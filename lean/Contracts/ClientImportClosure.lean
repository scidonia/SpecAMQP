import Std.Data.HashMap
import Lean.Parser.Module
import Lean.Elab.Import
import Lean.Util.Path

/-!
# The client import boundary is free of `Init.System.IO`

A downstream client imports two modules, `Client.State` and `Client.BrokerProfile`, and
neither may reach the `IO` machinery of the standard library through any import it makes.
The shared `Spec` and `Harness` modules behind those imports are the only place that
boundary can be lost: a single `import Lean.Data.Json` there pulls `Init.System.IO` into
both clients without changing a line of client code.

This check walks the compiler's own view of the source. It parses each module's header
with `Lean.Parser.parseHeader`, converts it with
`Lean.Elab.headerToImports header (includeInit := false)` so that only explicit imports
are edges — the compiler-injected `Init` prelude is not one — and resolves every module
name through `Lean.getSrcSearchPath` and `Lean.findLean`, first match wins, exactly as
Lean resolves a source import. Every explicit import is followed; no module is skipped
because of its name.

The assertions are:

* the explicit transitive closure of `Client.State` contains no `Init.System.IO` path;
* the explicit transitive closure of `Client.BrokerProfile` contains no
  `Init.System.IO` path;
* `Client.State` imports `Spec.Connection` and nothing else;
* `Client.BrokerProfile` imports `Spec.Codec` and nothing else;
* the same walk finds an explicit `Init.System.IO` path from `Harness.Codec`, so a
  closure reported IO-free is a statement about the tree and not about a walk that
  reaches nothing.

This is a statement about source imports. It does not claim that a module in the
closure mentions no `IO`-typed declaration through the implicit prelude.
-/

open Lean

namespace SpecAMQP.ClientImportClosure

/-- The explicit imports in one module's source header.

The module is resolved on `srcPath` and its header is parsed; a header that yields parse
errors is a setup failure rather than a graph result, so it is thrown instead of being
read as an empty import list. -/
def headerImports (srcPath : SearchPath) (mod : Name) : IO (Array Name) := do
  let file ← findLean srcPath mod
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file.toString
  let (header, _, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    let rendered ← messages.toList.mapM (fun message => Message.toString message)
    throw <| IO.userError
      s!"cannot parse the header of {mod} ({file}):\n{String.intercalate "\n" rendered}"
  return (Elab.headerToImports header (includeInit := false)).map (·.module)

/-- The explicit import graph reachable from `roots`, each module parsed once.

`graph[m]` is the array of explicit imports of `m`, in header order. A module is present
in the graph after its header has parsed, so an unparsable header fails the whole walk
rather than being mistaken for a leaf. -/
def buildGraph (srcPath : SearchPath) (roots : Array Name) :
    IO (Std.HashMap Name (Array Name)) := do
  let mut graph : Std.HashMap Name (Array Name) := {}
  let mut pending : List Name := roots.toList
  while !pending.isEmpty do
    let mod := pending.head!
    pending := pending.tail!
    if !graph.contains mod then
      let direct ← headerImports srcPath mod
      graph := graph.insert mod direct
      for imported in direct do
        if !graph.contains imported then
          pending := imported :: pending
  return graph

/-- The modules reachable from `root`, with the first parent that reached each one.

The root maps to `none`. A module absent from the map was not reached, which for
`Init.System.IO` is exactly the no-path assertion. -/
def explore (graph : Std.HashMap Name (Array Name)) (root : Name) :
    Std.HashMap Name (Option Name) :=
  Id.run do
    let mut parent : Std.HashMap Name (Option Name) := {}
    parent := parent.insert root none
    let mut frontier : Array Name := #[root]
    while !frontier.isEmpty do
      let mut next : Array Name := #[]
      for mod in frontier do
        for imported in (graph.get? mod).getD #[] do
          if !parent.contains imported then
            parent := parent.insert imported (some mod)
            next := next.push imported
      frontier := next
    return parent

/-- The root-to-`target` path in an `explore` map, if `target` was reached. -/
def pathTo (parent : Std.HashMap Name (Option Name)) (target : Name) :
    Option (List Name) :=
  if !parent.contains target then
    none
  else
    Id.run do
      let mut reversed : List Name := [target]
      let mut current := target
      let mut going := true
      while going do
        match parent.get? current with
        | some (some previous) =>
          reversed := previous :: reversed
          current := previous
        | _ => going := false
      return some reversed

/-- A path rendered in the order the imports are made. -/
def renderPath (path : List Name) : String :=
  String.intercalate " -> " (path.map (·.toString))

end SpecAMQP.ClientImportClosure

open SpecAMQP.ClientImportClosure

def main : IO Unit := do
  let srcPath ← getSrcSearchPath
  IO.println "explicit-import source search path:"
  for entry in srcPath do
    IO.println s!"  {entry}"

  let roots : Array Name := #[`Client.State, `Client.BrokerProfile, `Harness.Codec]
  let graph ← buildGraph srcPath roots
  IO.println s!"explicit modules reached from {roots.toList}: {graph.size}"

  let mut failures : Array String := #[]

  -- The client import surface is fixed: one explicit import each.
  let expectedImports : List (Name × List Name) :=
    [(`Client.State, [`Spec.Connection]),
     (`Client.BrokerProfile, [`Spec.Codec])]
  for (root, expected) in expectedImports do
    let actual := ((graph.get? root).getD #[]).toList
    IO.println s!"{root} direct imports: {actual}"
    if actual != expected then
      failures := failures.push
        s!"{root} imports {actual}, expected {expected}"

  -- Neither client root may reach Init.System.IO.
  for root in [`Client.State, `Client.BrokerProfile] do
    let parent := explore graph root
    IO.println s!"{root} explicit closure: {parent.size} modules"
    match pathTo parent `Init.System.IO with
    | some path =>
      IO.println s!"  REACHES Init.System.IO via {renderPath path}"
      failures := failures.push
        s!"{root} reaches Init.System.IO via {renderPath path}"
    | none =>
      IO.println s!"  no explicit path to Init.System.IO"

  -- The negative result is only meaningful if the walk finds an IO path where one is
  -- known to exist.
  let control := explore graph `Harness.Codec
  IO.println s!"positive control Harness.Codec explicit closure: {control.size} modules"
  match pathTo control `Init.System.IO with
  | some path =>
    IO.println s!"  REACHES Init.System.IO via {renderPath path}"
  | none =>
    IO.println s!"  does not reach Init.System.IO"
    failures := failures.push
      "positive control Harness.Codec does not reach Init.System.IO"

  if failures.isEmpty then
    IO.println "client import closure: every assertion holds"
  else
    IO.println s!"client import closure: {failures.size} assertion(s) failed"
    for failure in failures do
      IO.println s!"  FAIL: {failure}"
    throw <| IO.userError s!"{failures.size} assertion(s) failed"
