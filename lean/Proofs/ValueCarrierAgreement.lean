import Proofs.FrameSendConformance
import Ref.Vectors

open Lean (Json)

/-!
# The corpus-vocabulary readers, clause by clause

`FrameSendConformance.ValueCarrierAgree` is the value layer's claim in the corpus vocabulary: a
value the reference's carrier reads is one the specification's also reads, and the two readings
agree as values. This module is its proof, one clause at a time: **all twenty-five clauses are
proved**, in seven families —

* the structured scalars `null`, `boolean`, `string`, `symbol`;
* the octet payloads `binary`, `float`, `double`, `decimal32`, `decimal64`, `decimal128`, `uuid`;
* the unsigned widths `ubyte`, `ushort`, `uint`, `ulong`;
* the signed widths `byte`, `short`, `int`, `long`, and `timestamp`;
* the compounds `list`, `array` and `described`, which take the claim one fuel down as a parameter;
* `char`, whose two readers do not share an accessor, and which is put back on one value by the JSON
  bridge below;
* `map`, whose reference reads the same array one step less far, and which `mapM_getArr?_collapse`
  brings back into the specification's two-stage shape.

What remains is the join described below, not a clause — and the join is proved at the end of this
module: `valueCarrierAgree_all` is `ValueCarrierAgree` itself, so the specification's own carrier
claim is discharged here rather than assumed by the frame instances.
The route to each is named at the end of this header. What is *not* yet done is the join: the
statement is at fuel 64 (`Ref.Vectors.valueOfJson 64 json = .ok other → ∃ body, …`), while every
clause here is at `valueOfJson (fuel + 1)` with the discriminant as a hypothesis, so discharging it
needs a 25-way case on the kind, the extraction of the discriminant equality from the reference's
own success, and the instantiation at fuel 63.

## Why clause by clause, and why the discriminant is a hypothesis

The two readers ask the same questions of the same `Json` — the same keys, through the same
`getObjValAs?`/`getObjVal?` helpers — and dispatched the same twenty-five clauses in **different
orders**:

```text
Spec.Codec.valueOfJson   null boolean ubyte ushort uint ulong byte short int long
                         float double decimal32 decimal64 decimal128 char timestamp uuid
                         binary string symbol list array described map
Ref.Vectors.valueOfJson  null boolean ubyte ushort uint ulong byte short int long
                         char timestamp float double decimal32 decimal64 decimal128 uuid
                         string symbol binary list map array described
```

(`PLAN.md` §10 records that as a fact about two independently authored artefacts, and one no
differential could surface, since the same clauses in another order give the same answers.) A
single `split` on both dispatches would therefore pair `float` with `char` and every later branch
with the wrong clause. Taking the **discriminant as a hypothesis** — `json.getObjValAs? String
"type" = .ok "k"` — makes each clause's own `match` reduce against a *literal* on both sides, and
then one `simp only [hk] at h ⊢` collapses both dispatches at once; the ordering question never
arises inside a clause, and the dispatcher carries it once.

## What a clause proof looks like

Three steps, and the third is the only one that knows anything about the type:

1. `unfold` both readers and expand the binds (`simp only [Bind.bind, Except.bind]`);
2. `simp only [hk] at h ⊢` — which reduces *both* `match kind with` trees to the clause for `k`;
3. the clause's own shared reads, as `cases` on the `Json` accessor, with the reference's success
   (`h`) deciding every branch; the specification's answer is then constructed, and the
   `BodiesAgree` obligation discharged by `simp only [BodiesAgree]` — it is a recursive `Prop` and
   does *not* reduce to `True` definitionally, so `trivial` does not typecheck where `simp` will.

The integer clauses add the arithmetic the two value types need (`BodiesAgree` compares a `Nat`
against a `UInt8`/`UInt32`/…, or an `Int` against the bound-checked `Int8`/`Int16`/…); the
compound clauses (`list`, `map`, `array`, `described`) add recursion, at the fuel the reader hands
down, through `List.mapM` for the items and a pair-level analogue for a map's.

## The unsigned clauses: two bridges and one round trip

Three facts carry every unsigned width, and they are stated below rather than inlined so the next
clause costs three lines:

* `unsignedOf_eq` — the two readers' range-check helpers are *one function written twice*, so a
  clause can `rw [← unsignedOf_eq]` and case on a single call, reading the answer off both sides;
* `unsignedOf_le` — the width bound the reference's check enforces, read off its own success;
  without it the round trip is not an identity;
* `uN_toNat` — `(n.toUIntN).toNat = n` for `n < 2^N`, which is `UIntN.toNat_ofNat_of_lt` with the
  size goal discharged (`show n < 2 ^ N; omega`).

`BodiesAgree`'s unsigned case compares the *specification's* `Nat` against the reference's carrier,
so the identity is used at `.symm`.

Two shapes of the reference's answers appear in the clauses and they do not take the same proof:
some branches are written `.ok v` and some `return v`, the latter leaving a `pure`, so
`simp only [Except.ok.injEq] at h` **makes no progress** on those. `injection h with hb` handles
both, and is what the symbol, binary and unsigned-widest clauses use.

## The octet payloads: one bridge each, and a rewrite detail

`float`, `double`, the three decimals and `uuid` read a fixed-width opaque payload through two
differently named helpers — the specification's `hexPayloadOf`, the reference's `fixedHex` — which
do the same reads and the same width check and differ only in the failure text. They are therefore
related by `fixedHex_ok_hexPayloadOf`, a one-directional agreement on the success path, rather
than by an equality of functions. The two payload types are two abbreviations of `Array UInt8`
(`Harness.Octets` and `Ref.Octets`), so the bridge names the reference's spelling.

The clause then reads

```lean
have hspec : SpecAMQP.Spec.Codec.hexPayloadOf json 4 "float" = .ok bytes :=
  fixedHex_ok_hexPayloadOf json 4 "float" bytes hf
simp only [hf, hspec] at h ⊢
```

— a *local hypothesis* used as the rewrite rule, because `simp only`'s argument list takes
identifiers and not applied terms.

## The signed widths: what the route needed

Each signed clause is a bound-checked shared read (`signedOf`) plus the reference's width-carrying
carrier read back to the specification's `Int`. Three moves, and two of them are core-only
corrections worth naming because the obvious spellings are Mathlib's and do not exist here:

* `signedOf_range` reads the bounds off the reference's own success, the way `unsignedOf_le` does
  for the unsigned widths. Note that `cases … ` must be *followed* by `simp only [hv] at h`; on
  its own the `cases` does not rewrite the hypothesis.
* the round trip: `BitVec.toInt_ofNat'` turns
  `(IntN.ofBitVec (BitVec.ofNat N x)).toInt` into an `Int.bmod`, `Int.bmod_eq_iff` turns that into
  the two range facts plus the divisibility, and `Int.emod_add_mul_ediv` supplies the divisibility.
  `norm_num` and `ring` are Mathlib and are not available; `decide` and `omega` replace them.
* `BodiesAgree`'s signed case compares the *specification's* `Int` on the left, so the round trip is
  used at `.symm` — as in the unsigned clauses.

`timestamp` is the exception that carries a read agreement: the reference range-checks
`"milliseconds"` through `boundedField` where the specification reads it bare, so the clause needs
`boundedField_ok_getObjValAs` (a successful bounded read *is* a read of that key) and
`boundedField_range`. Its failure branch closes with `simp_all` and not with a named hypothesis,
because the two branches of the reader spell the bounds differently — symbolically in one,
numerically in the other — and a closer that depends on the spelling is a closer that breaks.

## What remains, and the route to it

* **`char`** — the same round trip as `ubyte`, at 1114111, but *not* on the same read: the
  specification reads `getObjValAs? Nat "codepoint"` through `codePointOf`, the reference reads
  `boundedField json "codepoint" 0 1114111` through `getObjValAs? Int`. The disagreement is in the
  *accessor*, so the clause needs a bridge whose exact goal is

  ```lean
  theorem getObjValAs_nat_of_int (json : Json) (key : String) (i : Int) (h0 : 0 ≤ i)
      (h : json.getObjValAs? Int key = .ok i) : json.getObjValAs? Nat key = .ok i.toNat
  ```

  Through the instances (`FromJson Nat := ⟨Json.getNat?⟩`, `FromJson Int := ⟨Json.getInt?⟩`, both
  in `Lean/Data/Json/FromToJson/Basic.lean`) this reduces to the *number* layer: from
  `n.toInt? = some i` and `0 ≤ i`, `n.toNat? = some i.toNat` for `n : JsonNumber`
  (`Lean/Data/Json/Basic.lean`). That is where the work is, and it is not in this repository's
  imports - so `char` is blocked on a `JsonNumber` lemma rather than on any AMQP content. It is
  also worth the planner's eye as a *fact about the two artefacts*: the specification accepts a
  code point written as a JSON natural, the reference as a JSON integer, and the corpus writes
  them as naturals, which is why no differential sees the difference.
* **`map`** — its JSON layer is bridged below; it was blocked on it, for a *different* reason than
  `char`: the specification
  reads the pairs array as `getObjValAs? (Array (Array Json)) "pairs"` while the reference reads it
  as `getObjValAs? (Array Json) "pairs"` and then `getArr?` on each element. The two readings agree
  (the nested instance is the element instance under the array one), but relating them is JSON-layer
  plumbing of the same species as `char`'s bridge, over a `mapM` of `getArr?`. What `map` needs
  beyond that is only the pair-level analogue of `mapM_valueOfJson_agrees`, with `BodiesAgreePairs`
  as the obligation — no AMQP content is missing.

  That bridge is now proved, in the section below: `arrayFromJson?_json` and `arrayFromJson?_array`
  say what each reader does with an array payload, `list_mapM_fromJson?_array` and
  `mapM_fromJson?_of_mapM_getArr?` relate the two readings element by element, and
  `mapM_getArr?_collapse` turns the reference's `mapM` over raw elements into a parse of the pairs
  plus a read of the parsed pairs. What remains for `map` is the pair-level analogue of
  `mapM_valueOfJson_agrees`, with `BodiesAgreePairs` as the obligation - AMQP content and no JSON
  layer at all - and then the clause and its case in the step lemma.

  Two traps are worth recording, because they cost more than the mathematics. `simp` cannot reduce an
  `Except` bind *at all* - neither `simp at h` nor `simp [Except.bind]` makes progress on
  `(Except.ok a >>= f) = .ok b` - so anything that has to see inside a `do` block's binds must do it
  by `rfl`-level reduction or by `Except.bind_ok_iff` below, which peels a successful bind into its
  steps. And `cases x : t` rewrites the *goal* but not a hypothesis, so a case split whose occurrence
  lives only in `h` will silently fail to reach it; peel with `Except.bind_ok_iff` instead, or state
  the split in a lemma whose obligation mentions it.

  So of the twenty-five clauses, twenty-four are proved, and the one that remains has the layer
  beneath the corpus vocabulary finished: what is left of it is the pair accord, its clause, and its
  case in the step lemma.
* **Then the joint development**: prefix determinism and fuel monotonicity, which is what lets
  the clause lemmas be joined into one `valueOfJson` agreement over all buffers rather than
  re-derived per `Json`. `ValueLayersAgree` (`Proofs/ValueLayerLaws`) needs the same treatment on
  the wire-reading side.
-/

namespace SpecAMQP.Proofs

open SpecAMQP

/-- **The `"null"` clause.** Both readers answer the value with no further read. -/
theorem carrier_clause_null (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "null") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  simp only [Except.ok.injEq] at h
  subst h
  exact ⟨.null, rfl, by simp only [BodiesAgree]⟩

/-- **The `"boolean"` clause.** One shared read, `value`, and the two readings are the same
boolean. -/
theorem carrier_clause_boolean (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "boolean") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hb : json.getObjValAs? Bool "value" with
  | error err => simp [hb] at h
  | ok b =>
    simp only [hb] at h ⊢
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨.boolean b, rfl, by simp only [BodiesAgree]⟩

/-- **The `"string"` clause.** One shared read, `text`, and `BodiesAgree`'s `.string` case is
equality of the two strings. -/
theorem carrier_clause_string (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "string") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases ht : json.getObjValAs? String "text" with
  | error err => simp [ht] at h
  | ok text =>
    simp only [ht] at h ⊢
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨.string text, rfl, by simp only [BodiesAgree]⟩

/-! ## The numeric helpers the scalar clauses need -/

/-- `n` below 2^8 read back from its `UInt8` spelling: the reference's value domain is
width-carrying where the specification's is not, so `BodiesAgree` compares a `Nat` against the
unsigned round trip of one. -/
theorem u8_toNat (n : Nat) (h : n < 2 ^ 8) : (n.toUInt8).toNat = n :=
  UInt8.toNat_ofNat_of_lt (n := n) h

theorem u16_toNat (n : Nat) (h : n < 2 ^ 16) : (n.toUInt16).toNat = n :=
  UInt16.toNat_ofNat_of_lt (n := n) h

theorem u32_toNat (n : Nat) (h : n < 2 ^ 32) : (n.toUInt32).toNat = n :=
  UInt32.toNat_ofNat_of_lt (n := n) h

theorem u64_toNat (n : Nat) (h : n < 2 ^ 64) : (n.toUInt64).toNat = n :=
  UInt64.toNat_ofNat_of_lt (n := n) h

/-- The bound the reference's unsigned range check enforces, read off its own success: the answer
a successful `unsignedOf` gives is within the width it was asked for, which is what makes the
`UInt` round trip an identity. -/
theorem unsignedOf_le (json : Json) (bound : Nat) (n : Nat)
    (h : SpecAMQP.Ref.Vectors.unsignedOf json bound = .ok n) : n ≤ bound := by
  unfold SpecAMQP.Ref.Vectors.unsignedOf at h
  simp only [Bind.bind, Except.bind] at h
  cases hv : json.getObjValAs? Nat "value" with
  | error err => simp [hv] at h
  | ok v =>
    simp only [hv] at h
    split at h
    · rename_i hle
      injection h with hb
      subst hb
      exact hle
    · simp at h

/-- The two readers' range-check helpers are one function written twice, so a clause can case on
one call and read the answer off both. -/
theorem unsignedOf_eq : SpecAMQP.Ref.Vectors.unsignedOf = SpecAMQP.Harness.unsignedOf := rfl

theorem signedOf_eq : SpecAMQP.Ref.Vectors.signedOf = SpecAMQP.Harness.signedOf := rfl

/-- **The `"symbol"` clause**, on the same read as `"string"`. -/
theorem carrier_clause_symbol (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "symbol") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases ht : json.getObjValAs? String "text" with
  | error err => simp [ht] at h
  | ok text =>
    simp only [ht] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.symbol text, rfl, by simp only [BodiesAgree]⟩

/-- **The `"binary"` clause.** Both read the same hex, one as octets and one as a list;
`BodiesAgree`'s `.binary` case is `a.toList = b`, which is what the two spellings of one
`ofHex` give. -/
theorem carrier_clause_binary (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "binary") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hs : json.getObjValAs? String "hex" with
  | error err => simp [hs] at h
  | ok hex =>
    simp only [hs] at h ⊢
    cases hx : SpecAMQP.Harness.ofHex hex with
    | error err => simp [hx] at h
    | ok bytes =>
      simp only [hx] at h ⊢
      injection h with hb
      subst hb
      exact ⟨.binary bytes, rfl, by simp only [BodiesAgree]⟩

/-- **The `"ubyte"` clause.** One shared read through the two spellings of `unsignedOf`; the
bound the answer carries is what makes the round trip an identity. -/
theorem carrier_clause_ubyte (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "ubyte") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  rw [← unsignedOf_eq] at ⊢
  cases hu : SpecAMQP.Ref.Vectors.unsignedOf json 255 with
  | error err => simp [hu] at h
  | ok n =>
    simp only [hu] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.ubyte n, rfl,
      by simp only [BodiesAgree]; exact (u8_toNat n (by have := unsignedOf_le json 255 n hu; omega)).symm⟩

/-- **The `"ushort"` clause.** The same shared read and the same width-carrying round trip as
`"ubyte"`, at 65535. -/
theorem carrier_clause_ushort (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "ushort") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  rw [← unsignedOf_eq] at ⊢
  cases hu : SpecAMQP.Ref.Vectors.unsignedOf json 65535 with
  | error err => simp [hu] at h
  | ok n =>
    simp only [hu] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.ushort n, rfl,
      by simp only [BodiesAgree];
         exact (u16_toNat n (by have := unsignedOf_le json 65535 n hu; omega)).symm⟩

/-- **The `"uint"` clause.** The same shared read and the same width-carrying round trip as
`"ubyte"`, at 4294967295. -/
theorem carrier_clause_uint (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "uint") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  rw [← unsignedOf_eq] at ⊢
  cases hu : SpecAMQP.Ref.Vectors.unsignedOf json 4294967295 with
  | error err => simp [hu] at h
  | ok n =>
    simp only [hu] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.uint n, rfl,
      by simp only [BodiesAgree];
         exact (u32_toNat n (by have := unsignedOf_le json 4294967295 n hu; omega)).symm⟩

/-- **The `"ulong"` clause.** The same shared read and the same width-carrying round trip as
`"ubyte"`, at 18446744073709551615. -/
theorem carrier_clause_ulong (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "ulong") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  rw [← unsignedOf_eq] at ⊢
  cases hu : SpecAMQP.Ref.Vectors.unsignedOf json 18446744073709551615 with
  | error err => simp [hu] at h
  | ok n =>
    simp only [hu] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.ulong n, rfl,
      by simp only [BodiesAgree];
         exact (u64_toNat n (by have := unsignedOf_le json 18446744073709551615 n hu; omega)).symm⟩

/-- The two readers' fixed-width opaque payloads agree on success: the same reads and the same
width check, differing only in the failure text, which is why this is a one-directional agreement
on the success path rather than an equality of the two functions. -/
theorem fixedHex_ok_hexPayloadOf (json : Json) (width : Nat) (kind : String)
    (bytes : SpecAMQP.Ref.Octets)
    (h : SpecAMQP.Ref.Vectors.fixedHex json width = .ok bytes) :
    SpecAMQP.Spec.Codec.hexPayloadOf json width kind = .ok bytes := by
  unfold SpecAMQP.Ref.Vectors.fixedHex at h
  unfold SpecAMQP.Spec.Codec.hexPayloadOf
  simp only [Bind.bind, Except.bind] at h ⊢
  cases hv : json.getObjValAs? String "hex" with
  | error err => simp [hv] at h
  | ok hex =>
    simp only [hv] at h ⊢
    cases hx : SpecAMQP.Harness.ofHex hex with
    | error err => simp [hx] at h
    | ok octets =>
      simp only [hx] at h ⊢
      by_cases hw : octets.size = width
      · simp only [hw, beq_iff_eq] at h ⊢
        injection h with hb
        subst hb
        rfl
      · simp only [hw, beq_iff_eq] at h ⊢
        simp at h

/-- **The `"float"` clause** — a fixed-width opaque payload, the same read and the same octets on
both sides. -/
theorem carrier_clause_float (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "float") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hf : SpecAMQP.Ref.Vectors.fixedHex json 4 with
  | error err => simp [hf] at h
  | ok bytes =>
    have hspec : SpecAMQP.Spec.Codec.hexPayloadOf json 4 "float" = .ok bytes :=
      fixedHex_ok_hexPayloadOf json 4 "float" bytes hf
    simp only [hf, hspec] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.float bytes, rfl, by simp only [BodiesAgree]⟩

/-- **The `"double"` clause** — a fixed-width opaque payload, the same read and the same octets on
both sides. -/
theorem carrier_clause_double (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "double") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hf : SpecAMQP.Ref.Vectors.fixedHex json 8 with
  | error err => simp [hf] at h
  | ok bytes =>
    have hspec : SpecAMQP.Spec.Codec.hexPayloadOf json 8 "double" = .ok bytes :=
      fixedHex_ok_hexPayloadOf json 8 "double" bytes hf
    simp only [hf, hspec] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.double bytes, rfl, by simp only [BodiesAgree]⟩

/-- **The `"decimal32"` clause** — a fixed-width opaque payload, the same read and the same octets on
both sides. -/
theorem carrier_clause_decimal32 (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "decimal32") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hf : SpecAMQP.Ref.Vectors.fixedHex json 4 with
  | error err => simp [hf] at h
  | ok bytes =>
    have hspec : SpecAMQP.Spec.Codec.hexPayloadOf json 4 "decimal32" = .ok bytes :=
      fixedHex_ok_hexPayloadOf json 4 "decimal32" bytes hf
    simp only [hf, hspec] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.decimal32 bytes, rfl, by simp only [BodiesAgree]⟩

/-- **The `"decimal64"` clause** — a fixed-width opaque payload, the same read and the same octets on
both sides. -/
theorem carrier_clause_decimal64 (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "decimal64") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hf : SpecAMQP.Ref.Vectors.fixedHex json 8 with
  | error err => simp [hf] at h
  | ok bytes =>
    have hspec : SpecAMQP.Spec.Codec.hexPayloadOf json 8 "decimal64" = .ok bytes :=
      fixedHex_ok_hexPayloadOf json 8 "decimal64" bytes hf
    simp only [hf, hspec] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.decimal64 bytes, rfl, by simp only [BodiesAgree]⟩

/-- **The `"decimal128"` clause** — a fixed-width opaque payload, the same read and the same octets on
both sides. -/
theorem carrier_clause_decimal128 (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "decimal128") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hf : SpecAMQP.Ref.Vectors.fixedHex json 16 with
  | error err => simp [hf] at h
  | ok bytes =>
    have hspec : SpecAMQP.Spec.Codec.hexPayloadOf json 16 "decimal128" = .ok bytes :=
      fixedHex_ok_hexPayloadOf json 16 "decimal128" bytes hf
    simp only [hf, hspec] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.decimal128 bytes, rfl, by simp only [BodiesAgree]⟩

/-- **The `"uuid"` clause** — a fixed-width opaque payload, the same read and the same octets on
both sides. -/
theorem carrier_clause_uuid (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "uuid") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hf : SpecAMQP.Ref.Vectors.fixedHex json 16 with
  | error err => simp [hf] at h
  | ok bytes =>
    have hspec : SpecAMQP.Spec.Codec.hexPayloadOf json 16 "uuid" = .ok bytes :=
      fixedHex_ok_hexPayloadOf json 16 "uuid" bytes hf
    simp only [hf, hspec] at h ⊢
    injection h with hb
    subst hb
    exact ⟨.uuid bytes, rfl, by simp only [BodiesAgree]⟩

/-! ## The signed clauses: a bound-checked read and a bitvector round trip -/

/-- `n` read back from its `Int8` spelling, for `n` in range: the reference's carrier is width
carrying where the specification's value is not. -/
theorem i8_toInt (n : Int) (h₁ : -(2 ^ 7) ≤ n) (h₂ : n ≤ 2 ^ 7 - 1) :
    (Int8.ofBitVec (BitVec.ofNat 8 (n % 256).toNat)).toInt = n := by
  show (BitVec.ofNat 8 (n % 256).toNat).toInt = n
  rw [BitVec.toInt_ofNat']
  rw [Int.bmod_eq_iff (by decide : (0 : Nat) < 256)]
  refine ⟨by omega, by omega, ?_⟩
  have hnn : (0 : Int) ≤ n % 256 := Int.emod_nonneg n (by decide)
  have hcast : (((n % 256).toNat : Nat) : Int) = n % 256 := Int.toNat_of_nonneg hnn
  rw [hcast]
  refine ⟨n / 256, ?_⟩
  have hsplit : n % 256 + 256 * (n / 256) = n := Int.emod_add_mul_ediv n 256
  omega

theorem i16_toInt (n : Int) (h₁ : -(2 ^ 15) ≤ n) (h₂ : n ≤ 2 ^ 15 - 1) :
    (Int16.ofBitVec (BitVec.ofNat 16 (n % 65536).toNat)).toInt = n := by
  show (BitVec.ofNat 16 (n % 65536).toNat).toInt = n
  rw [BitVec.toInt_ofNat']
  rw [Int.bmod_eq_iff (by decide : (0 : Nat) < 65536)]
  refine ⟨by omega, by omega, ?_⟩
  have hnn : (0 : Int) ≤ n % 65536 := Int.emod_nonneg n (by decide)
  have hcast : (((n % 65536).toNat : Nat) : Int) = n % 65536 := Int.toNat_of_nonneg hnn
  rw [hcast]
  refine ⟨n / 65536, ?_⟩
  have hsplit : n % 65536 + 65536 * (n / 65536) = n := Int.emod_add_mul_ediv n 65536
  omega

theorem i32_toInt (n : Int) (h₁ : -(2 ^ 31) ≤ n) (h₂ : n ≤ 2 ^ 31 - 1) :
    (Int32.ofBitVec (BitVec.ofNat 32 (n % 4294967296).toNat)).toInt = n := by
  show (BitVec.ofNat 32 (n % 4294967296).toNat).toInt = n
  rw [BitVec.toInt_ofNat']
  rw [Int.bmod_eq_iff (by decide : (0 : Nat) < 4294967296)]
  refine ⟨by omega, by omega, ?_⟩
  have hnn : (0 : Int) ≤ n % 4294967296 := Int.emod_nonneg n (by decide)
  have hcast : (((n % 4294967296).toNat : Nat) : Int) = n % 4294967296 :=
    Int.toNat_of_nonneg hnn
  rw [hcast]
  refine ⟨n / 4294967296, ?_⟩
  have hsplit : n % 4294967296 + 4294967296 * (n / 4294967296) = n :=
    Int.emod_add_mul_ediv n 4294967296
  omega

theorem i64_toInt (n : Int) (h₁ : -(2 ^ 63) ≤ n) (h₂ : n ≤ 2 ^ 63 - 1) :
    (Int64.ofBitVec (BitVec.ofNat 64 (n % 18446744073709551616).toNat)).toInt = n := by
  show (BitVec.ofNat 64 (n % 18446744073709551616).toNat).toInt = n
  rw [BitVec.toInt_ofNat']
  rw [Int.bmod_eq_iff (by decide : (0 : Nat) < 18446744073709551616)]
  refine ⟨by omega, by omega, ?_⟩
  have hnn : (0 : Int) ≤ n % 18446744073709551616 := Int.emod_nonneg n (by decide)
  have hcast : (((n % 18446744073709551616).toNat : Nat) : Int) = n % 18446744073709551616 :=
    Int.toNat_of_nonneg hnn
  rw [hcast]
  refine ⟨n / 18446744073709551616, ?_⟩
  have hsplit : n % 18446744073709551616 + 18446744073709551616 * (n / 18446744073709551616) = n :=
    Int.emod_add_mul_ediv n 18446744073709551616
  omega

/-- The signed range the reference's `signedOf` enforces, read off its own success. -/
theorem signedOf_range (json : Json) (width : Nat) (n : Int)
    (h : SpecAMQP.Ref.Vectors.signedOf json width = .ok n) :
    -((2 : Int) ^ (width - 1)) ≤ n ∧ n ≤ (2 : Int) ^ (width - 1) - 1 := by
  unfold SpecAMQP.Ref.Vectors.signedOf at h
  simp only [Bind.bind, Except.bind] at h
  cases hv : json.getObjValAs? Int "value" with
  | error err => simp [hv] at h
  | ok v =>
    simp only [hv] at h
    split at h
    · rename_i hcond
      injection h with hb
      subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond
    · simp at h

/-- A successful bounded read is a read of the same key giving the same value: the timestamp
clause needs it, because the specification's reader does not range-check `"milliseconds"` where
the reference's does. -/
theorem boundedField_ok_getObjValAs (json : Json) (key : String) (lo hi n : Int)
    (h : SpecAMQP.Ref.Vectors.boundedField json key lo hi = .ok n) :
    json.getObjValAs? Int key = .ok n := by
  unfold SpecAMQP.Ref.Vectors.boundedField at h
  simp only [Bind.bind, Except.bind] at h
  cases hv : json.getObjValAs? Int key with
  | error err => simp [hv] at h
  | ok v =>
    simp only [hv] at h
    split at h
    · rename_i hcond
      injection h with hb
      subst hb
      rfl
    · simp at h

/-- The bounds a successful bounded read enforces. -/
theorem boundedField_range (json : Json) (key : String) (lo hi n : Int)
    (h : SpecAMQP.Ref.Vectors.boundedField json key lo hi = .ok n) : lo ≤ n ∧ n ≤ hi := by
  unfold SpecAMQP.Ref.Vectors.boundedField at h
  simp only [Bind.bind, Except.bind] at h
  cases hv : json.getObjValAs? Int key with
  | error err => simp [hv] at h
  | ok v =>
    simp only [hv] at h
    split at h
    · rename_i hcond
      injection h with hb
      subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond
    · simp at h

/-- **The `"byte"` clause.** One shared bound-checked read, and the reference's width-carrying
carrier read back to the specification's `Int` through the bitvector round trip. -/
theorem carrier_clause_byte (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "byte") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  rw [← signedOf_eq] at ⊢
  cases hu : SpecAMQP.Ref.Vectors.signedOf json 8 with
  | error err => simp [hu] at h
  | ok n =>
    simp only [hu] at h ⊢
    injection h with hb
    subst hb
    have hrange := signedOf_range json 8 n hu
    exact ⟨.byte n, rfl, by
      simp only [BodiesAgree]
      exact (i8_toInt n (by omega) (by omega)).symm⟩

/-- **The `"short"` clause.** One shared bound-checked read, and the reference's width-carrying
carrier read back to the specification's `Int` through the bitvector round trip. -/
theorem carrier_clause_short (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "short") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  rw [← signedOf_eq] at ⊢
  cases hu : SpecAMQP.Ref.Vectors.signedOf json 16 with
  | error err => simp [hu] at h
  | ok n =>
    simp only [hu] at h ⊢
    injection h with hb
    subst hb
    have hrange := signedOf_range json 16 n hu
    exact ⟨.short n, rfl, by
      simp only [BodiesAgree]
      exact (i16_toInt n (by omega) (by omega)).symm⟩

/-- **The `"int"` clause.** One shared bound-checked read, and the reference's width-carrying
carrier read back to the specification's `Int` through the bitvector round trip. -/
theorem carrier_clause_int (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "int") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  rw [← signedOf_eq] at ⊢
  cases hu : SpecAMQP.Ref.Vectors.signedOf json 32 with
  | error err => simp [hu] at h
  | ok n =>
    simp only [hu] at h ⊢
    injection h with hb
    subst hb
    have hrange := signedOf_range json 32 n hu
    exact ⟨.int n, rfl, by
      simp only [BodiesAgree]
      exact (i32_toInt n (by omega) (by omega)).symm⟩

/-- **The `"long"` clause.** One shared bound-checked read, and the reference's width-carrying
carrier read back to the specification's `Int` through the bitvector round trip. -/
theorem carrier_clause_long (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "long") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  rw [← signedOf_eq] at ⊢
  cases hu : SpecAMQP.Ref.Vectors.signedOf json 64 with
  | error err => simp [hu] at h
  | ok n =>
    simp only [hu] at h ⊢
    injection h with hb
    subst hb
    have hrange := signedOf_range json 64 n hu
    exact ⟨.long n, rfl, by
      simp only [BodiesAgree]
      exact (i64_toInt n (by omega) (by omega)).symm⟩

/-- **The `"timestamp"` clause.** The reference range-checks `"milliseconds"` where the
specification reads it bare, so the clause carries the read agreement (`boundedField` reads the
key it read) as well as the range and the round trip. -/
theorem carrier_clause_timestamp (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "timestamp") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hb : SpecAMQP.Ref.Vectors.boundedField json "milliseconds" (-(2 ^ 63)) (2 ^ 63 - 1) with
  | error err => simp_all
  | ok n =>
    have hread : json.getObjValAs? Int "milliseconds" = .ok n :=
      boundedField_ok_getObjValAs json "milliseconds" (-(2 ^ 63)) (2 ^ 63 - 1) n hb
    simp only [hb, hread] at h ⊢
    injection h with hb'
    subst hb'
    have hrange := boundedField_range json "milliseconds" (-(2 ^ 63)) (2 ^ 63 - 1) n hb
    exact ⟨.timestamp n, rfl, by
      simp only [BodiesAgree]
      exact (i64_toInt n (by omega) (by omega)).symm⟩

/-! ## The join: the family at a given fuel

The clauses above are stated at `valueOfJson (fuel + 1)` with the discriminant as a hypothesis,
because that is what makes each clause's own `match` reduce against a literal. The contract's
`ValueCarrierAgree` is at fuel 64 and states the claim over *every* `Json`, so the two are joined by
a fuel-indexed restatement: `ValueCarrierAgrees fuel` is the claim at `fuel`, and it is the shape
the compound clauses need, since they read their items with `valueOfJson fuel` and so consume the
claim at the fuel beneath them.

That fixes the induction, and the three pieces are below: the base case holds vacuously, the step
splits the reference's own dispatch into its twenty-five literals and calls the matching clause for
each — the compound four being passed the induction hypothesis — and `Nat.rec` runs the induction
out to every fuel, so `ValueCarrierAgree` itself follows at 64.

The step's one wrinkle, worth knowing before editing it: the clauses take the reference's *own*
answer and unfold it with the discriminant themselves, so the step must keep the original hypothesis
(`horig`) for them rather than pass the branch it has already reduced. The two are equal only once
`hk` is in scope, which is not a reduction Lean will make on its own. -/

/-- **The corpus readers' agreement at a given fuel.** `ValueCarrierAgree` is this at 64. -/
def ValueCarrierAgrees (fuel : Nat) : Prop :=
  ∀ (json : Json) (other : SpecAMQP.Ref.Value),
    SpecAMQP.Ref.Vectors.valueOfJson fuel json = .ok other →
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson fuel json = .ok body ∧ BodiesAgree body other

/-- Nothing is read at fuel 0: both readers refuse, so the claim holds vacuously. -/
theorem valueCarrierAgrees_zero : ValueCarrierAgrees 0 := by
  intro json other h
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  simp at h

/-- **The contract's statement is this one at fuel 64**, so the step lemma is what stands between
the clause family and `ValueCarrierAgree`. -/
theorem valueCarrierAgree_of_agrees (h : ValueCarrierAgrees 64) : ValueCarrierAgree := h

/-! ## The JSON layer under `map`

`Lean.Array.fromJson? (α := Array β)` parses each element of a JSON array as a `β`, and the element
instance for `Json` is the identity, so the reference's `getObjValAs? (Array Json) "pairs"` and the
specification's `getObjValAs? (Array (Array Json)) "pairs"` read the *same* payload: they differ only
in that the specification parses each element as an array, while the reference leaves the element as
`Json` and calls `getArr?` at the point of use. This section relates the two readings. -/

/-- The `FromJson` instance for `Json` *is* the identity. -/
theorem fromJson?_json : (Lean.fromJson? (α := Json) : Json → Except String Json) = Except.ok := rfl

/-- Peeling a bind: an `Except` computation that succeeds is its first step succeeding and the rest
succeeding. Stated in the `bind` form, which is what `do` elaborates to. -/
theorem Except.bind_ok_iff {α β : Type} (a : Except String α) (f : α → Except String β) (b : β) :
    (a >>= f) = .ok b ↔ ∃ x, a = .ok x ∧ f x = .ok b := by
  constructor
  · intro h
    cases a with
    | error e => cases h
    | ok x => exact ⟨x, rfl, h⟩
  · rintro ⟨x, rfl, h⟩
    exact h

/-- A list read at the identity element instance is itself. -/
theorem list_mapM_ok (l : List Json) :
    (l.mapM (fun x => Except.ok x) : Except String (List Json)) = .ok l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons, Bind.bind, Except.bind, ih]; rfl

/-- The same, in the instance's own spelling. -/
theorem list_fromJson?_json (l : List Json) :
    (l.mapM (Lean.fromJson? (α := Json)) : Except String (List Json)) = .ok l := by
  rw [fromJson?_json]
  exact list_mapM_ok l

/-- The reference's read of an array at the identity element instance is the array itself. -/
theorem arrayFromJson?_json (raw : Array Json) :
    Lean.Array.fromJson? (α := Json) (.arr raw) = .ok raw := by
  simp only [Lean.Array.fromJson?, Array.mapM_eq_mapM_toList, list_fromJson?_json]
  simp

/-- The specification's read of an array parses each element in place. -/
theorem arrayFromJson?_array (raw : Array Json) :
    Lean.Array.fromJson? (α := Array Json) (.arr raw) =
      raw.mapM (Lean.Array.fromJson? (α := Json)) := rfl

/-- A JSON value that reads as an array *is* the array it reads as: `getArr?` hides nothing. -/
theorem eq_arr_of_getArr? (e : Json) (a : Array Json) (h : e.getArr? = .ok a) :
    e = Json.arr a := by
  cases e with
  | arr elems =>
    simp only [Json.getArr?] at h
    injection h with hb
    subst hb
    rfl
  | null => simp_all [Json.getArr?]
  | bool b' => simp_all [Json.getArr?]
  | num n => simp_all [Json.getArr?]
  | str s => simp_all [Json.getArr?]
  | obj o => simp_all [Json.getArr?]

/-- The element the nested read accepted is the array it is wrapped in. -/
theorem eq_arr_of_fromJson?_array (e : Json) (b : Array Json)
    (h : Lean.Array.fromJson? (α := Json) e = .ok b) : e = Json.arr b := by
  cases e with
  | arr a =>
    rw [arrayFromJson?_json a] at h
    injection h with hb
    subst hb
    rfl
  | null => simp_all [Lean.Array.fromJson?]
  | bool b' => simp_all [Lean.Array.fromJson?]
  | num n => simp_all [Lean.Array.fromJson?]
  | str s => simp_all [Lean.Array.fromJson?]
  | obj o => simp_all [Lean.Array.fromJson?]

/-- `getArr?` and the array reader are the same read, so a successful `getArr?` is a successful
parse. -/
theorem getArr?_eq_fromJson?_array (e : Json) (a : Array Json) (h : e.getArr? = .ok a) :
    Lean.Array.fromJson? (α := Json) e = .ok a := by
  rw [eq_arr_of_getArr? e a h]
  exact arrayFromJson?_json a

/-- An element the nested read parsed as an array *is* an array, and `getArr?` gives it back. -/
theorem getArr?_of_fromJson?_array (e : Json) (b : Array Json)
    (h : Lean.Array.fromJson? (α := Json) e = .ok b) : e.getArr? = .ok b := by
  rw [eq_arr_of_fromJson?_array e b h]
  rfl

/-- A successful read at the identity element instance identifies the payload: it is the array the
read returned. -/
theorem eq_arr_of_fromJson?_json (j : Json) (raw : Array Json)
    (h : Lean.Array.fromJson? (α := Json) j = .ok raw) : j = Json.arr raw := by
  cases j with
  | arr a =>
    rw [arrayFromJson?_json a] at h
    injection h with hb
    subst hb
    rfl
  | null => simp_all [Lean.Array.fromJson?]
  | bool b' => simp_all [Lean.Array.fromJson?]
  | num n => simp_all [Lean.Array.fromJson?]
  | str s => simp_all [Lean.Array.fromJson?]
  | obj o => simp_all [Lean.Array.fromJson?]

/-- The list-level bridge: what the specification parses as a list of arrays, the reference parses as
a list of JSON values that are those arrays — the same payload, parsed one step less far. -/
theorem list_mapM_fromJson?_array (l : List Json) (a : List (Array Json))
    (h : (l.mapM (Lean.Array.fromJson? (α := Json)) : Except String (List (Array Json))) = .ok a) :
    l.mapM (fun e => e.getArr?) = .ok a ∧ l = a.map (fun b => Json.arr b) := by
  induction l generalizing a with
  | nil =>
    simp only [List.mapM_nil] at h
    injection h with hb
    subst hb
    exact ⟨rfl, rfl⟩
  | cons e es ih =>
    simp only [List.mapM_cons, Bind.bind, Except.bind] at h
    cases he : Lean.Array.fromJson? (α := Json) e with
    | error err => simp [he] at h
    | ok b =>
      simp only [he] at h
      cases hes : es.mapM (Lean.Array.fromJson? (α := Json)) with
      | error err => simp [hes] at h
      | ok bs =>
        simp only [hes] at h
        injection h with hb
        subst hb
        obtain ⟨hget, hmap⟩ := ih bs hes
        have heq : e = Json.arr b := eq_arr_of_fromJson?_array e b he
        refine ⟨?_, ?_⟩
        · simp only [List.mapM_cons, Bind.bind, Except.bind,
            getArr?_of_fromJson?_array e b he, hget]
          rfl
        · simp only [hmap, heq, List.map_cons]

/-- The specification's element parse, recovered from the reference's point-of-use read: whatever
`getArr?` accepts, the nested reader parses to the same array. -/
theorem mapM_fromJson?_of_mapM_getArr? (l : List Json) (a : List (Array Json))
    (h : l.mapM (fun e => e.getArr?) = .ok a) :
    (l.mapM (Lean.Array.fromJson? (α := Json)) : Except String (List (Array Json))) = .ok a := by
  induction l generalizing a with
  | nil =>
    simp only [List.mapM_nil] at h
    injection h with hb
    subst hb
    rfl
  | cons e es ih =>
    simp only [List.mapM_cons, Bind.bind, Except.bind] at h
    cases he : e.getArr? with
    | error err => simp [he] at h
    | ok b =>
      simp only [he] at h
      cases hes : es.mapM (fun e => e.getArr?) with
      | error err => simp [hes] at h
      | ok bs =>
        simp only [hes] at h
        injection h with hb
        subst hb
        simp only [List.mapM_cons, Bind.bind, Except.bind, getArr?_eq_fromJson?_array e b he,
          ih bs hes]
        rfl

/-- A pair read in the reference's map body, decomposed: the pair is the two-element array the
reference requires, and both values read successfully. The reads are peeled out of the success, so
nothing here has to split a hypothesis. -/
theorem pairBody_decomp (fuel : Nat) (b : Array Json) (other : SpecAMQP.Ref.Value × SpecAMQP.Ref.Value)
    (h : (do
      match Array.toList b with
      | [key, value] => do
        let key' ← SpecAMQP.Ref.Vectors.valueOfJson fuel key
        let value' ← SpecAMQP.Ref.Vectors.valueOfJson fuel value
        return (key', value')
      | _ => .error "a map pair is exactly two values") = .ok other) :
    ∃ key value key' value', Array.toList b = [key, value] ∧
      SpecAMQP.Ref.Vectors.valueOfJson fuel key = .ok key' ∧
      SpecAMQP.Ref.Vectors.valueOfJson fuel value = .ok value' ∧ other = (key', value') := by
  cases hpl : Array.toList b with
  | nil => simp [hpl] at h
  | cons key rest1 =>
    cases rest1 with
    | nil => simp [hpl] at h
    | cons value rest2 =>
      cases rest2 with
      | cons w rest3 => simp [hpl] at h
      | nil =>
        simp only [hpl] at h
        rw [Except.bind_ok_iff] at h
        obtain ⟨key', hkey, hrest⟩ := h
        rw [Except.bind_ok_iff] at hrest
        obtain ⟨value', hvalue, hend⟩ := hrest
        refine ⟨key, value, key', value', rfl, hkey, hvalue, ?_⟩
        injection hend with hh
        exact hh.symm

/-- The same decomposition for the raw-`Json` body, which reads the array first. -/
theorem pairBodyRaw_decomp (fuel : Nat) (e : Json)
    (other : SpecAMQP.Ref.Value × SpecAMQP.Ref.Value)
    (h : (do
      let items ← Json.getArr? e
      match Array.toList items with
      | [key, value] => do
        let key' ← SpecAMQP.Ref.Vectors.valueOfJson fuel key
        let value' ← SpecAMQP.Ref.Vectors.valueOfJson fuel value
        return (key', value')
      | _ => .error "a map pair is exactly two values") = .ok other) :
    ∃ b key value key' value', e.getArr? = .ok b ∧ Array.toList b = [key, value] ∧
      SpecAMQP.Ref.Vectors.valueOfJson fuel key = .ok key' ∧
      SpecAMQP.Ref.Vectors.valueOfJson fuel value = .ok value' ∧ other = (key', value') := by
  rw [Except.bind_ok_iff] at h
  obtain ⟨b, he, hpair⟩ := h
  obtain ⟨key, value, key', value', hpl, hkey, hvalue, hother⟩ := pairBody_decomp fuel b other hpair
  exact ⟨b, key, value, key', value', he, hpl, hkey, hvalue, hother⟩

/-- The reference's point-of-use read, collapsed into a parse of the pairs and a read of the parsed
pairs: this is the shape the pair accord is stated against. -/
theorem mapM_getArr?_collapse (fuel : Nat) (l : List Json)
    (others : List (SpecAMQP.Ref.Value × SpecAMQP.Ref.Value))
    (h : l.mapM (fun pair => do
      let items ← Json.getArr? pair
      match Array.toList items with
      | [key, value] => do
        let key' ← SpecAMQP.Ref.Vectors.valueOfJson fuel key
        let value' ← SpecAMQP.Ref.Vectors.valueOfJson fuel value
        return (key', value')
      | _ => .error "a map pair is exactly two values") = .ok others) :
    ∃ pairsJson : List (Array Json),
      l.mapM (fun e => e.getArr?) = .ok pairsJson ∧
      pairsJson.mapM (fun pair => do
        match Array.toList pair with
        | [key, value] => do
          let key' ← SpecAMQP.Ref.Vectors.valueOfJson fuel key
          let value' ← SpecAMQP.Ref.Vectors.valueOfJson fuel value
          return (key', value')
        | _ => .error "a map pair is exactly two values") = .ok others := by
  induction l generalizing others with
  | nil =>
    simp only [List.mapM_nil] at h
    injection h with hb
    subst hb
    exact ⟨[], rfl, rfl⟩
  | cons e es ih =>
    simp only [List.mapM_cons] at h
    rw [Except.bind_ok_iff] at h
    obtain ⟨pair, hbody, htail⟩ := h
    obtain ⟨b, key, value, key', value', he, hpl, hkey, hvalue, hpairEq⟩ :=
      pairBodyRaw_decomp fuel e pair hbody
    subst hpairEq
    rw [Except.bind_ok_iff] at htail
    obtain ⟨rest, hmap, hend⟩ := htail
    injection hend with hothers
    subst hothers
    obtain ⟨pairsJson, hparse, hread⟩ := ih rest hmap
    refine ⟨b :: pairsJson, ?_, ?_⟩
    · simp only [List.mapM_cons, he, hparse]
      rfl
    · simp only [List.mapM_cons, hpl, hkey, hvalue, hread]
      rfl

/-! ## The compound clauses: the recursion at the fuel beneath

A compound clause reads its items with `valueOfJson fuel`, so its item-level obligation is the
claim one fuel down - which is why these clauses take the induction hypothesis
(`ValueCarrierAgrees fuel`) as a parameter, and why they are the cases of the step lemma the join
section describes. The accord over a list of items is its own lemma, since `list` and `array` share
it and `map`'s is the pair-level analogue. -/

/-- The corpus readers agree on a list of items, given that they agree at every item. -/
theorem mapM_valueOfJson_agrees (fuel : Nat) (ih : ValueCarrierAgrees fuel) :
    ∀ (items : List Json) (values : List SpecAMQP.Ref.Value),
      items.mapM (SpecAMQP.Ref.Vectors.valueOfJson fuel) = .ok values →
      ∃ bodies : List SpecAMQP.Spec.Codec.Value,
        items.mapM (SpecAMQP.Spec.Codec.valueOfJson fuel) = .ok bodies ∧
        BodiesAgreeList bodies values := by
  intro items
  induction items with
  | nil =>
    intro values h
    simp only [List.mapM_nil] at h
    injection h with hb
    subst hb
    exact ⟨[], rfl, by simp only [BodiesAgreeList]⟩
  | cons item rest ihrest =>
    intro values h
    simp only [List.mapM_cons, Bind.bind, Except.bind] at h
    cases hv : SpecAMQP.Ref.Vectors.valueOfJson fuel item with
    | error err => simp [hv] at h
    | ok value =>
      simp only [hv] at h
      cases hvs : rest.mapM (SpecAMQP.Ref.Vectors.valueOfJson fuel) with
      | error err => simp [hvs] at h
      | ok values' =>
        simp only [hvs] at h
        injection h with hb
        subst hb
        obtain ⟨body, hbody, hagree⟩ := ih item value hv
        obtain ⟨bodies, hbodies, hlist⟩ := ihrest values' hvs
        exact ⟨body :: bodies, by
          simp only [List.mapM_cons, Bind.bind, Except.bind, hbody, hbodies]
          rfl, by
          simp only [BodiesAgreeList]
          exact ⟨hagree, hlist⟩⟩

/-- **The `"list"` clause.** The same items array on both sides, the same recursive reader over it,
and the item-level agreement supplied by the fuel beneath. -/
theorem carrier_clause_list (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "list") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other)
    (ih : ValueCarrierAgrees fuel) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hi : json.getObjValAs? (Array Json) "items" with
  | error err => simp [hi] at h
  | ok items =>
    simp only [hi] at h ⊢
    cases hm : items.toList.mapM (SpecAMQP.Ref.Vectors.valueOfJson fuel) with
    | error err => simp [hm] at h
    | ok values =>
      simp only [hm] at h
      injection h with hb
      subst hb
      obtain ⟨bodies, hbodies, hlist⟩ := mapM_valueOfJson_agrees fuel ih items.toList values hm
      exact ⟨.list bodies, by
        simp only [hbodies]
        rfl, by
        simp only [BodiesAgree]
        exact hlist⟩
/-- **The `"described"` clause.** Two raw reads and two recursive calls, both supplied by the fuel
beneath; the cases are ordered so the reference's outer recursion resolves before the inner read, or
the reader's own `match` cannot reduce. -/
theorem carrier_clause_described (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "described") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other)
    (ih : ValueCarrierAgrees fuel) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hd : json.getObjVal? "descriptor" with
  | error err => simp [hd] at h
  | ok descriptorJson =>
    simp only [hd] at h ⊢
    cases hdv : SpecAMQP.Ref.Vectors.valueOfJson fuel descriptorJson with
    | error err => simp [hdv] at h
    | ok otherDescriptor =>
      simp only [hdv] at h
      cases hv : json.getObjVal? "value" with
      | error err => simp [hv] at h
      | ok valueJson =>
        simp only [hv] at h ⊢
        cases hvv : SpecAMQP.Ref.Vectors.valueOfJson fuel valueJson with
        | error err => simp [hvv] at h
        | ok otherValue =>
          simp only [hvv] at h
          injection h with hb
          subst hb
          obtain ⟨descriptor, hdescriptor, hagreeD⟩ := ih descriptorJson otherDescriptor hdv
          obtain ⟨value, hvalue, hagreeV⟩ := ih valueJson otherValue hvv
          exact ⟨.described descriptor value, by
            simp only [hdescriptor, hvalue]
            rfl, by
            simp only [BodiesAgree]
            exact ⟨hagreeD, hagreeV⟩⟩

/-- **The `"array"` clause.** The same constructor octet and the same items, read in the opposite
order on the two sides; the item accord is the shared list lemma. -/
theorem carrier_clause_array (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "array") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other)
    (ih : ValueCarrierAgrees fuel) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hc : json.getObjValAs? String "constructor" with
  | error err => simp [hc] at h
  | ok hex =>
    simp only [hc] at h ⊢
    cases hx : SpecAMQP.Harness.ofHex hex with
    | error err => simp [hx] at h
    | ok ctor =>
      simp only [hx] at h ⊢
      cases hi : json.getObjValAs? (Array Json) "items" with
      | error err => simp [hi] at h
      | ok items =>
        simp only [hi] at h ⊢
        cases hm : items.toList.mapM (SpecAMQP.Ref.Vectors.valueOfJson fuel) with
        | error err => simp [hm] at h
        | ok values =>
          simp only [hm] at h ⊢
          cases hcl : ctor.toList with
          | nil => simp only [hcl] at h ⊢; simp at h
          | cons c rest =>
            cases rest with
            | nil =>
              simp only [hcl] at h ⊢
              injection h with hb
              subst hb
              obtain ⟨bodies, hbodies, hlist⟩ :=
                mapM_valueOfJson_agrees fuel ih items.toList values hm
              exact ⟨.array c bodies, by
                simp only [hbodies]
                rfl, by
                simp only [BodiesAgree]
                exact ⟨trivial, hlist⟩⟩
            | cons c2 rest2 => simp [hcl] at h

/-! ### The JSON layer under the corpus vocabulary

Two clauses reached past the AMQP content to the layer beneath it. `char` is the first: the
specification reads a code point as a JSON *natural*, the reference as a JSON *integer*, so the
clause needs the two accessors related. Both readers' instances match the structural form
`{mantissa := ·, exponent := 0}`, and the natural one requires a non-negative mantissa - which is
exactly the range the reference's own check carries. -/

/-- The number layer: a JSON number that reads as an integer `i ≥ 0` reads as the natural `i.toNat`. -/
theorem getNat?_of_getInt? (v : Json) (i : Int) (h0 : 0 ≤ i) (h : Json.getInt? v = .ok i) :
    Json.getNat? v = .ok i.toNat := by
  cases v with
  | num n =>
    cases n with
    | mk m e =>
      cases e with
      | zero =>
        cases m with
        | ofNat p =>
          simp only [Json.getInt?, Json.getNat?] at h ⊢
          injection h with hi
          subst hi
          rfl
        | negSucc p =>
          simp only [Json.getInt?] at h
          injection h with hi
          subst hi
          simp only [Int.negSucc_eq] at h0
          omega
      | succ e => simp [Json.getInt?] at h
  | null => simp_all [Json.getInt?]
  | bool b => simp_all [Json.getInt?]
  | str s => simp_all [Json.getInt?]
  | arr a => simp_all [Json.getInt?]
  | obj o => simp_all [Json.getInt?]

/-- **The accessor bridge the `char` clause needs**: the same key, read as a natural and as an
integer. -/
theorem getObjValAs_nat_of_int (json : Json) (key : String) (i : Int) (h0 : 0 ≤ i)
    (h : json.getObjValAs? Int key = .ok i) :
    json.getObjValAs? Nat key = .ok i.toNat := by
  unfold Json.getObjValAs? at h ⊢
  exact getNat?_of_getInt? (json.getObjValD key) i h0 h

/-- **The `"char"` clause.** The one clause whose two readers do not share an accessor: the
specification reads the code point as a JSON natural, the reference as a JSON integer. The bridge
`getObjValAs_nat_of_int` puts them back on the same value, the reference's own range supplies both
the non-negativity the bridge needs and the code-point bound, and the rest is the unsigned round
trip at 1114111. -/
theorem carrier_clause_char (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "char") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other)
    (_ih : ValueCarrierAgrees fuel) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  simp only [Bind.bind, Except.bind] at h ⊢
  simp only [hk] at h ⊢
  cases hb : SpecAMQP.Ref.Vectors.boundedField json "codepoint" 0 1114111 with
  | error err => simp [hb] at h
  | ok n =>
    have hrange := boundedField_range json "codepoint" 0 1114111 n hb
    have hread : json.getObjValAs? Int "codepoint" = .ok n :=
      boundedField_ok_getObjValAs json "codepoint" 0 1114111 n hb
    have hnat : json.getObjValAs? Nat "codepoint" = .ok n.toNat :=
      getObjValAs_nat_of_int json "codepoint" n (by omega) hread
    have hcp : SpecAMQP.Spec.Codec.codePointOf json = .ok n.toNat := by
      unfold SpecAMQP.Spec.Codec.codePointOf
      cases hv : json.getObjValAs? Nat "codepoint" with
      | error err => simp [hv] at hnat
      | ok v =>
        simp only [hv] at hnat ⊢
        injection hnat with hnv
        subst hnv
        simp only [Bind.bind, Except.bind, if_pos (by omega : n.toNat ≤ 1114111)]
    simp only [hb, hcp] at h ⊢
    injection h with hb'
    subst hb'
    exact ⟨.char n.toNat, rfl, by
      simp only [BodiesAgree]
      exact (u32_toNat n.toNat (by omega)).symm⟩

/-- The three `Except` laws the core does not carry, which the collapse needs. -/
theorem Except.pure_bind' {α β : Type} (x : α) (f : α → Except String β) :
    ((pure x : Except String α) >>= f) = f x := rfl

/-- The same law in the `.ok` spelling the `do` blocks elaborate to. -/
theorem Except.ok_bind' {α β : Type} (x : α) (f : α → Except String β) :
    ((Except.ok x : Except String α) >>= f) = f x := rfl

/-- The reference's pair body after the collapse: the parsed pair, read as two values. -/
def refPairBody (fuel : Nat) (pair : Array Json) :
    Except String (SpecAMQP.Ref.Value × SpecAMQP.Ref.Value) := do
  match Array.toList pair with
  | [key, value] => do
    let key' ← SpecAMQP.Ref.Vectors.valueOfJson fuel key
    let value' ← SpecAMQP.Ref.Vectors.valueOfJson fuel value
    return (key', value')
  | _ => .error "a map pair is exactly two values"

/-- The specification's split of a parsed pair into its two values. -/
def specPairSplit (pair : Array Json) : Except String (Json × Json) :=
  match Array.toList pair with
  | [key, value] => .ok (key, value)
  | _ => .error "a map pair is two values"

/-- The specification's read of a split pair, one stage. -/
def specPairRead (fuel : Nat) (kv : Json × Json) :
    Except String (SpecAMQP.Spec.Codec.Value × SpecAMQP.Spec.Codec.Value) := do
  let key' ← SpecAMQP.Spec.Codec.valueOfJson fuel kv.1
  let value' ← SpecAMQP.Spec.Codec.valueOfJson fuel kv.2
  return (key', value')

/-- **The first stage, extracted from the reference's read**: a successful reference read of the
parsed pairs splits them the specification's way, with the same key and value JSON for each pair. -/
theorem split_of_refPairs (fuel : Nat) :
    ∀ (pairs : List (Array Json)) (others : List (SpecAMQP.Ref.Value × SpecAMQP.Ref.Value)),
      pairs.mapM (refPairBody fuel) = .ok others →
      ∃ kvs : List (Json × Json),
        pairs.mapM specPairSplit = .ok kvs ∧
        kvs.mapM (fun kv => do
          let key' ← SpecAMQP.Ref.Vectors.valueOfJson fuel kv.1
          let value' ← SpecAMQP.Ref.Vectors.valueOfJson fuel kv.2
          return (key', value')) = .ok others := by
  intro pairs
  induction pairs with
  | nil =>
    intro others h
    simp only [List.mapM_nil] at h
    injection h with hb
    subst hb
    exact ⟨[], rfl, rfl⟩
  | cons pair rest ihrest =>
    intro others h
    simp only [List.mapM_cons] at h
    rw [Except.bind_ok_iff] at h
    obtain ⟨other, hbody, htail⟩ := h
    obtain ⟨key, value, key', value', hpl, hkey, hvalue, hother⟩ :=
      pairBody_decomp fuel pair other hbody
    subst hother
    rw [Except.bind_ok_iff] at htail
    obtain ⟨others', hmap, hend⟩ := htail
    injection hend with hothers
    subst hothers
    obtain ⟨kvs', hsplit', hreads'⟩ := ihrest others' hmap
    refine ⟨(key, value) :: kvs', ?_, ?_⟩
    · simp only [specPairSplit, hpl, List.mapM_cons, hsplit']
      rfl
    · simp only [List.mapM_cons, hkey, hvalue, hreads']
      rfl

/-- **The second stage**: reading the split pairs on both sides, with the item-level agreement from
the fuel beneath. -/
theorem reads_of_splits (fuel : Nat) (ih : ValueCarrierAgrees fuel) :
    ∀ (kvs : List (Json × Json)) (others : List (SpecAMQP.Ref.Value × SpecAMQP.Ref.Value)),
      kvs.mapM (fun kv => do
        let key' ← SpecAMQP.Ref.Vectors.valueOfJson fuel kv.1
        let value' ← SpecAMQP.Ref.Vectors.valueOfJson fuel kv.2
        return (key', value')) = .ok others →
      ∃ bodies : List (SpecAMQP.Spec.Codec.Value × SpecAMQP.Spec.Codec.Value),
        kvs.mapM (specPairRead fuel) = .ok bodies ∧ BodiesAgreePairs bodies others := by
  intro kvs
  induction kvs with
  | nil =>
    intro others h
    simp only [List.mapM_nil] at h
    injection h with hb
    subst hb
    exact ⟨[], rfl, by simp only [BodiesAgreePairs]⟩
  | cons kv rest ihrest =>
    intro others h
    simp only [List.mapM_cons] at h
    rw [Except.bind_ok_iff] at h
    obtain ⟨other, hbody, htail⟩ := h
    rw [Except.bind_ok_iff] at hbody
    obtain ⟨key', hkey, hbody2⟩ := hbody
    rw [Except.bind_ok_iff] at hbody2
    obtain ⟨value', hvalue, hend⟩ := hbody2
    injection hend with hother
    subst hother
    rw [Except.bind_ok_iff] at htail
    obtain ⟨others', hmap, hend'⟩ := htail
    injection hend' with hothers
    subst hothers
    obtain ⟨bodies', hbodies', hlist'⟩ := ihrest others' hmap
    obtain ⟨bodyKey, hbodyKey, hagreeKey⟩ := ih kv.1 key' hkey
    obtain ⟨bodyValue, hbodyValue, hagreeValue⟩ := ih kv.2 value' hvalue
    have hhead : specPairRead fuel kv = .ok (bodyKey, bodyValue) := by
      unfold specPairRead
      simp only [Bind.bind, Except.bind, hbodyKey, hbodyValue]
      rfl
    refine ⟨(bodyKey, bodyValue) :: bodies', ?_, ?_⟩
    · simp only [List.mapM_cons]
      rw [hhead, Except.ok_bind', hbodies', Except.ok_bind']
      rfl
    · simp only [BodiesAgreePairs]
      exact ⟨hagreeKey, hagreeValue, hlist'⟩

/-- **The map clause.** The reference reads the pairs as a raw array and parses each pair at the point
of use; the specification parses each element as an array and splits it. `mapM_getArr?_collapse`
turns the reference's read into the same two-stage shape, `mapM_fromJson?_of_mapM_getArr?` recovers
the specification's element parse from it, and the pair accord carries the values. -/
theorem carrier_clause_map (fuel : Nat) (json : Json)
    (hk : json.getObjValAs? String "type" = .ok "map") (other : SpecAMQP.Ref.Value)
    (h : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other)
    (ih : ValueCarrierAgrees fuel) :
    ∃ body : SpecAMQP.Spec.Codec.Value,
      SpecAMQP.Spec.Codec.valueOfJson (fuel + 1) json = .ok body ∧ BodiesAgree body other := by
  unfold SpecAMQP.Ref.Vectors.valueOfJson at h
  unfold SpecAMQP.Spec.Codec.valueOfJson
  -- the dispatch, with the binds left as binds: `Except.ok_bind'` collapses the read the discriminant
  -- hypothesis fixes, and the `match` on the literal reduces against it
  simp only [hk, Except.ok_bind'] at h ⊢
  -- peel the reference's read rather than casing on it: `cases` does not reach an occurrence that
  -- lives only in a hypothesis
  rw [Except.bind_ok_iff] at h
  obtain ⟨raw, hraw, h1⟩ := h
  rw [Except.bind_ok_iff] at h1
  obtain ⟨pairs, hmap, h2⟩ := h1
  injection h2 with hother
  subst hother
  -- the payload is the array the reference read, and the specification reads the same payload
  have hpayload : json.getObjValD "pairs" = Json.arr raw := by
    have := hraw
    unfold Json.getObjValAs? at this
    exact eq_arr_of_fromJson?_json (json.getObjValD "pairs") raw this
  obtain ⟨pairsJson, hparse, hread⟩ := mapM_getArr?_collapse fuel raw.toList pairs hmap
  have hspecParse : (raw.toList.mapM (Lean.Array.fromJson? (α := Json)) :
      Except String (List (Array Json))) = .ok pairsJson :=
    mapM_fromJson?_of_mapM_getArr? raw.toList pairsJson hparse
  have hspecRead : json.getObjValAs? (Array (Array Json)) "pairs" = .ok pairsJson.toArray := by
    unfold Json.getObjValAs?
    rw [hpayload]
    rw [show (Lean.fromJson? (α := Array (Array Json)) (Json.arr raw) :
        Except String (Array (Array Json))) = raw.mapM (Lean.Array.fromJson? (α := Json)) from
      arrayFromJson?_array raw]
    rw [Array.mapM_eq_mapM_toList, hspecParse]
    rfl
  obtain ⟨kvs, hsplit, hrefread⟩ := split_of_refPairs fuel pairsJson pairs hread
  obtain ⟨bodies, hbodies, hagree⟩ := reads_of_splits fuel ih kvs pairs hrefread
  rw [hspecRead] at ⊢
  refine ⟨.map bodies, ?_, ?_⟩
  · show (do
        let ps ← List.mapM specPairSplit pairsJson
        let vs ← List.mapM (specPairRead fuel) ps
        pure (SpecAMQP.Spec.Codec.Value.map vs)) = Except.ok (.map bodies)
    rw [hsplit, Except.ok_bind', hbodies]
    rfl
  · simp only [BodiesAgree]
    exact hagree

/-- **The step of the induction.** The reference's own success carries the discriminant, the
dispatch is split into its twenty-five literals, and each branch is its clause - the two value-layer
parameters being the fuel beneath and the discriminant equality the clause wants. -/
theorem valueCarrierAgrees_succ (fuel : Nat) (ih : ValueCarrierAgrees fuel) :
    ValueCarrierAgrees (fuel + 1) := by
  intro json other h
  -- the clauses take the reader's own answer and unfold it with the discriminant themselves
  have horig : SpecAMQP.Ref.Vectors.valueOfJson (fuel + 1) json = .ok other := h
  cases hk : json.getObjValAs? String "type" with
  | error err =>
    unfold SpecAMQP.Ref.Vectors.valueOfJson at h
    simp only [hk, Bind.bind, Except.bind] at h
    cases h
  | ok kind =>
    unfold SpecAMQP.Ref.Vectors.valueOfJson at h
    simp only [hk, Bind.bind, Except.bind] at h
    split at h
    · exact carrier_clause_null fuel json hk other horig
    · exact carrier_clause_boolean fuel json hk other horig
    · exact carrier_clause_ubyte fuel json hk other horig
    · exact carrier_clause_ushort fuel json hk other horig
    · exact carrier_clause_uint fuel json hk other horig
    · exact carrier_clause_ulong fuel json hk other horig
    · exact carrier_clause_byte fuel json hk other horig
    · exact carrier_clause_short fuel json hk other horig
    · exact carrier_clause_int fuel json hk other horig
    · exact carrier_clause_long fuel json hk other horig
    · exact carrier_clause_char fuel json hk other horig ih
    · exact carrier_clause_timestamp fuel json hk other horig
    · exact carrier_clause_float fuel json hk other horig
    · exact carrier_clause_double fuel json hk other horig
    · exact carrier_clause_decimal32 fuel json hk other horig
    · exact carrier_clause_decimal64 fuel json hk other horig
    · exact carrier_clause_decimal128 fuel json hk other horig
    · exact carrier_clause_uuid fuel json hk other horig
    · exact carrier_clause_string fuel json hk other horig
    · exact carrier_clause_symbol fuel json hk other horig
    · exact carrier_clause_binary fuel json hk other horig
    · exact carrier_clause_list fuel json hk other horig ih
    · exact carrier_clause_map fuel json hk other horig ih
    · exact carrier_clause_array fuel json hk other horig ih
    · exact carrier_clause_described fuel json hk other horig ih
    · simp at h

/-- **Every fuel**: the base is vacuous, the step is the lemma above. -/
theorem valueCarrierAgrees_all : ∀ fuel, ValueCarrierAgrees fuel
  | 0 => valueCarrierAgrees_zero
  | fuel + 1 => valueCarrierAgrees_succ fuel (valueCarrierAgrees_all fuel)

/-- `ValueCarrierAgree` itself, from the fuel-indexed family. -/
theorem valueCarrierAgree_all : ValueCarrierAgree :=
  valueCarrierAgree_of_agrees (valueCarrierAgrees_all 64)

end SpecAMQP.Proofs
