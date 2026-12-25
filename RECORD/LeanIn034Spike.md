# LeanIn 0.34 spike — the reshaped AMQP connection and service host

> Record of a scratch spike on 2026-12-25, after the 0.10.1 thread-and-gate shape (`wi/s1`) was set
> aside in favour of the LeanIn v0.34.0 / `sc_tls` v0.9.0 shapes described in `ROADMAP.md` §"LeanIn
> 0.34 and the reshaped AMQP client and service host". No repository source was changed by the spike.

## Question

Can the recommended connection shape be built from **public** LeanIn v0.34.0 / `sc_tls` v0.9.0 APIs and
what does it cost? The shape under test:

1. one born-pinned owner-lane connection loop (`Runtime.connectPinned` + `PinnedConn`, a single in-flight
   `PinnedConn.readEvent` arm via `Submitted`/`selectOwner`, a `Task.Join` wake cell, length-prefixed
   framing, batched `sendAllAsync` writes);
2. TLS by pumping `Tls.Session` / `Tls.Server.Session` over that same `PinnedConn` on the owner lane,
   clean `close_notify` versus abrupt truncation;
3. a bounded `LaneHandoff.Mpsc` handoff to a handler on another carrier that awaits LeanIn timers
   inline and returns a typed reply, compared with handling inline on the connection lane.

## Result

The hypothesis held: all of it compiles and runs on public APIs, and the cost is small.

| Measurement (loopback, one connection, untuned) | Observed |
|---|---|
| TCP actor: 10k sequential ping-pong | p50 24.8–25.1 µs, p99 36.2–43.8 µs |
| TCP actor: 50k pipelined frames, window 64 (1.8 MB wire) | 41–44 ms ≈ 40.5–43.4 MB/s |
| TCP actor: 500 ms idle | 1 owner-lane turn, 0 CPU ticks — parks in `selectOwner` |
| TLS clean close | `.eof` on both ends, `shutdown=queued` |
| TLS abrupt close without `shutdown` | server `.refused .truncated`, never clean EOF |
| Handler handoff (no timer) versus inline | +15.7–16.1 µs p50, +19.1–20.5 µs average |
| Handler handoff with a 1 ms timer | +18–33 µs average over inline |
| Cold package build on prebuilt dependencies | ≈ 5.6 s; warm ≈ 0.4 s |

## Findings that shape the reshape

- **The TLS pump is synchronous on the connection owner lane.** Every `Tls.Session` call is an inline
  `PinnedConn.liftIO`; `takeOutput` is drained after each call, `inputEof` is called once after
  transport EOF, and `.eof` means `close_notify` only. Overlapping a write with an in-flight read arm
  was not tested; AMQP must choose sequential single-direction pumping (reject `wantRead` on write) or
  serialise both directions through one session gate.
- **Native read cancellation is not lossless.** `Submitted.cancelAndDrain` retires the Lean
  registration; the accepted native read completes inertly. "Never cancel the in-flight read to serve
  a command or per-link stop" is a contract to keep.
- **The wake cell needs explicit state**: a one-shot `Option (Task.Join Unit)` plus a pending list
  under a mutex, because `selectOwner` leaves losing arms running and `Std.Mutex.atomically` cannot
  allocate a `Task.Join` without lifting or pre-allocation.
- **`Mpsc` has no per-item ticket**; a reply `Task.Join` per request is built alongside it. Ordering is
  one in-flight request per ordered link, enforced by the owner awaiting the reply before the next
  frame; a capacity-4 queue was not the limiter.
- **`servePinned` / caller-owned loops were not exercised.** The prototype used `serveGroupCarriers`
  for the server side, `Runtime.runFresh` for the client, and `Spawn.spawnOn` + `Pinned.startOn` for
  the handler lane.
- **Build facts for a downstream package:** `main` must sit at the root namespace (or Lean links the
  `LeanExport` main); `precompileModules := true` and an explicit `leanin-core` `require` work with a
  path manifest; `lake build` builds only the default library target; `-L dir -lfoo` picks the shared
  `.so` so either `LD_LIBRARY_PATH` or explicit `.a`/rpath is needed; `BaseIO` needs a `liftBase`
  wrapper as an `IO` argument; no `liftIO` after `PinnedConn.close`; `Tls.ReadOutcome` has no `Repr`.
- **Clear separation of work:** the connection lane owns reads, writes, credit and settlement; the
  handler lane owns the handler and its timers; the handoff cost (~20 µs) is well below a broker round
  trip, so moving handler work off the connection lane is cheap.

## Limits of the spike

- TLS duplex concurrency and large/multi-record payloads were not exercised (only short ping/pong
  records).
- Throughput is a single loopback connection without `TCP_NODELAY` or server tuning; no multi-worker
  scaling was measured.
- `Mpsc` full/closed paths, handler error surfacing, the command-send wake-cell variant beyond `.quit`,
  and `Runtime.Io.stop` ordering across several executors were not stressed.
- Windows remains untested and out of scope.

## Consequence

`wi/s1` is retired as a candidate; the reshape slice builds `F2`, `A1`, `S1` and `S2` on this shape,
reusing the prototype's structure and carrying its four measurements into a small bench target in the
package (ping/bulk/idle, TLS clean/truncation, handoff versus inline).
