import AmqpLeanIn.Error
import LeanIn.Net.Tcp
import LeanIn.Net.Tls
import LeanIn.Runtime.Clock

/-!
# A connected host-and-port channel

`Channel` is an opaque handle on one connected peer. Its operations connect by
host and port, write a complete buffer, read an exact byte count, and close.

`connect` establishes a verified TLS session over the TCP connection. The
peer's certificate must chain to the trust anchors described by
`ConnectOptions.caFile`, and it must name the `host` the caller requested, so a
session is verified against the requested identity rather than against the
resolved peer address. A TCP connect failure is reported as `.net` and a TLS
establishment failure as `.tls`; once connected, the channel's writes, reads,
and close use the TLS stream, whose I/O failures are also reported as `.tls`.
Failures are reported on the typed `AmqpLeanIn.Error` channel.
-/

namespace AmqpLeanIn.Channel

/-- A connected peer. The constructor is private; only `connect` creates one. -/
structure Channel where
  private mk ::
  /-- The verified TLS stream, which owns the TCP client and the session. -/
  private stream : LeanIn.Net.Tls.Stream

/-- Options for an operation on a connected channel. -/
structure OperationOptions where
  /-- Relative budget for the operation; `none` means no caller deadline.

  This option is currently ignored by `Channel.write`, `Channel.readExact` and
  `Channel.close`. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- Resolving this task cancels the operation.

  This option is currently ignored by `Channel.write`, `Channel.readExact` and
  `Channel.close`. -/
  stop : Option (LeanIn.Task.Task Unit) := none

/-- Options for `connect`. -/
structure ConnectOptions where
  /-- CA bundle added to the platform's default trust roots, or `none` to use
  the platform defaults alone.

  When the platform default paths load, this file is added to that store rather
  than replacing it. When they cannot be loaded, this file is the sole trust
  anchor: `none` then leaves no anchor, and the handshake fails. -/
  caFile : Option System.FilePath := none
  /-- Relative budget for establishing the connection; `none` means no caller deadline.

  This option is currently ignored by `Channel.connect`: `LeanIn.Net.Tcp.connectHost`
  and `LeanIn.Net.Tls.start` each use their own default bound of 10,000 ms rather
  than this budget. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- Resolving this task cancels the connection attempt.

  This option is currently ignored by `Channel.connect`, which runs neither the
  TCP connect nor the TLS handshake under a caller cancellation. -/
  stop : Option (LeanIn.Task.Task Unit) := none
  /-- Clock used for the channel's deadline races; `none` selects the live clock.

  This option is currently ignored by `Channel.connect`. -/
  clock : Option LeanIn.Runtime.Clock := none

/-- A TCP-level computation whose failure is reported as `.net`, the channel's
transport carrier. -/
private def mapNetError {α : Type} (work : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Error α :=
  ⟨fun k ctx => work.step (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error (.net error)) ctx') ctx⟩

/-- An established TLS-stream computation: its I/O failures are reported as
`.tls`, the channel's TLS carrier, while the stream's state outcomes —
deadline, cancellation, close and busy — keep their `.net` carrier, as do the
other transport constructors. -/
private def mapStreamError {α : Type} (work : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Error α :=
  ⟨fun k ctx => work.step (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error (.io message) => k (.error (.tls (.io message))) ctx'
    | .error error => k (.error (.net error)) ctx') ctx⟩

/-- The underlying `Except` of a computation, so a failure can be handled where
the monad would otherwise short-circuit. -/
private def capture {ε α : Type} (work : LeanIn.Task.EAsync ε α) :
    LeanIn.Task.EAsync AmqpLeanIn.Error (Except ε α) :=
  ⟨fun k ctx => work.step (fun result ctx' => k (.ok result) ctx') ctx⟩

/-- Connect to `host` on `port` and verify the peer's certificate against the
trust anchors described by `ConnectOptions.caFile`. The requested `host` is the
identity the certificate must name, so an IP literal is verified as an address
and a host name as a host name (and sent as SNI).

The TCP connect and the TLS handshake each run under their own default bound of
10,000 ms; `options.timeout` does not shorten or extend either. -/
def connect (host : String) (port : UInt16)
    (options : ConnectOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error Channel := do
  let client ← mapNetError (LeanIn.Net.Tcp.connectHost host port)
  match ← capture (LeanIn.Net.Tls.start client host { caFile := options.caFile }) with
  | .ok stream => return ⟨stream⟩
  | .error error =>
      -- `Tls.start` takes ownership of `client`: every failure path it reports
      -- closes the socket itself, appending a cleanup failure to the returned
      -- establishment failure rather than discarding it. The client here comes
      -- straight from `connectHost` and has no aliases and no prior I/O, so it
      -- is fresh and its handoff claim cannot be refused. Nothing is left for
      -- the caller to close, and the establishment failure is reported as-is.
      throw (.tls error)

/-- Write the complete `bytes` buffer. -/
def write (channel : Channel) (bytes : ByteArray)
    (options : OperationOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error Unit :=
  mapStreamError (LeanIn.Net.Tls.sendAll channel.stream #[bytes])

/-- Accumulate successive stream reads into a buffer reserved for the requested
byte count until `remaining` bytes have arrived. -/
private partial def readExactGo (stream : LeanIn.Net.Tls.Stream) (remaining : Nat)
    (acc : ByteArray) : LeanIn.Task.EAsync AmqpLeanIn.Error ByteArray := do
  if remaining == 0 then
    return acc
  else do
    let request := min remaining 65536
    match ← mapStreamError (LeanIn.Net.Tls.recv stream (UInt64.ofNat request)) with
    | none =>
        throw (.tls (.io
          "AmqpLeanIn.Channel.readExact: the peer closed before the requested byte count was read"))
    | some chunk =>
        if chunk.isEmpty then
          throw (.tls (.io
            "AmqpLeanIn.Channel.readExact: a read returned no bytes before the requested byte count was read"))
        else do
          let taken := min remaining chunk.size
          readExactGo stream (remaining - taken) (chunk.copySlice 0 acc acc.size taken)

/-- Read exactly `count` bytes, accumulating successive reads into a buffer
reserved for `count` bytes. -/
def readExact (channel : Channel) (count : Nat)
    (options : OperationOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error ByteArray :=
  readExactGo channel.stream count (ByteArray.emptyWithCapacity count)

/-- Close the connection. -/
def close (channel : Channel) : LeanIn.Task.EAsync AmqpLeanIn.Error Unit :=
  mapStreamError (LeanIn.Net.Tls.close channel.stream)

end AmqpLeanIn.Channel
