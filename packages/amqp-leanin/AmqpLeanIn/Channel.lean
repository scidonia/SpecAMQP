import AmqpLeanIn.Error
import LeanIn.Net.Tcp
import LeanIn.Runtime.Clock

/-!
# A connected host-and-port channel

`Channel` is an opaque handle on one connected peer. Its operations connect by
host and port, write a complete buffer, read an exact byte count, and close.
Failures are reported on the typed `AmqpLeanIn.Error` channel.
-/

namespace AmqpLeanIn.Channel

/-- A connected peer. The constructor is private; only `connect` creates one. -/
structure Channel where
  private mk ::
  private client : LeanIn.Net.Tcp.Client

/-- Options for an operation on a connected channel. -/
structure OperationOptions where
  /-- Relative budget for the operation; `none` means no caller deadline. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- Resolving this task cancels the operation. -/
  stop : Option (LeanIn.Task.Task Unit) := none

/-- Options for `connect`. -/
structure ConnectOptions where
  /-- CA bundle added to the platform roots, or `none` for the platform default. -/
  caFile : Option System.FilePath := none
  /-- Relative budget for establishing the connection; `none` means no caller deadline. -/
  timeout : Option Std.Time.Millisecond.Offset := none
  /-- Resolving this task cancels the connection attempt. -/
  stop : Option (LeanIn.Task.Task Unit) := none
  /-- Clock used for the channel's deadline races; `none` selects the live clock. -/
  clock : Option LeanIn.Runtime.Clock := none

/-- A transport computation whose failure is reported on the channel's error
type. -/
private def mapNetError {α : Type} (work : LeanIn.Task.EAsync LeanIn.Net.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Error α :=
  ⟨fun k ctx => work.step (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error (.net error)) ctx') ctx⟩

/-- An `IO.Error` computation whose failure is reported as the transport's own
I/O failure on the channel's error type. -/
private def mapIOError {α : Type} (work : LeanIn.Task.EAsync IO.Error α) :
    LeanIn.Task.EAsync AmqpLeanIn.Error α :=
  ⟨fun k ctx => work.step (fun result ctx' =>
    match result with
    | .ok value => k (.ok value) ctx'
    | .error error => k (.error (.net (LeanIn.Net.Error.ofIO error))) ctx') ctx⟩

/-- Connect to `host` on `port`. -/
def connect (host : String) (port : UInt16)
    (options : ConnectOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error Channel := do
  let client ← mapNetError (LeanIn.Net.Tcp.connectHost host port)
  return ⟨client⟩

/-- Write the complete `bytes` buffer. -/
def write (channel : Channel) (bytes : ByteArray)
    (options : OperationOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error Unit :=
  mapIOError (LeanIn.Net.Tcp.sendAll channel.client #[bytes])

/-- Accumulate successive socket reads into a buffer reserved for the requested
byte count until `remaining` bytes have arrived. -/
private partial def readExactGo (client : LeanIn.Net.Tcp.Client) (remaining : Nat)
    (acc : ByteArray) : LeanIn.Task.EAsync AmqpLeanIn.Error ByteArray := do
  if remaining == 0 then
    return acc
  else do
    let request := min remaining 65536
    match ← mapIOError (LeanIn.Net.Tcp.recv client (UInt64.ofNat request)) with
    | none =>
        throw (.net (.io
          "AmqpLeanIn.Channel.readExact: the peer closed before the requested byte count was read"))
    | some chunk =>
        if chunk.isEmpty then
          throw (.net (.io
            "AmqpLeanIn.Channel.readExact: a read returned no bytes before the requested byte count was read"))
        else do
          let taken := min remaining chunk.size
          readExactGo client (remaining - taken) (chunk.copySlice 0 acc acc.size taken)

/-- Read exactly `count` bytes, accumulating successive reads into a buffer
reserved for `count` bytes. -/
def readExact (channel : Channel) (count : Nat)
    (options : OperationOptions := {}) : LeanIn.Task.EAsync AmqpLeanIn.Error ByteArray :=
  readExactGo channel.client count (ByteArray.emptyWithCapacity count)

/-- Close the connection. -/
def close (channel : Channel) : LeanIn.Task.EAsync AmqpLeanIn.Error Unit :=
  mapIOError (LeanIn.Net.Tcp.close channel.client)

end AmqpLeanIn.Channel
