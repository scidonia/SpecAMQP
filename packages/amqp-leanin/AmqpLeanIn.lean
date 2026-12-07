import LeanIn.Net.Tcp
import LeanIn.Runtime.Net

/-!
# A loopback round trip through LeanIn

The package's executable and runtime smoke: it binds an ephemeral loopback
listener, connects LeanIn's TCP client to it, accepts the connection, sends one
fixed payload, echoes it back through a server-side `Runtime.Conn`, reads the
reply, and succeeds only when every octet it read equals every octet it sent.

The payload contains each byte value once, so a path that treats the connection
as text, stops at NUL, or truncates cannot report a successful round trip. No
broker, TLS session, clock, or randomness is involved: the listener is bound
before the client connects, and both ends complete once the fixed exchange
finishes.

This is unproved runtime code. It is not part of the root package's build, and
it makes no protocol claim; the adapter's protocol behavior is stated by the
behaviour contracts that land with it.
-/

open LeanIn

namespace AmqpLeanIn

/-- Every byte value once, in ascending order. -/
def payload : ByteArray :=
  (Array.range 256).foldl (fun bytes value => bytes.push value.toUInt8) ByteArray.empty

/-- Read until the peer's end of stream, accumulating each chunk in order. -/
partial def readAllGo (recv : UInt64 → Task.EAsync IO.Error (Option ByteArray))
    (acc : ByteArray) : Task.EAsync IO.Error ByteArray := do
  match ← recv 4096 with
  | some chunk => readAllGo recv (acc ++ chunk)
  | none => pure acc

/-- Read until the peer's end of stream. -/
def readAll (recv : UInt64 → Task.EAsync IO.Error (Option ByteArray)) :
    Task.EAsync IO.Error ByteArray :=
  readAllGo recv ByteArray.empty

/-- The one-connection echo: collect the request until the client's end of
stream, send the same octets, and shut the write side down so the client sees
the end of the reply. -/
def echoBody (hooks : Runtime.Hooks) (conn : Runtime.Conn) : Task.EAsync IO.Error Unit := do
  let request ← readAll (fun size => Runtime.Conn.recv conn hooks size)
  Runtime.Conn.send conn hooks request
  Runtime.Conn.shutdown conn hooks

/-- One loopback exchange, returning only when the reply is byte-identical to
the payload. Each operation is awaited in turn: the client's write and shutdown
put the payload and the FIN in the server's receive queue before the server
reads, and the server's write and shutdown put the reply and the FIN in the
client's receive queue before the client reads. -/
def roundTrip : Task.EAsync IO.Error Unit := do
  let hooks ← monadLift Runtime.Hooks.new
  let listener ← monadLift (Runtime.Listener.bind (Runtime.loopback 0))
  let address ← monadLift (Runtime.Listener.sockName listener)
  let client ← LeanIn.Net.Tcp.connect address
  let server ← Runtime.Listener.accept listener hooks
  monadLift (Runtime.Listener.close listener)

  LeanIn.Net.Tcp.send client payload
  LeanIn.Net.Tcp.shutdown client
  echoBody hooks server

  let echoed ← readAll (fun size => LeanIn.Net.Tcp.recv client size none)
  LeanIn.Net.Tcp.close client

  if echoed == payload then
    monadLift (IO.println s!"amqp-leanin-echo: round-tripped {payload.size} octets")
  else
    throw (IO.userError
      s!"amqp-leanin-echo: read {echoed.size} octets, expected {payload.size}; the echo changed the payload")

end AmqpLeanIn

open AmqpLeanIn

/-- Run the exchange on one executor. The exit status is zero only after the
byte comparison in `roundTrip` succeeds. -/
public def main : IO UInt32 := do
  let executor ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
  let outcome : Except IO.Error Unit ← Runtime.run executor roundTrip
  Runtime.Io.stop
  match outcome with
  | .ok () => pure 0
  | .error error =>
      IO.eprintln s!"amqp-leanin-echo: {error}"
      pure 1
