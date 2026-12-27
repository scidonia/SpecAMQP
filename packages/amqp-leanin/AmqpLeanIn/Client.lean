import AmqpLeanIn.Driver

/-!
# The LeanIn client

This module is the public boundary of the LeanIn-backed AMQP 1.0 client. It imports
`AmqpLeanIn.Driver`, which holds the owner-lane connection machine and the shared
vocabulary types, and declares the opaque handle and operations a caller uses.

* `Client` is an opaque connected client handle.
* `Options` carries the TLS, clock, connect-budget, receive-mode, epoch, SASL, and
  batch-threshold settings, the additive receiver credit window
  (`receiverCreditWindow : Option Nat := none`), the clean TLS close option
  (`closeNotify : Bool := false`), the sender-only option
  (`senderOnly : Bool := false`), and the optional addressing fields
  (`openHostname`, `senderSource`, `senderTarget`, `receiverSource`, and
  `receiverTarget`, each `Option String := none`) whose configured strings are emitted
  verbatim at the AMQP `open` hostname and the link `source`/`target` terminus fields.
  With the defaults, both links attach, the receiver link grants a fixed credit of 8
  once, close writes only the AMQP Close and detaches both links sender then receiver,
  and the open and attach bytes carry no hostname or terminus address; a configured
  positive window grants that credit initially, bounds unsettled inbound deliveries by
  it, replenishes one credit at each settlement, and `closeNotify := true` starts a
  clean TLS `close_notify` after the AMQP Close is flushed. A zero window is refused at
  `connect` before any AMQP octet. With `senderOnly := true` the connection attaches
  only the sender link, grants no receiver credit or Flow, refuses a peer sender attach
  for the receiver link, detaches only the sender link on close, and treats
  `drainReceiver` as an idempotent no-op; `send` and `sendOutcome` are unchanged.
* `Error` is a typed failure: `transport` carries the channel's own error, `closed` is
  the terminal client state, `authentication` names a SASL failure, `config` reports an
  environment policy failure, and `protocol` carries an engine or inbound-path refusal.
* `Received` is a decoded message and its delivery-number, exact delivery-tag, and epoch.
* `Delivery` is an opaque deferred delivery with read-only accessors and delivery-scoped
  settlement operations.
* `Accounting` lists peer-confirmed sent deliveries, outstanding sent deliveries, and
  received deliveries still unsettled by this client.

The operations are `connect`, `send`, `sendOutcome`, `receive`, `receiveDeferred`,
`accept`, `release`, `reject`, `rejectWithError`, `drainReceiver`, `accounting`, `drain`,
`observations`, and `close`. `connect` must be called from a step on an owner lane of the
supplied executor; the executor's carrier loop must stay alive until `close` completes.
-/

namespace AmqpLeanIn.Client

/-- The key the client handle's representation is held behind. -/
private inductive ClientKey where
  | key

/-- The connection control behind the opaque public handle. -/
private structure ClientImpl where
  control : Control

/-- A connected client. The public type is a function from a key this module alone can
produce, so no caller can construct or inspect one; operations are the only access. -/
def Client : Type := ClientKey → ClientImpl

/-- Connect to `addr`, verify the peer certificate for `host`, complete the AMQP
handshake, and return the opaque client. Called from an owner-lane step of `e`. -/
def connect {cap : Nat} (e : LeanIn.Runtime.Executor cap)
    (addr : Std.Net.SocketAddress) (host : String) (opts : Options) :
    LeanIn.Task.EAsync Error Client := do
  let control ← launchClient e addr host opts
  pure (fun _ => ({ control := control } : ClientImpl))

/-- Send one message on the client's sender link and return the delivery-number the
transfer carries. -/
def send (client : Client) (message : Message) : LeanIn.Task.EAsync Error Nat :=
  submitSend (client ClientKey.key).control message

/-- Send one message on the client's sender link and wait for its classified outcome. -/
def sendOutcome (client : Client) (message : Message) :
    LeanIn.Task.EAsync Error SendOutcome :=
  submitSendOutcome (client ClientKey.key).control message

/-- Wait for one message the peer delivered on the client's receiver link, on an
auto-settling client. On a sender-only client no receiver link exists, so the wait
stays pending while the connection is healthy and resolves with the existing
connection failure or close. -/
def receive (client : Client) : LeanIn.Task.EAsync Error Received :=
  submitReceive (client ClientKey.key).control

/-- Wait for one unsettled delivery on a deferred-mode client. On a sender-only client
no receiver link exists, so the wait stays pending while the connection is healthy and
resolves with the existing connection failure or close. -/
def receiveDeferred (client : Client) : LeanIn.Task.EAsync Error Delivery :=
  submitReceiveDeferred (client ClientKey.key).control

/-- Report a deferred delivery accepted. -/
def accept (client : Client) (delivery : Delivery) : LeanIn.Task.EAsync Error Unit :=
  submitSettlement (client ClientKey.key).control delivery .accept

/-- Report a deferred delivery released. -/
def release (client : Client) (delivery : Delivery) : LeanIn.Task.EAsync Error Unit :=
  submitSettlement (client ClientKey.key).control delivery .release

/-- Report a deferred delivery rejected. -/
def reject (client : Client) (delivery : Delivery) : LeanIn.Task.EAsync Error Unit :=
  submitSettlement (client ClientKey.key).control delivery .reject

/-- Report a deferred delivery rejected with an AMQP error condition and description. -/
def rejectWithError (client : Client) (delivery : Delivery)
    (condition : String) (description : String) : LeanIn.Task.EAsync Error Unit :=
  submitSettlement (client ClientKey.key).control delivery
    (.rejectWithError condition description)

/-- Emit the receiver Flow with the AMQP `drain` flag and no new link credit; on a
sender-only client it is an idempotent no-op that writes no Flow. -/
def drainReceiver (client : Client) : LeanIn.Task.EAsync Error Unit :=
  submitDrainReceiver (client ClientKey.key).control

/-- Report the unsettled-delivery ledger without stopping the client. -/
def accounting (client : Client) : LeanIn.Task.EAsync Error Accounting :=
  submitAccounting (client ClientKey.key).control

/-- Stop accepting sends and report the ledger. -/
def drain (client : Client) : LeanIn.Task.EAsync Error Accounting :=
  submitDrain (client ClientKey.key).control

/-- Report the ordered read-only observation counters. -/
def observations (client : Client) : LeanIn.Task.EAsync Error Observations :=
  submitObservations (client ClientKey.key).control

/-- Close the client and report the ledger, idempotently. -/
def close (client : Client) : LeanIn.Task.EAsync Error Accounting :=
  submitCloseClient (client ClientKey.key).control

end AmqpLeanIn.Client
