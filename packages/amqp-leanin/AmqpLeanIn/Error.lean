import LeanIn.Runtime.Net
import Tls

/-!
# Typed failures of the adapter's TLS byte carrier

The carrier reports every failure structurally, so callers branch on the constructor rather
than parsing diagnostic text: a raw carrier failure, a client-side TLS refusal or truncation,
a server-side TLS refusal, a closed or terminal channel, a read or handshake deadline, a
cancellation stop, and the write policy's `wantRead` refusal.
-/

namespace AmqpLeanIn

inductive Error where
  /-- A raw carrier failure, or an owner close not classified below. -/
  | net (e : LeanIn.Net.Error)
  /-- A client-side TLS refusal or truncation. -/
  | tls (e : Tls.Error)
  /-- A server-side TLS refusal; includes `.refused .truncated alert` for an abrupt close. -/
  | serverTls (e : Tls.Server.Error)
  /-- An operation on a closed or terminal channel. -/
  | closed
  /-- A read or handshake deadline expired. -/
  | deadline
  /-- A read or handshake stop control or operation cancellation fired. -/
  | cancelled
  /-- A write needed peer input; the channel is terminal. -/
  | writeNeedsRead

-- `LeanIn.Net.Error` carries no `BEq` or `Repr` instance; compare and render it here so the
-- adapter's error vocabulary keeps the same structural equality and representation.

private def sameNetError (a b : LeanIn.Net.Error) : Bool :=
  match a, b with
  | .connect x, .connect y => x == y
  | .dns x, .dns y => x == y
  | .io x, .io y => x == y
  | .deadline, .deadline => true
  | .cancelled, .cancelled => true
  | .busy, .busy => true
  | .closed, .closed => true
  | _, _ => false

private def netErrorText : LeanIn.Net.Error → String
  | .connect message => s!"connect {repr message}"
  | .dns message => s!"dns {repr message}"
  | .io message => s!"io {repr message}"
  | .deadline => "deadline"
  | .cancelled => "cancelled"
  | .busy => "busy"
  | .closed => "closed"

private def errorText : Error → String
  | .net e => s!"net ({netErrorText e})"
  | .tls e => s!"tls ({repr e})"
  | .serverTls e => s!"serverTls ({repr e})"
  | .closed => "closed"
  | .deadline => "deadline"
  | .cancelled => "cancelled"
  | .writeNeedsRead => "writeNeedsRead"

instance : BEq Error where
  beq a b :=
    match a, b with
    | .net x, .net y => sameNetError x y
    | .tls x, .tls y => x == y
    | .serverTls x, .serverTls y => x == y
    | .closed, .closed => true
    | .deadline, .deadline => true
    | .cancelled, .cancelled => true
    | .writeNeedsRead, .writeNeedsRead => true
    | _, _ => false

instance : Repr Error where
  reprPrec e _ := errorText e

end AmqpLeanIn
