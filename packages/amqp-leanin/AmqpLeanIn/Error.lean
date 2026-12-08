import LeanIn.Net.Error

/-!
# Channel failures

A channel operation reports either a transport failure or a TLS failure. The
two carriers stay distinct so a caller branches on the constructor instead of
classifying a diagnostic string.
-/

namespace AmqpLeanIn

inductive Error where
  /-- A transport operation failed. -/
  | net (error : LeanIn.Net.Error)
  /-- TLS establishment or the TLS stream failed. -/
  | tls (error : LeanIn.Net.Tls.Error)

end AmqpLeanIn
