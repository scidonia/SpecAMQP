import LeanIn
import LeanIn.Runtime.Net
import LeanIn.Runtime.Clock
import Tls
import AmqpLeanIn.Channel
import AmqpLeanIn.Error
import AmqpLeanIn.Client
import AmqpLeanIn.Auth
import AmqpLeanIn.Publish
import Client.Message
import Client.BrokerProfile
import Client.Profile.ServiceBus
import Generated.Oasis.Types
import Spec.Codec

/-!
# Publish behavior-contract driver

Compiled caller for the publish and connection-string contracts PUB1–PUB5. The
scenario identifier is the single command-line argument. Exit status 0 means
the scenario's own assertions hold, 1 means its own assertion failed, and 2
means a setup failure that never reached the assertion.

The scenarios are:

- PUB1 runs in-process: it drives the public `AmqpLeanIn.Publish`
  `PublishMessage`, `ApplicationPropertyValue`, and `buildMessage` boundary, the
  `SpecAMQP.Client` `encodeMessage` / `decodeMessage` and `Message` `BEq`
  surface, and the `SpecAMQP.Generated.Oasis.descriptorOf` descriptor table for
  the publish builder's message shape and round trip.
- PUB2–PUB4 use the loopback `peer.py pub` Service Bus-profile peer for the
  PLAIN credential exchange and publish flow, with PUB4 additionally driving
  typed connection-string refusal negative rows and a valid control.
- PUB5 runs in-process: it checks redaction of the connection-string key and
  full connection string together with an affirmative positive control.

PUB1 and PUB5 are in-process and use no peer process, socket, TLS, clock,
random source, or external service. PUB2–PUB4 use the loopback peer `peer.py`
with fixed fixtures, a harness clock for scenario time, and no random source or
external service. All inputs and expected values are fixed synthetic literals.
Assertion failures carry fixed relation labels and structural values only.
-/

open SpecAMQP.Spec.Codec (Value)
open SpecAMQP.Client (Message)

namespace PublishContract

private def failAssert {α : Type} (label : String) : IO α :=
  throw (IO.userError ("ASSERT: " ++ label))

private def failSetup {α : Type} (label : String) : IO α :=
  throw (IO.userError ("SETUP: " ++ label))

private def require (cond : Bool) (label : String) : IO Unit :=
  if cond then pure () else failAssert label

private def ctorToken (value : Value) : String :=
  SpecAMQP.Spec.Codec.typeName value

private structure SectionParts where
  descriptor : Value
  body : Value
deriving Repr

private def sectionAt (message : Message) (index : Nat)
    (label : String) : IO Value :=
  match message.sections[index]? with
  | some sec => pure sec
  | none =>
      failAssert s!"{label} section-index {index} absent at length {message.sections.length}"

private def describedParts (sec : Value) (label : String) : IO SectionParts :=
  match sec with
  | .described descriptor body => pure ⟨descriptor, body⟩
  | other =>
      failAssert s!"{label} section constructor {ctorToken other}, expected described"

private def ulongCode (descriptor : Value) (label : String) : IO Nat :=
  match descriptor with
  | .ulong n => pure n
  | other =>
      failAssert s!"{label} descriptor constructor {ctorToken other}, expected ulong"

private def tableDescriptor (name : String) (label : String) : IO SpecAMQP.Generated.Oasis.Descriptor :=
  match SpecAMQP.Generated.Oasis.descriptorOf name with
  | some descriptor => pure descriptor
  | none => failAssert s!"{label} descriptorOf absent for section {name}"

private def descriptorCode (descriptor : SpecAMQP.Generated.Oasis.Descriptor) : Nat :=
  descriptor.domain * 2 ^ 32 + descriptor.code

private def expectTableDescriptor (name : String) (expectedCode : Nat)
    (label : String) : IO SpecAMQP.Generated.Oasis.Descriptor := do
  let descriptor ← tableDescriptor name label
  require (descriptor.domain == 0 && descriptor.code == expectedCode)
    s!"{label} descriptorOf {name} has domain {descriptor.domain} code {descriptor.code}, expected domain 0 code {expectedCode}"
  pure descriptor

private def expectDescriptorBinding (sec : Value) (sectionName : String)
    (expectedCode : Nat) (label : String) :
    IO (SectionParts × SpecAMQP.Generated.Oasis.Descriptor) := do
  let parts ← describedParts sec label
  let n ← ulongCode parts.descriptor s!"{label} descriptor"
  let descriptor ← expectTableDescriptor sectionName expectedCode
    s!"{label} descriptorOf"
  require (n == expectedCode)
    s!"{label} descriptor code {n}, expected {expectedCode}"
  require (n == descriptorCode descriptor)
    s!"{label} descriptor code {n} differs from generated descriptorOf {sectionName} product"
  pure (parts, descriptor)

private def listItems (body : Value) (label : String) : IO (List Value) :=
  match body with
  | .list items => pure items
  | other =>
      failAssert s!"{label} body constructor {ctorToken other}, expected list"

private def mapPairs (body : Value) (label : String) : IO (List (Value × Value)) :=
  match body with
  | .map pairs => pure pairs
  | other =>
      failAssert s!"{label} body constructor {ctorToken other}, expected map"

private def binaryBytes (body : Value) (label : String) : IO (Array UInt8) :=
  match body with
  | .binary bytes => pure bytes
  | other =>
      failAssert s!"{label} body constructor {ctorToken other}, expected binary"

/-! ## Fixed synthetic inputs and expected values -/

private def bodyText : String := "{\"sink\":\"b8\",\"note\":\"café\"}"

private def inputA : AmqpLeanIn.Publish.PublishMessage :=
  { messageId := "b8-msg-0001"
    applicationProperties :=
      [ ("trace", .string "b8-value"),
        ("attempt", .ulong 42) ]
    body := bodyText }

private def inputB : AmqpLeanIn.Publish.PublishMessage :=
  { messageId := "b8-msg-0001"
    applicationProperties := []
    body := bodyText }

private def expectedPropertiesFields (messageId : String) : List Value :=
  [ .string messageId, .null, .null, .null, .null, .null,
    .symbol "application/json", .null ]

private def nearMissPropertiesFields (messageId : String) : List Value :=
  [ .string messageId, .null, .null, .null, .null, .null,
    .string "application/json", .null ]

private def expectedApplicationPairs : List (Value × Value) :=
  [ (.string "trace", .string "b8-value"),
    (.string "attempt", .ulong 42) ]

private def nearMissPairsStringAttempt : List (Value × Value) :=
  [ (.string "trace", .string "b8-value"),
    (.string "attempt", .string "42") ]

private def nearMissPairsSymbolKeys : List (Value × Value) :=
  [ (.symbol "trace", .string "b8-value"),
    (.symbol "attempt", .ulong 42) ]

private def nearMissPairsSwapped : List (Value × Value) :=
  [ (.string "b8-value", .string "trace"),
    (.ulong 42, .string "attempt") ]

private def nearMissPairsUintAttempt : List (Value × Value) :=
  [ (.string "trace", .string "b8-value"),
    (.string "attempt", .uint 42) ]

private def expectedBodyOctets : Array UInt8 :=
  #[123, 34, 115, 105, 110, 107, 34, 58, 34, 98, 56, 34, 44, 34, 110, 111,
    116, 101, 34, 58, 34, 99, 97, 102, 195, 169, 34, 125]

private def nearMissBodyOctetsShortE : Array UInt8 :=
  #[123, 34, 115, 105, 110, 107, 34, 58, 34, 98, 56, 34, 44, 34, 110, 111,
    116, 101, 34, 58, 34, 99, 97, 102, 233, 34, 125]

/-! ## Structural assertions -/

private def expectPropertiesFields (body : Value) (message : AmqpLeanIn.Publish.PublishMessage)
    (label : String) : IO (List Value) := do
  let items ← listItems body label
  require (items.length == 8)
    s!"{label} field-count {items.length}, expected 8"
  let expected := expectedPropertiesFields message.messageId
  require (items == expected)
    s!"{label} field-list differs from expected 8-field list"
  match items with
  | [f0, f1, f2, f3, f4, f5, f6, f7] =>
      require (f0 == .string message.messageId)
        s!"{label} field-index 0 constructor {ctorToken f0}, expected string bound to messageId operand"
      require (f1 == .null)
        s!"{label} field-index 1 constructor {ctorToken f1}, expected null"
      require (f2 == .null)
        s!"{label} field-index 2 constructor {ctorToken f2}, expected null"
      require (f3 == .null)
        s!"{label} field-index 3 constructor {ctorToken f3}, expected null"
      require (f4 == .null)
        s!"{label} field-index 4 constructor {ctorToken f4}, expected null"
      require (f5 == .null)
        s!"{label} field-index 5 constructor {ctorToken f5}, expected null"
      require (f6 == .symbol "application/json")
        s!"{label} field-index 6 constructor {ctorToken f6}, expected symbol content-type"
      require (f7 == .null)
        s!"{label} field-index 7 constructor {ctorToken f7}, expected null"
  | _ =>
      failAssert s!"{label} field-list length {items.length}, expected 8"
  let nearMiss := nearMissPropertiesFields message.messageId
  require (nearMiss != items)
    s!"{label} string content-type near-miss compared equal"
  pure items

private def expectApplicationPairs (body : Value) (label : String) : IO Unit := do
  let pairs ← mapPairs body label
  require (pairs == expectedApplicationPairs)
    s!"{label} pair-list differs from expected ordered pair list"
  require (nearMissPairsStringAttempt != pairs)
    s!"{label} string attempt near-miss compared equal"
  require (nearMissPairsSymbolKeys != pairs)
    s!"{label} symbol key near-miss compared equal"
  require (nearMissPairsSwapped != pairs)
    s!"{label} swapped key/value near-miss compared equal"
  require (nearMissPairsUintAttempt != pairs)
    s!"{label} uint attempt near-miss compared equal"
  pure ()

private def expectDataBytes (body : Value) (label : String) : IO Unit := do
  let bytes ← binaryBytes body label
  require (bytes.size == 28)
    s!"{label} octet-count {bytes.size}, expected 28"
  require (bytes == expectedBodyOctets)
    s!"{label} octets differ from expected body octet list"
  require (nearMissBodyOctetsShortE != bytes)
    s!"{label} single-octet e near-miss compared equal"
  pure ()

private def expectInputAMessage (message : Message) : IO Unit := do
  require (message.sections.length == 3)
    s!"inputA section-count {message.sections.length}, expected 3"
  let section1 ← sectionAt message 0 "inputA section-index 0"
  let (parts1, _) ← expectDescriptorBinding section1 "properties" 115
    "inputA section-index 0"
  require (ctorToken parts1.body == "list")
    s!"inputA section-index 0 body constructor {ctorToken parts1.body}, expected list"
  let _ ← expectPropertiesFields parts1.body inputA "inputA section-index 0"
  let section2 ← sectionAt message 1 "inputA section-index 1"
  let (parts2, _) ← expectDescriptorBinding section2 "application-properties" 116
    "inputA section-index 1"
  require (ctorToken parts2.body == "map")
    s!"inputA section-index 1 body constructor {ctorToken parts2.body}, expected map"
  expectApplicationPairs parts2.body "inputA section-index 1"
  let section3 ← sectionAt message 2 "inputA section-index 2"
  let (parts3, _) ← expectDescriptorBinding section3 "data" 117
    "inputA section-index 2"
  require (ctorToken parts3.body == "binary")
    s!"inputA section-index 2 body constructor {ctorToken parts3.body}, expected binary"
  expectDataBytes parts3.body "inputA section-index 2"
  pure ()

private def expectInputBMessage (message : Message) : IO Unit := do
  require (message.sections.length == 2)
    s!"inputB section-count {message.sections.length}, expected 2"
  let section1 ← sectionAt message 0 "inputB section-index 0"
  let (parts1, _) ← expectDescriptorBinding section1 "properties" 115
    "inputB section-index 0"
  require (ctorToken parts1.body == "list")
    s!"inputB section-index 0 body constructor {ctorToken parts1.body}, expected list"
  let _ ← expectPropertiesFields parts1.body inputB "inputB section-index 0"
  let section2 ← sectionAt message 1 "inputB section-index 1"
  let (parts2, _) ← expectDescriptorBinding section2 "data" 117
    "inputB section-index 1"
  require (ctorToken parts2.body == "binary")
    s!"inputB section-index 1 body constructor {ctorToken parts2.body}, expected binary"
  expectDataBytes parts2.body "inputB section-index 1"
  let appDescriptor ← expectTableDescriptor "application-properties" 116
    "inputB omission descriptorOf"
  let appCode := descriptorCode appDescriptor
  let carriesAppProps := message.sections.any fun sec =>
    match sec with
    | .described (.ulong n) _ => n == appCode
    | _ => false
  require (!carriesAppProps)
    s!"inputB carries application-properties descriptor {appCode}"
  pure ()

private def checkRoundTripSection (original decoded : Message) (index : Nat)
    (expectedBodyCtor : String) : IO Unit := do
  let origSection ← sectionAt original index s!"round-trip original section-index {index}"
  let decSection ← sectionAt decoded index s!"round-trip decoded section-index {index}"
  let origParts ← describedParts origSection s!"round-trip original section-index {index}"
  let decParts ← describedParts decSection s!"round-trip decoded section-index {index}"
  let _ ← ulongCode origParts.descriptor
    s!"round-trip original section-index {index} descriptor"
  require (decParts.descriptor == origParts.descriptor)
    s!"round-trip decoded section-index {index} descriptor constructor {ctorToken decParts.descriptor} differs from original ulong descriptor"
  require (decParts.body == origParts.body)
    s!"round-trip decoded section-index {index} body differs from original body"
  require (ctorToken decParts.body == expectedBodyCtor)
    s!"round-trip decoded section-index {index} body constructor {ctorToken decParts.body}, expected {expectedBodyCtor}"
  pure ()

private def scenarioPUB1 : IO Unit := do
  let messageA := AmqpLeanIn.Publish.buildMessage inputA
  expectInputAMessage messageA
  let messageB := AmqpLeanIn.Publish.buildMessage inputB
  expectInputBMessage messageB
  match SpecAMQP.Client.encodeMessage messageA with
  | .error refusal =>
      failAssert s!"round-trip encode refusal class {refusal.reasonClass}"
  | .ok octets =>
      match SpecAMQP.Client.decodeMessage octets with
      | .error refusal =>
          failAssert s!"round-trip decode refusal class {refusal.reasonClass}"
      | .ok decoded =>
          require (decoded == messageA)
            "round-trip decoded message differs from built message by BEQ"
          require (decoded.sections.length == 3)
            s!"round-trip decoded section-count {decoded.sections.length}, expected 3"
          checkRoundTripSection messageA decoded 0 "list"
          checkRoundTripSection messageA decoded 1 "map"
          checkRoundTripSection messageA decoded 2 "binary"

/-! ## PUB2–PUB5 shared helpers -/

private abbrev ContractExec := LeanIn.Sched.Executor LeanIn.Task.Item 256
private abbrev ContractClient := AmqpLeanIn.Client.Client
private abbrev ContractOptions := AmqpLeanIn.Client.Options
private abbrev EA (α : Type) := LeanIn.Task.EAsync IO.Error α

private instance : Inhabited (LeanIn.Runtime.Pinned α) :=
  ⟨LeanIn.Runtime.Pinned.fail default⟩

private def failAssertA {α : Type} (msg : String) : EA α :=
  throw (IO.userError ("ASSERT: " ++ msg))

private def failSetupA {α : Type} (msg : String) : EA α :=
  throw (IO.userError ("SETUP: " ++ msg))

private def ioA {α : Type} (act : IO α) : EA α :=
  LeanIn.Task.EAsync.ofAsync (LeanIn.Task.Async.ofIO act)

private def capture {α : Type}
    (a : LeanIn.Task.EAsync AmqpLeanIn.Client.Error α) :
    EA (Except AmqpLeanIn.Client.Error α) :=
  LeanIn.Task.EAsync.ofAsync a

private def requireA (cond : Bool) (msg : String) : EA Unit :=
  if cond then pure () else failAssertA msg

private def ioTask {α : Type} (act : IO α) : EA α := do
  let cell ← ioA (LeanIn.Task.Join.new (α := Except IO.Error α))
  let push ← LeanIn.Task.EAsync.ofAsync LeanIn.Task.Async.resumeShared
  let _ ← ioA (IO.asTask (do
    let res : Except IO.Error α ←
      try pure (.ok (← act))
      catch err => pure (.error err)
    let _ ← LeanIn.Task.Join.resolveFirst? cell push res
    pure ()) Task.Priority.dedicated)
  match ← LeanIn.Task.EAsync.ofAsync ⟨fun k ctx =>
      LeanIn.Task.Join.onReady cell ctx k⟩ with
  | .ok v => pure v
  | .error err => throw err

private def bytesOfList (xs : List UInt8) : ByteArray := ByteArray.mk xs.toArray

private def utf8List (s : String) : List UInt8 := s.toUTF8.data.toList

private def derivedPlain (name key : String) : ByteArray :=
  bytesOfList ([0] ++ utf8List name ++ [0] ++ utf8List key)

private def chomp (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile
    (fun c => c == '\n' || c == '\r' || c == ' ' || c == '\t')).reverse)

private def stripPrefix (pre s : String) : Option String :=
  let pl := pre.toList
  let sl := s.toList
  if sl.take pl.length == pl then some (String.ofList (sl.drop pl.length)) else none

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def hexDecode (s : String) : Option ByteArray :=
  let rec go (cs : List Char) (acc : ByteArray) : Option ByteArray :=
    match cs with
    | [] => some acc
    | a :: b :: rest => do
        let hi ← hexDigit a
        let lo ← hexDigit b
        go rest (acc.push (UInt8.ofNat (hi * 16 + lo)))
    | [_] => none
  go s.toList ByteArray.empty

private def hexCharLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + '0'.toNat)
  else Char.ofNat (n - 10 + 'a'.toNat)

private def hexCharUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat (n + '0'.toNat)
  else Char.ofNat (n - 10 + 'A'.toNat)

private def toHexWith (upper : Bool) (bytes : ByteArray) : String :=
  let ch := if upper then hexCharUpper else hexCharLower
  String.join (bytes.data.toList.map fun b =>
    String.ofList [ch (b.toNat / 16), ch (b.toNat % 16)])

private def toHex (bytes : ByteArray) : String := toHexWith false bytes

private def containsSub (hay needle : String) : Bool :=
  if needle.isEmpty then true else (hay.splitOn needle).length > 1

private def containsBytesList : List UInt8 → List UInt8 → Bool
  | hay, needle =>
      if needle.isEmpty then true
      else match hay with
        | [] => false
        | _ :: rest =>
            if hay.take needle.length == needle then true
            else containsBytesList rest needle

private def containsBytes (hay needle : ByteArray) : Bool :=
  containsBytesList hay.data.toList needle.data.toList

private def b64Value (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c == '+' || c == '-' then some 62
  else if c == '/' || c == '_' then some 63
  else if c == '=' then some 0
  else none

private def stripTrailingEq (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (fun c => c == '=')).reverse

private def b64DecodeList : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | [a, b] => do
      let va ← b64Value a
      let vb ← b64Value b
      let n := va * 64 + vb
      pure ([UInt8.ofNat (n / 4)] : List UInt8)
  | [a, b, c] => do
      let va ← b64Value a
      let vb ← b64Value b
      let vc ← b64Value c
      let n := (va * 64 + vb) * 64 + vc
      pure ([UInt8.ofNat (n / 16), UInt8.ofNat ((n / 4) % 256)] : List UInt8)
  | a :: b :: c :: d :: rest => do
      let va ← b64Value a
      let vb ← b64Value b
      let vc ← b64Value c
      let vd ← b64Value d
      let n := ((va * 64 + vb) * 64 + vc) * 64 + vd
      let tail ← b64DecodeList rest
      let b1 := UInt8.ofNat ((n / 65536) % 256)
      let b2 := UInt8.ofNat ((n / 256) % 256)
      let b3 := UInt8.ofNat (n % 256)
      pure (b1 :: b2 :: b3 :: tail)

private def base64Decode (s : String) : Option ByteArray := do
  let bytes ← b64DecodeList (stripTrailingEq s.toList)
  pure (bytesOfList bytes)

private def pairwiseDistinct : List ByteArray → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && pairwiseDistinct xs

private def tokensOf (s : String) : List String :=
  (s.splitOn " ").filter (fun t => !t.isEmpty)

private def afterWord (word : String) (line : String) : Option (List String) :=
  let rec go : List String → Option (List String)
    | [] => none
    | t :: rest => if t == word then some rest else go rest
  go (tokensOf line)

private def parseKV (tok : String) : Option (String × String) :=
  match tok.splitOn "=" with
  | [k, v] => some (k, v)
  | _ => none

private def kvsAfter (word : String) (line : String) : List (String × String) :=
  match afterWord word line with
  | some toks => toks.filterMap parseKV
  | none => []

private def kv? (kvs : List (String × String)) (key : String) : Option String :=
  (kvs.find? (fun pair => pair.1 == key)).map (fun pair => pair.2)

private def parsePort (line : String) : Option Nat :=
  match stripPrefix "READY " line with
  | some rest => (chomp rest).toNat?
  | none => none

private def strValueToken (s : String) : String := "str." ++ toHex s.toUTF8

private def symValueToken (s : String) : String := "sym." ++ toHex s.toUTF8

private def uintValueToken (n : Nat) : String := "uint." ++ toString n

private def ulongValueToken (n : Nat) : String := "ulong." ++ toString n

private def tableCodeOf (typeName : String) : Nat :=
  match SpecAMQP.Generated.Oasis.descriptorOf typeName with
  | some d => d.domain * 2 ^ 32 + d.code
  | none => 0

private def compositeToken (typeName : String) (address : String) : String :=
  s!"described.int.{tableCodeOf typeName}(list.1[{strValueToken address}])"

private def outcomeMarker (typeName : String) : String :=
  s!"described:{tableCodeOf typeName}:list:0"

private def be32Tag (n : Nat) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat ((n / 2 ^ 24) % 256),
    UInt8.ofNat ((n / 2 ^ 16) % 256),
    UInt8.ofNat ((n / 2 ^ 8) % 256),
    UInt8.ofNat (n % 256)]

/-! ## Fixed synthetic operands for PUB2–PUB5 -/

private def policyName : String := "B8-POLICY"
private def policyKey : String := "B8-SYNTHETIC-KEY"
private def entityPathValue : String := "b8-path-ignored"
private def openHostnameB8 : String := "b8-synthetic-host.example"
private def senderTargetB8 : String := "b8-entity"
private def pubMessageId : String := "b8-pub-0001"
private def trustedCa : String := "../channel/fixtures/trusted-ca.pem"

private def connStrPub2 : String :=
  "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY"

private def connStrPub3 : String :=
  "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY;EntityPath=b8-path-ignored"

private def publishMessage : AmqpLeanIn.Publish.PublishMessage :=
  { messageId := pubMessageId
    applicationProperties :=
      [ ("trace", .string "b8-value"),
        ("attempt", .ulong 42) ]
    body := bodyText }

private def pubExpectedAppTokens : List (String × String) :=
  [ (strValueToken "trace", strValueToken "b8-value"),
    (strValueToken "attempt", ulongValueToken 42) ]

private def pubNearMissAppUint : List (String × String) :=
  [ (strValueToken "trace", strValueToken "b8-value"),
    (strValueToken "attempt", uintValueToken 42) ]

private def pubNearMissAppString : List (String × String) :=
  [ (strValueToken "trace", strValueToken "b8-value"),
    (strValueToken "attempt", strValueToken "42") ]

private def pubNearMissAppSwapped : List (String × String) :=
  [ (strValueToken "b8-value", strValueToken "trace"),
    (ulongValueToken 42, strValueToken "attempt") ]

private def expectedBodyBytes : ByteArray := ByteArray.mk expectedBodyOctets
private def nearMissBodyBytes : ByteArray := ByteArray.mk nearMissBodyOctetsShortE

/-! ## Parsed peer reports -/

private structure OpenReport where
  conn : Nat
  container : String
  hostname : String
deriving Repr

private structure AttachReport where
  conn : Nat
  name : String
  handle : Nat
  role : String
  source : String
  target : String
deriving Repr

private structure OutboundReport where
  conn : Nat
  id : Nat
  tag : ByteArray
  format : Nat
  sections : Nat
  sectionTypes : String
  messageId : String
  contentType : String
  app : List (String × String)
  dataCount : Nat
  data : ByteArray

private def parseOpenLine (line : String) : Option OpenReport := do
  let kvs := kvsAfter "OPEN" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let container ← kv? kvs "container-id"
  let hostname ← kv? kvs "hostname"
  pure { conn := conn, container := container, hostname := hostname }

private def parseAttachLine (line : String) : Option AttachReport := do
  let kvs := kvsAfter "ATTACH" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let name ← kv? kvs "name"
  let handleS ← kv? kvs "handle"
  let handle ← handleS.toNat?
  let role ← kv? kvs "role"
  let source ← kv? kvs "source"
  let target ← kv? kvs "target"
  pure { conn := conn, name := name, handle := handle, role := role,
         source := source, target := target }

private def parseAppToken : String → Option (List (String × String))
  | "none" => some []
  | token =>
      let rec go : List String → Option (List (String × String))
        | [] => some []
        | part :: rest => do
            let pair ← match part.splitOn ":" with
              | [k, v] => some (k, v)
              | _ => none
            let tail ← go rest
            pure (pair :: tail)
      go (token.splitOn "|")

private def parseOutboundLine (line : String) : Option OutboundReport := do
  let kvs := kvsAfter "OUTBOUND" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let idS ← kv? kvs "id"
  let id ← idS.toNat?
  let tagS ← kv? kvs "tag"
  let tag ← hexDecode tagS
  let fmtS ← kv? kvs "format"
  let format ← fmtS.toNat?
  let secS ← kv? kvs "sections"
  let sections ← secS.toNat?
  let sectionTypes ← kv? kvs "section-types"
  let messageId ← kv? kvs "message-id"
  let contentType ← kv? kvs "content-type"
  let appS ← kv? kvs "app"
  let app ← parseAppToken appS
  let dcS ← kv? kvs "data-count"
  let dataCount ← dcS.toNat?
  let dataS ← kv? kvs "data"
  let data ← hexDecode dataS
  pure { conn := conn, id := id, tag := tag, format := format,
         sections := sections, sectionTypes := sectionTypes,
         messageId := messageId, contentType := contentType, app := app,
         dataCount := dataCount, data := data }

private def parseDispSentLine (line : String) :
    Option (Nat × String × String × String × String × String) := do
  let kvs := kvsAfter "DISPOSITION_SENT" line
  let connS ← kv? kvs "conn"
  let conn ← connS.toNat?
  let role ← kv? kvs "role"
  let first ← kv? kvs "first"
  let last ← kv? kvs "last"
  let settled ← kv? kvs "settled"
  let state ← kv? kvs "state"
  pure (conn, role, first, last, settled, state)

private def parseStatsLine (line : String) : Option (Nat × Nat × Nat) := do
  let kvs := kvsAfter "STATS" line
  let aS ← kv? kvs "attempts"
  let cS ← kv? kvs "conns"
  let bS ← kv? kvs "bytes"
  let a ← aS.toNat?
  let c ← cS.toNat?
  let b ← bS.toNat?
  pure (a, c, b)

/-! ## Peer process and line queue -/

private structure LineQueue where
  lock : Std.Mutex (List String × Bool)

private def LineQueue.new : IO LineQueue := do
  pure { lock := ← Std.Mutex.new ([], false) }

private partial def pumpLines (h : IO.FS.Handle) (q : LineQueue) : IO Unit := do
  let line ← h.getLine
  let endsNl := line.endsWith "\n"
  let cleaned := chomp line
  if !line.isEmpty then
    q.lock.atomically do
      let (lines, eof) ← get
      set (lines ++ [cleaned], eof || !endsNl)
  if endsNl then
    pumpLines h q
  else
    q.lock.atomically do
      let (lines, _) ← get
      set (lines, true)

private def LineQueue.take (q : LineQueue) : IO (Option String × Bool) :=
  q.lock.atomically do
    let (lines, eof) ← get
    match lines with
    | line :: rest =>
        set (rest, eof)
        pure (some line, eof)
    | [] => pure (none, eof)

private partial def LineQueue.nextWithin (q : LineQueue) (ms : Nat)
    (what : String) : IO String := do
  let deadline ← pure ((← IO.monoNanosNow) + ms * 1000000)
  let rec go : IO String := do
    let (line?, eof) ← q.take
    match line? with
    | some line => pure line
    | none =>
        if eof then
          throw (IO.userError s!"SETUP: peer closed before {what}")
        else
          let now ← IO.monoNanosNow
          if now >= deadline then
            throw (IO.userError s!"SETUP: peer did not report {what} within the host watchdog")
          else do
            IO.sleep 2
            go
  go

private structure Peer where
  stdin : IO.FS.Handle
  q : LineQueue
  stop : IO Unit

private def spawnPeer (args : Array String) : IO Peer := do
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := args
    stdin := .piped
    stdout := .piped
    stderr := .inherit }
  let (stdin, child) ← child.takeStdin
  let stdout := child.stdout
  let q ← LineQueue.new
  let reader ← IO.asTask (pumpLines stdout q) Task.Priority.dedicated
  let stop : IO Unit := do
    try child.kill catch _ => pure ()
    try
      let _ ← child.wait
      pure ()
    catch _ => pure ()
    try
      let _ ← IO.wait reader
      pure ()
    catch _ => pure ()
  pure { stdin := stdin, q := q, stop := stop }

private def Peer.sendLine (p : Peer) (line : String) : IO Unit := do
  p.stdin.putStrLn line
  p.stdin.flush

private def withPeerMode {α : Type} (mode : String) (body : Peer → IO α) : IO α := do
  let peer ← spawnPeer #["peer.py", mode]
  try body peer
  finally peer.stop

private def pSendLine (p : Peer) (line : String) : EA Unit :=
  ioA (p.sendLine line)

private def peerLineWithin (p : Peer) (ms : Nat) (what : String) : EA String := do
  let line ← ioTask (p.q.nextWithin ms what)
  if line.startsWith "ERROR" || line.startsWith "PEER " then
    failSetupA s!"peer reported an error before {what}"
  else pure line

private def peerLine (p : Peer) (what : String) : EA String :=
  peerLineWithin p 30000 what

private def peerPort (p : Peer) : EA Nat := do
  let line ← peerLine p "READY"
  match parsePort line with
  | some port => pure port
  | none => failSetupA "expected READY <port> from peer"

private def expectPeerExactA (p : Peer) (expected : String)
    (label : String) : EA Unit := do
  let line ← peerLine p label
  requireA (line == expected) label

private def expectPeerPrefixA (p : Peer) (pre : String)
    (label : String) : EA String := do
  let line ← peerLine p label
  if line.startsWith pre then pure line
  else failAssertA label

private def readMechanisms (p : Peer) (sid : String) : EA Unit := do
  let line ← expectPeerPrefixA p "MECHANISMS conn=1 "
    s!"{sid} peer MECHANISMS conn=1"
  let kvs := kvsAfter "MECHANISMS" line
  requireA (kv? kvs "conn" == some "1" &&
      kv? kvs "list" == some "MSSBCBS,PLAIN,ANONYMOUS,EXTERNAL")
    s!"{sid} peer mechanism list differs from the Service Bus list"

private def readSaslInit (p : Peer) (sid : String) (expected : ByteArray)
    (nearMisses : List (String × ByteArray)) : EA ByteArray := do
  let line ← expectPeerPrefixA p "SASL_INIT conn=1 "
    s!"{sid} peer SASL_INIT conn=1"
  let kvs := kvsAfter "SASL_INIT" line
  requireA (kv? kvs "conn" == some "1")
    s!"{sid} SASL_INIT conn differs from 1"
  requireA (kv? kvs "mechanism" == some "PLAIN")
    s!"{sid} peer SASL mechanism is not PLAIN"
  let respHex ← match kv? kvs "response" with
    | some tok => pure tok
    | none => failSetupA s!"{sid} malformed SASL_INIT report"
  let bytes ← match hexDecode respHex with
    | some b => pure b
    | none => failSetupA s!"{sid} malformed SASL_INIT response field"
  requireA (bytes == expected)
    s!"{sid} peer initial-response differs (got {bytes.size}, expected {expected.size})"
  for (label, nm) in nearMisses do
    requireA (bytes != nm)
      s!"{sid} peer initial-response equals near-miss {label}"
  pure bytes

private def readOpen (p : Peer) (sid : String) : EA Unit := do
  let line ← expectPeerPrefixA p "OPEN conn=1 " s!"{sid} peer OPEN conn=1"
  let report ← match parseOpenLine line with
    | some r => pure r
    | none => failSetupA s!"{sid} malformed OPEN report"
  requireA (report.conn == 1 &&
      report.container == strValueToken "amqp-leanin-client")
    s!"{sid} OPEN container-id differs from amqp-leanin-client"
  requireA (report.hostname == strValueToken openHostnameB8 &&
      report.hostname != "null" && report.hostname != "absent")
    s!"{sid} OPEN hostname differs from configured open hostname"

private def readSenderAttach (p : Peer) (sid : String) : EA Unit := do
  let line ← expectPeerPrefixA p "ATTACH conn=1 "
    s!"{sid} peer sender ATTACH conn=1"
  let attach ← match parseAttachLine line with
    | some a => pure a
    | none => failSetupA s!"{sid} malformed ATTACH report"
  requireA (attach.conn == 1 && attach.name == strValueToken "send" &&
      attach.role == "false")
    s!"{sid} sender-only attach is not the sender link send with sender role"
  requireA (attach.target == compositeToken "target" senderTargetB8)
    s!"{sid} sender attach target differs from configured entity"

private def readCreditSent (p : Peer) (sid : String) : EA Unit := do
  let line ← expectPeerPrefixA p "CREDIT_SENT conn=1 "
    s!"{sid} peer CREDIT_SENT conn=1"
  let kvs := kvsAfter "CREDIT_SENT" line
  match kv? kvs "handle", kv? kvs "link-credit" with
  | some h, some c =>
      match h.toNat?, c.toNat? with
      | some hn, some cn =>
          requireA (hn == 20 && cn == 8)
            s!"{sid} peer credit differs from handle 20 link-credit 8"
      | _, _ => failSetupA s!"{sid} malformed CREDIT_SENT report"
  | _, _ => failSetupA s!"{sid} malformed CREDIT_SENT report"

private def readConnect (p : Peer) (sid : String) : EA Unit :=
  expectPeerExactA p "CONNECT conn=1" s!"{sid} peer CONNECT conn=1"

private def readHandshake (p : Peer) (sid : String) (expected : ByteArray)
    (nearMisses : List (String × ByteArray)) : EA ByteArray := do
  readMechanisms p sid
  let bytes ← readSaslInit p sid expected nearMisses
  expectPeerExactA p "AUTH_ACCEPTED conn=1" s!"{sid} peer AUTH_ACCEPTED conn=1"
  readOpen p sid
  readSenderAttach p sid
  readCreditSent p sid
  readConnect p sid
  pure bytes

private def readOutboundChecked (p : Peer) (sid : String) : EA OutboundReport := do
  let line ← expectPeerPrefixA p "OUTBOUND conn=1 "
    s!"{sid} peer OUTBOUND conn=1"
  let out ← match parseOutboundLine line with
    | some o => pure o
    | none => failSetupA s!"{sid} malformed OUTBOUND report"
  requireA (out.conn == 1)
    s!"{sid} outbound conn {out.conn} differs from 1"
  requireA (out.tag == be32Tag out.id)
    s!"{sid} outbound tag differs from the big-endian encoding of delivery id {out.id}"
  requireA (out.format == 0)
    s!"{sid} outbound message format is {out.format}, expected 0"
  requireA (out.sections == 3)
    s!"{sid} outbound carries {out.sections} section(s), expected 3"
  requireA (out.sectionTypes == "properties,application-properties,data")
    s!"{sid} outbound section types differ from properties,application-properties,data"
  requireA (out.messageId == strValueToken pubMessageId)
    s!"{sid} outbound message-id token differs from the string token for the message-id operand"
  requireA (out.contentType == symValueToken "application/json")
    s!"{sid} outbound content-type token differs from the symbol application/json"
  requireA (out.contentType != strValueToken "application/json")
    s!"{sid} outbound content-type token equals the string near-miss"
  requireA (out.app == pubExpectedAppTokens)
    s!"{sid} outbound application-properties differ from the expected ordered pair list"
  requireA (out.app != pubNearMissAppUint)
    s!"{sid} outbound application-properties equal the uint near-miss"
  requireA (out.app != pubNearMissAppString)
    s!"{sid} outbound application-properties equal the string 42 near-miss"
  requireA (out.app != pubNearMissAppSwapped)
    s!"{sid} outbound application-properties equal the swapped near-miss"
  requireA (out.dataCount == 1)
    s!"{sid} outbound carries {out.dataCount} data section(s), expected 1"
  requireA (out.data == expectedBodyBytes)
    s!"{sid} outbound data body differs from the fixed 28-octet body list"
  requireA (out.data != nearMissBodyBytes)
    s!"{sid} outbound data body equals the single-octet e near-miss"
  pure out

private def readDispositionChecked (p : Peer) (sid : String)
    (out : OutboundReport) : EA Unit := do
  let line ← expectPeerPrefixA p "DISPOSITION_SENT conn=1 "
    s!"{sid} peer DISPOSITION_SENT conn=1"
  match parseDispSentLine line with
  | some (conn, role, first, last, settled, state) =>
      requireA (conn == 1 && role == "receiver" &&
          first == toString out.id && last == toString out.id &&
          settled == "true" && state == outcomeMarker "accepted")
        s!"{sid} accepted disposition differs from outbound delivery id {out.id} or accepted state"
  | none => failSetupA s!"{sid} malformed DISPOSITION_SENT report"

private def readClosed (p : Peer) (sid : String) : EA Unit := do
  let line ← peerLine p s!"{sid} peer CLOSED conn=1"
  requireA (line == "CLOSED conn=1")
    s!"{sid} connection emitted an unexpected frame before close (no receiver ATTACH and no client FLOW are allowed)"

/-! ## Client helpers -/

private def newClientClock : EA LeanIn.Runtime.Clock :=
  ioA (do
    let hc ← LeanIn.Runtime.HarnessClock.new
    pure (LeanIn.Runtime.HarnessClock.clock hc))

private def pubOptions (clock : LeanIn.Runtime.Clock)
    (creds : AmqpLeanIn.Auth.Credentials) : ContractOptions :=
  { clock := clock
    caFile := some trustedCa
    sasl := some (AmqpLeanIn.Auth.plainHandlerWith
      SpecAMQP.Client.Profile.ServiceBus.serviceBus creds)
    senderOnly := true
    openHostname := some openHostnameB8
    senderTarget := some senderTargetB8 }

private def connectClient (e : ContractExec) (port : Nat)
    (opts : ContractOptions) (label : String) : EA ContractClient := do
  let res ← capture
    (AmqpLeanIn.Client.connect e (LeanIn.Runtime.loopback port.toUInt16)
      "localhost" opts)
  match res with
  | .ok client => pure client
  | .error _ => failAssertA s!"{label} returned an error"

private def closeClient (client : ContractClient) (label : String) : EA Unit := do
  match ← capture (AmqpLeanIn.Client.close client) with
  | .ok _ => pure ()
  | .error _ => failAssertA s!"{label} returned an error"

/-! ## PUB2 and PUB3 — connection-string PLAIN loopback publish -/

private def scenarioPublishProgram (sid connStr : String) (withEntityPath : Bool)
    (e : ContractExec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  let nm := utf8List policyName
  let ky := utf8List policyKey
  let expected := derivedPlain policyName policyKey
  let decodedKey ← match base64Decode policyKey with
    | some d => pure d
    | none => failSetupA s!"{sid} base64 decode of the fixed key operand failed"
  let nearAuthz := bytesOfList (nm ++ [0] ++ nm ++ [0] ++ ky)
  let nearDecoded := bytesOfList ([0] ++ nm ++ [0] ++ decodedKey.data.toList)
  let nearSwap := bytesOfList ([0] ++ ky ++ [0] ++ nm)
  let nearName := bytesOfList ([0] ++ nm ++ [0])
  let baseNear : List (String × ByteArray) :=
    [ ("non-empty-authzid", nearAuthz),
      ("base64-decoded-key", nearDecoded),
      ("swapped-name-key", nearSwap),
      ("name-only", nearName) ]
  let epBytes := entityPathValue.toUTF8
  let epNearAppend :=
    bytesOfList ([0] ++ nm ++ [0] ++ ky ++ [0] ++ utf8List entityPathValue)
  let epNearKey := bytesOfList
    ([0] ++ nm ++ [0] ++ utf8List (policyKey ++ ";EntityPath=" ++ entityPathValue))
  let allNear : List (String × ByteArray) :=
    if withEntityPath then
      baseNear ++ [ ("entitypath-appended", epNearAppend),
                    ("entitypath-in-key", epNearKey) ]
    else baseNear
  requireA (pairwiseDistinct (expected :: allNear.map (fun pair => pair.2)))
    s!"{sid} expected and near-miss PLAIN sequences are not pairwise distinct"
  if withEntityPath then do
    requireA (containsBytes connStr.toUTF8 epBytes &&
        containsBytes epNearAppend epBytes && containsBytes epNearKey epBytes)
      s!"{sid} EntityPath byte detector affirmative control failed"
  else pure ()
  let creds ← match AmqpLeanIn.Auth.parseConnectionString connStr with
    | .ok creds => pure creds
    | .error _ =>
        failAssertA s!"{sid} parseConnectionString refused the fixed connection string"
  let response := AmqpLeanIn.Auth.plainResponse creds
  requireA (response == expected)
    s!"{sid} plainResponse differs (got {response.size}, expected {expected.size})"
  requireA (allNear.all (fun pair => response != pair.2))
    s!"{sid} plainResponse equals a near-miss PLAIN sequence"
  if withEntityPath then do
    requireA (!(containsBytes response epBytes))
      s!"{sid} plainResponse contains the EntityPath operand bytes"
    requireA (response != epNearAppend && response != epNearKey)
      s!"{sid} plainResponse equals an EntityPath near-miss sequence"
  else pure ()
  let clock ← newClientClock
  let opts := pubOptions clock creds
  let client ← connectClient e port opts s!"{sid} connect"
  let saslBytes ← readHandshake p sid expected allNear
  requireA (saslBytes == response)
    s!"{sid} peer initial-response differs from public plainResponse bytes"
  if withEntityPath then do
    requireA (!(containsBytes saslBytes epBytes))
      s!"{sid} peer SASL response contains the EntityPath operand bytes"
  else pure ()
  let message := AmqpLeanIn.Publish.buildMessage publishMessage
  let sendRes ← capture (AmqpLeanIn.Client.sendOutcome client message)
  let out ← readOutboundChecked p sid
  if withEntityPath then do
    let epTok := entityPathValue
    let epHex := toHex epBytes
    let tokens := out.messageId :: out.contentType ::
      (out.app.map (fun pair => pair.1) ++
        out.app.map (fun pair => pair.2) ++
        ["section-types:" ++ out.sectionTypes, toHex out.tag])
    requireA (tokens.all (fun tok =>
        !containsSub tok epTok && !containsSub tok epHex))
      s!"{sid} outbound token contains the EntityPath operand"
    requireA (!containsBytes out.data epBytes &&
        !containsSub (toHex out.data) epHex)
      s!"{sid} outbound data contains the EntityPath operand bytes"
  else pure ()
  readDispositionChecked p sid out
  match sendRes with
  | .ok .sent => pure ()
  | .ok _ => failAssertA s!"{sid} sendOutcome did not resolve .sent"
  | .error _ => failAssertA s!"{sid} sendOutcome returned an error"
  closeClient client s!"{sid} close"
  readClosed p sid

/-! ## PUB4 — typed refusal before any byte, with valid-control affirmative detector -/

private def pub4Rows :
    List (String × String × String × AmqpLeanIn.Auth.ConnectionStringError × String) :=
  [ ("R1",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKey=B8-SYNTHETIC-KEY",
     "B8-SYNTHETIC-KEY",
     .missingSharedAccessKeyName, "missingSharedAccessKeyName"),
    ("R2",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=;SharedAccessKey=B8-SYNTHETIC-KEY",
     "B8-SYNTHETIC-KEY",
     .emptySharedAccessKeyName, "emptySharedAccessKeyName"),
    ("R3",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY",
     "B8-POLICY",
     .missingSharedAccessKey, "missingSharedAccessKey"),
    ("R4",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=",
     "B8-POLICY",
     .emptySharedAccessKey, "emptySharedAccessKey"),
    ("R5",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY;SharedAccessSignature=B8-TOKEN",
     "B8-TOKEN",
     .unsupportedField, "unsupportedField"),
    ("R6",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY;malformed",
     "B8-SYNTHETIC-KEY",
     .malformedSegment, "malformedSegment"),
    ("R7",
     "SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY",
     "B8-POLICY",
     .missingEndpoint, "missingEndpoint"),
    ("R8",
     "Endpoint=sb://other.example.com/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SYNTHETIC-KEY",
     "other.example.com",
     .invalidEndpoint, "invalidEndpoint"),
    ("R9",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKeyName=B8-POLICY-DUP;SharedAccessKey=B8-SYNTHETIC-KEY",
     "B8-POLICY-DUP",
     .duplicateField, "duplicateField") ]

private def allConnectionStringErrors :
    List (String × AmqpLeanIn.Auth.ConnectionStringError) :=
  [ ("malformedSegment", .malformedSegment),
    ("duplicateField", .duplicateField),
    ("unsupportedField", .unsupportedField),
    ("missingEndpoint", .missingEndpoint),
    ("invalidEndpoint", .invalidEndpoint),
    ("missingSharedAccessKeyName", .missingSharedAccessKeyName),
    ("emptySharedAccessKeyName", .emptySharedAccessKeyName),
    ("missingSharedAccessKey", .missingSharedAccessKey),
    ("emptySharedAccessKey", .emptySharedAccessKey) ]

private def scenarioPUB4Program (e : ContractExec) (p : Peer) : EA Unit := do
  let port ← peerPort p
  for (rowId, operand, marker, expected, ctorLabel) in pub4Rows do
    requireA (containsSub operand marker)
      s!"{rowId} affirmative detector control failed on the raw row operand"
    match AmqpLeanIn.Auth.parseConnectionString operand with
    | .ok _ =>
        failAssertA
          s!"{rowId} parseConnectionString returned ok, expected error {ctorLabel}"
    | .error err =>
        requireA (err == expected)
          s!"{rowId} parseConnectionString error differs from expected constructor {ctorLabel}"
        for (otherLabel, otherCtor) in allConnectionStringErrors do
          if otherLabel != ctorLabel then
            requireA (err != otherCtor)
              s!"{rowId} parsed error compares equal to unexpected constructor {otherLabel}"
          else pure ()
        requireA (toString err == ctorLabel)
          s!"{rowId} error ToString differs from fixed constructor label {ctorLabel}"
        let reprStr := toString (repr err)
        requireA (containsSub reprStr ctorLabel)
          s!"{rowId} error Repr lacks constructor label {ctorLabel}"
        let lastComponent := (reprStr.splitOn ".").reverse.headD ""
        requireA (lastComponent == ctorLabel)
          s!"{rowId} error Repr ends in an unexpected constructor label"
        requireA (!containsSub reprStr marker)
          s!"{rowId} error Repr contains the row operand marker"
        requireA (!containsSub (toString err) marker)
          s!"{rowId} error ToString contains the row operand marker"
    pSendLine p "PROBE"
    let statsLine ← peerLine p s!"{rowId} STATS"
    match parseStatsLine statsLine with
    | some (attempts, conns, bytes) =>
        requireA (attempts == 0 && conns == 0 && bytes == 0)
          s!"{rowId} peer counters are not zero (attempts={attempts} conns={conns} bytes={bytes})"
    | none => failSetupA s!"{rowId} malformed STATS report"
  let expectedPlain := derivedPlain policyName policyKey
  let creds ← match AmqpLeanIn.Auth.parseConnectionString connStrPub2 with
    | .ok creds => pure creds
    | .error _ => failAssertA "PUB4 valid control parseConnectionString refused"
  let response := AmqpLeanIn.Auth.plainResponse creds
  requireA (response == expectedPlain)
    s!"PUB4 valid control plainResponse differs (got {response.size}, expected {expectedPlain.size})"
  let clock ← newClientClock
  let opts := pubOptions clock creds
  let client ← connectClient e port opts "PUB4 valid control connect"
  let _ ← readHandshake p "PUB4 valid control" expectedPlain []
  let message := AmqpLeanIn.Publish.buildMessage publishMessage
  let sendRes ← capture (AmqpLeanIn.Client.sendOutcome client message)
  let out ← readOutboundChecked p "PUB4 valid control"
  readDispositionChecked p "PUB4 valid control" out
  match sendRes with
  | .ok .sent => pure ()
  | .ok _ => failAssertA "PUB4 valid control sendOutcome did not resolve .sent"
  | .error _ => failAssertA "PUB4 valid control sendOutcome returned an error"
  closeClient client "PUB4 valid control close"
  readClosed p "PUB4 valid control"
  pSendLine p "PROBE"
  let statsLine ← peerLine p "PUB4 valid control STATS"
  match parseStatsLine statsLine with
  | some (attempts, conns, bytes) =>
      requireA (attempts == 1 && conns == 1 && bytes > 0)
        s!"PUB4 valid control peer counters are attempts={attempts} conns={conns} bytes={bytes}, expected 1, 1, and >0"
  | none => failSetupA "PUB4 valid control malformed STATS report"

/-! ## PUB5 — redaction of key and full connection string with affirmative control -/

private def sentinelKey : String := "B8-SENTINEL-KEY-7E4A"

private def fullConnStr : String :=
  "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SENTINEL-KEY-7E4A"

private def keyHexLower : String := toHexWith false sentinelKey.toUTF8
private def keyHexUpper : String := toHexWith true sentinelKey.toUTF8
private def connHexLower : String := toHexWith false fullConnStr.toUTF8
private def connHexUpper : String := toHexWith true fullConnStr.toUTF8

private def hitSecret (text : String) : Bool :=
  containsSub text sentinelKey ||
    containsSub text fullConnStr ||
    containsSub text keyHexLower ||
    containsSub text keyHexUpper ||
    containsSub text connHexLower ||
    containsSub text connHexUpper

private def pub5Rows :
    List (String × String × AmqpLeanIn.Auth.ConnectionStringError × String) :=
  [ ("N1",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKey=B8-SENTINEL-KEY-7E4A;SharedAccessSignature=B8-SENTINEL-KEY-7E4A",
     .unsupportedField, "unsupportedField"),
    ("N2",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKey=B8-SENTINEL-KEY-7E4A",
     .missingSharedAccessKeyName, "missingSharedAccessKeyName"),
    ("N3",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=;SharedAccessKey=B8-SENTINEL-KEY-7E4A",
     .emptySharedAccessKeyName, "emptySharedAccessKeyName"),
    ("N4",
     "Endpoint=sb://b8-synthetic.servicebus.windows.net/;SharedAccessKeyName=B8-POLICY;SharedAccessKeyName=B8-SENTINEL-KEY-7E4A;SharedAccessKey=B8-SENTINEL-KEY-7E4A",
     .duplicateField, "duplicateField") ]

private def pub5FailureLabels : List String :=
  [ "PUB5 secret detector affirmative control failed",
    "PUB5 hex-form detector affirmative control failed",
    "PUB5 driver failure-label control contains the secret",
    "PUB5 parseConnectionString refused the sentinel connection string",
    "PUB5 credentials representation differs from the redacted rendering",
    "PUB5 credentials representation contains the secret",
    "PUB5 parse result representation contains the secret",
    "PUB5 plainResponse differs from expected PLAIN bytes",
    "PUB5 plainResponse lacks the sentinel key bytes",
    "PUB5 plainResponse equals near-miss without sentinel key" ] ++
    (pub5Rows.flatMap fun (rowId, _, _, ctorLabel) =>
      [ s!"{rowId} affirmative detector control failed on the row operand",
        s!"{rowId} parseConnectionString returned ok for a negative row",
        s!"{rowId} error differs from expected constructor {ctorLabel}",
        s!"{rowId} error ToString differs from fixed constructor label {ctorLabel}",
        s!"{rowId} error Repr lacks constructor label {ctorLabel}",
        s!"{rowId} error Repr contains the row operand marker",
        s!"{rowId} error rendering contains the secret" ] ++
        ((allConnectionStringErrors.filter
          fun (otherLabel, _) => otherLabel != ctorLabel).map
          fun (otherLabel, _) =>
            s!"{rowId} error differs from expected constructor (matches {otherLabel})"))

private def scenarioPUB5 : IO Unit := do
  require (hitSecret sentinelKey) "PUB5 secret detector affirmative control failed"
  require (hitSecret fullConnStr) "PUB5 secret detector affirmative control failed"
  require (hitSecret (fullConnStr ++ " " ++ sentinelKey))
    "PUB5 secret detector affirmative control failed"
  require (hitSecret (toString (repr (fullConnStr, sentinelKey))))
    "PUB5 secret detector affirmative control failed"
  require (hitSecret keyHexLower && hitSecret keyHexUpper &&
      hitSecret connHexLower && hitSecret connHexUpper)
    "PUB5 hex-form detector affirmative control failed"
  require (pub5FailureLabels.all (fun label => !hitSecret label))
    "PUB5 driver failure-label control contains the secret"
  let fullResult := AmqpLeanIn.Auth.parseConnectionString fullConnStr
  let creds ← match fullResult with
    | .ok creds => pure creds
    | .error _ =>
        failAssert "PUB5 parseConnectionString refused the sentinel connection string"
  let credsRepr := toString (repr creds)
  require (credsRepr == "AmqpLeanIn.Auth.Credentials <redacted>")
    "PUB5 credentials representation differs from the redacted rendering"
  require (!hitSecret credsRepr && !hitSecret (toString (repr creds)))
    "PUB5 credentials representation contains the secret"
  require (!hitSecret (toString (repr (some creds))))
    "PUB5 credentials representation contains the secret"
  require (!hitSecret (toString (repr fullResult)))
    "PUB5 parse result representation contains the secret"
  for (rowId, operand, expected, ctorLabel) in pub5Rows do
    require (hitSecret operand)
      s!"{rowId} affirmative detector control failed on the row operand"
    match AmqpLeanIn.Auth.parseConnectionString operand with
    | .ok _ =>
        failAssert s!"{rowId} parseConnectionString returned ok for a negative row"
    | .error err =>
        require (err == expected)
          s!"{rowId} error differs from expected constructor {ctorLabel}"
        for (otherLabel, otherCtor) in allConnectionStringErrors do
          if otherLabel != ctorLabel then
            require (err != otherCtor)
              s!"{rowId} error differs from expected constructor (matches {otherLabel})"
          else pure ()
        require (toString err == ctorLabel)
          s!"{rowId} error ToString differs from fixed constructor label {ctorLabel}"
        let reprStr := toString (repr err)
        require (containsSub reprStr ctorLabel)
          s!"{rowId} error Repr lacks constructor label {ctorLabel}"
        require (!containsSub reprStr sentinelKey)
          s!"{rowId} error Repr contains the row operand marker"
        let errorResult : Except AmqpLeanIn.Auth.ConnectionStringError
            AmqpLeanIn.Auth.Credentials := .error err
        require (!hitSecret reprStr && !hitSecret (toString err))
          s!"{rowId} error rendering contains the secret"
        require (!hitSecret (toString (repr err)) &&
            !hitSecret (toString (repr errorResult)))
          s!"{rowId} error rendering contains the secret"
  let expectedPlain := derivedPlain "B8-POLICY" sentinelKey
  let response := AmqpLeanIn.Auth.plainResponse creds
  require (response == expectedPlain)
    "PUB5 plainResponse differs from expected PLAIN bytes"
  require (containsBytes response sentinelKey.toUTF8)
    "PUB5 plainResponse lacks the sentinel key bytes"
  let nearMiss := bytesOfList ([0] ++ utf8List "B8-POLICY" ++ [0])
  require (response != nearMiss)
    "PUB5 plainResponse equals near-miss without sentinel key"

/-! ## Executor program driver and scenario wrappers -/

private def mkCtx (e : ContractExec) (tok : LeanIn.Task.Cancel) :
    LeanIn.Task.Ctx :=
  LeanIn.Task.Ctx.at tok
    (fun _ it => LeanIn.Runtime.sharedPush e it)
    (LeanIn.Runtime.sharedPush e)
    (fun n it =>
      LeanIn.Sched.Executor.tryPushPinnedRaw e n
        (LeanIn.Task.Item.sendable it).val)
    (LeanIn.Sched.Executor.ownerToken e)
    ({} : LeanIn.Task.Local)
    0
    none
    (some (LeanIn.Sched.Executor.ownerStop e
      (LeanIn.Sched.Executor.workerId e 0)))
    (LeanIn.Runtime.ownerIdentities e)

private def awaitJoin {α : Type} (cell : LeanIn.Task.Join α) :
    LeanIn.Task.Async α :=
  ⟨fun k ctx => LeanIn.Task.Join.onReady cell ctx k⟩

private def runProgramOn (e : ContractExec) (prog : EA Unit) :
    IO (Except IO.Error Unit) := do
  let tok ← LeanIn.Task.Cancel.new
  let resultCell ← Std.Mutex.new (none : Option (Except IO.Error Unit))
  let caller : LeanIn.Task.Async Unit := do
    let ctx := mkCtx e tok
    let cell ← LeanIn.Task.Join.new (α := Except IO.Error Unit)
    prog.step (fun r _ => do
      let _ ← LeanIn.Task.Join.resolveFirst? cell
        (LeanIn.Runtime.sharedPush e) r
      pure ()) ctx
    let r ← awaitJoin cell
    LeanIn.Task.Async.ofIO do
      resultCell.atomically do
        set (some r)
    LeanIn.Task.Async.ofIO (LeanIn.Sched.Executor.stop e)
    pure ()
  LeanIn.Runtime.runFresh e caller
  let r ← resultCell.atomically do pure (← get)
  pure (r.getD (.error (IO.userError "owner program produced no result")))

private def runPeerScenario
    (scenario : ContractExec → Peer → EA Unit) : IO Unit :=
  withPeerMode "pub" fun peer => do
    let e ← LeanIn.Sched.Executor.new LeanIn.Task.Item 256 1
    match ← runProgramOn e (scenario e peer) with
    | .ok () => pure ()
    | .error err => throw err

private def scenarioPUB2 : IO Unit :=
  runPeerScenario (scenarioPublishProgram "PUB2" connStrPub2 false)

private def scenarioPUB3 : IO Unit :=
  runPeerScenario (scenarioPublishProgram "PUB3" connStrPub3 true)

private def scenarioPUB4 : IO Unit :=
  runPeerScenario scenarioPUB4Program

end PublishContract

open PublishContract

public def main (args : List String) : IO UInt32 := do
  let id := match args with
    | [id] => id
    | _ => ""
  let runOne (id : String) : IO Unit :=
    match id with
    | "PUB1" => scenarioPUB1
    | "PUB2" => scenarioPUB2
    | "PUB3" => scenarioPUB3
    | "PUB4" => scenarioPUB4
    | "PUB5" => scenarioPUB5
    | _ => throw (IO.userError s!"SETUP: unknown scenario '{id}'")
  let status ←
    try
      if id.isEmpty then
        throw (IO.userError "SETUP: usage: amqp-leanin-publish-contract PUB1|PUB2|PUB3|PUB4|PUB5")
      runOne id
      IO.println s!"{id}: pass"
      pure (0 : UInt32)
    catch e =>
      let msg := toString e
      let rendered :=
        if msg.startsWith "ASSERT:" || msg.startsWith "SETUP:" then msg
        else "SETUP: " ++ msg
      IO.eprintln s!"{id}: {rendered}"
      if rendered.startsWith "ASSERT:" then pure (1 : UInt32)
      else pure (2 : UInt32)
  try LeanIn.Runtime.Io.stop catch _ => pure ()
  pure status
