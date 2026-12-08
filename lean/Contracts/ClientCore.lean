import Client.State
import Spec.Connection
import Spec.Frame

namespace SpecAMQP.Contracts

open SpecAMQP.Client.State
open SpecAMQP.Spec.Connection

structure ClientEngineStepResult (Notification : Type) where
  accepted : Bool
  state : ClientState
  effects : List (Effect Notification)

def ClientCoreWireBytes {Notification : Type}
    (effects : List (Effect Notification)) : Array UInt8 :=
  effects.foldl
    (fun accumulated effect =>
      match effect with
      | .octets bytes => accumulated ++ bytes
      | .notification _ => accumulated
      | .closeChannel => accumulated)
    #[]

def ClientCoreOutcomeBytes (writes : List (Array UInt8)) : Array UInt8 :=
  writes.foldl (fun accumulated bytes => accumulated ++ bytes) #[]

def ClientCoreSubmissionWellFormed :
    Submission → Prop
  | .header _ => True
  | .frame channel bytes body =>
      ∃ frame,
        SpecAMQP.Spec.Frame.readFrame bytes = .ok (frame, bytes.size) ∧
        frame.channel = channel ∧
        frame.body = body
  | .arriving _ => False

def ClientCoreTrace {Notification : Type} :
    ClientState → List Submission →
      List (ClientEngineStepResult Notification) → Prop
  | _, [], [] => True
  | endpoint, submission :: submissions, result :: results =>
      (ClientCoreSubmissionWellFormed submission →
        match SpecAMQP.Spec.Connection.step endpoint true submission with
        | .error _ =>
            result.accepted = false ∧
            result.state = endpoint ∧
            result.effects = [] ∧
            ClientCoreTrace endpoint submissions results
        | .ok outcome =>
            result.accepted = true ∧
            result.state = outcome.endpoint ∧
            ClientCoreWireBytes result.effects =
              ClientCoreOutcomeBytes outcome.wrote ∧
            ClientCoreTrace outcome.endpoint submissions results) ∧
      (¬ ClientCoreSubmissionWellFormed submission →
        result.accepted = false ∧
        result.state = endpoint ∧
        result.effects = [] ∧
        ClientCoreTrace endpoint submissions results)
  | _, [], _ :: _ => False
  | _, _ :: _, [] => False

def ClientCoreInterface {Notification : Type}
    (engine : ClientState → List Submission →
      List (ClientEngineStepResult Notification)) : Prop :=
  ∀ endpoint submissions,
    ClientCoreTrace endpoint submissions
      (engine endpoint submissions)

end SpecAMQP.Contracts
