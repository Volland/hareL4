import Harel.Tape.Basic

/-!
# Replay under the Tape datamodel

A recorded run is replayed one macrostep at a time: each step starts with that step's tape in the
store, runs the traced interpreter, and must leave a store with no fault and no unread entry.
A latched fault, an unread entry or running out of fuel is a `ReplayError`, never an SCXML event.
-/

namespace Harel.Tape

open Harel.Core Harel.Core.Interp

variable {lang : String}

/-- Why a replayed step failed. -/
inductive ReplayError where
  /-- The step's requests and the tape disagree. -/
  | fault (f : Fault)
  /-- The step finished with entries left; `next` is the first. -/
  | unread (pos : Nat) (next : Req)
  /-- Stabilisation needed more than the fuel. -/
  | outOfFuel
deriving BEq, Repr

/-- The tape store of a Tape snapshot. -/
def tapeOf {n : Nat} (s : Snapshot (Tape lang) n) : Store := s.store

/-- A snapshot with a fresh tape. -/
def withTape {n : Nat} (s : Snapshot (Tape lang) n) (t : List Entry) : Snapshot (Tape lang) n :=
  { s with store := ({ (tapeOf s) with tape := t, pos := 0 } : Store) }

/-- A replayed step: the snapshot after it, its effects and its microsteps. -/
structure Replayed (lang : String) (n : Nat) where
  snap : Snapshot (Tape lang) n
  effects : List (Effect TVal)
  micro : List (MicroRec n)

/-- Check the store a step left: no fault and no unread entry. -/
def finished {n : Nat} : TResult (Tape lang) n → Except ReplayError (Replayed lang n)
  | .outOfFuel => .error .outOfFuel
  | .ok s effs rs =>
    let st := tapeOf s
    match st.fault, st.tape with
    | some f, _ => .error (.fault f)
    | none, e :: _ => .error (.unread st.pos e.req)
    | none, [] => .ok ⟨s, effs, rs⟩

/-- Start a session, answering its datamodel requests from `t`. -/
def replayStart (fuel : Nat) (v : Variant) (c : WFChart (Tape lang)) (sessionid : String)
    (t : List Entry) : Except ReplayError (Replayed lang c.n) :=
  finished (startT fuel v c (({ tape := t } : Store) : (Tape lang).Store) sessionid)

/-- One macrostep on external event `e`, answering its datamodel requests from `t`. -/
def replayStep (fuel : Nat) (v : Variant) (c : WFChart (Tape lang)) (s : Snapshot (Tape lang) c.n)
    (e : Event TVal) (t : List Entry) : Except ReplayError (Replayed lang c.n) :=
  finished (macrostepT fuel v c (withTape s t) e)

/-- Check the store a budgeted step left; the flag says the budget ran out. -/
def finishedB {n : Nat} : BResult (Tape lang) n → Except ReplayError (Replayed lang n × Bool)
  | .outOfFuel => .error .outOfFuel
  | .ok s effs rs => (·, false) <$> finished (.ok s effs rs)
  | .exhausted s effs rs => (·, true) <$> finished (.ok s effs rs)

/-- Start a session under the microstep budget `budget`, answering its requests from `t`. -/
def replayStartB (fuel budget : Nat) (v : Variant) (c : WFChart (Tape lang)) (sessionid : String)
    (t : List Entry) : Except ReplayError (Replayed lang c.n × Bool) :=
  finishedB (startB fuel budget v c (({ tape := t } : Store) : (Tape lang).Store) sessionid)

/-- One macrostep under the microstep budget `budget`, answering its requests from `t`. -/
def replayStepB (fuel budget : Nat) (v : Variant) (c : WFChart (Tape lang))
    (s : Snapshot (Tape lang) c.n) (e : Event TVal) (t : List Entry) :
    Except ReplayError (Replayed lang c.n × Bool) :=
  finishedB (macrostepB fuel budget v c (withTape s t) e)

/-- Cancel the session, answering the requests of its `onexit` and `donedata` from `t`. -/
def replayCancel (c : WFChart (Tape lang)) (s : Snapshot (Tape lang) c.n) (t : List Entry) :
    Except ReplayError (Replayed lang c.n) :=
  let r := cancel c (withTape s t)
  finished (.ok r.1 r.2 [])

/-- A step under the Tape datamodel is a function of the snapshot (whose store holds the tape)
and the event: the specification relates them to one result. -/
-- @tg: implements:: [[openspec:datamodel#Tape Replay Determinism]]
theorem step_deterministic (v : Variant) (c : WFChart (Tape lang)) (s : Snapshot (Tape lang) c.n)
    (e : Event TVal) (s₁ s₂ : Snapshot (Tape lang) c.n) (f₁ f₂ : List (Effect TVal))
    (h₁ : Spec.Macrostep v c s e s₁ f₁) (h₂ : Spec.Macrostep v c s e s₂ f₂) :
    s₁ = s₂ ∧ f₁ = f₂ :=
  Spec.macrostep_deterministic v c s e s₁ s₂ f₁ f₂ h₁ h₂

/-- Replay is a function of the snapshot, the event and the tape. -/
theorem replayStep_deterministic (fuel : Nat) (v : Variant) (c : WFChart (Tape lang))
    (s₁ s₂ : Snapshot (Tape lang) c.n) (e₁ e₂ : Event TVal) (t₁ t₂ : List Entry)
    (hs : s₁ = s₂) (he : e₁ = e₂) (ht : t₁ = t₂) :
    replayStep fuel v c s₁ e₁ t₁ = replayStep fuel v c s₂ e₂ t₂ := by
  subst hs he ht; rfl

end Harel.Tape
