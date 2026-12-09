import Harel.Core.Step

/-!
# The traced interpreter

`startT` and `macrostepT` run like `start` and `macrostep` and also record each microstep: the
event it consumed (`none` when eventless) and the transitions it took, in selection order. A
microstep is recorded when it takes transitions, or when it consumes an event that enables none;
an eventless selection that enables nothing is not recorded. The projection theorems show the
traced interpreter computes exactly what the plain one does.
-/

namespace Harel.Core

variable {D : Datamodel}

/-- One recorded microstep: the event it consumed, and the transitions it took. -/
structure MicroRec (n : Nat) where
  event : Option String
  transitions : List (TId n)
deriving DecidableEq, Repr

namespace Interp

/-- `microstep`, also returning the transitions it took. -/
def microstepT (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String) :
    List (TId c.n) × Bool × Mach D c.n :=
  let (cands, S, m₁) := select v c m ev
  if cands.any S then (cands.filter S, true, apply v c m₁ cands S) else ([], false, m₁)

theorem microstepT_snd (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String) :
    (microstepT v c m ev).2 = microstep v c m ev := by
  simp only [microstepT, microstep]
  split <;> rfl

/-- `settle`, also recording its microsteps. -/
def settleT (v : Variant) (c : WFChart D) :
    Nat → Mach D c.n → Option (Mach D c.n × List (MicroRec c.n))
  | fuel, m =>
    match m.snap.status with
    | .halted => some (finish c (runInstrs c m (haltInstrs c m.snap)) m.snap.config, [])
    | .done _ => some (m, [])
    | .running =>
      match microstepT v c m none with
      | (ts, true, m₁) => match fuel with
        | 0 => none
        | f + 1 => (settleT v c f m₁).map fun r => (r.1, ⟨none, ts⟩ :: r.2)
      | (_, false, m₁) =>
        match m₁.snap.internal with
        | e :: _ => match fuel with
          | 0 => none
          | f + 1 =>
            let r := microstepT v c (m₁.pop.bind e) (some e.name)
            (settleT v c f r.2.2).map fun r' => (r'.1, ⟨some e.name, r.1⟩ :: r'.2)
        | [] =>
          let m₂ := runInstrs c m₁ (invokeInstrs c m₁.snap)
          match m₂.snap.internal with
          | [] => some (m₂.clearInvoke, [])
          | _ :: _ => match fuel with
            | 0 => none
            | f + 1 => settleT v c f m₂.clearInvoke

theorem settleT_fst (v : Variant) (c : WFChart D) (fuel : Nat) (m : Mach D c.n) :
    (settleT v c fuel m).map Prod.fst = settle v c fuel m := by
  induction fuel generalizing m with
  | zero =>
    unfold settleT settle
    simp only [← microstepT_snd]
    cases hs : m.snap.status <;> simp only
    case halted => rfl
    case done => rfl
    rcases h : microstepT v c m none with ⟨ts, b, m₁⟩
    cases b <;> simp only
    · cases m₁.snap.internal
      · cases (runInstrs c m₁ (invokeInstrs c m₁.snap)).snap.internal <;> rfl
      · rfl
    · rfl
  | succ f ih =>
    unfold settleT settle
    simp only [← microstepT_snd]
    cases hs : m.snap.status <;> simp only
    case halted => rfl
    case done => rfl
    rcases h : microstepT v c m none with ⟨ts, b, m₁⟩
    cases b <;> simp only
    · cases m₁.snap.internal <;> simp only
      · cases (runInstrs c m₁ (invokeInstrs c m₁.snap)).snap.internal <;> simp only
        · rfl
        · exact ih _
      · rw [← ih, Option.map_map]; rfl
    · rw [← ih, Option.map_map]; rfl

/-- The traced result of `startT` or `macrostepT`. -/
inductive TResult (D : Datamodel) (n : Nat) where
  | ok (s : Snapshot D n) (effs : List (Effect D.Val)) (micro : List (MicroRec n))
  | outOfFuel

/-- Forget the trace. -/
def TResult.plain {n : Nat} : TResult D n → Result D n
  | .ok s effs _ => .ok s effs
  | .outOfFuel => .outOfFuel

/-- `start` from the datamodel store `init` in session `sessionid`, also recording its
microsteps. `start` is the case `init = D.init`, `sessionid = ""`; a datamodel whose store holds
outside input (the Tape) starts from another store, and the system layer names the session. -/
def startT (fuel : Nat) (v : Variant) (c : WFChart D) (init : D.Store) (sessionid : String)
    (peers : Option (List String) := none) : TResult D c.n :=
  let m₁ := runInstrs c ⟨Snapshot.fresh c init sessionid peers, []⟩ (startInstrs c)
  let m₂ := runInstrs c m₁ (startEntryInstrs v c m₁)
  let m₃ := startPost c m₁ m₂
  match settleT v c fuel m₃ with
  | some (m, rs) => .ok m.snap m.effs rs
  | none => .outOfFuel

/-- `macrostep`, also recording its microsteps; the first is the external event's. -/
def macrostepT (fuel : Nat) (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (e : Event D.Val) : TResult D c.n :=
  match s.status with
  | .running =>
    match fuel with
    | 0 => .outOfFuel
    | f + 1 =>
      let m₁ := runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e)
      let r := microstepT v c m₁ (some e.name)
      match settleT v c f r.2.2 with
      | some (m, rs) => .ok m.snap m.effs (⟨some e.name, r.1⟩ :: rs)
      | none => .outOfFuel
  | _ => .ok s [] []

/-- The traced start from a store computes what `startFrom` does. -/
-- @tg: implements:: [[openspec:step-semantics#Traced Interpreter]]
theorem startT_plain_from (fuel : Nat) (v : Variant) (c : WFChart D) (init : D.Store)
    (sid : String) (peers : Option (List String)) :
    (startT fuel v c init sid peers).plain = startFrom fuel v c (Snapshot.fresh c init sid peers) := by
  simp only [startT, startFrom]
  rw [← settleT_fst]
  generalize settleT v c fuel _ = o
  rcases o with _ | ⟨m, rs⟩ <;> rfl

/-- The traced start computes what `start` does. -/
-- @tg: implements:: [[openspec:step-semantics#Traced Interpreter]]
theorem startT_plain (fuel : Nat) (v : Variant) (c : WFChart D) :
    (startT fuel v c D.init "").plain = start fuel v c :=
  startT_plain_from fuel v c D.init "" none

/-- The traced macrostep computes what `macrostep` does. -/
-- @tg: implements:: [[openspec:step-semantics#Traced Interpreter]]
theorem macrostepT_plain (fuel : Nat) (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (e : Event D.Val) : (macrostepT fuel v c s e).plain = macrostep fuel v c s e := by
  simp only [macrostepT, macrostep]
  cases s.status with
  | running =>
    cases fuel with
    | zero => rfl
    | succ f =>
      simp only
      rw [← microstepT_snd, ← settleT_fst]
      generalize settleT v c f _ = o
      rcases o with _ | ⟨m, rs⟩ <;> rfl
  | halted => rfl
  | done _ => rfl

end Interp

end Harel.Core
