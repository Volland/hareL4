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

/-! ## The budgeted traced interpreter

vertep's step runs under a microstep budget and, when it runs out, returns the macrostep so far.
`settleB` follows `settleT` and also counts down the budget `b`: an eventless microstep that
takes transitions, and every internal event, is charged after its selection; with nothing left it
stops there, keeping what the selection's guards did but taking no transition and recording
nothing. Fuel still bounds the recursion. -/

/-- `settleT` under the remaining budget `b`; the flag says the budget ran out. -/
def settleB (v : Variant) (c : WFChart D) :
    Nat → Nat → Mach D c.n → Option (Mach D c.n × List (MicroRec c.n) × Bool)
  | fuel, b, m =>
    match m.snap.status with
    | .halted => some (finish c (runInstrs c m (haltInstrs c m.snap)) m.snap.config, [], false)
    | .done _ => some (m, [], false)
    | .running =>
      match microstepT v c m none with
      | (ts, true, m₁) => match b with
        | 0 => some ((select v c m none).2.2, [], true)
        | b + 1 => match fuel with
          | 0 => none
          | f + 1 => (settleB v c f b m₁).map fun r => (r.1, ⟨none, ts⟩ :: r.2.1, r.2.2)
      | (_, false, m₁) =>
        match m₁.snap.internal with
        | e :: _ => match fuel with
          | 0 => none
          | f + 1 => match b with
            | 0 => some ((select v c (m₁.pop.bind e) (some e.name)).2.2, [], true)
            | b + 1 =>
              let r := microstepT v c (m₁.pop.bind e) (some e.name)
              (settleB v c f b r.2.2).map fun r' => (r'.1, ⟨some e.name, r.1⟩ :: r'.2.1, r'.2.2)
        | [] =>
          let m₂ := runInstrs c m₁ (invokeInstrs c m₁.snap)
          match m₂.snap.internal with
          | [] => some (m₂.clearInvoke, [], false)
          | _ :: _ => match fuel with
            | 0 => none
            | f + 1 => settleB v c f b m₂.clearInvoke

/-- A budgeted run: finished, stopped by the budget (with the macrostep so far), or out of fuel. -/
inductive BResult (D : Datamodel) (n : Nat) where
  | ok (s : Snapshot D n) (effs : List (Effect D.Val)) (micro : List (MicroRec n))
  | exhausted (s : Snapshot D n) (effs : List (Effect D.Val)) (micro : List (MicroRec n))
  | outOfFuel

/-- The result of a budgeted settle, after the records `pre`. -/
def BResult.ofSettle {n : Nat} (pre : List (MicroRec n)) :
    Option (Mach D n × List (MicroRec n) × Bool) → BResult D n
  | some (m, rs, false) => .ok m.snap m.effs (pre ++ rs)
  | some (m, rs, true) => .exhausted m.snap m.effs (pre ++ rs)
  | none => .outOfFuel

/-- `startT` under the microstep budget `B`; entering the initial configuration is not charged. -/
def startB (fuel B : Nat) (v : Variant) (c : WFChart D) (init : D.Store) (sessionid : String)
    (peers : Option (List String) := none) : BResult D c.n :=
  let m₁ := runInstrs c ⟨Snapshot.fresh c init sessionid peers, []⟩ (startInstrs c)
  let m₂ := runInstrs c m₁ (startEntryInstrs v c m₁)
  let m₃ := startPost c m₁ m₂
  .ofSettle [] (settleB v c fuel B m₃)

/-- `macrostepT` under the microstep budget `B`. The external event is charged when it takes
transitions; one that enables none is recorded free of charge. -/
-- @tg: implements:: [[openspec:step-semantics#Budgeted Macrostep]]
def macrostepB (fuel B : Nat) (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (e : Event D.Val) : BResult D c.n :=
  match s.status with
  | .running =>
    match fuel with
    | 0 => .outOfFuel
    | f + 1 =>
      let m₁ := runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e)
      let r := microstepT v c m₁ (some e.name)
      match r.2.1, B with
      | true, 0 => let m := (select v c m₁ (some e.name)).2.2; .exhausted m.snap m.effs []
      | true, b + 1 => .ofSettle [⟨some e.name, r.1⟩] (settleB v c f b r.2.2)
      | false, b => .ofSettle [⟨some e.name, r.1⟩] (settleB v c f b r.2.2)
  | _ => .ok s [] []

/-- The charges of a macrostep's records: all but an external event that took no transition. -/
def charges {n : Nat} : List (MicroRec n) → Nat
  | [] => 0
  | r :: rs => (if r.transitions.isEmpty then 0 else 1) + rs.length

theorem settleB_within (v : Variant) (c : WFChart D) :
    ∀ (fuel b : Nat) (m m' : Mach D c.n) (rs : List (MicroRec c.n)),
      settleB v c fuel b m = some (m', rs, false) → settleT v c fuel m = some (m', rs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b m m' rs h
    unfold settleB at h; unfold settleT
    split at h
    · cases h; rfl
    · cases h; rfl
    · split at h
      · cases b <;> simp at h
      · split at h
        · simp at h
        · dsimp only at h ⊢
          split at h
          · cases h; rfl
          · simp at h
  | succ f ih =>
    intro b m m' rs h
    unfold settleB at h; unfold settleT
    split at h
    · cases h; rfl
    · cases h; rfl
    · split at h
      · cases b with
        | zero => simp at h
        | succ b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨m'', rs'', x⟩, h1, h2⟩ := h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          simp only [ih b _ _ _ h1, Option.map_some]
      · split at h
        · cases b with
          | zero => simp at h
          | succ b =>
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨m'', rs'', x⟩, h1, h2⟩ := h
            simp only [Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl, rfl⟩ := h2
            simp only [ih b _ _ _ h1, Option.map_some]
        · dsimp only at h ⊢
          split at h
          · cases h; rfl
          · exact ih b _ _ _ h

theorem settleB_enough (v : Variant) (c : WFChart D) :
    ∀ (fuel b : Nat) (m m' : Mach D c.n) (rs : List (MicroRec c.n)),
      settleT v c fuel m = some (m', rs) → rs.length ≤ b → settleB v c fuel b m = some (m', rs, false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b m m' rs h hb
    unfold settleT at h; unfold settleB
    split at h
    · cases h; rfl
    · cases h; rfl
    · split at h
      · simp at h
      · split at h
        · simp at h
        · dsimp only at h ⊢
          split at h
          · cases h; rfl
          · simp at h
  | succ f ih =>
    intro b m m' rs h hb
    unfold settleT at h; unfold settleB
    split at h
    · cases h; rfl
    · cases h; rfl
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨m'', rs''⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        cases b with
        | zero => simp at hb
        | succ b =>
          simp only [List.length_cons, Nat.add_le_add_iff_right] at hb
          simp only [ih b _ _ _ h1 hb, Option.map_some]
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨m'', rs''⟩, h1, h2⟩ := h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          cases b with
          | zero => simp at hb
          | succ b =>
            simp only [List.length_cons, Nat.add_le_add_iff_right] at hb
            simp only [ih b _ _ _ h1 hb, Option.map_some]
        · dsimp only at h ⊢
          split at h
          · cases h; rfl
          · exact ih b _ _ _ h hb

/-- A budgeted start that finishes gives the traced start's result. -/
-- @tg: implements:: [[openspec:step-semantics#Budget Agreement]]
theorem startB_within (fuel B : Nat) (v : Variant) (c : WFChart D) (init : D.Store) (sid : String)
    (peers : Option (List String)) (s : Snapshot D c.n) (effs : List (Effect D.Val))
    (rs : List (MicroRec c.n)) :
    startB fuel B v c init sid peers = .ok s effs rs → startT fuel v c init sid peers = .ok s effs rs := by
  intro h
  simp only [startB] at h
  unfold BResult.ofSettle at h
  split at h
  · rename_i m rs' ho
    cases h
    simp only [startT, settleB_within v c _ _ _ _ _ ho, List.nil_append]
  · cases h
  · cases h

/-- A traced start whose records fit in the budget is not stopped by it. -/
-- @tg: implements:: [[openspec:step-semantics#Budget Agreement]]
theorem startB_enough (fuel B : Nat) (v : Variant) (c : WFChart D) (init : D.Store) (sid : String)
    (peers : Option (List String)) (s : Snapshot D c.n) (effs : List (Effect D.Val))
    (rs : List (MicroRec c.n)) :
    startT fuel v c init sid peers = .ok s effs rs → rs.length ≤ B →
      startB fuel B v c init sid peers = .ok s effs rs := by
  intro h hb
  simp only [startT] at h
  split at h
  · rename_i m rs' ho
    cases h
    simp only [startB, settleB_enough v c _ _ _ _ _ ho hb, BResult.ofSettle, List.nil_append]
  · cases h

/-- A microstep records transitions exactly when it takes some. -/
theorem microstepT_isEmpty (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String) :
    (microstepT v c m ev).1.isEmpty = !(microstepT v c m ev).2.1 := by
  simp only [microstepT]
  split
  · rename_i hany
    obtain ⟨x, hx, hs⟩ := List.any_eq_true.mp hany
    have : x ∈ List.filter _ _ := List.mem_filter.mpr ⟨hx, hs⟩
    cases hf : List.filter _ _ with
    | nil => rw [hf] at this; cases this
    | cons _ _ => rfl
  · rfl

/-- A budgeted macrostep that finishes gives the traced macrostep's result. -/
-- @tg: implements:: [[openspec:step-semantics#Budget Agreement]]
theorem macrostepB_within (fuel B : Nat) (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (e : Event D.Val) (s' : Snapshot D c.n) (effs : List (Effect D.Val)) (rs : List (MicroRec c.n)) :
    macrostepB fuel B v c s e = .ok s' effs rs → macrostepT fuel v c s e = .ok s' effs rs := by
  intro h
  unfold macrostepB at h
  unfold macrostepT
  split at h
  · cases fuel with
    | zero => cases h
    | succ f =>
      dsimp only at h ⊢
      revert h
      generalize microstepT v c (runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e)) (some e.name) = r
      rcases r with ⟨ts, fired, m₂⟩
      intro h
      have key : ∀ b, BResult.ofSettle [⟨some e.name, ts⟩] (settleB v c f b m₂) = .ok s' effs rs →
          (match settleT v c f m₂ with
            | some (m, rs) => TResult.ok m.snap m.effs (⟨some e.name, ts⟩ :: rs)
            | none => TResult.outOfFuel) = .ok s' effs rs := by
        intro b hb
        unfold BResult.ofSettle at hb
        split at hb
        · rename_i m rs' ho
          cases hb
          simp only [settleB_within v c _ _ _ _ _ ho, List.singleton_append]
        · cases hb
        · cases hb
      cases fired with
      | true =>
        cases B with
        | zero => cases h
        | succ b => exact key b h
      | false => exact key B h
  · cases h; rfl

/-- A traced macrostep whose charges fit in the budget is not stopped by it. -/
-- @tg: implements:: [[openspec:step-semantics#Budget Agreement]]
theorem macrostepB_enough (fuel B : Nat) (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (e : Event D.Val) (s' : Snapshot D c.n) (effs : List (Effect D.Val)) (rs : List (MicroRec c.n)) :
    macrostepT fuel v c s e = .ok s' effs rs → charges rs ≤ B →
      macrostepB fuel B v c s e = .ok s' effs rs := by
  intro h hb
  unfold macrostepT at h
  unfold macrostepB
  split at h
  · cases fuel with
    | zero => cases h
    | succ f =>
      dsimp only at h ⊢
      have hk := microstepT_isEmpty v c (runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e))
        (some e.name)
      revert h hk
      generalize microstepT v c (runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e)) (some e.name) = r
      rcases r with ⟨ts, fired, m₂⟩
      intro h hk
      dsimp only at h hk ⊢
      split at h
      · rename_i m rs' ho
        cases h
        simp only [charges] at hb
        cases fired with
        | true =>
          simp only [Bool.not_true] at hk
          simp only [hk] at hb
          cases B with
          | zero => simp at hb
          | succ b =>
            dsimp only
            rw [settleB_enough v c f b m₂ m rs' ho (by simp at hb; omega)]
            simp [BResult.ofSettle]
        | false =>
          simp only [Bool.not_false] at hk
          simp only [hk] at hb
          dsimp only
          rw [settleB_enough v c f B m₂ m rs' ho (by simp at hb; omega)]
          simp [BResult.ofSettle]
      · cases h
  · cases h; rfl

end Interp

end Harel.Core
