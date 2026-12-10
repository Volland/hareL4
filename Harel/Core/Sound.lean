import Harel.Core.Step

/-!
# Soundness, completeness and determinism

The interpreter returns exactly what the relational specification relates: `microstep`,
`start` and `macrostep` are sound (every result is related) and complete (every derivation
taking `k` steps is returned with fuel `k` or more). Determinism of the specification follows,
because the interpreter is a function.
-/

namespace Harel.Core

variable {D : Datamodel}

namespace Spec

theorem select_iff (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (m' : Mach D c.n) :
    Select v c m ev cands S m' ↔ Interp.select v c m ev = (cands, S, m') := by
  unfold Select Interp.select candidates
  constructor
  · rintro ⟨st, hg, hm, ho⟩
    rw [(gather_iff _ _ _ _ _ _ _).mp hg]
    have := optimal_unique v c _ _ cands _ _ (greedy_optimal v c m.snap.config m.snap.history cands) ho
    simp only [this, hm]
  · intro h
    match hg : gather c (ctxOf c m.snap.config) ev (c.atomics m.snap.config) [] m.ex with
    | (cands', st) =>
      rw [hg] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      exact ⟨st, (gather_iff _ _ _ _ _ _ _).mpr hg, rfl, greedy_optimal v c _ _ _⟩

theorem apply_iff (v : Variant) (c : WFChart D) (m : Mach D c.n) (cands : List (TId c.n))
    (S : TId c.n → Bool) (m' : Mach D c.n) :
    Apply v c m cands S m' ↔ Interp.apply v c m cands S = m' := by
  unfold Apply Interp.apply
  constructor
  · rintro ⟨m₁, hr, rfl⟩; dsimp only; rw [(runI_iff _ _ _ _).mp hr]
  · intro h; exact ⟨_, (runI_iff _ _ _ _).mpr rfl, h.symm⟩

theorem any_iff_exists (v : Variant) (c : WFChart D) (cfg : SSet c.n)
    (hist : Vector (SSet c.n) c.n) (cands : List (TId c.n)) (S : TId c.n → Bool)
    (ho : Optimal v c cfg hist cands S) : cands.any S = true ↔ ∃ t, S t = true := by
  constructor
  · intro h; obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h; exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩; exact List.any_eq_true.mpr ⟨t, ho.1 t ht, ht⟩

theorem select_optimal_of (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String) :
    let r := Interp.select v c m ev
    Optimal v c m.snap.config m.snap.history r.1 r.2.1 := by
  simp only [Interp.select]
  exact greedy_optimal v c _ _ _

theorem microstep_iff (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String)
    (m' : Mach D c.n) : Microstep v c m ev m' ↔ Interp.microstep v c m ev = (true, m') := by
  constructor
  · rintro ⟨cands, S, m₁, hs, ⟨t, ht⟩, ha⟩
    have hs' := (select_iff _ _ _ _ _ _ _).mp hs
    have ho := hs.choose_spec.2.2
    unfold Interp.microstep
    rw [hs']
    simp only [(any_iff_exists v c _ _ cands S ho).mpr ⟨t, ht⟩, ↓reduceIte,
      (apply_iff _ _ _ _ _ _).mp ha]
  · intro h
    unfold Interp.microstep at h
    match hs : Interp.select v c m ev with
    | (cands, S, m₁) =>
      rw [hs] at h
      have ho : Optimal v c m.snap.config m.snap.history cands S := by
        have := select_optimal_of v c m ev; rw [hs] at this; exact this
      by_cases ha : cands.any S = true
      · simp only [ha, ↓reduceIte, Prod.mk.injEq, true_and] at h
        exact ⟨cands, S, m₁, (select_iff _ _ _ _ _ _ _).mpr hs,
          (any_iff_exists v c _ _ cands S ho).mp ha, (apply_iff _ _ _ _ _ _).mpr h⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        exact absurd h.1 (by simp)

theorem noMicrostep_iff (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String)
    (m' : Mach D c.n) : NoMicrostep v c m ev m' ↔ Interp.microstep v c m ev = (false, m') := by
  constructor
  · rintro ⟨cands, S, hs, hS⟩
    unfold Interp.microstep
    rw [(select_iff _ _ _ _ _ _ _).mp hs]
    have : cands.any S = false := by simp [hS]
    simp [this]
  · intro h
    unfold Interp.microstep at h
    match hs : Interp.select v c m ev with
    | (cands, S, m₁) =>
      rw [hs] at h
      have ho : Optimal v c m.snap.config m.snap.history cands S := by
        have := select_optimal_of v c m ev; rw [hs] at this; exact this
      by_cases ha : cands.any S = true
      · simp only [ha, ↓reduceIte, Prod.mk.injEq] at h; exact absurd h.1 (by simp)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at h
        subst h
        refine ⟨cands, S, (select_iff _ _ _ _ _ _ _).mpr hs, fun t => ?_⟩
        cases e : S t
        · rfl
        · exact absurd ((any_iff_exists v c _ _ cands S ho).mpr ⟨t, e⟩) ha

theorem microstep_cases (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String) :
    Microstep v c m ev (Interp.microstep v c m ev).2 ∧ (Interp.microstep v c m ev).1 = true ∨
    NoMicrostep v c m ev (Interp.microstep v c m ev).2 ∧ (Interp.microstep v c m ev).1 = false := by
  match h : Interp.microstep v c m ev with
  | (true, m') => exact Or.inl ⟨(microstep_iff _ _ _ _ _).mpr h, rfl⟩
  | (false, m') => exact Or.inr ⟨(noMicrostep_iff _ _ _ _ _).mpr h, rfl⟩

/-- A settle derivation is computed with enough fuel. -/
theorem settle_complete (v : Variant) (c : WFChart D) {m : Mach D c.n} {k : Nat} {m' : Mach D c.n}
    (h : Settle v c m k m') : ∀ fuel, k ≤ fuel → Interp.settle v c fuel m = some m' := by
  induction h with
  | halt hs hr =>
    intro fuel _
    rw [Interp.settle, hs]; simp only [(runI_iff _ _ _ _).mp hr]
  | isDone hs =>
    intro fuel _
    rw [Interp.settle, hs]
  | eventless hs hm _ ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [Interp.settle, hs]; simp only [(microstep_iff _ _ _ _ _).mp hm]
    exact ih f (by omega)
  | internal hs hn hq hm _ ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [Interp.settle, hs]; simp only [(noMicrostep_iff _ _ _ _ _).mp hn, hq,
      (microstep_iff _ _ _ _ _).mp hm]
    exact ih f (by omega)
  | internalIgnored hs hn hq hm _ ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [Interp.settle, hs]; simp only [(noMicrostep_iff _ _ _ _ _).mp hn, hq,
      (noMicrostep_iff _ _ _ _ _).mp hm]
    exact ih f (by omega)
  | @invokeMore _ _ m₂ _ _ hs hn hq hr hne _ ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [Interp.settle, hs]; simp only [(noMicrostep_iff _ _ _ _ _).mp hn, hq,
      (runI_iff _ _ _ _).mp hr]
    cases he : m₂.snap.internal with
    | nil => exact absurd he hne
    | cons => exact ih f (by omega)
  | stable hs hn hq hr he =>
    intro fuel _
    rw [Interp.settle, hs]; simp only [(noMicrostep_iff _ _ _ _ _).mp hn, hq,
      (runI_iff _ _ _ _).mp hr, he]

/-- Whatever `settle` computes is a settle derivation within the fuel. -/
theorem settle_sound (v : Variant) (c : WFChart D) :
    ∀ (fuel : Nat) (m m' : Mach D c.n), Interp.settle v c fuel m = some m' →
      ∃ k, k ≤ fuel ∧ Settle v c m k m'
  | fuel, m, m', h => by
    rw [Interp.settle] at h
    match hs : m.snap.status with
    | .halted =>
      rw [hs] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨0, Nat.zero_le _, .halt hs ((runI_iff _ _ _ _).mpr rfl)⟩
    | .done _ =>
      rw [hs] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨0, Nat.zero_le _, .isDone hs⟩
    | .running =>
      rw [hs] at h
      match hm : Interp.microstep v c m none with
      | (true, m₁) =>
        simp only [hm] at h
        match fuel with
        | 0 => simp at h
        | f + 1 =>
          simp only at h
          obtain ⟨k, hk, hset⟩ := settle_sound v c f m₁ m' h
          exact ⟨k + 1, by omega, .eventless hs ((microstep_iff _ _ _ _ _).mpr hm) hset⟩
      | (false, m₁) =>
        simp only [hm] at h
        match hq : m₁.snap.internal with
        | e :: q =>
          simp only [hq] at h
          match fuel with
          | 0 => simp at h
          | f + 1 =>
            simp only at h
            obtain ⟨k, hk, hset⟩ := settle_sound v c f _ m' h
            rcases microstep_cases v c (m₁.pop.bind e) (some e.name) with ⟨hmic, _⟩ | ⟨hno, _⟩
            · exact ⟨k + 1, by omega, .internal hs ((noMicrostep_iff _ _ _ _ _).mpr hm) hq hmic hset⟩
            · exact ⟨k + 1, by omega,
                .internalIgnored hs ((noMicrostep_iff _ _ _ _ _).mpr hm) hq hno hset⟩
        | [] =>
          simp only [hq] at h
          match hi : (runInstrs c m₁ (invokeInstrs c m₁.snap)).snap.internal with
          | [] =>
            simp only [hi, Option.some.injEq] at h; subst h
            exact ⟨0, Nat.zero_le _, .stable hs ((noMicrostep_iff _ _ _ _ _).mpr hm) hq
              ((runI_iff _ _ _ _).mpr rfl) hi⟩
          | _ :: _ =>
            simp only [hi] at h
            match fuel with
            | 0 => simp at h
            | f + 1 =>
              simp only at h
              obtain ⟨k, hk, hset⟩ := settle_sound v c f _ m' h
              exact ⟨k + 1, by omega, .invokeMore hs ((noMicrostep_iff _ _ _ _ _).mpr hm) hq
                ((runI_iff _ _ _ _).mpr rfl) (by simp [hi]) hset⟩

end Spec

namespace Interp

open Spec

/-- A microstep the interpreter takes is a specified microstep. -/
-- @tg: implements:: [[openspec:step-semantics#Interpreter Soundness]]
theorem microstep_sound (v : Variant) (c : WFChart D) (m m' : Mach D c.n) (ev : Option String)
    (h : microstep v c m ev = (true, m')) : Spec.Microstep v c m ev m' :=
  (microstep_iff v c m ev m').mpr h

/-- A specified microstep is the one the interpreter takes. -/
-- @tg: implements:: [[openspec:step-semantics#Interpreter Completeness]]
theorem microstep_complete (v : Variant) (c : WFChart D) (m m' : Mach D c.n) (ev : Option String)
    (h : Spec.Microstep v c m ev m') : microstep v c m ev = (true, m') :=
  (microstep_iff v c m ev m').mp h

/-- A session the interpreter starts from `s₀` is a specified start within the fuel. -/
theorem startFrom_sound (fuel : Nat) (v : Variant) (c : WFChart D) (s₀ s : Snapshot D c.n)
    (effs : List (Effect D.Val)) (h : startFrom fuel v c s₀ = .ok s effs) :
    ∃ k, k ≤ fuel ∧ StartFromN v c s₀ k s effs := by
  unfold startFrom at h
  match hs : settle v c fuel (startPost c (runInstrs c ⟨s₀, []⟩ (startInstrs c))
      (runInstrs c (runInstrs c ⟨s₀, []⟩ (startInstrs c))
        (startEntryInstrs v c (runInstrs c ⟨s₀, []⟩ (startInstrs c))))) with
  | some m =>
    simp only [hs, Result.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, hk, hset⟩ := settle_sound v c fuel _ m hs
    exact ⟨k, hk, .mk ((runI_iff _ _ _ _).mpr rfl) ((runI_iff _ _ _ _).mpr rfl) hset⟩
  | none => simp [hs] at h

/-- A start from `s₀` taking `k` steps is computed with fuel `k` or more. -/
theorem startFrom_complete (fuel k : Nat) (v : Variant) (c : WFChart D) (s₀ s : Snapshot D c.n)
    (effs : List (Effect D.Val)) (h : StartFromN v c s₀ k s effs) (hk : k ≤ fuel) :
    startFrom fuel v c s₀ = .ok s effs := by
  obtain ⟨h₁, h₂, hset⟩ := h
  unfold startFrom
  rw [(runI_iff _ _ _ _).mp h₁]; dsimp only
  rw [(runI_iff _ _ _ _).mp h₂, settle_complete v c hset fuel hk]

/-- A session the interpreter starts is a specified start within the fuel. -/
theorem start_sound (fuel : Nat) (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (effs : List (Effect D.Val)) (h : start fuel v c = .ok s effs) :
    ∃ k, k ≤ fuel ∧ StartN v c k s effs :=
  startFrom_sound fuel v c _ s effs h

/-- A start taking `k` steps is computed with fuel `k` or more. -/
theorem start_complete (fuel k : Nat) (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (effs : List (Effect D.Val)) (h : StartN v c k s effs) (hk : k ≤ fuel) :
    start fuel v c = .ok s effs :=
  startFrom_complete fuel k v c _ s effs h hk

/-- A macrostep the interpreter computes is a specified macrostep within the fuel. -/
theorem macrostep_sound (fuel : Nat) (v : Variant) (c : WFChart D) (s s' : Snapshot D c.n)
    (e : Event D.Val) (effs : List (Effect D.Val)) (h : macrostep fuel v c s e = .ok s' effs) :
    ∃ k, k ≤ fuel ∧ MacrostepN v c s e k s' effs := by
  unfold macrostep at h
  match hst : s.status with
  | .running =>
    simp only [hst] at h
    match fuel with
    | 0 => simp at h
    | f + 1 =>
      simp only at h
      match hs : settle v c f (microstep v c (runInstrs c (Mach.bind ⟨s, []⟩ e)
          (externalInstrs c s e)) (some e.name)).2 with
      | some m =>
        simp only [hs, Result.ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨k, hk, hset⟩ := settle_sound v c f _ m hs
        rcases microstep_cases v c (runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e))
          (some e.name) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact ⟨k + 1, by omega, .taken hst ((runI_iff _ _ _ _).mpr rfl) hm hset⟩
        · exact ⟨k + 1, by omega, .ignored hst ((runI_iff _ _ _ _).mpr rfl) hm hset⟩
      | none => simp [hs] at h
  | .halted =>
    simp only [hst, Result.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, Nat.zero_le _, .notRunning (by simp [hst])⟩
  | .done _ =>
    simp only [hst, Result.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, Nat.zero_le _, .notRunning (by simp [hst])⟩

/-- A macrostep taking `k` steps is computed with fuel `k` or more. -/
theorem macrostep_complete (fuel k : Nat) (v : Variant) (c : WFChart D) (s s' : Snapshot D c.n)
    (e : Event D.Val) (effs : List (Effect D.Val)) (h : MacrostepN v c s e k s' effs)
    (hk : k ≤ fuel) : macrostep fuel v c s e = .ok s' effs := by
  cases h with
  | notRunning hst =>
    unfold macrostep
    cases h' : s.status with
    | running => exact absurd h' hst
    | halted => rfl
    | done _ => rfl
  | taken hst h₁ hm hset =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold macrostep
    simp only [hst, (runI_iff _ _ _ _).mp h₁, (microstep_iff _ _ _ _ _).mp hm,
      settle_complete v c hset f (by omega)]
  | ignored hst h₁ hm hset =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold macrostep
    simp only [hst, (runI_iff _ _ _ _).mp h₁, (noMicrostep_iff _ _ _ _ _).mp hm,
      settle_complete v c hset f (by omega)]

/-- `cancel` computes a result the specification allows. -/
-- @tg: implements:: [[openspec:step-semantics#Cancellation Specified]]
theorem cancel_sound (c : WFChart D) (s : Snapshot D c.n) :
    Cancel c s (cancel c s).1 (cancel c s).2 := by
  unfold cancel
  split
  · rename_i hs
    exact .running hs ((runI_iff _ _ _ _).mpr rfl)
  · rename_i hs
    exact .notRunning hs

/-- Every result the specification allows is the one `cancel` computes. -/
-- @tg: implements:: [[openspec:step-semantics#Cancellation Specified]]
theorem cancel_complete (c : WFChart D) {s s' : Snapshot D c.n} {effs : List (Effect D.Val)}
    (h : Cancel c s s' effs) : cancel c s = (s', effs) := by
  cases h with
  | running hs hr =>
    unfold cancel
    rw [hs]
    simp only [(runI_iff _ _ _ _).mp hr]
  | notRunning hs =>
    unfold cancel
    split
    · rename_i h; exact absurd h hs
    · rfl

end Interp

namespace Spec

/-- The specification relates a snapshot and an external event to at most one result. -/
-- @tg: implements:: [[openspec:step-semantics#Determinism]]
theorem macrostep_deterministic (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (e : Event D.Val) (s₁ s₂ : Snapshot D c.n) (f₁ f₂ : List (Effect D.Val))
    (h₁ : Macrostep v c s e s₁ f₁) (h₂ : Macrostep v c s e s₂ f₂) : s₁ = s₂ ∧ f₁ = f₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  have e₁ := Interp.macrostep_complete (max k₁ k₂) k₁ v c s s₁ e f₁ h₁ (Nat.le_max_left ..)
  have e₂ := Interp.macrostep_complete (max k₁ k₂) k₂ v c s s₂ e f₂ h₂ (Nat.le_max_right ..)
  rw [e₁] at e₂
  simp only [Result.ok.injEq] at e₂
  exact e₂

/-- Startup from `s₀` reaches at most one snapshot and effect list. -/
theorem startFrom_deterministic (v : Variant) (c : WFChart D) (s₀ s₁ s₂ : Snapshot D c.n)
    (f₁ f₂ : List (Effect D.Val)) (h₁ : StartFrom v c s₀ s₁ f₁) (h₂ : StartFrom v c s₀ s₂ f₂) :
    s₁ = s₂ ∧ f₁ = f₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  have e₁ := Interp.startFrom_complete (max k₁ k₂) k₁ v c s₀ s₁ f₁ h₁ (Nat.le_max_left ..)
  have e₂ := Interp.startFrom_complete (max k₁ k₂) k₂ v c s₀ s₂ f₂ h₂ (Nat.le_max_right ..)
  rw [e₁] at e₂
  simp only [Result.ok.injEq] at e₂
  exact e₂

/-- Startup reaches at most one snapshot and effect list. -/
theorem start_deterministic (v : Variant) (c : WFChart D) (s₁ s₂ : Snapshot D c.n)
    (f₁ f₂ : List (Effect D.Val)) (h₁ : Start v c s₁ f₁) (h₂ : Start v c s₂ f₂) :
    s₁ = s₂ ∧ f₁ = f₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  have e₁ := Interp.start_complete (max k₁ k₂) k₁ v c s₁ f₁ h₁ (Nat.le_max_left ..)
  have e₂ := Interp.start_complete (max k₁ k₂) k₂ v c s₂ f₂ h₂ (Nat.le_max_right ..)
  rw [e₁] at e₂
  simp only [Result.ok.injEq] at e₂
  exact e₂

/-- Cancelling a snapshot has at most one result. -/
-- @tg: implements:: [[openspec:step-semantics#Cancellation Specified]]
theorem cancel_deterministic (c : WFChart D) {s s₁ s₂ : Snapshot D c.n} {f₁ f₂ : List (Effect D.Val)}
    (h₁ : Cancel c s s₁ f₁) (h₂ : Cancel c s s₂ f₂) : s₁ = s₂ ∧ f₁ = f₂ := by
  have e := (Interp.cancel_complete c h₁).symm.trans (Interp.cancel_complete c h₂)
  simp only [Prod.mk.injEq] at e
  exact e

end Spec

end Harel.Core
