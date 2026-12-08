import Harel.Core.Sound

/-!
# Transition selection and enabled events

The set the interpreter selects in a microstep is enabled (each member is a matching
transition of an active atomic state or one of its ancestors), conflict-free and optimal.
`candidateEvents` lists the event descriptors of the active transitions and over-approximates
the events that fire; `enabledEvents` and `enabledEventsExact` run selection for candidate
payloads and characterise firing exactly. They are meant for datamodels whose guards are
read-only (`Datamodel.ReadOnlyCond`), where asking does not change the store.
-/

namespace Harel.Core

variable {D : Datamodel}

/-! ## Configuration is unchanged by instructions and selection -/

theorem runInstr_config (c : WFChart D) (m : Mach D c.n) (i : Instr D c.n) :
    (runInstr c m i).snap.config = m.snap.config := by
  cases i with
  | invoke cfg s k inv =>
    simp only [runInstr]; split <;> rfl
  | _ => rfl

theorem runInstrs_config (c : WFChart D) :
    ∀ (is : List (Instr D c.n)) (m : Mach D c.n), (runInstrs c m is).snap.config = m.snap.config
  | [], _ => rfl
  | i :: is, m => by
    have := runInstrs_config c is (runInstr c m i)
    simp only [runInstrs, List.foldl_cons] at *
    rw [this, runInstr_config]

/-! ## Members of the gathered candidates -/

theorem firstEnabled_some {n : Nat} (ctx : Ctx) (ev : Option String) :
    ∀ (l : List (TId n × Transition D)) (st st' : ExState D) (t : TId n),
      firstEnabled ctx ev l st = (some t, st') → ∃ tr, (t, tr) ∈ l ∧ tr.matches ev = true
  | [], _, _, _, h => by simp [firstEnabled] at h
  | (tid, tr) :: rest, st, st', t, h => by
    unfold firstEnabled at h
    by_cases hm : tr.matches ev = true
    · simp only [hm, ↓reduceIte] at h
      split at h
      · simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact ⟨tr, h.1 ▸ List.mem_cons_self .., hm⟩
      · split at h
        · obtain ⟨tr', h1, h2⟩ := firstEnabled_some ctx ev rest _ _ t h
          exact ⟨tr', List.mem_cons_of_mem _ h1, h2⟩
        · simp only [Prod.mk.injEq, Option.some.injEq] at h
          exact ⟨tr, h.1 ▸ List.mem_cons_self .., hm⟩
        · obtain ⟨tr', h1, h2⟩ := firstEnabled_some ctx ev rest _ _ t h
          exact ⟨tr', List.mem_cons_of_mem _ h1, h2⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨tr', h1, h2⟩ := firstEnabled_some ctx ev rest _ _ t h
      exact ⟨tr', List.mem_cons_of_mem _ h1, h2⟩

theorem gather_mem (c : WFChart D) (ctx : Ctx) (ev : Option String) :
    ∀ (as : List (Fin c.n)) (acc : List (TId c.n)) (st : ExState D) (t : TId c.n),
      t ∈ (gather c ctx ev as acc st).1 →
        t ∈ acc ∨ ∃ a ∈ as, ∃ tr, (t, tr) ∈ c.chain a ∧ tr.matches ev = true
  | [], _, _, _, h => Or.inl h
  | a :: as, acc, st, t, h => by
    rw [gather] at h
    split at h
    · rename_i t' st' hf
      rcases gather_mem c ctx ev as _ _ t h with h' | ⟨a', ha', h''⟩
      · unfold addNew at h'; split at h'
        · exact Or.inl h'
        · rcases List.mem_append.mp h' with h₁ | h₁
          · exact Or.inl h₁
          · simp only [List.mem_singleton] at h₁; subst h₁
            exact Or.inr ⟨a, List.mem_cons_self .., firstEnabled_some ctx ev _ _ _ _ hf⟩
      · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h''⟩
    · rcases gather_mem c ctx ev as _ _ t h with h' | ⟨a', ha', h''⟩
      · exact Or.inl h'
      · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h''⟩

theorem WFChart.mem_atomics (c : WFChart D) (cfg : SSet c.n) (a : Fin c.n) :
    a ∈ c.atomics cfg ↔ cfg.mem a = true ∧ c.isAtomic a = true := by
  simp [WFChart.atomics]

namespace Interp

/-- Every selected transition matches the event and belongs to the chain of an active atomic
state: its own transitions or an ancestor's. -/
-- @tg: implements:: [[openspec:step-semantics#Transition Selection]]
theorem select_enabled (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (m' : Mach D c.n)
    (h : select v c m ev = (cands, S, m')) (t : TId c.n) (ht : S t = true) :
    t ∈ cands ∧ ∃ a, m.snap.config.mem a = true ∧ c.isAtomic a = true ∧
      ∃ tr, (t, tr) ∈ c.chain a ∧ tr.matches ev = true := by
  have ho := Spec.select_optimal_of v c m ev
  rw [h] at ho
  have hc := ho.1 t ht
  refine ⟨hc, ?_⟩
  simp only [select, candidates, Prod.mk.injEq] at h
  obtain ⟨h1, -, -⟩ := h
  rw [← h1] at hc
  rcases gather_mem c _ ev _ [] _ t hc with h' | ⟨a, ha, htr⟩
  · simp at h'
  · obtain ⟨h₁, h₂⟩ := (c.mem_atomics _ a).mp ha
    exact ⟨a, h₁, h₂, htr⟩

/-- Selected transitions have disjoint exit sets. -/
theorem select_conflictFree (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (m' : Mach D c.n)
    (h : select v c m ev = (cands, S, m')) (t u : TId c.n) (ht : S t = true) (hu : S u = true)
    (hne : t ≠ u) (s : Fin c.n) :
    ¬ ((c.exitSet m.snap.config m.snap.history t).mem s = true ∧
      (c.exitSet m.snap.config m.snap.history u).mem s = true) := by
  have ho := Spec.select_optimal_of v c m ev
  rw [h] at ho
  have hf := ho.2.1 t u ht hu hne
  simp only [WFChart.conflict, List.any_eq_false, Bool.and_eq_true] at hf
  exact hf s (List.mem_finRange s)

/-- The selected set is the optimal set of the variant's priority. -/
theorem select_optimal (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (m' : Mach D c.n)
    (h : select v c m ev = (cands, S, m')) :
    Spec.Optimal v c m.snap.config m.snap.history cands S := by
  have ho := Spec.select_optimal_of v c m ev
  rw [h] at ho; exact ho

theorem select_config (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String) :
    (select v c m ev).2.2.snap.config = m.snap.config := rfl

/-- Whether external event `e` takes a transition from snapshot `s`. -/
def fires (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) : Bool :=
  match s.status with
  | .running => (microstep v c (runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e))
      (some e.name)).1
  | _ => false

end Interp

/-! ## Enabled events -/

/-- The event descriptors of the transitions of the active atomic states and their ancestors. -/
-- @tg: implements:: [[openspec:step-semantics#Enabled Events]]
def candidateEvents (c : WFChart D) (cfg : SSet c.n) : List String :=
  (c.atomics cfg).flatMap fun a => (c.chain a).flatMap (·.2.events)

/-- The external event named `d` carrying `payload`. -/
def eventOf (d : String) (payload : Option D.Val) : Event D.Val :=
  { name := d, type := .external, data := payload }

/-- The candidate descriptors that fire, as event names, for some payload in `payloads`. -/
def enabledEvents (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (payloads : List D.Val) :
    List String :=
  (candidateEvents c s.config).filter fun d =>
    payloads.any fun p => Interp.fires v c s (eventOf d (some p))

/-- The candidate descriptors that fire, as event names, with exactly `payload`. -/
def enabledEventsExact (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (payload : D.Val) :
    List String :=
  (candidateEvents c s.config).filter fun d => Interp.fires v c s (eventOf d (some payload))

namespace Spec

/-- External event `e` takes a transition from `s`: the session runs, and after `<finalize>`
and forwarding a microstep on `e` is taken. -/
def Fires (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) : Prop :=
  s.status = .running ∧ ∃ m₁ m₂, RunI c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e) m₁ ∧
    Microstep v c m₁ (some e.name) m₂

theorem fires_iff (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) :
    Interp.fires v c s e = true ↔ Fires v c s e := by
  unfold Interp.fires Fires
  constructor
  · intro h
    split at h
    · rename_i hs
      refine ⟨hs, _, (Interp.microstep v c (runInstrs c (Mach.bind ⟨s, []⟩ e)
        (externalInstrs c s e)) (some e.name)).2, (runI_iff _ _ _ _).mpr rfl, ?_⟩
      rcases microstep_cases v c (runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e))
        (some e.name) with ⟨hm, _⟩ | ⟨_, hf⟩
      · exact hm
      · rw [hf] at h; cases h
    · cases h
  · rintro ⟨hs, m₁, m₂, hr, hm⟩
    rw [hs]; dsimp only
    rw [(runI_iff _ _ _ _).mp hr, (microstep_iff _ _ _ _ _).mp hm]

/-- Every event that fires is matched by a candidate descriptor. -/
theorem candidateEvents_complete (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (e : Event D.Val) (h : Fires v c s e) :
    ∃ d ∈ candidateEvents c s.config, descMatches d e.name = true := by
  obtain ⟨_, m₁, m₂, hr, cands, S, m₃, hsel, ⟨t, ht⟩, _⟩ := h
  have hsel' := (select_iff _ _ _ _ _ _ _).mp hsel
  obtain ⟨_, a, ha, hat, tr, htr, hm⟩ := Interp.select_enabled v c m₁ _ _ _ _ hsel' t ht
  have hcfg : m₁.snap.config = s.config := by
    rw [← (runI_iff _ _ _ _).mp hr, runInstrs_config]; rfl
  rw [hcfg] at ha
  simp only [Transition.matches, List.any_eq_true] at hm
  obtain ⟨d, hd, hdm⟩ := hm
  refine ⟨d, ?_, hdm⟩
  simp only [candidateEvents, List.mem_flatMap]
  exact ⟨a, (c.mem_atomics _ a).mpr ⟨ha, hat⟩, (t, tr), htr, hd⟩

/-- `enabledEvents` holds exactly the candidate descriptors that fire for some payload. -/
theorem enabledEvents_iff (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (payloads : List D.Val) (d : String) :
    d ∈ enabledEvents v c s payloads ↔
      d ∈ candidateEvents c s.config ∧ ∃ p ∈ payloads, Fires v c s (eventOf d (some p)) := by
  simp only [enabledEvents, List.mem_filter, List.any_eq_true, fires_iff]

/-- `enabledEventsExact` holds exactly the candidate descriptors that fire with the payload. -/
theorem enabledEventsExact_iff (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (payload : D.Val) (d : String) :
    d ∈ enabledEventsExact v c s payload ↔
      d ∈ candidateEvents c s.config ∧ Fires v c s (eventOf d (some payload)) := by
  simp only [enabledEventsExact, List.mem_filter, fires_iff]

end Spec

end Harel.Core
