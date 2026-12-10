import Harel.Core.Legal

/-!
# Macrostep invariants

A datamodel's typing discipline, like any property of the datamodel store, the internal queue
and the effects, survives a macrostep when every piece of the chart that runs in one keeps it:
its blocks of executable content, its transitions' conditions and bodies, its late `<data>`
declarations, its `<donedata>` and its invocations. `Preserves c I Good` lists those obligations
for an invariant `I` indexed by the name of the event a microstep processes (`none` when it is
eventless), with `Good` the external and internal events it admits. `Spec.macrostep_preserves`
proves that a macrostep keeps the invariant: the datamodel then proves only the obligations,
each about one piece of its own chart.
-/

namespace Harel.Core

variable {D : Datamodel}

/-- An invariant of the store, the internal queue and the effects, indexed by the name of the
event a microstep processes (`none` when eventless). -/
abbrev Invariant (D : Datamodel) :=
  Option String → D.Store → List (Event D.Val) → List (Effect D.Val) → Prop

/-- The invariant holds of an executable-content state. -/
def ExState.Holds (I : Invariant D) (ev : Option String) (st : ExState D) : Prop :=
  I ev st.store st.internal st.effects

namespace WFChart

variable (c : WFChart D)

/-- The blocks of state `s` that run whatever event is processed: `<onentry>`, `<onexit>`, the
`<initial>` transition's content, a history state's default content and `<finalize>`. -/
def blocks (s : Fin c.n) : List (Block D) :=
  (c.state s).onentry ++ (c.state s).onexit ++ [c.initialBody s, c.historyBody s] ++
    (c.state s).invokes.map (·.finalize)

end WFChart

/-- Evaluating the condition of a transition that matches the event keeps `I`: all that guard
evaluation needs. -/
def CondKeeps (c : WFChart D) (I : Invariant D) : Prop :=
  ∀ ev ctx (s : Fin c.n) (tr : Transition D) g (st : ExState D),
    tr ∈ (c.state s).transitions → tr.matches ev = true → tr.cond = some g → st.Holds I ev →
    match D.evalCond st.store ctx g with
    | (.error e, s') => ({ st with store := s' }.raiseError e).Holds I ev
    | (.ok _, s') => ({ st with store := s' } : ExState D).Holds I ev

/-- What every instruction a microstep can run must do for the invariant `I` to hold, with
`Good` the forwarded events it admits. -/
structure StepObligations (c : WFChart D) (I : Invariant D) (Good : Event D.Val → Prop) : Prop where
  forward : ∀ ev σ q f i e, I ev σ q f → Good e → I ev σ q (f ++ [.forward i e])
  uninvoke : ∀ ev σ q f i, I ev σ q f → I ev σ q (f ++ [.uninvoke i])
  /-- A `done.state` event without data, for a parallel state's completion. -/
  raiseDone : ∀ ev σ q f (a : Fin c.n), I ev σ q f →
    I ev σ (q ++ [{ name := "done.state." ++ (c.state a).id, type := .platform }]) f
  block : ∀ ev ctx (s : Fin c.n) b (st : ExState D), b ∈ c.blocks s → st.Holds I ev →
    (execBlock ctx b st).Holds I ev
  /-- A transition's body runs only on an event it matches. -/
  body : ∀ ev ctx (s : Fin c.n) (tr : Transition D) (st : ExState D),
    tr ∈ (c.state s).transitions → tr.matches ev = true → st.Holds I ev →
    (execBlock ctx tr.body st).Holds I ev
  /-- A transition's condition is evaluated only on an event it matches. -/
  cond : CondKeeps c I
  declare : ∀ ev ctx (s : Fin c.n) d (st : ExState D), d ∈ (c.state s).data → st.Holds I ev →
    (runDeclare ctx d st).Holds I ev
  /-- `done.state` of the parent `p` of an entered final state `s`. -/
  done : ∀ ev ctx (s p : Fin c.n) (st : ExState D), c.parent s = some p → st.Holds I ev →
    (runDone ctx (c.state p).id (c.state s).donedata st).Holds I ev
  invoke : ∀ ev ctx (s : Fin c.n) (k : Nat) inv (st : ExState D), (c.state s).invokes[k]? = some inv →
    st.Holds I ev →
    match EM.run (evalInvoke ctx inv (c.state s).id) st with
    | (.ok (id, type, src, data, content), st') =>
      (st'.emit (.invoke id type src data content inv.autoforward)).Holds I ev
    | (.error e, st') => (st'.raiseError e).Holds I ev

/-- What every piece of a chart must do for the invariant `I` to hold across macrosteps, with
`Good` the events it admits: the obligations of every instruction, and how the invariant
survives binding, popping and finishing. -/
-- @tg: implements:: [[openspec:step-semantics#Macrostep Invariants]]
structure Preserves (c : WFChart D) (I : Invariant D) (Good : Event D.Val → Prop) : Prop
    extends StepObligations c I Good where
  /-- What holds while processing an event holds outside it. -/
  weaken : ∀ ev σ q f, I ev σ q f → I none σ q f
  /-- Binding an admitted event makes it the one processed. -/
  bind : ∀ ev σ q f e, I ev σ q f → Good e → I (some e.name) (D.bindEvent σ e) q f
  /-- Queued events are admitted, and removing one keeps the invariant. -/
  pop : ∀ ev σ e q f, I ev σ (e :: q) f → Good e ∧ I ev σ q f
  /-- The `<donedata>` of the top-level final state a session halts in. -/
  finish : ∀ ev ctx (s : Fin c.n) (st : ExState D), st.Holds I ev →
    (∀ dd, (c.state s).donedata = some dd →
      match EM.run (evalDone ctx (some dd)) st with
      | (.ok _, st') => st'.Holds I ev
      | (.error e, st') => (st'.raiseError e).Holds I ev)

namespace Preserves

variable {c : WFChart D} {I : Invariant D} {Good : Event D.Val → Prop}

/-- The instructions a microstep on `ev` may run. -/
def InstrOk (c : WFChart D) (Good : Event D.Val → Prop) (ev : Option String) :
    Instr D c.n → Prop
  | .block _ b => b = [] ∨ (∃ s, b ∈ c.blocks s) ∨
      ∃ s tr, tr ∈ (c.state s).transitions ∧ tr.matches ev = true ∧ b = tr.body
  | .declare _ d => ∃ s, d ∈ (c.state s).data
  | .done _ id dd => ∃ s p, c.parent s = some p ∧ id = (c.state p).id ∧ dd = (c.state s).donedata
  | .raise e => ∃ a : Fin c.n, e = { name := "done.state." ++ (c.state a).id, type := .platform }
  | .emit f => ∃ i e, f = .forward i e ∧ Good e
  | .uninvoke _ => True
  | .invoke _ s k inv => (c.state s).invokes[k]? = some inv

theorem holds_withEx {n : Nat} (m : Mach D n) (st : ExState D) (ev : Option String) :
    (m.withEx st).ex.Holds I ev ↔ st.Holds I ev := Iff.rfl

theorem uninvoke_all {α : Type} (hp : StepObligations c I Good) (ev : Option String) (σ : D.Store)
    (q : List (Event D.Val)) (g : α → String) :
    ∀ (l : List α) (f : List (Effect D.Val)), I ev σ q f → I ev σ q (f ++ l.map fun x => .uninvoke (g x))
  | [], f, h => by simpa using h
  | i :: l, f, h => by
    have := uninvoke_all hp ev σ q g l _ (hp.uninvoke ev σ q f (g i) h)
    simpa using this

theorem runInstr_holds (hp : StepObligations c I Good) (ev : Option String) (m : Mach D c.n)
    (i : Instr D c.n) (hi : InstrOk c Good ev i) (hm : m.ex.Holds I ev) :
    (runInstr c m i).ex.Holds I ev := by
  cases i with
  | block cfg b =>
    rcases hi with rfl | ⟨s, hs⟩ | ⟨s, tr, htr, hmt, rfl⟩
    · exact hm
    · exact hp.block ev _ s b _ hs hm
    · exact hp.body ev _ s tr _ htr hmt hm
  | declare cfg d =>
    obtain ⟨s, hs⟩ := hi
    exact hp.declare ev _ s d _ hs hm
  | done cfg id dd =>
    obtain ⟨s, p, hp', rfl, rfl⟩ := hi
    exact hp.done ev _ s p _ hp' hm
  | raise e =>
    obtain ⟨a, rfl⟩ := hi
    exact hp.raiseDone ev _ _ _ a hm
  | emit f =>
    obtain ⟨i, e, rfl, he⟩ := hi
    exact hp.forward ev _ _ _ i e hm he
  | uninvoke s =>
    exact uninvoke_all hp ev m.snap.store m.snap.internal (fun i : Invocation c.n => i.invokeid) _ m.effs hm
  | invoke cfg s k inv =>
    have h := hp.invoke ev (ctxOf c cfg) s k inv m.ex hi hm
    simp only [runInstr]
    split
    · rename_i id type src data content st' he
      rw [he] at h
      exact h
    · rename_i e st' he
      rw [he] at h
      exact h

theorem runI_holds (hp : StepObligations c I Good) (ev : Option String) :
    ∀ {m : Mach D c.n} {is : List (Instr D c.n)} {m' : Mach D c.n},
      Spec.RunI c m is m' → (∀ i ∈ is, InstrOk c Good ev i) → m.ex.Holds I ev → m'.ex.Holds I ev
  | _, _, _, .nil, _, hm => hm
  | m, _, _, .block (cfg := cfg) (b := b) (r := r) he hr, hall, hm => by
    have hr1 : r.1 = execBlock (ctxOf c cfg) b m.ex := by
      rw [execBlock, (Spec.execL_iff _ _ _ _).mp he]
    have h1 := runInstr_holds hp ev m (.block cfg b) (hall _ (List.mem_cons_self ..)) hm
    simp only [runInstr] at h1
    rw [← hr1] at h1
    exact runI_holds hp ev hr (fun i hi => hall i (List.mem_cons_of_mem _ hi)) h1
  | m, _, _, .other (i := i) _ hr, hall, hm =>
    runI_holds hp ev hr (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      (runInstr_holds hp ev m i (hall _ (List.mem_cons_self ..)) hm)

/-! ## Guard evaluation -/

theorem mem_zipIdx_getElem? {α : Type} : ∀ (l : List α) (k : Nat) (p : α × Nat),
    p ∈ l.zipIdx k → l[p.2 - k]? = some p.1 ∧ k ≤ p.2
  | [], _, _, h => by simp at h
  | a :: l, k, p, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := mem_zipIdx_getElem? l (k + 1) p h
      refine ⟨?_, by omega⟩
      have : p.2 - k = (p.2 - (k + 1)) + 1 := by omega
      rw [this]
      simpa using h1

/-- A transition in a chain is a transition of its source state, found at its position. -/
theorem transAt_of_mem_chain (a : Fin c.n) (t : TId c.n) (tr : Transition D)
    (h : (t, tr) ∈ c.chain a) : c.transAt t = some tr ∧ tr ∈ (c.state t.src).transitions := by
  simp only [WFChart.chain, List.mem_flatMap, List.mem_map] at h
  obtain ⟨s, -, p, hp, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have := (mem_zipIdx_getElem? _ 0 p hp).1
  simp only [Nat.sub_zero] at this
  refine ⟨this, ?_⟩
  exact List.mem_of_getElem? this

theorem firstEnabled_holds (hp : CondKeeps c I) (ev : Option String) (ctx : Ctx) (a : Fin c.n)
    {l : List (TId c.n × Transition D)} {st : ExState D} {r : Option (TId c.n) × ExState D}
    (hl : ∀ p ∈ l, p ∈ c.chain a) (hf : Spec.FirstEnabled ctx ev l st r) (h : st.Holds I ev) :
    r.2.Holds I ev := by
  induction hf with
  | nil => exact h
  | skip _ _ ih => exact ih (fun p hp' => hl p (List.mem_cons_of_mem _ hp')) h
  | noCond _ _ => exact h
  | @condError tid t _ st₀ _ _ _ _ hm hc he _ ih =>
    have hmem := (transAt_of_mem_chain a tid t (hl _ (List.mem_cons_self ..))).2
    have := hp ev ctx tid.src t _ st₀ hmem hm hc h
    rw [he] at this
    exact ih (fun p hp' => hl p (List.mem_cons_of_mem _ hp')) this
  | @condTrue tid t _ st₀ _ _ hm hc he =>
    have hmem := (transAt_of_mem_chain a tid t (hl _ (List.mem_cons_self ..))).2
    have := hp ev ctx tid.src t _ st₀ hmem hm hc h
    rw [he] at this
    exact this
  | @condFalse tid t _ st₀ _ _ _ hm hc he _ ih =>
    have hmem := (transAt_of_mem_chain a tid t (hl _ (List.mem_cons_self ..))).2
    have := hp ev ctx tid.src t _ st₀ hmem hm hc h
    rw [he] at this
    exact ih (fun p hp' => hl p (List.mem_cons_of_mem _ hp')) this

theorem gather_holds (hp : CondKeeps c I) (ev : Option String) (ctx : Ctx) :
    ∀ {as : List (Fin c.n)} {acc : List (TId c.n)} {st : ExState D} {r : List (TId c.n) × ExState D},
      Spec.Gather c ctx ev as acc st r → st.Holds I ev → r.2.Holds I ev
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .found (a := a) hf hr, h =>
    gather_holds hp ev ctx hr (firstEnabled_holds hp ev ctx a (fun _ hp' => hp') hf h)
  | _, _, _, _, .none (a := a) hf hr, h =>
    gather_holds hp ev ctx hr (firstEnabled_holds hp ev ctx a (fun _ hp' => hp') hf h)

/-! ## Microsteps -/

theorem select_holds (hp : CondKeeps c I) (v : Variant) (m : Mach D c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (m' : Mach D c.n)
    (h : Spec.Select v c m ev cands S m') (hm : m.ex.Holds I ev) : m'.ex.Holds I ev := by
  obtain ⟨st, hg, rfl, -⟩ := h
  exact gather_holds hp ev _ hg hm

/-- Every selected transition matches the event and is a transition of its source state. -/
theorem select_matches (v : Variant) (m : Mach D c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (m' : Mach D c.n)
    (h : Spec.Select v c m ev cands S m') (t : TId c.n) (ht : S t = true) :
    ∃ tr, c.transAt t = some tr ∧ tr ∈ (c.state t.src).transitions ∧ tr.matches ev = true := by
  obtain ⟨st, hg, -, ho⟩ := h
  have hc := ho.1 t ht
  have hg' := (Spec.gather_iff c _ ev _ _ _ _).mp hg
  have := gather_mem c (ctxOf c m.snap.config) ev (c.atomics m.snap.config) [] m.ex t
  rw [hg'] at this
  rcases this hc with h' | ⟨a, -, tr, hmem, hmt⟩
  · simp at h'
  · obtain ⟨h1, h2⟩ := transAt_of_mem_chain a t tr hmem
    exact ⟨tr, h1, h2, hmt⟩

theorem exitInstrs_ok (C X : SSet c.n) (ev : Option String) :
    ∀ i ∈ c.exitInstrs C X, InstrOk c Good ev i := by
  intro i hi
  simp only [WFChart.exitInstrs, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_singleton] at hi
  obtain ⟨s, -, (⟨b, hb, rfl⟩ | rfl)⟩ := hi
  · exact Or.inr (Or.inl ⟨s, by simp [WFChart.blocks, hb]⟩)
  · trivial

theorem doneInstrs_ok (v : Variant) (cfg : SSet c.n) (s : Fin c.n) (ev : Option String) :
    ∀ i ∈ c.doneInstrs v cfg s, InstrOk c Good ev i := by
  intro i hi
  unfold WFChart.doneInstrs at hi
  split at hi
  · simp at hi
  · rename_i p hp'
    split at hi
    · simp at hi
    · simp only [List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨a, -, rfl⟩
      · exact ⟨s, p, hp', rfl, rfl⟩
      · exact ⟨a, rfl⟩

theorem entryInstrs_ok (v : Variant) (C1 entered : SSet c.n) (acc : EntryAcc c.n)
    (ev : Option String) : ∀ i ∈ c.entryInstrs v C1 entered acc, InstrOk c Good ev i := by
  intro i hi
  simp only [WFChart.entryInstrs, List.mem_flatMap] at hi
  obtain ⟨s, -, hi⟩ := hi
  simp only [List.mem_append] at hi
  rcases hi with (((h | h) | h) | h) | h
  · split at h
    · simp only [List.mem_map] at h
      obtain ⟨d, hd, rfl⟩ := h
      exact ⟨s, (List.mem_filter.mp hd).1⟩
    · simp at h
  · simp only [List.mem_map] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact Or.inr (Or.inl ⟨s, by simp [WFChart.blocks, hb]⟩)
  · split at h
    · simp only [List.mem_singleton] at h
      subst h
      exact Or.inr (Or.inl ⟨s, by simp [WFChart.blocks]⟩)
    · simp at h
  · simp only [List.mem_map] at h
    obtain ⟨p, -, rfl⟩ := h
    exact Or.inr (Or.inl ⟨p.2, by simp [WFChart.blocks]⟩)
  · split at h
    · exact doneInstrs_ok v _ s ev i h
    · simp at h

theorem apply_holds (hp : StepObligations c I Good) (v : Variant) (m : Mach D c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (m' : Mach D c.n)
    (hS : ∀ t, S t = true → ∃ tr, c.transAt t = some tr ∧ tr ∈ (c.state t.src).transitions ∧
      tr.matches ev = true)
    (h : Spec.Apply v c m cands S m') (hm : m.ex.Holds I ev) : m'.ex.Holds I ev := by
  obtain ⟨m₁, hr, rfl⟩ := h
  have := runI_holds hp ev hr ?_ hm
  · exact this
  intro i hi
  simp only [mkPlan, List.mem_append, List.mem_map] at hi
  rcases hi with (h | ⟨t, ht, rfl⟩) | h
  · exact exitInstrs_ok _ _ ev i h
  · obtain ⟨tr, h1, h2, h3⟩ := hS t (WFChart.mem_order c v cands S t ht)
    refine Or.inr (Or.inr ⟨t.src, tr, h2, h3, ?_⟩)
    simp [WFChart.bodyOf, h1]
  · exact entryInstrs_ok v _ _ _ ev i h

theorem microstep_holds (hp : StepObligations c I Good) (v : Variant) (m m' : Mach D c.n)
    (ev : Option String) (h : Spec.Microstep v c m ev m') (hm : m.ex.Holds I ev) :
    m'.ex.Holds I ev := by
  obtain ⟨cands, S, m₁, hs, -, ha⟩ := h
  exact apply_holds hp v m₁ ev cands S m' (select_matches v m ev cands S m₁ hs) ha
    (select_holds hp.cond v m ev cands S m₁ hs hm)

theorem noMicrostep_holds (hp : CondKeeps c I) (v : Variant) (m m' : Mach D c.n)
    (ev : Option String) (h : Spec.NoMicrostep v c m ev m') (hm : m.ex.Holds I ev) :
    m'.ex.Holds I ev := by
  obtain ⟨cands, S, hs, -⟩ := h
  exact select_holds hp v m ev cands S m' hs hm

/-! ## Stabilisation and macrosteps -/

theorem finish_holds (hp : Preserves c I Good) (m : Mach D c.n) (cfg : SSet c.n)
    (hm : m.ex.Holds I none) : (Harel.Core.finish c m cfg).ex.Holds I none := by
  have key : ∀ dd, (dd = none ∨ ∃ s, (c.state s).donedata = dd) →
      match EM.run (evalDone (D := D) (ctxOf c cfg) dd) m.ex with
      | (.ok _, st') => st'.Holds I none
      | (.error e, st') => (st'.raiseError e).Holds I none := by
    rintro dd (rfl | ⟨s, hs⟩)
    · exact hm
    · cases dd with
      | none => exact hm
      | some dd => exact hp.finish none _ s m.ex hm dd hs
  have hfd : finalDone c cfg = none ∨ ∃ s, (c.state s).donedata = finalDone c cfg := by
    unfold finalDone
    cases (cfg.toList.find? fun s => c.kind s == .final && c.parent s == some c.root) with
    | none => exact Or.inl rfl
    | some s => exact Or.inr ⟨s, rfl⟩
  have := key _ hfd
  unfold Harel.Core.finish
  split
  · rename_i v st he
    rw [he] at this
    exact this
  · rename_i e st he
    rw [he] at this
    exact this

theorem externalInstrs_ok (s : Snapshot D c.n) (e : Event D.Val) (he : Good e) (ev : Option String) :
    ∀ i ∈ externalInstrs c s e, InstrOk c Good ev i := by
  intro i hi
  simp only [externalInstrs, List.mem_flatMap, List.mem_append] at hi
  obtain ⟨inv, -, h | h⟩ := hi
  · split at h
    · simp only [List.mem_singleton] at h
      subst h
      cases hk : (c.state inv.state).invokes[inv.index]? with
      | none => exact Or.inl (by simp)
      | some iv =>
        refine Or.inr (Or.inl ⟨inv.state, ?_⟩)
        simp only [Option.map_some, Option.getD_some]
        simp only [WFChart.blocks, List.mem_append, List.mem_map]
        exact Or.inr ⟨iv, List.mem_of_getElem? hk, rfl⟩
    · simp at h
  · split at h
    · simp only [List.mem_singleton] at h
      subst h
      exact ⟨_, e, rfl, he⟩
    · simp at h

theorem invokeInstrs_ok (s : Snapshot D c.n) (ev : Option String) :
    ∀ i ∈ invokeInstrs c s, InstrOk c Good ev i := by
  intro i hi
  simp only [invokeInstrs, List.mem_flatMap, List.mem_map] at hi
  obtain ⟨st, -, p, hp', rfl⟩ := hi
  have := (mem_zipIdx_getElem? _ 0 p hp').1
  simpa [InstrOk] using this

theorem settle_holds (hp : Preserves c I Good) (v : Variant) :
    ∀ {m : Mach D c.n} {k : Nat} {m' : Mach D c.n},
      Spec.Settle v c m k m' → m.ex.Holds I none → m'.ex.Holds I none
  | m, _, _, .halt _ hr, hm =>
    finish_holds hp _ _ (runI_holds hp.toStepObligations none hr (exitInstrs_ok _ _ none) hm)
  | _, _, _, .isDone _, hm => hm
  | _, _, _, .eventless _ hμ hs, hm => settle_holds hp v hs (microstep_holds hp.toStepObligations v _ _ none hμ hm)
  | _, _, _, .internal (m₁ := m₁) (e := e) (q := q) _ hn hq hμ hs, hm => by
    have h1 := noMicrostep_holds hp.cond v _ _ none hn hm
    have h1' : I none m₁.snap.store (e :: q) m₁.effs := hq ▸ h1
    obtain ⟨hg, h2⟩ := hp.pop none _ e q _ h1'
    have h3 : (m₁.pop.bind e).ex.Holds I (some e.name) := by
      show I (some e.name) (D.bindEvent m₁.snap.store e) m₁.snap.internal.tail m₁.effs
      rw [hq]
      exact hp.bind none _ q _ e h2 hg
    exact settle_holds hp v hs (hp.weaken _ _ _ _ (microstep_holds hp.toStepObligations v _ _ _ hμ h3))
  | _, _, _, .internalIgnored (m₁ := m₁) (e := e) (q := q) _ hn hq hμ hs, hm => by
    have h1 := noMicrostep_holds hp.cond v _ _ none hn hm
    have h1' : I none m₁.snap.store (e :: q) m₁.effs := hq ▸ h1
    obtain ⟨hg, h2⟩ := hp.pop none _ e q _ h1'
    have h3 : (m₁.pop.bind e).ex.Holds I (some e.name) := by
      show I (some e.name) (D.bindEvent m₁.snap.store e) m₁.snap.internal.tail m₁.effs
      rw [hq]
      exact hp.bind none _ q _ e h2 hg
    exact settle_holds hp v hs (hp.weaken _ _ _ _ (noMicrostep_holds hp.cond v _ _ _ hμ h3))
  | _, _, _, .invokeMore _ hn _ hr _ hs, hm => by
    have := runI_holds hp.toStepObligations none hr (invokeInstrs_ok _ none) (noMicrostep_holds hp.cond v _ _ none hn hm)
    exact settle_holds hp v hs this
  | _, _, _, .stable _ hn _ hr _, hm => by
    have := runI_holds hp.toStepObligations none hr (invokeInstrs_ok _ none) (noMicrostep_holds hp.cond v _ _ none hn hm)
    exact this

end Preserves

namespace Spec

/-- **Macrostep invariants.** When every piece of the chart keeps the invariant `I` and the
external event is admitted, a macrostep from a snapshot whose store and internal queue satisfy
`I` ends in one that does, with effects that satisfy it too. -/
-- @tg: implements:: [[openspec:step-semantics#Macrostep Invariants]]
theorem macrostep_preserves {v : Variant} {c : WFChart D} {I : Invariant D}
    {Good : Event D.Val → Prop} (hp : Preserves c I Good) {s s' : Snapshot D c.n}
    {e : Event D.Val} {k : Nat} {effs : List (Effect D.Val)}
    (hs : I none s.store s.internal []) (he : Good e) (h : MacrostepN v c s e k s' effs) :
    I none s'.store s'.internal effs := by
  cases h with
  | notRunning _ => exact hs
  | taken _ hr hμ hst =>
    have h0 : (Mach.bind ⟨s, []⟩ e).ex.Holds I (some e.name) := hp.bind none _ _ _ e hs he
    have h1 := Preserves.runI_holds hp.toStepObligations _ hr (Preserves.externalInstrs_ok s e he _) h0
    exact Preserves.settle_holds hp v hst
      (hp.weaken _ _ _ _ (Preserves.microstep_holds hp.toStepObligations v _ _ _ hμ h1))
  | ignored _ hr hμ hst =>
    have h0 : (Mach.bind ⟨s, []⟩ e).ex.Holds I (some e.name) := hp.bind none _ _ _ e hs he
    have h1 := Preserves.runI_holds hp.toStepObligations _ hr (Preserves.externalInstrs_ok s e he _) h0
    exact Preserves.settle_holds hp v hst
      (hp.weaken _ _ _ _ (Preserves.noMicrostep_holds hp.cond v _ _ _ hμ h1))

/-- A macrostep of the interpreter keeps every invariant the chart preserves. -/
theorem macrostep_preserves_interp {fuel : Nat} {v : Variant} {c : WFChart D} {I : Invariant D}
    {Good : Event D.Val → Prop} (hp : Preserves c I Good) {s s' : Snapshot D c.n}
    {e : Event D.Val} {effs : List (Effect D.Val)}
    (hs : I none s.store s.internal []) (he : Good e)
    (h : Interp.macrostep fuel v c s e = .ok s' effs) : I none s'.store s'.internal effs := by
  obtain ⟨k, -, hk⟩ := Interp.macrostep_sound fuel v c s s' e effs h
  exact macrostep_preserves hp hs he hk

end Spec

end Harel.Core
