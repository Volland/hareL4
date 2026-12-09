import Harel.System.State

/-!
# Theorems of the system layer

`Good` collects what every reachable system satisfies: session numbers are fresh, a session
ends at most once and only while live, delayed sends are numbered below `nextSeq`, and a
cancelled send is neither pending nor delivered afterwards. `AllLegal` says every session's
configuration is legal. Each primitive change of `Harel.System.State` keeps both, so every
`SystemStep` does, which gives `cancelled_never_delivered`, `doneInvoke_at_most_once`,
`no_done_after_cancel` and `step_legal`.
-/

namespace Harel.System

open Harel.Core

variable {D : Datamodel}

/-- Every session of `σ` has a legal configuration. -/
def AllLegal (σ : Sys D) : Prop := ∀ x ∈ σ.sessions, Legal x.chart x.snap.config

/-- The invariants of the system's numbering and trace. -/
structure Good (σ : Sys D) : Prop where
  liveLt : ∀ n, σ.isLive n = true → n < σ.nextNum
  endedOnce : ∀ n, σ.trace.countP (Note.ends n) ≤ 1
  endedGone : ∀ n, (σ.isLive n = true ∨ σ.nextNum ≤ n) → σ.trace.countP (Note.ends n) = 0
  timerLt : ∀ t ∈ σ.timers, t.seq < σ.nextSeq
  cancelled : ∀ newer q older, σ.trace = newer ++ Note.cancel q :: older →
    Note.deliver q ∉ newer ∧ (∀ t ∈ σ.timers, t.seq ≠ q) ∧ q < σ.nextSeq

theorem split_cons {α : Type} {a b : α} {l newer older : List α}
    (h : a :: l = newer ++ b :: older) :
    (newer = [] ∧ a = b ∧ l = older) ∨ ∃ newer', newer = a :: newer' ∧ l = newer' ++ b :: older := by
  cases newer with
  | nil => simp only [List.nil_append, List.cons.injEq] at h; exact Or.inl ⟨rfl, h.1, h.2⟩
  | cons y ys =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact Or.inr ⟨ys, by rw [h.1], h.2⟩

namespace Sys

theorem isLive_iff (σ : Sys D) (n : Nat) :
    σ.isLive n = true ↔ (∃ x ∈ σ.sessions, x.num = n) ∨ (∃ p ∈ σ.pending, p.num = n) := by
  simp [isLive, List.any_eq_true]

/-! ## Primitives keep the invariants -/

/-- Recording a note that neither ends a session nor delivers or cancels a send. -/
theorem good_push {σ : Sys D} (x : Note D.Val) (hp : x.plain = true) (he : ∀ n, x.ends n = false)
    (h : Good σ) : Good (σ.push x) where
  liveLt := h.liveLt
  endedOnce n := by simp only [push, List.countP_cons, he, Bool.false_eq_true, ite_false]; exact h.endedOnce n
  endedGone n hn := by
    simp only [push, List.countP_cons, he, Bool.false_eq_true, ite_false]; exact h.endedGone n hn
  timerLt := h.timerLt
  cancelled newer q older hs := by
    rcases split_cons hs with ⟨-, e, -⟩ | ⟨newer', rfl, hs'⟩
    · subst e; cases hp
    · obtain ⟨h1, h2, h3⟩ := h.cancelled newer' q older hs'
      refine ⟨?_, h2, h3⟩
      intro hm
      rcases List.mem_cons.mp hm with e | e
      · subst e; cases hp
      · exact h1 e

theorem isLive_mapQueue (σ : Sys D) (n : Nat) (f : List (Event D.Val) → List (Event D.Val)) (m : Nat) :
    (σ.mapQueue n f).isLive m = σ.isLive m := by
  simp only [isLive, mapQueue, List.any_map]
  congr 2
  funext x
  simp only [Function.comp_apply]
  split <;> rfl

theorem good_mapQueue {σ : Sys D} (n : Nat) (f : List (Event D.Val) → List (Event D.Val))
    (h : Good σ) : Good (σ.mapQueue n f) where
  liveLt m hm := by rw [isLive_mapQueue] at hm; exact h.liveLt m hm
  endedOnce := h.endedOnce
  endedGone m hm := by rw [isLive_mapQueue] at hm; exact h.endedGone m hm
  timerLt := h.timerLt
  cancelled := h.cancelled

theorem legal_mapQueue {σ : Sys D} (n : Nat) (f : List (Event D.Val) → List (Event D.Val))
    (h : AllLegal σ) : AllLegal (σ.mapQueue n f) := by
  intro x hx
  simp only [mapQueue, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  by_cases e : (y.num == n) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true e)]; exact h y hy
  · rw [ite_eq_right_of_eq_false _ _ (eq_false e)]; exact h y hy

theorem good_addTimer {σ : Sys D} (due owner : Nat) (sid : String) (dest : Nat) (e : Event D.Val)
    (h : Good σ) : Good (σ.addTimer due owner sid dest e) where
  liveLt := h.liveLt
  endedOnce := h.endedOnce
  endedGone := h.endedGone
  timerLt t ht := by
    simp only [addTimer, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact Nat.lt_succ_of_lt (h.timerLt t ht)
    · exact Nat.lt_succ_self _
  cancelled newer q older hs := by
    obtain ⟨h1, h2, h3⟩ := h.cancelled newer q older hs
    refine ⟨h1, ?_, Nat.lt_succ_of_lt h3⟩
    intro t ht
    simp only [addTimer, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact h2 t ht
    · exact fun e => by simp only at e; omega

theorem good_cancelOne {σ : Sys D} (q : Nat) (h : Good σ) : Good (σ.cancelOne q) := by
  unfold cancelOne
  split
  · rename_i hq
    obtain ⟨t₀, ht₀, hq₀⟩ := List.any_eq_true.mp hq
    simp only [beq_iff_eq] at hq₀
    exact {
      liveLt := h.liveLt
      endedOnce n := by
        simp only [push, dropTimer, List.countP_cons, Note.ends, Bool.false_eq_true, ite_false]
        exact h.endedOnce n
      endedGone n hn := by
        simp only [push, dropTimer, List.countP_cons, Note.ends, Bool.false_eq_true, ite_false]
        exact h.endedGone n hn
      timerLt t ht := h.timerLt t (List.mem_filter.mp ht).1
      cancelled newer q' older hs := by
        rcases split_cons hs with ⟨rfl, e, -⟩ | ⟨newer', rfl, hs'⟩
        · cases e
          refine ⟨List.not_mem_nil, ?_, hq₀ ▸ h.timerLt t₀ ht₀⟩
          intro t ht
          have := (List.mem_filter.mp ht).2
          simp only [bne_iff_ne, ne_eq] at this
          exact this
        · obtain ⟨h1, h2, h3⟩ := h.cancelled newer' q' older hs'
          refine ⟨?_, fun t ht => h2 t (List.mem_filter.mp ht).1, h3⟩
          intro hm
          rcases List.mem_cons.mp hm with e | e
          · cases e
          · exact h1 e }
  · exact h

theorem good_fireOne {σ : Sys D} (t : Timer D) (h : Good σ) : Good (σ.fireOne t) := by
  unfold fireOne
  split
  · rename_i hq
    obtain ⟨t₀, ht₀, hq₀⟩ := List.any_eq_true.mp hq
    simp only [beq_iff_eq] at hq₀
    apply good_mapQueue
    exact {
      liveLt := h.liveLt
      endedOnce n := by
        simp only [push, dropTimer, List.countP_cons, Note.ends, Bool.false_eq_true, ite_false]
        exact h.endedOnce n
      endedGone n hn := by
        simp only [push, dropTimer, List.countP_cons, Note.ends, Bool.false_eq_true, ite_false]
        exact h.endedGone n hn
      timerLt u hu := h.timerLt u (List.mem_filter.mp hu).1
      cancelled newer q older hs := by
        rcases split_cons hs with ⟨rfl, e, -⟩ | ⟨newer', rfl, hs'⟩
        · cases e
        · obtain ⟨h1, h2, h3⟩ := h.cancelled newer' q older hs'
          refine ⟨?_, fun u hu => h2 u (List.mem_filter.mp hu).1, h3⟩
          intro hm
          rcases List.mem_cons.mp hm with e | e
          · cases e; exact h2 t₀ ht₀ hq₀
          · exact h1 e }
  · exact h

theorem legal_fireOne {σ : Sys D} (t : Timer D) (h : AllLegal σ) : AllLegal (σ.fireOne t) := by
  unfold fireOne
  split
  · exact legal_mapQueue _ _ h
  · exact h

theorem isLive_addPending (σ : Sys D) (parent : Option Nat) (id : Option String) (c : WFChart D)
    (params : Option D.Val) (m : Nat) :
    (σ.addPending parent id c params).isLive m = true ↔ σ.isLive m = true ∨ m = σ.nextNum := by
  simp only [isLive_iff, addPending, List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | ⟨p, hp | rfl, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
    · exact Or.inr rfl
  · rintro ((h | ⟨p, hp, rfl⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨p, Or.inl hp, rfl⟩
    · exact Or.inr ⟨_, Or.inr rfl, rfl⟩

theorem good_addPending {σ : Sys D} (parent : Option Nat) (id : Option String) (c : WFChart D)
    (params : Option D.Val) (h : Good σ) : Good (σ.addPending parent id c params) where
  liveLt m hm := by
    rcases (isLive_addPending σ parent id c params m).mp hm with hm | rfl
    · exact Nat.lt_succ_of_lt (h.liveLt m hm)
    · exact Nat.lt_succ_self _
  endedOnce := h.endedOnce
  endedGone m hm := by
    show σ.trace.countP _ = 0
    rcases hm with hm | hm
    · rcases (isLive_addPending σ parent id c params m).mp hm with hm | rfl
      · exact h.endedGone m (Or.inl hm)
      · exact h.endedGone _ (Or.inr (Nat.le_refl _))
    · exact h.endedGone m (Or.inr (Nat.le_of_succ_le hm))
  timerLt := h.timerLt
  cancelled := h.cancelled

theorem isLive_endOne_of_ne {σ : Sys D} {n m : Nat}
    (hm : ({ σ with sessions := σ.sessions.filter (·.num != n),
                    pending := σ.pending.filter (·.num != n),
                    timers := σ.timers.filter (·.owner != n) } : Sys D).isLive m = true) :
    σ.isLive m = true ∧ m ≠ n := by
  simp only [isLive_iff, List.mem_filter, bne_iff_ne, ne_eq] at hm ⊢
  rcases hm with ⟨x, ⟨hx, hxn⟩, rfl⟩ | ⟨p, ⟨hp, hpn⟩, rfl⟩
  · exact ⟨Or.inl ⟨x, hx, rfl⟩, hxn⟩
  · exact ⟨Or.inr ⟨p, hp, rfl⟩, hpn⟩

theorem good_endOne {σ : Sys D} (n : Nat) (done : Bool) (h : Good σ) : Good (σ.endOne n done) := by
  unfold endOne
  split
  · rename_i hn
    have hends : ∀ m, (if done then (Note.done n : Note D.Val) else .cancelled n).ends m = (n == m) := by
      intro m; cases done <;> rfl
    exact {
      liveLt := fun m hm => h.liveLt m (isLive_endOne_of_ne hm).1
      endedOnce := fun m => by
        simp only [push, List.countP_cons, hends]
        by_cases e : n = m
        · subst e; rw [h.endedGone n (Or.inl hn)]; simp
        · simp only [beq_iff_eq, e, ite_false]; exact h.endedOnce m
      endedGone := fun m hm => by
        simp only [push] at hm
        simp only [push, List.countP_cons, hends]
        rcases hm with hm | hm
        · obtain ⟨hm, hne⟩ := isLive_endOne_of_ne hm
          simp only [beq_iff_eq, Ne.symm hne, ite_false, Nat.add_zero]
          exact h.endedGone m (Or.inl hm)
        · have hlt := h.liveLt n hn
          have hne : n ≠ m := by omega
          simp only [beq_iff_eq, hne, ite_false, Nat.add_zero]
          exact h.endedGone m (Or.inr hm)
      timerLt := fun t ht => h.timerLt t (List.mem_filter.mp ht).1
      cancelled := fun newer q older hs => by
        rcases split_cons hs with ⟨-, e, -⟩ | ⟨newer', rfl, hs'⟩
        · cases done <;> cases e
        · obtain ⟨h1, h2, h3⟩ := h.cancelled newer' q older hs'
          refine ⟨?_, fun t ht => h2 t (List.mem_filter.mp ht).1, h3⟩
          intro hm
          rcases List.mem_cons.mp hm with e | e
          · cases done <;> cases e
          · exact h1 e }
  · exact h

theorem legal_endOne {σ : Sys D} (n : Nat) (done : Bool) (h : AllLegal σ) :
    AllLegal (σ.endOne n done) := by
  unfold endOne
  split
  · intro x hx
    exact h x (List.mem_filter.mp hx).1
  · exact h

theorem isLive_admit (σ : Sys D) (p : Pending D) (s : Snapshot D p.chart.n) (m : Nat) :
    (σ.admit p s).isLive m = true ↔ σ.isLive m = true := by
  unfold admit
  split
  · rename_i hp
    obtain ⟨p₀, hp₀, hq₀⟩ := List.any_eq_true.mp hp
    simp only [beq_iff_eq] at hq₀
    simp only [isLive_iff, List.mem_append, List.mem_singleton, List.mem_filter, bne_iff_ne,
      ne_eq]
    constructor
    · rintro (⟨x, hx | rfl, rfl⟩ | ⟨q, ⟨hq, -⟩, rfl⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨p₀, hp₀, hq₀⟩
      · exact Or.inr ⟨q, hq, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact Or.inl ⟨x, Or.inl hx, rfl⟩
      · by_cases e : q.num = p.num
        · exact Or.inl ⟨_, Or.inr rfl, e.symm⟩
        · exact Or.inr ⟨q, ⟨hq, e⟩, rfl⟩
  · exact Iff.rfl

theorem good_admit {σ : Sys D} (p : Pending D) (s : Snapshot D p.chart.n) (h : Good σ) :
    Good (σ.admit p s) := by
  have ht : (σ.admit p s).trace = σ.trace ∧ (σ.admit p s).timers = σ.timers ∧
      (σ.admit p s).nextNum = σ.nextNum ∧ (σ.admit p s).nextSeq = σ.nextSeq := by
    unfold admit; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := ht
  exact {
    liveLt := fun m hm => h3 ▸ h.liveLt m ((isLive_admit σ p s m).mp hm)
    endedOnce := fun m => h1 ▸ h.endedOnce m
    endedGone := fun m hm => h1 ▸ h.endedGone m (by rw [h3] at hm; exact hm.imp_left (isLive_admit σ p s m).mp)
    timerLt := fun t ht => h4 ▸ h.timerLt t (h2 ▸ ht)
    cancelled := fun newer q older hs => by
      rw [h2, h4]; exact h.cancelled newer q older (h1 ▸ hs) }

theorem legal_admit {σ : Sys D} (p : Pending D) (s : Snapshot D p.chart.n)
    (hs : Legal p.chart s.config) (h : AllLegal σ) : AllLegal (σ.admit p s) := by
  unfold admit
  split
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h x hx
    · exact hs
  · exact h

theorem isLive_setSession (σ : Sys D) (x : Session D) (m : Nat) :
    (σ.setSession x).isLive m = σ.isLive m := by
  simp only [isLive, setSession, List.any_map]
  congr 2
  funext y
  simp only [Function.comp_apply]
  split
  · rename_i e; simp only [beq_iff_eq] at e; rw [e]
  · rfl

theorem good_setSession {σ : Sys D} (x : Session D) (h : Good σ) : Good (σ.setSession x) where
  liveLt m hm := by rw [isLive_setSession] at hm; exact h.liveLt m hm
  endedOnce := h.endedOnce
  endedGone m hm := by rw [isLive_setSession] at hm; exact h.endedGone m hm
  timerLt := h.timerLt
  cancelled := h.cancelled

theorem legal_setSession {σ : Sys D} (x : Session D) (hx : Legal x.chart x.snap.config)
    (h : AllLegal σ) : AllLegal (σ.setSession x) := by
  intro y hy
  simp only [setSession, List.mem_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  by_cases e : (z.num == x.num) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true e)]; exact hx
  · rw [ite_eq_right_of_eq_false _ _ (eq_false e)]; exact h z hz

/-! ## Composite changes keep the invariants -/

theorem good_foldl {α : Type} (l : List α) (F : Sys D → α → Sys D)
    (hF : ∀ σ a, Good σ → Good (F σ a)) {σ : Sys D} (h : Good σ) : Good (l.foldl F σ) := by
  induction l generalizing σ with
  | nil => exact h
  | cons a l ih => exact ih (hF σ a h)

theorem legal_foldl {α : Type} (l : List α) (F : Sys D → α → Sys D)
    (hF : ∀ σ a, AllLegal σ → AllLegal (F σ a)) {σ : Sys D} (h : AllLegal σ) :
    AllLegal (l.foldl F σ) := by
  induction l generalizing σ with
  | nil => exact h
  | cons a l ih => exact ih (hF σ a h)

theorem good_cancelSends {σ : Sys D} (owner : Nat) (sid : String) (h : Good σ) :
    Good (σ.cancelSends owner sid) := by
  unfold cancelSends
  generalize (List.map _ _) = qs
  induction qs generalizing σ with
  | nil => exact h
  | cons q qs ih => exact ih (good_cancelOne q h)

theorem legal_cancelSends {σ : Sys D} (owner : Nat) (sid : String) (h : AllLegal σ) :
    AllLegal (σ.cancelSends owner sid) := by
  unfold cancelSends
  generalize (List.map _ _) = qs
  induction qs generalizing σ with
  | nil => exact h
  | cons q qs ih =>
    apply ih
    unfold cancelOne
    split
    · exact h
    · exact h

theorem good_prune {σ : Sys D} (f : Nat) (h : Good σ) : Good (σ.prune f) := by
  induction f generalizing σ with
  | zero => exact h
  | succ f ih =>
    unfold prune
    split
    · exact ih (good_endOne _ _ h)
    · exact h

theorem legal_prune {σ : Sys D} (f : Nat) (h : AllLegal σ) : AllLegal (σ.prune f) := by
  induction f generalizing σ with
  | zero => exact h
  | succ f ih =>
    unfold prune
    split
    · exact ih (legal_endOne _ _ h)
    · exact h

theorem good_endTree {σ : Sys D} (n : Nat) (done : Bool) (h : Good σ) : Good (σ.endTree n done) :=
  good_prune _ (good_endOne n done h)

theorem legal_endTree {σ : Sys D} (n : Nat) (done : Bool) (h : AllLegal σ) :
    AllLegal (σ.endTree n done) :=
  legal_prune _ (legal_endOne n done h)

theorem good_perform (host : Host D) (me : Session D) {σ : Sys D} (eff : Effect D.Val)
    (h : Good σ) : Good (σ.perform host me eff) := by
  cases eff with
  | send ev target type sid delay data exposed =>
    simp only [perform]
    split
    · exact h
    · split
      · exact good_mapQueue _ _ h
      · exact good_addTimer _ _ _ _ _ h
  | cancel sid => exact good_cancelSends _ _ h
  | invoke id type src data content af =>
    simp only [perform]
    split
    · split
      · exact good_addPending _ _ _ _ h
      · exact good_mapQueue _ _ h
    · split
      · exact good_foldl _ _ (fun _ _ h => good_mapQueue _ _ h) h
      · exact good_mapQueue _ _ h
  | uninvoke id =>
    simp only [perform]
    split
    · exact good_endTree _ _ h
    · exact h
  | forward id ev =>
    simp only [perform]
    split
    · exact good_mapQueue _ _ h
    · exact h
  | log label value => exact good_push _ rfl (fun _ => rfl) h

theorem legal_perform (host : Host D) (me : Session D) {σ : Sys D} (eff : Effect D.Val)
    (h : AllLegal σ) : AllLegal (σ.perform host me eff) := by
  cases eff with
  | send ev target type sid delay data exposed =>
    simp only [perform]
    split
    · exact h
    · split
      · exact legal_mapQueue _ _ h
      · exact h
  | cancel sid => exact legal_cancelSends _ _ h
  | invoke id type src data content af =>
    simp only [perform]
    split
    · split
      · exact h
      · exact legal_mapQueue _ _ h
    · split
      · exact legal_foldl _ _ (fun _ _ h => legal_mapQueue _ _ h) h
      · exact legal_mapQueue _ _ h
  | uninvoke id =>
    simp only [perform]
    split
    · exact legal_endTree _ _ h
    · exact h
  | forward id ev =>
    simp only [perform]
    split
    · exact legal_mapQueue _ _ h
    · exact h
  | log label value => exact h

theorem good_performAll (host : Host D) (me : Session D) (effs : List (Effect D.Val)) {σ : Sys D}
    (h : Good σ) : Good (effs.foldl (perform host me) σ) := by
  induction effs generalizing σ with
  | nil => exact h
  | cons e es ih => exact ih (good_perform host me e h)

theorem legal_performAll (host : Host D) (me : Session D) (effs : List (Effect D.Val))
    {σ : Sys D} (h : AllLegal σ) : AllLegal (effs.foldl (perform host me) σ) := by
  induction effs generalizing σ with
  | nil => exact h
  | cons e es ih => exact ih (legal_perform host me e h)

theorem good_conclude {σ : Sys D} (me : Session D) (st : Status D.Val) (h : Good σ) :
    Good (σ.conclude me st) := by
  unfold conclude
  split
  · split
    · exact good_mapQueue _ _ (good_endTree _ _ h)
    · exact good_endTree _ _ h
  · exact h

theorem legal_conclude {σ : Sys D} (me : Session D) (st : Status D.Val) (h : AllLegal σ) :
    AllLegal (σ.conclude me st) := by
  unfold conclude
  split
  · split
    · exact legal_mapQueue _ _ (legal_endTree _ _ h)
    · exact legal_endTree _ _ h
  · exact h

end Sys

/-! ## System steps keep the invariants -/

/-- Every system step keeps the numbering and trace invariants. -/
theorem step_good {host : Host D} {v : Variant} {σ σ' : Sys D} (hs : SystemStep host v σ σ')
    (h : Good σ) : Good σ' := by
  cases hs with
  | boot _ _ =>
    exact Sys.good_conclude _ _ (Sys.good_performAll _ _ _ (Sys.good_admit _ _ h))
  | fire _ _ => exact Sys.good_fireOne _ h
  | macrostep _ _ _ _ _ =>
    exact Sys.good_conclude _ _ (Sys.good_performAll _ _ _
      (Sys.good_push _ rfl (fun _ => rfl) (Sys.good_setSession _ h)))
  | tick _ _ _ _ => exact { h with }

/-- Every system step keeps every session of the tree in a legal configuration. -/
-- @tg: implements:: [[openspec:system-layer#Session Legality]]
theorem step_legal {host : Host D} {v : Variant} {σ σ' : Sys D} (hs : SystemStep host v σ σ')
    (h : AllLegal σ) : AllLegal σ' := by
  cases hs with
  | boot _ hst =>
    exact Sys.legal_conclude _ _ (Sys.legal_performAll _ _ _
      (Sys.legal_admit _ _ (Spec.startFrom_legal _ _ _ _ _ hst) h))
  | fire _ _ => exact Sys.legal_fireOne _ h
  | @macrostep x e rest s' effs _ _ hr _ hm =>
    apply Sys.legal_conclude _ _ (Sys.legal_performAll _ _ _ _)
    intro y hy
    apply Sys.legal_setSession _ _ h y hy
    have hx : x ∈ σ.sessions := List.mem_of_find?_eq_some hr
    exact Spec.macrostep_legal _ _ _ _ _ _ hm (h x hx)
  | tick _ _ _ _ => exact h

/-- A step the executable system takes is a relational system step. -/
-- @tg: implements:: [[openspec:system-layer#System State]]
theorem step_sound (host : Host D) (fuel : Nat) (v : Variant) (σ σ' : Sys D)
    (h : step host fuel v σ = .step σ') : SystemStep host v σ σ' := by
  unfold step at h
  split at h
  · rename_i p rest hp
    split at h
    · rename_i s effs hs
      cases h
      obtain ⟨k, -, hk⟩ := Interp.startFrom_sound fuel v p.chart _ s effs hs
      exact .boot hp ⟨k, hk⟩
    · cases h
  · rename_i hp
    split at h
    · rename_i t ht; cases h; exact .fire hp ht
    · rename_i ht
      split at h
      · rename_i x hx
        split at h
        · rename_i e rest hq
          split at h
          · rename_i s' effs hm
            cases h
            obtain ⟨k, -, hk⟩ := Interp.macrostep_sound fuel v x.chart _ s' e effs hm
            exact .macrostep hp ht hx hq ⟨k, hk⟩
          · cases h
        · cases h
      · rename_i hx
        split at h
        · rename_i t hn; cases h; exact .tick hp ht hx hn
        · cases h

theorem good_init (c : WFChart D) : Good (Sys.init c) where
  liveLt n hn := by
    simp only [Sys.isLive_iff, Sys.init, List.not_mem_nil, false_and, exists_false,
      List.mem_singleton, exists_eq_left, false_or] at hn
    subst hn; exact Nat.zero_lt_one
  endedOnce _ := by simp [Sys.init]
  endedGone _ _ := by simp [Sys.init]
  timerLt _ ht := by simp [Sys.init] at ht
  cancelled newer q older hs := by simp [Sys.init] at hs

theorem reachable_good {host : Host D} {v : Variant} {c : WFChart D} {σ : Sys D}
    (h : Reachable host v c σ) : Good σ ∧ AllLegal σ := by
  induction h with
  | init => exact ⟨good_init c, fun x hx => by simp [Sys.init] at hx⟩
  | step _ hs ih => exact ⟨step_good hs ih.1, step_legal hs ih.2⟩

/-! ## The system theorems -/

/-- A cancelled delayed send is never delivered after its cancellation. -/
-- @tg: implements:: [[openspec:system-layer#Delays And Cancel]]
theorem cancelled_never_delivered {host : Host D} {v : Variant} {c : WFChart D} {σ : Sys D}
    (h : Reachable host v c σ) (newer older : List (Note D.Val)) (q : Nat)
    (hs : σ.trace = newer ++ .cancel q :: older) : Note.deliver q ∉ newer :=
  ((reachable_good h).1.cancelled newer q older hs).1

/-- Every session ends (finishing or cancelled) at most once. -/
theorem ended_at_most_once {host : Host D} {v : Variant} {c : WFChart D} {σ : Sys D}
    (h : Reachable host v c σ) (n : Nat) : σ.trace.countP (Note.ends n) ≤ 1 :=
  (reachable_good h).1.endedOnce n

/-- Each child session instance delivers `done.invoke` at most once: it finishes at most once. -/
-- @tg: implements:: [[openspec:system-layer#SCXML Invoke]]
theorem doneInvoke_at_most_once {host : Host D} {v : Variant} {c : WFChart D} {σ : Sys D}
    (h : Reachable host v c σ) (n : Nat) : σ.trace.countP (Note.isDone n) ≤ 1 := by
  refine Nat.le_trans (List.countP_mono_left fun x _ hx => ?_) (ended_at_most_once h n)
  cases x <;> simp_all [Note.isDone, Note.ends]

theorem two_le_countP {α : Type} {p : α → Bool} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) (hpa : p a = true) (hpb : p b = true) : 2 ≤ l.countP p := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  rw [List.countP_append, List.countP_cons, hpa]
  simp only [ite_true]
  rcases List.mem_append.mp hb with hb | hb
  · have := List.countP_pos_iff.mpr ⟨b, hb, hpb⟩; omega
  · rcases List.mem_cons.mp hb with e | hb
    · exact absurd e.symm hne
    · have := List.countP_pos_iff.mpr ⟨b, hb, hpb⟩; omega

/-- A child session instance that was cancelled never finishes: no `done.invoke` follows its
cancellation, and none preceded it. -/
-- @tg: implements:: [[openspec:system-layer#SCXML Invoke]]
theorem no_done_after_cancel {host : Host D} {v : Variant} {c : WFChart D} {σ : Sys D}
    (h : Reachable host v c σ) (n : Nat) (hc : Note.cancelled n ∈ σ.trace) :
    Note.done n ∉ σ.trace := by
  intro hd
  have := two_le_countP (p := Note.ends n) hc hd (fun e => by cases e) (by simp [Note.ends]) (by simp [Note.ends])
  have := ended_at_most_once h n
  omega

end Harel.System
