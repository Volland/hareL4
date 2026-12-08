import Harel.Core.Select

/-!
# The optimal transition set: greedy computation and uniqueness

`greedy` sorts the candidates by priority (insertion sort, which the kernel can evaluate) and keeps each one that conflicts with none kept so
far. `greedy_optimal` proves the result is an optimal set, and `Spec.optimal_unique` proves an
optimal set is unique (the kernel of an acyclic conflict orientation), so the interpreter's set
is the one the specification describes.
-/

namespace Harel.Core

variable {D : Datamodel}

section Order

variable {n : Nat} (before : TId n → TId n → Bool) (hl : PriorityLaws before)
include hl

/-- The non-strict order of a priority, used to sort. -/
def leOf (a b : TId n) : Bool := !before b a

theorem leOf_trans (a b c : TId n) : leOf before a b = true → leOf before b c = true →
    leOf before a c = true := by
  simp only [leOf, Bool.not_eq_true']
  intro h1 h2
  cases h : before c a
  · rfl
  · by_cases hcb : c = b
    · subst hcb; rw [h1] at h; cases h
    · rcases hl.total c b hcb with h3 | h3
      · rw [h2] at h3; cases h3
      · have := hl.trans b c a h3 h; rw [h1] at this; cases this

theorem leOf_total (a b : TId n) : (leOf before a b || leOf before b a) = true := by
  simp only [leOf, Bool.or_eq_true, Bool.not_eq_true']
  cases h1 : before b a <;> cases h2 : before a b <;> simp
  have := hl.trans a b a h2 h1; rw [hl.irrefl] at this; cases this

theorem before_of_leOf (u t : TId n) (h : leOf before u t = true) (hne : u ≠ t) :
    before u t = true := by
  simp only [leOf, Bool.not_eq_true'] at h
  rcases hl.total u t hne with h' | h'
  · exact h'
  · rw [h] at h'; cases h'

end Order

section Sorting

variable {α : Type} (le : α → α → Bool)

/-- Insert into a sorted list. Structural, so the kernel evaluates it (unlike `mergeSort`). -/
def insertBy (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy x ys

/-- Insertion sort, structural so that charts can be run by `decide`. -/
def isort : List α → List α
  | [] => []
  | x :: xs => insertBy le x (isort xs)

theorem mem_insertBy (x z : α) : ∀ l : List α, z ∈ insertBy le x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertBy]
  | y :: ys => by
    unfold insertBy; split
    · simp
    · simp only [List.mem_cons, mem_insertBy x z ys]
      constructor <;> rintro (h | h | h) <;> simp [h]

theorem mem_isort (z : α) : ∀ l : List α, z ∈ isort le l ↔ z ∈ l
  | [] => by simp [isort]
  | x :: xs => by simp only [isort, mem_insertBy, mem_isort z xs, List.mem_cons]

variable (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
  (htotal : ∀ a b, (le a b || le b a) = true)
include htrans htotal

theorem pairwise_insertBy (x : α) : ∀ l : List α, l.Pairwise (fun a b => le a b = true) →
    (insertBy le x l).Pairwise (fun a b => le a b = true)
  | [], _ => by simp [insertBy]
  | y :: ys, h => by
    have hy := (List.pairwise_cons.mp h).1
    have hys := (List.pairwise_cons.mp h).2
    unfold insertBy; split
    · rename_i hxy
      refine List.Pairwise.cons ?_ h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact htrans _ _ _ hxy (hy z hz)
    · rename_i hxy
      have hyx : le y x = true := by
        have := htotal x y; simp only [Bool.or_eq_true] at this
        rcases this with h' | h'
        · exact absurd h' hxy
        · exact h'
      refine List.Pairwise.cons ?_ (pairwise_insertBy x ys hys)
      intro z hz
      rcases (mem_insertBy le x z ys).mp hz with rfl | hz
      · exact hyx
      · exact hy z hz

theorem pairwise_isort : ∀ l : List α, (isort le l).Pairwise (fun a b => le a b = true)
  | [] => by simp [isort]
  | x :: xs => pairwise_insertBy le htrans htotal x _ (pairwise_isort xs)

end Sorting

/-- Keep each candidate, in order, that conflicts with none already kept. -/
def keepStep {α : Type} (conf : α → α → Bool) (acc : List α) (t : α) : List α :=
  if acc.any (conf t) then acc else acc ++ [t]

/-- The interpreter's optimal set: candidates in priority order, kept greedily. -/
def greedy (v : Variant) (c : WFChart D) (cfg : SSet c.n) (hist : Vector (SSet c.n) c.n)
    (cands : List (TId c.n)) : List (TId c.n) :=
  (isort (leOf (v.policy.before c)) cands).foldl (keepStep (c.conflict cfg hist)) []

section Fold

variable {α : Type} (conf : α → α → Bool)

theorem fold_mono : ∀ (l acc : List α), ∀ x ∈ acc, x ∈ l.foldl (keepStep conf) acc
  | [], _, _, h => h
  | t :: l, acc, x, h => by
    simp only [List.foldl_cons]
    apply fold_mono l
    unfold keepStep; split
    · exact h
    · exact List.mem_append_left _ h

theorem fold_sub : ∀ (l acc : List α), ∀ x ∈ l.foldl (keepStep conf) acc, x ∈ acc ∨ x ∈ l
  | [], _, _, h => Or.inl h
  | t :: l, acc, x, h => by
    simp only [List.foldl_cons] at h
    rcases fold_sub l _ x h with h' | h'
    · unfold keepStep at h'; split at h'
      · exact Or.inl h'
      · rcases List.mem_append.mp h' with h'' | h''
        · exact Or.inl h''
        · simp at h''; subst h''; exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem fold_pairwise (hsym : ∀ a b, conf a b = conf b a) :
    ∀ (l acc : List α), (∀ x ∈ acc, ∀ y ∈ acc, x ≠ y → conf x y = false) →
      ∀ x ∈ l.foldl (keepStep conf) acc, ∀ y ∈ l.foldl (keepStep conf) acc, x ≠ y → conf x y = false
  | [], _, h => h
  | t :: l, acc, h => by
    simp only [List.foldl_cons]
    apply fold_pairwise hsym l
    unfold keepStep; split
    · exact h
    · rename_i hany
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hany
      intro x hx y hy hxy
      rcases List.mem_append.mp hx with hx1 | hx1 <;> rcases List.mem_append.mp hy with hy1 | hy1
      · exact h x hx1 y hy1 hxy
      · simp at hy1; subst hy1; rw [hsym]; exact hany x hx1
      · simp at hx1; subst hx1; exact hany y hy1
      · simp at hx1 hy1; subst hx1 hy1; exact absurd rfl hxy

theorem fold_omitted (le : α → α → Bool) :
    ∀ (l acc : List α), l.Pairwise (fun a b => le a b = true) →
      (∀ a ∈ acc, ∀ b ∈ l, le a b = true) →
      ∀ t ∈ l, t ∉ l.foldl (keepStep conf) acc →
        ∃ u ∈ l.foldl (keepStep conf) acc, conf t u = true ∧ le u t = true ∧ u ≠ t
  | [], _, _, _, t, ht, _ => by simp at ht
  | x :: l, acc, hp, hacc, t, ht, hnot => by
    simp only [List.foldl_cons] at hnot ⊢
    rcases List.mem_cons.mp ht with h | h
    · subst h
      unfold keepStep at hnot ⊢
      split at hnot
      · rename_i hany
        simp only [hany, ↓reduceIte] at hnot ⊢
        obtain ⟨u, hu, hc⟩ := List.any_eq_true.mp hany
        refine ⟨u, fold_mono conf l acc u hu, hc, hacc u hu _ (List.mem_cons_self ..), ?_⟩
        intro e; subst e
        exact hnot (fold_mono conf l acc u hu)
      · exact absurd (fold_mono conf l _ t (List.mem_append_right _ (List.mem_singleton_self _))) hnot
    · apply fold_omitted le l _ (List.pairwise_cons.mp hp).2 _ t h hnot
      intro a ha b hb
      unfold keepStep at ha; split at ha
      · exact hacc a ha b (List.mem_cons_of_mem _ hb)
      · rcases List.mem_append.mp ha with ha | ha
        · exact hacc a ha b (List.mem_cons_of_mem _ hb)
        · simp at ha; subst ha; exact (List.pairwise_cons.mp hp).1 b hb

end Fold

theorem WFChart.conflict_symm (c : WFChart D) (cfg : SSet c.n) (hist : Vector (SSet c.n) c.n)
    (t u : TId c.n) : c.conflict cfg hist t u = c.conflict cfg hist u t := by
  simp only [WFChart.conflict, Bool.and_comm]

/-- The greedy set is optimal. -/
theorem greedy_optimal (v : Variant) (c : WFChart D) (cfg : SSet c.n)
    (hist : Vector (SSet c.n) c.n) (cands : List (TId c.n)) :
    Spec.Optimal v c cfg hist cands (fun t => decide (t ∈ greedy v c cfg hist cands)) := by
  have hl := Policy.laws v.policy c
  have hsorted := pairwise_isort (leOf (v.policy.before c))
    (fun a b c' => leOf_trans _ hl a b c') (leOf_total _ hl) cands
  refine ⟨fun t ht => ?_, fun t u ht hu hne => ?_, fun t ht hS => ?_⟩
  · have := fold_sub (c.conflict cfg hist) _ [] t (of_decide_eq_true ht)
    simpa [mem_isort] using this
  · exact fold_pairwise (c.conflict cfg hist) (c.conflict_symm cfg hist) _ []
      (by simp) t (of_decide_eq_true ht) u (of_decide_eq_true hu) hne
  · have hnot : t ∉ greedy v c cfg hist cands := by simpa using hS
    obtain ⟨u, hu, hc, hle, hne⟩ := fold_omitted (c.conflict cfg hist) (leOf (v.policy.before c))
      _ [] hsorted (by simp) t ((mem_isort _ t cands).mpr ht) hnot
    exact ⟨u, decide_eq_true hu, hc, before_of_leOf _ hl u t hle hne⟩

namespace Spec

/-- An optimal set is unique: two optimal sets over the same candidates are equal. -/
theorem optimal_unique (v : Variant) (c : WFChart D) (cfg : SSet c.n)
    (hist : Vector (SSet c.n) c.n) (cands : List (TId c.n)) (S₁ S₂ : TId c.n → Bool)
    (h₁ : Optimal v c cfg hist cands S₁) (h₂ : Optimal v c cfg hist cands S₂) : S₁ = S₂ := by
  have hl := Policy.laws v.policy c
  let le := leOf (v.policy.before c)
  let L := isort le cands
  have hsorted : L.Pairwise (fun a b => le a b = true) := pairwise_isort le
    (fun a b c' => leOf_trans _ hl a b c') (leOf_total _ hl) cands
  have hagree : ∀ (M : List (TId c.n)), M.Pairwise (fun a b => le a b = true) →
      (∀ t ∈ M, ∀ u ∈ cands, v.policy.before c u t = true → u ∈ M ∨ S₁ u = S₂ u) →
      ∀ t ∈ M, S₁ t = S₂ t := by
    intro M
    induction M with
    | nil => intro _ _ t ht; simp at ht
    | cons x M ih =>
      intro hp hcl
      have hxM : ∀ y ∈ M, le x y = true := (List.pairwise_cons.mp hp).1
      -- a member of higher priority than `x` agrees
      have hpre : ∀ u ∈ cands, v.policy.before c u x = true → S₁ u = S₂ u := by
        intro u hu hb
        rcases hcl x (List.mem_cons_self ..) u hu hb with h | h
        · exfalso
          rcases List.mem_cons.mp h with h | h
          · subst h; rw [hl.irrefl] at hb; cases hb
          · have := hxM u h; simp only [le, leOf, Bool.not_eq_true'] at this; rw [this] at hb; cases hb
        · exact h
      have hx : S₁ x = S₂ x := by
        cases e₁ : S₁ x <;> cases e₂ : S₂ x
        · rfl
        · exfalso
          obtain ⟨u, hu, hc, hb⟩ := h₁.2.2 x (h₂.1 x e₂) e₁
          have hu2 : S₂ u = true := by rw [← hpre u (h₁.1 u hu) hb]; exact hu
          have hne : x ≠ u := fun e => by subst e; rw [hl.irrefl] at hb; cases hb
          rw [h₂.2.1 x u e₂ hu2 hne] at hc; cases hc
        · exfalso
          obtain ⟨u, hu, hc, hb⟩ := h₂.2.2 x (h₁.1 x e₁) e₂
          have hu1 : S₁ u = true := by rw [hpre u (h₂.1 u hu) hb]; exact hu
          have hne : x ≠ u := fun e => by subst e; rw [hl.irrefl] at hb; cases hb
          rw [h₁.2.1 x u e₁ hu1 hne] at hc; cases hc
        · rfl
      intro t ht
      rcases List.mem_cons.mp ht with h | h
      · subst h; exact hx
      · apply ih (List.pairwise_cons.mp hp).2 _ t h
        intro t' ht' u hu hb
        rcases hcl t' (List.mem_cons_of_mem _ ht') u hu hb with h' | h'
        · rcases List.mem_cons.mp h' with h'' | h''
          · subst h''; exact Or.inr hx
          · exact Or.inl h''
        · exact Or.inr h'
  funext t
  by_cases ht : t ∈ cands
  · apply hagree L hsorted _ t ((mem_isort le t cands).mpr ht)
    intro t' _ u hu _
    exact Or.inl ((mem_isort le u cands).mpr hu)
  · cases e₁ : S₁ t <;> cases e₂ : S₂ t
    · rfl
    · exact absurd (h₂.1 t e₂) ht
    · exact absurd (h₁.1 t e₁) ht
    · rfl

end Spec

end Harel.Core
