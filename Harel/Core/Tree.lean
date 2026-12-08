import Harel.Core.Chart

/-!
# Flattening the state tree

A chart's state tree is flattened in preorder (document order). Each node records its parent's
index, its depth and the size of its subtree, so the descendants of node `i` are exactly the
indices `j` with `i < j < i + size i`. `Good` is the invariant that makes this true; every
structural proof about compiled charts reduces to it and to arithmetic.
-/

namespace Harel.Core

variable {D : Datamodel}

mutual
/-- The number of state elements in a subtree. -/
def State.size : State D → Nat
  | .mk _ _ _ _ _ _ cs _ _ _ _ => 1 + State.sizeList cs
/-- The number of state elements in a list of subtrees. -/
def State.sizeList : List (State D) → Nat
  | [] => 0
  | c :: cs => State.size c + State.sizeList cs
end

/-- A flattened state: the subtree rooted there, its parent's index, its depth and the size of
its subtree. -/
structure Node (D : Datamodel) where
  state : State D
  parent : Option Nat
  size : Nat
  depth : Nat

mutual
/-- Preorder flattening of a subtree whose root will sit at index `base`. -/
def flat (p : Option Nat) (d base : Nat) : State D → List (Node D)
  | s@(.mk _ _ _ _ _ _ cs _ _ _ _) =>
    ⟨s, p, State.size s, d⟩ :: flatList (some base) (d + 1) (base + 1) cs
/-- Preorder flattening of sibling subtrees, the first at index `base`. -/
def flatList (p : Option Nat) (d base : Nat) : List (State D) → List (Node D)
  | [] => []
  | c :: cs => flat p d base c ++ flatList p d (base + State.size c) cs
end

mutual
/-- Preorder (document order) of the state elements of a subtree. -/
def State.preorder : State D → List (State D)
  | s@(.mk _ _ _ _ _ _ cs _ _ _ _) => s :: State.preorderList cs
/-- Preorder of a list of subtrees. -/
def State.preorderList : List (State D) → List (State D)
  | [] => []
  | c :: cs => State.preorder c ++ State.preorderList cs
end

/-! ## Lengths -/

mutual
theorem flat_length (p : Option Nat) (d base : Nat) :
    ∀ s : State D, (flat p d base s).length = s.size
  | .mk _ _ _ _ _ _ cs _ _ _ _ => by
    simp only [flat, State.size, List.length_cons, flatList_length]; omega
theorem flatList_length (p : Option Nat) (d base : Nat) :
    ∀ cs : List (State D), (flatList p d base cs).length = State.sizeList cs
  | [] => by simp [flatList, State.sizeList]
  | c :: cs => by
    simp only [flatList, State.sizeList, List.length_append, flat_length, flatList_length]
end

mutual
theorem flat_states (p : Option Nat) (d base : Nat) :
    ∀ s : State D, (flat p d base s).map Node.state = s.preorder
  | .mk _ _ _ _ _ _ cs _ _ _ _ => by
    simp only [flat, State.preorder, List.map_cons, flatList_states]
theorem flatList_states (p : Option Nat) (d base : Nat) :
    ∀ cs : List (State D), (flatList p d base cs).map Node.state = State.preorderList cs
  | [] => by simp [flatList, State.preorderList]
  | c :: cs => by
    simp only [flatList, State.preorderList, List.map_append, flat_states, flatList_states]
end

theorem State.size_pos (s : State D) : 1 ≤ s.size := by
  cases s; simp only [State.size]; omega

/-! ## The interval invariant -/

/-- The subtree size recorded at index `k` (0 outside the list). -/
def szAt (G : List (Node D)) (k : Nat) : Nat := (G[k]?.map Node.size).getD 0

/-- The parent recorded at index `k` (`none` outside the list). -/
def parAt (G : List (Node D)) (k : Nat) : Option Nat := (G[k]?.map Node.parent).getD none

/-- The interval invariant of a flattened forest placed at index `b` whose roots have parent
`p`: every subtree interval lies inside the list, intervals are laminar, and each node's parent
is its closest enclosing interval (or `p` for a root). -/
structure Good (p : Option Nat) (b : Nat) (G : List (Node D)) : Prop where
  bound : ∀ k, k < G.length → 1 ≤ szAt G k ∧ k + szAt G k ≤ G.length
  laminar : ∀ k m, k < m → m < k + szAt G k → m + szAt G m ≤ k + szAt G k
  parent : ∀ k, k < G.length →
    (parAt G k = p ∧ ∀ m, m < k → ¬ k < m + szAt G m) ∨
    (∃ k', k' < k ∧ parAt G k = some (b + k') ∧ k < k' + szAt G k' ∧
      ∀ m, k' < m → m < k → ¬ k < m + szAt G m)
  size : ∀ x ∈ G, x.size = x.state.size

theorem szAt_append (F G : List (Node D)) (k : Nat) :
    szAt (F ++ G) k = if k < F.length then szAt F k else szAt G (k - F.length) := by
  unfold szAt
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega)]

theorem parAt_append (F G : List (Node D)) (k : Nat) :
    parAt (F ++ G) k = if k < F.length then parAt F k else parAt G (k - F.length) := by
  unfold parAt
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega)]

theorem szAt_eq_zero (G : List (Node D)) (k : Nat) (h : G.length ≤ k) : szAt G k = 0 := by
  simp [szAt, List.getElem?_eq_none h]

theorem szAt_cons_zero (x : Node D) (G : List (Node D)) : szAt (x :: G) 0 = x.size := rfl
theorem szAt_cons_succ (x : Node D) (G : List (Node D)) (k : Nat) :
    szAt (x :: G) (k + 1) = szAt G k := rfl
theorem parAt_cons_zero (x : Node D) (G : List (Node D)) : parAt (x :: G) 0 = x.parent := rfl
theorem parAt_cons_succ (x : Node D) (G : List (Node D)) (k : Nat) :
    parAt (x :: G) (k + 1) = parAt G k := rfl

theorem Good.nil (p : Option Nat) (b : Nat) : Good p b ([] : List (Node D)) where
  bound := by intro k hk; simp at hk
  laminar := by intro k m _ h; simp [szAt] at h; omega
  parent := by intro k hk; simp at hk
  size := by simp

theorem Good.append {p : Option Nat} {b : Nat} {F G : List (Node D)}
    (hF : Good p b F) (hG : Good p (b + F.length) G) : Good p b (F ++ G) where
  bound := by
    intro k hk
    rw [szAt_append]
    simp only [List.length_append] at hk ⊢
    split
    · have := hF.bound k (by omega); omega
    · have := hG.bound (k - F.length) (by omega); omega
  laminar := by
    intro k m hkm hm
    rw [szAt_append] at hm ⊢
    rw [szAt_append]
    by_cases hk : k < F.length
    · simp only [hk, ↓reduceIte] at hm ⊢
      have hb := hF.bound k hk
      have hmF : m < F.length := by omega
      simp only [hmF, ↓reduceIte]
      exact hF.laminar k m hkm hm
    · simp only [hk, ↓reduceIte] at hm ⊢
      have hmF : ¬ m < F.length := by omega
      simp only [hmF, ↓reduceIte]
      have := hG.laminar (k - F.length) (m - F.length) (by omega) (by omega)
      omega
  parent := by
    intro k hk
    simp only [List.length_append] at hk
    rw [parAt_append]
    by_cases hkF : k < F.length
    · simp only [hkF, ↓reduceIte]
      rcases hF.parent k hkF with ⟨h1, h2⟩ | ⟨k', hk', h1, h2, h3⟩
      · left
        refine ⟨h1, fun m hm => ?_⟩
        rw [szAt_append]; simp only [show m < F.length by omega, ↓reduceIte]; exact h2 m hm
      · right
        refine ⟨k', hk', h1, ?_, fun m hm1 hm2 => ?_⟩
        · rw [szAt_append]; simp only [show k' < F.length by omega, ↓reduceIte]; exact h2
        · rw [szAt_append]; simp only [show m < F.length by omega, ↓reduceIte]; exact h3 m hm1 hm2
    · simp only [hkF, ↓reduceIte]
      rcases hG.parent (k - F.length) (by omega) with ⟨h1, h2⟩ | ⟨k', hk', h1, h2, h3⟩
      · left
        refine ⟨h1, fun m hm => ?_⟩
        rw [szAt_append]
        split
        · have := hF.bound m (by assumption); omega
        · have := h2 (m - F.length) (by omega); omega
      · right
        refine ⟨k' + F.length, by omega, by rw [h1]; congr 1; omega, ?_, fun m hm1 hm2 => ?_⟩
        · rw [szAt_append]; simp only [show ¬ k' + F.length < F.length by omega, ↓reduceIte]
          simp only [Nat.add_sub_cancel]; omega
        · rw [szAt_append]; simp only [show ¬ m < F.length by omega, ↓reduceIte]
          have := h3 (m - F.length) (by omega) (by omega); omega
  size := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hF.size x h
    · exact hG.size x h

theorem Good.cons {p : Option Nat} {b : Nat} {G : List (Node D)} (x : Node D)
    (hG : Good (some b) (b + 1) G) (hx : x.size = G.length + 1) (hp : x.parent = p)
    (hs : x.size = x.state.size) : Good p b (x :: G) where
  bound := by
    intro k hk
    cases k with
    | zero => rw [szAt_cons_zero]; simp; omega
    | succ k =>
      rw [szAt_cons_succ]; simp only [List.length_cons] at hk ⊢
      have := hG.bound k (by omega); omega
  laminar := by
    intro k m hkm hm
    cases k with
    | zero =>
      rw [szAt_cons_zero] at hm ⊢
      cases m with
      | zero => omega
      | succ m =>
        rw [szAt_cons_succ]; have := hG.bound m (by omega); omega
    | succ k =>
      cases m with
      | zero => omega
      | succ m =>
        rw [szAt_cons_succ] at hm ⊢; rw [szAt_cons_succ]
        have := hG.laminar k m (by omega) (by omega); omega
  parent := by
    intro k hk
    cases k with
    | zero => left; exact ⟨hp, fun m hm => by omega⟩
    | succ k =>
      right
      rw [parAt_cons_succ]
      simp only [List.length_cons] at hk
      rcases hG.parent k (by omega) with ⟨h1, h2⟩ | ⟨k', hk', h1, h2, h3⟩
      · refine ⟨0, by omega, by simp [h1], by rw [szAt_cons_zero]; omega, fun m hm1 hm2 => ?_⟩
        cases m with
        | zero => omega
        | succ m => rw [szAt_cons_succ]; have := h2 m (by omega); omega
      · refine ⟨k' + 1, by omega, by rw [h1]; congr 1; omega, by rw [szAt_cons_succ]; omega,
          fun m hm1 hm2 => ?_⟩
        cases m with
        | zero => omega
        | succ m => rw [szAt_cons_succ]; have := h3 m (by omega) (by omega); omega
  size := by
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · subst h; exact hs
    · exact hG.size y h

mutual
theorem flat_good (p : Option Nat) (d base : Nat) :
    ∀ s : State D, Good p base (flat p d base s)
  | s@(.mk _ _ _ _ _ _ cs _ _ _ _) => by
    simp only [flat]
    refine Good.cons _ ?_ ?_ rfl rfl
    · exact flatList_good (some base) (d + 1) (base + 1) cs
    · simp only [flatList_length, State.size]; omega
theorem flatList_good (p : Option Nat) (d base : Nat) :
    ∀ cs : List (State D), Good p base (flatList p d base cs)
  | [] => Good.nil p base
  | c :: cs => by
    simp only [flatList]
    refine Good.append (flat_good p d base c) ?_
    rw [flat_length]
    exact flatList_good p d (base + State.size c) cs
end

/-! ## Occurrences: tree children are table children -/

/-- `Sub q s`: `q` is a subtree of `s` (possibly `s` itself). -/
inductive Sub : State D → State D → Prop where
  | refl (s : State D) : Sub s s
  | child {q c s : State D} : c ∈ s.children → Sub q c → Sub q s

mutual
/-- Every subtree occurs in the flattening, and each of its children occurs right below it. -/
theorem flat_occ (p : Option Nat) (d base : Nat) :
    ∀ (s q : State D), Sub q s → ∃ k, ∃ h : k < (flat p d base s).length,
      ((flat p d base s)[k]).state = q ∧
      ∀ c ∈ q.children, ∃ j, ∃ hj : j < (flat p d base s).length,
        ((flat p d base s)[j]).state = c ∧ ((flat p d base s)[j]).parent = some (base + k)
  | s@(.mk i kd ini ts en ex cs dt inv dd xs), q, hq => by
    cases hq with
    | refl =>
      refine ⟨0, by simp [flat], by simp [flat], fun c hc => ?_⟩
      simp only [State.children_mk] at hc
      obtain ⟨j, hj, h1, h2⟩ := flatList_roots (some base) (d + 1) (base + 1) cs c hc
      refine ⟨j + 1, by simp [flat]; omega, ?_, ?_⟩
      · simp [flat, h1]
      · simp [flat, h2]
    | child hc hsub =>
      simp only [State.children_mk] at hc
      obtain ⟨k, hk, h1, h2⟩ := flatList_occ (some base) (d + 1) (base + 1) cs _ _ hc hsub
      refine ⟨k + 1, by simp [flat]; omega, by simp [flat, h1], fun c' hc' => ?_⟩
      obtain ⟨j, hj, h3, h4⟩ := h2 c' hc'
      refine ⟨j + 1, by simp [flat]; omega, by simp [flat, h3], ?_⟩
      simp [flat, h4]; omega
/-- Occurrence in a flattened forest. -/
theorem flatList_occ (p : Option Nat) (d base : Nat) :
    ∀ (cs : List (State D)) (s q : State D), s ∈ cs → Sub q s →
      ∃ k, ∃ h : k < (flatList p d base cs).length,
      ((flatList p d base cs)[k]).state = q ∧
      ∀ c ∈ q.children, ∃ j, ∃ hj : j < (flatList p d base cs).length,
        ((flatList p d base cs)[j]).state = c ∧
        ((flatList p d base cs)[j]).parent = some (base + k)
  | [], _, _, h, _ => by simp at h
  | c :: cs, s, q, hs, hq => by
    simp only [flatList]
    rcases List.mem_cons.mp hs with h | h
    · obtain ⟨k, hk, h1, h2⟩ := flat_occ p d base c q (h ▸ hq)
      refine ⟨k, by simp; omega, by rw [List.getElem_append_left hk]; exact h1, fun c' hc' => ?_⟩
      obtain ⟨j, hj, h3, h4⟩ := h2 c' hc'
      exact ⟨j, by simp; omega, by rw [List.getElem_append_left hj]; exact h3,
        by rw [List.getElem_append_left hj]; exact h4⟩
    · obtain ⟨k, hk, h1, h2⟩ := flatList_occ p d (base + State.size c) cs s q h hq
      have hl := flat_length p d base c
      refine ⟨k + State.size c, by simp; omega, ?_, fun c' hc' => ?_⟩
      · rw [List.getElem_append_right (by omega)]; simp only [hl, Nat.add_sub_cancel]; exact h1
      · obtain ⟨j, hj, h3, h4⟩ := h2 c' hc'
        refine ⟨j + State.size c, by simp; omega, ?_, ?_⟩
        · rw [List.getElem_append_right (by omega)]; simp only [hl, Nat.add_sub_cancel]; exact h3
        · rw [List.getElem_append_right (by omega)]; simp only [hl, Nat.add_sub_cancel]
          rw [h4]; congr 1; omega
/-- The roots of a flattened forest have the forest's parent. -/
theorem flatList_roots (p : Option Nat) (d base : Nat) :
    ∀ (cs : List (State D)) (c : State D), c ∈ cs →
      ∃ j, ∃ hj : j < (flatList p d base cs).length,
        ((flatList p d base cs)[j]).state = c ∧ ((flatList p d base cs)[j]).parent = p
  | [], _, h => by simp at h
  | c :: cs, c', hc => by
    simp only [flatList]
    rcases List.mem_cons.mp hc with h | h
    · subst h
      cases c' with
      | mk =>
        exact ⟨0, by simp [flat], by simp [flat], by simp [flat]⟩
    · obtain ⟨j, hj, h1, h2⟩ := flatList_roots p d (base + State.size c) cs c' h
      have hl := flat_length p d base c
      refine ⟨j + State.size c, by simp; omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]; simp only [hl, Nat.add_sub_cancel]; exact h1
      · rw [List.getElem_append_right (by omega)]; simp only [hl, Nat.add_sub_cancel]; exact h2
end

end Harel.Core
