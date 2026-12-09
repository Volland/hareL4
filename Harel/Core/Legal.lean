import Harel.Core.Enabled

/-!
# Legal configurations

A configuration is legal when it contains the root, every active state's parent is active, no
history state is active, every active parallel state has all its (non-history) children active
and every active compound state has exactly one active child. `Spec.start_legal` proves startup
reaches a legal configuration and `Spec.microstep_legal` that a microstep preserves legality.

The proof rests on three facts. Subtree intervals are laminar and a state's parent is its
closest enclosing interval. The entry pass decides each state once, after its parent, so its
result is characterised state by state. The domains of distinct selected transitions have
disjoint subtrees, because their exit sets are disjoint and non-empty.
-/

namespace Harel.Core

variable {D : Datamodel}

/-- A legal configuration (W3C 3.11). Compound states are non-atomic `<state>`s. -/
structure Legal (c : WFChart D) (cfg : SSet c.n) : Prop where
  root : cfg.mem c.root = true
  parent : ∀ i p, cfg.mem i = true → c.parent i = some p → cfg.mem p = true
  noHistory : ∀ i, cfg.mem i = true → c.isHistory i = false
  parallel : ∀ i j, cfg.mem i = true → c.kind i = .parallel → c.parent j = some i →
    c.isHistory j = false → cfg.mem j = true
  compound : ∀ i, cfg.mem i = true → c.kind i = .state → c.isAtomic i = false →
    ∃ j, c.parent j = some i ∧ cfg.mem j = true ∧
      ∀ j', c.parent j' = some i → cfg.mem j' = true → j' = j

/-! ## Tree facts -/

mutual
theorem State.sub_of_mem_preorder : ∀ (s q : State D), q ∈ s.preorder → Sub q s
  | s@(.mk _ _ _ _ _ _ cs _ _ _ _), q, h => by
    simp only [State.preorder, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact .refl _
    · obtain ⟨ch, hch, hs⟩ := State.sub_of_mem_preorderList cs q h
      exact .child (by simpa using hch) hs
theorem State.sub_of_mem_preorderList : ∀ (cs : List (State D)) (q : State D),
    q ∈ State.preorderList cs → ∃ ch ∈ cs, Sub q ch
  | [], _, h => by simp [State.preorderList] at h
  | ch :: cs, q, h => by
    simp only [State.preorderList, List.mem_append] at h
    rcases h with h | h
    · exact ⟨ch, List.mem_cons_self .., State.sub_of_mem_preorder ch q h⟩
    · obtain ⟨ch', h1, h2⟩ := State.sub_of_mem_preorderList cs q h
      exact ⟨ch', List.mem_cons_of_mem _ h1, h2⟩
end

namespace WFChart

variable (c : WFChart D)

/-- `j` is a proper descendant of `a`, as an interval fact. -/
theorem desc_iff (a j : Fin c.n) : c.isDescendant a j = true ↔ a.1 < j.1 ∧ j.1 < a.1 + c.size a := by
  simp [isDescendant]

theorem desc_lt {a j : Fin c.n} (h : c.isDescendant a j = true) : a.1 < j.1 :=
  ((c.desc_iff a j).mp h).1

theorem desc_irrefl (a : Fin c.n) : c.isDescendant a a = false := by
  cases h : c.isDescendant a a
  · rfl
  · have := c.desc_lt h; omega

theorem laminar (a b : Fin c.n) (h : c.isDescendant a b = true) :
    b.1 + c.size b ≤ a.1 + c.size a := by
  obtain ⟨h1, h2⟩ := (c.desc_iff a b).mp h
  have := c.good.laminar a.1 b.1 h1 (by rw [szAt_eq]; exact h2)
  rwa [szAt_eq, szAt_eq] at this

theorem desc_trans {a b x : Fin c.n} (h1 : c.isDescendant a b = true)
    (h2 : c.isDescendant b x = true) : c.isDescendant a x = true := by
  have hl := c.laminar a b h1
  obtain ⟨h3, _⟩ := (c.desc_iff a b).mp h1
  obtain ⟨h5, h6⟩ := (c.desc_iff b x).mp h2
  exact (c.desc_iff a x).mpr ⟨by omega, by omega⟩

/-- Two ancestors of a state are comparable. -/
theorem desc_comparable {a b x : Fin c.n} (h1 : c.isDescendant a x = true)
    (h2 : c.isDescendant b x = true) :
    a = b ∨ c.isDescendant a b = true ∨ c.isDescendant b a = true := by
  obtain ⟨h3, h4⟩ := (c.desc_iff a x).mp h1
  obtain ⟨h5, h6⟩ := (c.desc_iff b x).mp h2
  rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inr (Or.inl ((c.desc_iff a b).mpr ⟨h, by omega⟩))
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inr ((c.desc_iff b a).mpr ⟨h, by omega⟩))

theorem parent_iff (i p : Fin c.n) : c.parent i = some p ↔ (c.node i).parent = some p.1 := by
  unfold parent
  constructor
  · intro h
    split at h
    · rename_i q hq
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact hq
      · cases h
    · cases h
  · intro h; rw [h]; simp [p.2]

/-- A parent's interval holds its child, and it is the closest enclosing interval. -/
theorem parent_desc {i p : Fin c.n} (h : c.parent i = some p) :
    c.isDescendant p i = true ∧ ∀ a, c.isDescendant a i = true → a = p ∨ c.isDescendant a p = true := by
  have hn := (c.parent_iff i p).mp h
  rcases c.good.parent i.1 i.2 with ⟨h1, _⟩ | ⟨k', hk', h1, h2, h3⟩
  · rw [parAt_eq, hn] at h1; cases h1
  · rw [parAt_eq, hn] at h1
    simp only [Nat.zero_add, Option.some.injEq] at h1
    subst h1
    rw [szAt_eq] at h2
    refine ⟨(c.desc_iff p i).mpr ⟨hk', h2⟩, fun a ha => ?_⟩
    obtain ⟨ha1, ha2⟩ := (c.desc_iff a i).mp ha
    rcases Nat.lt_trichotomy a.1 p.1 with hap | hap | hap
    · right; exact (c.desc_iff a p).mpr ⟨hap, by omega⟩
    · exact Or.inl (Fin.ext hap)
    · exfalso; exact h3 a.1 hap ha1 (by rw [szAt_eq]; exact ha2)

theorem parent_lt {i p : Fin c.n} (h : c.parent i = some p) : p.1 < i.1 :=
  c.desc_lt (c.parent_desc h).1

theorem root_desc (j : Fin c.n) (hj : j ≠ c.root) : c.isDescendant c.root j = true := by
  have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
  exact (c.desc_iff _ _).mpr ⟨by simp; omega, by rw [size_root]; simp [j.2]⟩

theorem not_desc_root (a : Fin c.n) : c.isDescendant a c.root = false := by
  cases h : c.isDescendant a c.root
  · rfl
  · have := c.desc_lt h; simp at this

/-- A proper descendant of `d` has a parent that is `d` or below `d`. -/
theorem parent_of_desc {d x : Fin c.n} (h : c.isDescendant d x = true) :
    ∃ p, c.parent x = some p ∧ (p = d ∨ c.isDescendant d p = true) := by
  have hx : x ≠ c.root := by intro e; subst e; rw [c.not_desc_root] at h; cases h
  obtain ⟨p, hp⟩ : ∃ p, c.parent x = some p := by
    cases h' : c.parent x with
    | none => exact absurd h' (c.parent_ne_none x hx)
    | some p => exact ⟨p, rfl⟩
  refine ⟨p, hp, ?_⟩
  rcases (c.parent_desc hp).2 d h with e | e
  · exact Or.inl e.symm
  · exact Or.inr e

theorem mem_children (p j : Fin c.n) : j ∈ c.children p ↔ c.parent j = some p := by
  simp [children]

/-- A compound state's subtree has more than one state. -/
theorem size_state (i : Fin c.n) : c.size i = (c.state i).size := by
  have := c.good.size (c.node i) (List.getElem_mem i.2)
  exact this

theorem state_sub (i : Fin c.n) : Sub (c.state i) c.1.root := by
  apply State.sub_of_mem_preorder
  rw [← flat_states none 0 0 c.1.root, ← nodes_eq]
  exact List.mem_map.mpr ⟨c.node i, List.getElem_mem i.2, rfl⟩

/-- A non-atomic `<state>` has a non-history child (its default initial state). -/
theorem exists_child (i : Fin c.n) (hk : c.kind i = .state) (ha : c.isAtomic i = false) :
    ∃ j, c.parent j = some i ∧ c.isHistory j = false := by
  have hok := c.nodeOk i
  have hw := hok.2.2.2.2.2.2.2.2.1
  have hne : (c.state i).children ≠ [] := by
    intro h
    have hs := c.size_state i
    simp only [isAtomic, beq_eq_false_iff_ne, ne_eq] at ha
    apply ha
    rw [hs]
    cases hsi : c.state i with
    | mk _ _ _ _ _ _ cs _ _ _ _ =>
      rw [hsi] at h; simp only [State.children_mk] at h; subst h
      simp [State.size, State.sizeList]
  obtain ⟨ch, hch, hh⟩ := hw hk hne
  have hps := Compiled.parent_spec c (c.state_sub i) hch
  obtain ⟨⟨_, j, _, hj⟩, hpar⟩ := hps
  refine ⟨j, hpar i j rfl hj, ?_⟩
  simp only [isHistory, kind, hj]; exact hh

/-- `choose` picks a non-history child of a non-atomic `<state>`. -/
theorem choose_spec (targets : SSet c.n) (p : Fin c.n) (hk : c.kind p = .state)
    (ha : c.isAtomic p = false) :
    ∃ ch, c.choose targets p = some ch ∧ c.parent ch = some p ∧ c.isHistory ch = false := by
  unfold choose
  split
  · rename_i ch hf
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact ⟨ch, rfl, (c.mem_children p ch).mp h1, h2.2⟩
  · unfold defaultChild
    obtain ⟨j, hj, hh⟩ := c.exists_child p hk ha
    cases hf : (c.children p).find? (fun ch => !c.isHistory ch) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf j ((c.mem_children p j).mpr hj)
      simp [hh] at this
    | some ch =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      simp only [Bool.not_eq_true'] at h2
      exact ⟨ch, rfl, (c.mem_children p ch).mp h1, h2⟩

theorem root_kind_nonatomic : c.kind c.root = .state ∧ c.isAtomic c.root = false := by
  refine ⟨c.kind_root, ?_⟩
  simp only [isAtomic, beq_eq_false_iff_ne, ne_eq, size_root]
  intro h
  have hs := c.2.1
  have hn := c.n_eq
  rw [h] at hn
  unfold Chart.root at hn
  simp only [State.size] at hn
  cases hst : c.1.states with
  | nil => exact hs hst
  | cons s ss =>
    rw [hst] at hn
    simp only [State.sizeList] at hn
    have := State.size_pos s
    omega

end WFChart

/-- An ancestor of an active state is active, in a configuration closed under parents. -/
theorem active_ancestor (c : WFChart D) (cfg : SSet c.n)
    (hp : ∀ i p, cfg.mem i = true → c.parent i = some p → cfg.mem p = true) :
    ∀ (x a : Fin c.n), cfg.mem x = true → c.isDescendant a x = true → cfg.mem a = true := by
  suffices h : ∀ (k : Nat) (x a : Fin c.n), x.1 = k → cfg.mem x = true →
      c.isDescendant a x = true → cfg.mem a = true from fun x a => h x.1 x a rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x a hk hx ha
    obtain ⟨p, hpx, hp'⟩ := c.parent_of_desc ha
    have hpa := hp x p hx hpx
    rcases hp' with e | hdp
    · subst e; exact hpa
    · exact ih p.1 (by rw [← hk]; exact c.parent_lt hpx) p a rfl hpa hdp


/-! ## The entry pass -/

namespace WFChart

variable (c : WFChart D) (hist : Vector (SSet c.n) c.n) (d : Fin c.n)

theorem addTargets_keeps (ts : List (Fin c.n)) (acc : EntryAcc c.n) :
    (c.addTargets hist d ts acc).entered = acc.entered ∧
    (c.addTargets hist d ts acc).chosen = acc.chosen := by
  unfold addTargets
  suffices h : ∀ (l : List (Fin c.n)) (f : EntryAcc c.n → Fin c.n → EntryAcc c.n),
      (∀ a y, (f a y).entered = a.entered ∧ (f a y).chosen = a.chosen) →
      ∀ acc : EntryAcc c.n, (l.foldl f acc).entered = acc.entered ∧ (l.foldl f acc).chosen = acc.chosen by
    apply h
    intro a y
    dsimp only
    split
    · split
      · apply h; intro _ _; exact ⟨rfl, rfl⟩
      · apply h; intro _ _; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  intro l f hf
  induction l with
  | nil => intro acc; exact ⟨rfl, rfl⟩
  | cons y l ih =>
    intro acc
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (f acc y)
    obtain ⟨h3, h4⟩ := hf acc y
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem step_entered (acc : EntryAcc c.n) (x z : Fin c.n) :
    (c.entryStep hist d acc x).entered.mem z = (acc.entered.mem z || (x == z && c.entersAt d acc x)) := by
  unfold entryStep
  by_cases he : c.entersAt d acc x = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    split
    · simp only
      split
      · simp [Bool.or_comm]
      · rw [(c.addTargets_keeps hist d _ _).1]; simp [Bool.or_comm]
    · simp [Bool.or_comm]
  · simp only [Bool.not_eq_true] at he
    simp [he]

theorem vec_set_ne {α : Type} {n : Nat} (v : Vector α n) (x z : Fin n) (a : α) (h : z ≠ x) :
    (v.set x a)[z] = v[z] :=
  Vector.getElem_set_ne _ _ (fun e => h (Fin.ext e.symm))

theorem vec_set_self {α : Type} {n : Nat} (v : Vector α n) (x : Fin n) (a : α) :
    (v.set x a)[x] = a :=
  Vector.getElem_set_self _

theorem step_chosen_ne (acc : EntryAcc c.n) (x z : Fin c.n) (hz : z ≠ x) :
    (c.entryStep hist d acc x).chosen[z] = acc.chosen[z] := by
  have hz' : (x : Nat) ≠ z := fun e => hz (Fin.ext e.symm)
  unfold entryStep
  split
  · rfl
  · split
    · simp only [vec_set_ne _ _ _ _ hz]
      have hX : ∀ (A : EntryAcc c.n), A.chosen = acc.chosen → A.chosen[z] = acc.chosen[z] :=
        fun A h => by rw [h]
      apply hX
      split
      · rfl
      · exact (c.addTargets_keeps hist d _ _).2
    · rfl

theorem step_chosen_self (acc : EntryAcc c.n) (x : Fin c.n) (he : c.entersAt d acc x = true)
    (hk : c.kind x = .state) (ha : c.isAtomic x = false) :
    ∃ ch, (c.entryStep hist d acc x).chosen[x] = some ch ∧ c.parent ch = some x ∧
      c.isHistory ch = false := by
  unfold entryStep
  rw [ite_eq_right (by simp [he])]
  dsimp only
  rw [ite_eq_left (by simp [hk, ha])]
  simp only [vec_set_self]
  exact c.choose_spec _ x hk ha

/-- `entersAt` reads only the entered and chosen slots of the parent. -/
theorem entersAt_congr (a b : EntryAcc c.n) (x : Fin c.n)
    (h : ∀ p, c.parent x = some p → a.entered.mem p = b.entered.mem p ∧ a.chosen[p] = b.chosen[p]) :
    c.entersAt d a x = c.entersAt d b x := by
  unfold entersAt
  split
  · rename_i p hp
    obtain ⟨h1, h2⟩ := h p hp
    rw [h1, h2]
  · rfl

/-- The invariant of the entry pass after the states below bound `b` were processed. -/
structure EntryInv (b : Nat) (acc : EntryAcc c.n) : Prop where
  bounded : ∀ y, acc.entered.mem y = true → c.isDescendant d y = true ∧ y.1 < b
  decided : ∀ y, c.isDescendant d y = true → y.1 < b → acc.entered.mem y = c.entersAt d acc y
  chosen : ∀ y, acc.entered.mem y = true → c.kind y = .state → c.isAtomic y = false →
    ∃ ch, acc.chosen[y] = some ch ∧ c.parent ch = some y ∧ c.isHistory ch = false
  domain : ∃ ch, acc.chosen[d] = some ch ∧ c.parent ch = some d ∧ c.isHistory ch = false

theorem entryInv_step (b : Nat) (acc : EntryAcc c.n) (x : Fin c.n) (hb : b ≤ x.1)
    (hx : c.isDescendant d x = true) (hgap : ∀ y, c.isDescendant d y = true → b ≤ y.1 → x.1 ≤ y.1)
    (h : c.EntryInv d b acc) :
    c.EntryInv d (x.1 + 1) (c.entryStep hist d acc x) := by
  have hdx : d ≠ x := fun e => by subst e; rw [c.desc_irrefl] at hx; cases hx
  have hxe : acc.entered.mem x = false := by
    cases e : acc.entered.mem x
    · rfl
    · have := (h.bounded x e).2; omega
  -- slots other than `x` are unchanged
  have hent : ∀ z, z ≠ x → (c.entryStep hist d acc x).entered.mem z = acc.entered.mem z := by
    intro z hz; rw [step_entered]
    have : (x == z) = false := by simp; exact fun e => hz e.symm
    simp [this]
  have hcho : ∀ z, z ≠ x → (c.entryStep hist d acc x).chosen[z] = acc.chosen[z] :=
    fun z hz => c.step_chosen_ne hist d acc x z hz
  have hpar : ∀ y, y.1 ≤ x.1 → ∀ p, c.parent y = some p →
      (c.entryStep hist d acc x).entered.mem p = acc.entered.mem p ∧
      (c.entryStep hist d acc x).chosen[p] = acc.chosen[p] := by
    intro y hy p hp
    have hpx : p ≠ x := fun e => by subst e; have := c.parent_lt hp; omega
    exact ⟨hent p hpx, hcho p hpx⟩
  refine ⟨fun y hy => ?_, fun y hy hyb => ?_, fun y hy hk ha => ?_, ?_⟩
  · by_cases hyx : y = x
    · subst hyx; exact ⟨hx, by omega⟩
    · rw [hent y hyx] at hy; have := h.bounded y hy; exact ⟨this.1, by omega⟩
  · rw [c.entersAt_congr d _ acc y (hpar y (by omega))]
    by_cases hyx : y = x
    · subst hyx; rw [step_entered]; simp [hxe]
    · rw [hent y hyx]
      refine h.decided y hy ?_
      -- no state below `d` lies in `[b, x)`
      have hne : y.1 ≠ x.1 := fun e => hyx (Fin.ext e)
      have := hgap y hy
      omega
  · by_cases hyx : y = x
    · subst hyx
      have he : c.entersAt d acc y = true := by
        rw [step_entered] at hy; simpa [hxe] using hy
      exact c.step_chosen_self hist d acc y he hk ha
    · rw [hent y hyx] at hy; rw [hcho y hyx]; exact h.chosen y hy hk ha
  · obtain ⟨ch, h1, h2, h3⟩ := h.domain
    exact ⟨ch, by rw [hcho d hdx]; exact h1, h2, h3⟩

theorem entryInv_fold : ∀ (r : List (Fin c.n)) (acc : EntryAcc c.n) (b : Nat),
    c.EntryInv d b acc → r.Pairwise (· < ·) →
    (∀ y, c.isDescendant d y = true → (y ∈ r ↔ b ≤ y.1)) →
    (∀ y ∈ r, c.isDescendant d y = true) →
    c.EntryInv d c.n (r.foldl (c.entryStep hist d) acc)
  | [], acc, b, h, _, hr, _ => by
    have hlt : ∀ y, c.isDescendant d y = true → y.1 < b := by
      intro y hy; have := hr y hy; simp at this; omega
    exact ⟨fun y hy => ⟨(h.bounded y hy).1, y.2⟩,
      fun y hy _ => h.decided y hy (hlt y hy), h.chosen, h.domain⟩
  | x :: r, acc, b, h, hp, hr, hd => by
    simp only [List.foldl_cons]
    have hx := hd x (List.mem_cons_self ..)
    have hbx : b ≤ x.1 := (hr x hx).mp (List.mem_cons_self ..)
    have hlt := (List.pairwise_cons.mp hp).1
    have hgap : ∀ y, c.isDescendant d y = true → b ≤ y.1 → x.1 ≤ y.1 := by
      intro y hy hby
      rcases List.mem_cons.mp ((hr y hy).mpr hby) with e | e
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hlt y e)
    apply entryInv_fold r _ (x.1 + 1) (c.entryInv_step hist d b acc x hbx hx hgap h)
      (List.pairwise_cons.mp hp).2
    · intro y hy
      constructor
      · intro hm; exact hlt y hm
      · intro hxy
        rcases List.mem_cons.mp ((hr y hy).mpr (by omega)) with e | e
        · subst e; omega
        · exact e
    · exact fun y hy => hd y (List.mem_cons_of_mem _ hy)

/-- The entry pass below a non-atomic `<state>` satisfies the invariant on every state. -/
theorem entryPass_inv (hk : c.kind d = .state) (ha : c.isAtomic d = false) (ts : List (Fin c.n)) :
    c.EntryInv d c.n (c.entryPass hist d ts) := by
  unfold entryPass
  dsimp only
  apply c.entryInv_fold hist d
  · refine ⟨fun y hy => ?_, fun y _ hy => absurd hy (Nat.not_lt_zero _), fun y hy => ?_, ?_⟩
    · rw [(c.addTargets_keeps hist d _ _).1] at hy; simp at hy
    · rw [(c.addTargets_keeps hist d _ _).1] at hy; simp at hy
    · simp only [vec_set_self]
      exact c.choose_spec _ d hk ha
  · exact (List.pairwise_lt_finRange c.n).filter _
  · intro y hy; simp [hy]
  · intro y hy; exact (List.mem_filter.mp hy).2

section Result

variable {c hist d} {F : EntryAcc c.n} (h : c.EntryInv d c.n F)
include h

theorem EntryInv.entered_iff (y : Fin c.n) (hy : c.isDescendant d y = true) :
    F.entered.mem y = c.entersAt d F y := h.decided y hy y.2

/-- Entered states are below the domain, not history states, and their parent is the domain or
entered. -/
theorem EntryInv.entered_parent (y : Fin c.n) (hy : F.entered.mem y = true) :
    c.isDescendant d y = true ∧ c.isHistory y = false ∧
      ∃ p, c.parent y = some p ∧ (p = d ∨ F.entered.mem p = true) := by
  have hd := (h.bounded y hy).1
  have he : c.entersAt d F y = true := (h.entered_iff y hd).symm.trans hy
  unfold entersAt at he
  refine ⟨hd, ?_, ?_⟩
  · cases e : c.isHistory y
    · rfl
    · rw [e] at he; simp at he
  · split at he
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at he
      exact ⟨p, hp, he.2.1⟩
    · simp at he

theorem EntryInv.entered_parallel (x ch : Fin c.n) (hx : F.entered.mem x = true)
    (hk : c.kind x = .parallel) (hp : c.parent ch = some x) (hh : c.isHistory ch = false) :
    F.entered.mem ch = true := by
  have hdx := (h.bounded x hx).1
  have hdch := c.desc_trans hdx (c.parent_desc hp).1
  rw [h.entered_iff ch hdch]
  unfold entersAt
  simp [hh, hp, hx, hk]

/-- The children of `x` the pass enters, when it chose `ch` for `x` (not parallel): exactly
`ch`. -/
theorem EntryInv.children_chosen (x ch : Fin c.n) (hdx : x = d ∨ F.entered.mem x = true)
    (hk : c.kind x = .state) (hc : F.chosen[x] = some ch) (hp : c.parent ch = some x)
    (hh : c.isHistory ch = false) :
    ∀ j, c.parent j = some x → (F.entered.mem j = true ↔ j = ch) := by
  have hdesc : ∀ j, c.parent j = some x → c.isDescendant d j = true := by
    intro j hj
    rcases hdx with e | e
    · subst e; exact (c.parent_desc hj).1
    · exact c.desc_trans (h.bounded x e).1 (c.parent_desc hj).1
  have hxd : (x == d || F.entered.mem x) = true := by
    rcases hdx with e | e
    · simp [e]
    · simp [e]
  intro j hj
  rw [h.entered_iff j (hdesc j hj)]
  unfold entersAt
  simp only [hj, hk, hc]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hxd ⊢
  constructor
  · rintro ⟨_, _, h3⟩
    rcases h3 with h3 | h3
    · cases h3
    · simp only [Option.some.injEq] at h3; exact h3.symm
  · rintro rfl
    exact ⟨hh, hxd, Or.inr rfl⟩

end Result

end WFChart

/-! ## Combining the transitions of a microstep -/

section Combine

variable (c : WFChart D) (C : SSet c.n) (hC : Legal c C) (T : List (TId c.n))
  (dom : TId c.n → Option (Fin c.n)) (F : TId c.n → Fin c.n → EntryAcc c.n)
  (hdom : ∀ t ∈ T, ∀ d, dom t = some d →
    C.mem d = true ∧ c.kind d = .state ∧ c.isAtomic d = false)
  (hinv : ∀ t ∈ T, ∀ d, dom t = some d → c.EntryInv d c.n (F t d))
  (hcf : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ∀ s, ∀ dt du, dom t = some dt → dom u = some du →
    ¬ (C.mem s = true ∧ c.isDescendant dt s = true ∧ c.isDescendant du s = true))

include hC hdom hcf in
/-- The domains of distinct selected transitions are distinct and not nested. -/
theorem domains_apart (t u : TId c.n) (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u) (dt du : Fin c.n)
    (hdt : dom t = some dt) (hdu : dom u = some du) :
    dt ≠ du ∧ c.isDescendant dt du = false := by
  obtain ⟨hCt, hkt, hat⟩ := hdom t ht dt hdt
  obtain ⟨hCu, hku, hau⟩ := hdom u hu du hdu
  obtain ⟨j, hj, hCj, -⟩ := hC.compound dt hCt hkt hat
  obtain ⟨k, hk, hCk, -⟩ := hC.compound du hCu hku hau
  refine ⟨fun e => ?_, ?_⟩
  · subst e
    exact hcf t ht u hu hne j dt dt hdt hdu ⟨hCj, (c.parent_desc hj).1, (c.parent_desc hj).1⟩
  · cases e : c.isDescendant dt du
    · rfl
    · exfalso
      have hdk := (c.parent_desc hk).1
      exact hcf t ht u hu hne k dt du hdt hdu ⟨hCk, c.desc_trans e hdk, hdk⟩

include hC hdom hcf in
/-- No state lies below the domains of two distinct selected transitions. -/
theorem subtrees_apart (t u : TId c.n) (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u) (dt du : Fin c.n)
    (hdt : dom t = some dt) (hdu : dom u = some du) (x : Fin c.n)
    (h1 : c.isDescendant dt x = true) (h2 : c.isDescendant du x = true) : False := by
  obtain ⟨a1, a2⟩ := domains_apart c C hC T dom hdom hcf t u ht hu hne dt du hdt hdu
  obtain ⟨-, a3⟩ := domains_apart c C hC T dom hdom hcf u t hu ht (Ne.symm hne) du dt hdu hdt
  rcases c.desc_comparable h1 h2 with e | e | e
  · exact a1 e
  · rw [a2] at e; cases e
  · rw [a3] at e; cases e

/-- The exited states: active and below a selected transition's domain. -/
def Exited (x : Fin c.n) : Prop :=
  ∃ t ∈ T, ∃ d, dom t = some d ∧ C.mem x = true ∧ c.isDescendant d x = true

/-- The entered states: entered by a selected transition's entry pass. -/
def Entered (x : Fin c.n) : Prop :=
  ∃ t ∈ T, ∃ d, dom t = some d ∧ (F t d).entered.mem x = true

include hC hdom hinv hcf in
/-- Exiting the exit sets and entering the entry passes keeps a configuration legal. -/
theorem legal_combine (cfg : SSet c.n)
    (hmem : ∀ x, cfg.mem x = true ↔
      (C.mem x = true ∧ ¬ Exited c C T dom x) ∨ Entered c T dom F x) : Legal c cfg := by
  have hsame : ∀ t u dt du, t = u → dom t = some dt → dom u = some du → dt = du := by
    intro t u dt du e h1 h2; subst e; rw [h1] at h2; exact Option.some.inj h2
  have hapart := subtrees_apart c C hC T dom hdom hcf
  -- an active state is exited when an exited or domain state is above it
  have hexit_of : ∀ t ∈ T, ∀ d, dom t = some d → ∀ x, C.mem x = true →
      c.isDescendant d x = true → Exited c C T dom x :=
    fun t ht d hd x hx hdx => ⟨t, ht, d, hd, hx, hdx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the root
    refine (hmem _).mpr (Or.inl ⟨hC.root, ?_⟩)
    rintro ⟨_, _, d, _, _, hd⟩; rw [c.not_desc_root] at hd; cases hd
  · -- parents
    intro x p hx hp
    rcases (hmem x).mp hx with ⟨hCx, hX⟩ | ⟨t, ht, d, hd, he⟩
    · refine (hmem p).mpr (Or.inl ⟨hC.parent x p hCx hp, ?_⟩)
      rintro ⟨u, hu, du, hdu, _, hdp⟩
      exact hX ⟨u, hu, du, hdu, hCx, c.desc_trans hdp (c.parent_desc hp).1⟩
    · obtain ⟨-, -, p', hp', hpd⟩ := (hinv t ht d hd).entered_parent x he
      rw [hp] at hp'; simp only [Option.some.injEq] at hp'; subst hp'
      rcases hpd with e | e
      · subst e
        refine (hmem _).mpr (Or.inl ⟨(hdom t ht _ hd).1, ?_⟩)
        rintro ⟨u, hu, du, hdu, _, hdp⟩
        by_cases htu : t = u
        · rw [hsame t u _ du htu hd hdu, c.desc_irrefl] at hdp; cases hdp
        · rw [(domains_apart c C hC T dom hdom hcf u t hu ht (Ne.symm htu) du p hdu hd).2] at hdp
          cases hdp
      · exact (hmem p).mpr (Or.inr ⟨t, ht, d, hd, e⟩)
  · -- no history state
    intro x hx
    rcases (hmem x).mp hx with ⟨hCx, _⟩ | ⟨t, ht, d, hd, he⟩
    · exact hC.noHistory x hCx
    · exact ((hinv t ht d hd).entered_parent x he).2.1
  · -- parallel states
    intro x ch hx hk hp hh
    rcases (hmem x).mp hx with ⟨hCx, hX⟩ | ⟨t, ht, d, hd, he⟩
    · refine (hmem ch).mpr (Or.inl ⟨hC.parallel x ch hCx hk hp hh, ?_⟩)
      rintro ⟨u, hu, du, hdu, _, hdch⟩
      rcases (c.parent_desc hp).2 du hdch with e | e
      · subst e; rw [(hdom u hu _ hdu).2.1] at hk; cases hk
      · exact hX ⟨u, hu, du, hdu, hCx, e⟩
    · exact (hmem ch).mpr (Or.inr ⟨t, ht, d, hd, (hinv t ht d hd).entered_parallel x ch he hk hp hh⟩)
  · -- compound states
    intro x hx hk ha
    -- the children of `x` in the new configuration, when an entry pass `t` chose `ch` for `x`
    have hpass : ∀ t ∈ T, ∀ d, dom t = some d → ∀ ch,
        (∀ j, c.parent j = some x → ((F t d).entered.mem j = true ↔ j = ch)) →
        c.isDescendant d x = true ∨ x = d → c.parent ch = some x →
        ∃ j, c.parent j = some x ∧ cfg.mem j = true ∧
          ∀ j', c.parent j' = some x → cfg.mem j' = true → j' = j := by
      intro t ht d hd ch hch hdx hpch
      have hdj : ∀ j, c.parent j = some x → c.isDescendant d j = true := by
        intro j hj
        rcases hdx with e | e
        · exact c.desc_trans e (c.parent_desc hj).1
        · subst e; exact (c.parent_desc hj).1
      refine ⟨ch, hpch, (hmem ch).mpr (Or.inr ⟨t, ht, d, hd, (hch ch hpch).mpr rfl⟩), ?_⟩
      intro j hj hjc
      rcases (hmem j).mp hjc with ⟨hCj, hX⟩ | ⟨u, hu, du, hdu, he⟩
      · exact absurd (hexit_of t ht d hd j hCj (hdj j hj)) hX
      · by_cases htu : t = u
        · subst htu
          have := hsame t t d du rfl hd hdu; subst this
          exact (hch j hj).mp he
        · exact (hapart t u ht hu htu d du hd hdu j (hdj j hj)
            ((hinv u hu du hdu).entered_parent j he).1).elim
    by_cases hA : ∃ t ∈ T, dom t = some x
    · obtain ⟨t, ht, hd⟩ := hA
      obtain ⟨ch, hc, hpch, hh⟩ := (hinv t ht x hd).domain
      exact hpass t ht x hd ch ((hinv t ht x hd).children_chosen x ch (Or.inl rfl) hk hc hpch hh)
        (Or.inr rfl) hpch
    · rcases (hmem x).mp hx with ⟨hCx, hX⟩ | ⟨t, ht, d, hd, he⟩
      · obtain ⟨j, hj, hCj, huniq⟩ := hC.compound x hCx hk ha
        -- a state below a domain is exited with its active parent `x`
        have hbelow : ∀ u ∈ T, ∀ du, dom u = some du → ∀ j', c.parent j' = some x →
            c.isDescendant du j' = true → False := by
          intro u hu du hdu j' hj' hd'
          rcases (c.parent_desc hj').2 du hd' with e | e
          · subst e; exact hA ⟨u, hu, hdu⟩
          · exact hX ⟨u, hu, du, hdu, hCx, e⟩
        refine ⟨j, hj, (hmem j).mpr (Or.inl ⟨hCj, ?_⟩), ?_⟩
        · rintro ⟨u, hu, du, hdu, _, hd'⟩; exact hbelow u hu du hdu j hj hd'
        · intro j' hj' hcj'
          rcases (hmem j').mp hcj' with ⟨hC', _⟩ | ⟨u, hu, du, hdu, he'⟩
          · exact huniq j' hj' hC'
          · exact (hbelow u hu du hdu j' hj' ((hinv u hu du hdu).entered_parent j' he').1).elim
      · obtain ⟨ch, hc, hpch, hh⟩ := (hinv t ht d hd).chosen x he hk ha
        exact hpass t ht d hd ch ((hinv t ht d hd).children_chosen x ch (Or.inr he) hk hc hpch hh)
          (Or.inl ((hinv t ht d hd).entered_parent x he).1) hpch

end Combine

/-! ## Domains, exit and entry of a microstep -/

namespace WFChart

variable (c : WFChart D)

theorem lcca_spec' (i : Fin c.n) (js : List (Fin c.n)) :
    c.kind (c.lcca i js) = .state ∧ c.isAtomic (c.lcca i js) = false ∧
      (c.lcca i js = c.root ∨ c.isDescendant (c.lcca i js) i = true) := by
  unfold lcca
  cases h : ((List.finRange c.n).filter (fun a =>
      c.isDescendant a i && js.all (fun j => c.isDescendant a j) && c.isCompound a)).getLast? with
  | none =>
    simp only [Option.getD_none]
    exact ⟨c.root_kind_nonatomic.1, c.root_kind_nonatomic.2, Or.inl trivial⟩
  | some y =>
    simp only [Option.getD_some]
    have hy := (List.mem_filter.mp (List.mem_of_getLast? h)).2
    simp only [Bool.and_eq_true, isCompound, beq_iff_eq] at hy
    obtain ⟨⟨hd, -⟩, hk⟩ := hy
    refine ⟨hk, ?_, Or.inr hd⟩
    obtain ⟨h1, h2⟩ := (c.desc_iff y i).mp hd
    simp only [isAtomic, beq_eq_false_iff_ne, ne_eq]; omega

/-- A transition domain is a non-atomic `<state>` that is the source or above it. -/
theorem domain_spec (hist : Vector (SSet c.n) c.n) (t : TId c.n) (d : Fin c.n)
    (h : c.domain hist t = some d) :
    c.kind d = .state ∧ c.isAtomic d = false ∧ (d = t.src ∨ c.isDescendant d t.src = true) := by
  unfold domain at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        exact ⟨hc.1.1.2, hc.1.2, Or.inl rfl⟩
      · simp only [Option.some.injEq] at h; subst h
        obtain ⟨h1, h2, h3⟩ := c.lcca_spec' t.src _
        refine ⟨h1, h2, ?_⟩
        rcases h3 with e | e
        · by_cases hs : t.src = c.root
          · exact Or.inl (e.trans hs.symm)
          · rw [e]; exact Or.inr (c.root_desc _ hs)
        · exact Or.inr e

theorem src_of_mem_chain (a : Fin c.n) (t : TId c.n) (tr : Transition D) (h : (t, tr) ∈ c.chain a) :
    t.src = a ∨ c.isDescendant t.src a = true := by
  simp only [chain, List.mem_flatMap, List.mem_cons, List.mem_map] at h
  obtain ⟨s, hs, p, -, he⟩ := h
  simp only [Prod.mk.injEq] at he
  rw [← he.1]
  rcases hs with e | e
  · exact Or.inl e
  · simp only [properAncestors, List.mem_reverse, List.mem_filter] at e
    exact Or.inr e.2

theorem mem_exitSet (cfg : SSet c.n) (hist : Vector (SSet c.n) c.n) (t : TId c.n) (x : Fin c.n) :
    (c.exitSet cfg hist t).mem x = true ↔
      ∃ d, c.domain hist t = some d ∧ cfg.mem x = true ∧ c.isDescendant d x = true := by
  simp only [exitSet, SSet.mem_ofPred, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    split at h2
    · rename_i d hd; exact ⟨d, hd, h1, h2⟩
    · cases h2
  · rintro ⟨d, hd, h1, h2⟩
    exact ⟨h1, by rw [hd]; exact h2⟩

theorem mem_exitUnion (cfg : SSet c.n) (hist : Vector (SSet c.n) c.n) (T : List (TId c.n))
    (x : Fin c.n) :
    (c.exitUnion cfg hist T).mem x = true ↔ ∃ t ∈ T, (c.exitSet cfg hist t).mem x = true := by
  simp [exitUnion]

theorem mem_entryOf (domHist hist : Vector (SSet c.n) c.n) (T : List (TId c.n)) (x : Fin c.n) :
    (c.entryOf domHist hist T).entered.mem x = true ↔
      ∃ t ∈ T, ∃ d, c.domain domHist t = some d ∧
        (c.entryPass hist d (c.targetsOf t)).entered.mem x = true := by
  unfold entryOf
  suffices h : ∀ (l : List (TId c.n)) (acc : EntryAcc c.n),
      (l.foldl (c.entryAdd domHist hist) acc).entered.mem x = true ↔
      acc.entered.mem x = true ∨ ∃ t ∈ l, ∃ d, c.domain domHist t = some d ∧
        (c.entryPass hist d (c.targetsOf t)).entered.mem x = true by
    rw [h]; simp
  intro l
  induction l with
  | nil => intro acc; simp
  | cons t l ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    unfold entryAdd
    split
    · rename_i hn
      constructor
      · rintro (h | ⟨u, hu, d, hd, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, d, hd, he⟩
      · rintro (h | ⟨u, hu, d, hd, he⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hu with e | e
          · subst e; rw [hn] at hd; cases hd
          · exact Or.inr ⟨u, e, d, hd, he⟩
    · rename_i d hd
      simp only [SSet.mem_union, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | ⟨u, hu, d', hd', he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨t, List.mem_cons_self .., d, hd, h⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, d', hd', he⟩
      · rintro (h | ⟨u, hu, d', hd', he⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hu with e | e
          · subst e; rw [hd] at hd'; simp only [Option.some.injEq] at hd'; subst hd'
            exact Or.inl (Or.inr he)
          · exact Or.inr ⟨u, e, d', hd', he⟩

theorem mem_order (v : Variant) (cands : List (TId c.n)) (S : TId c.n → Bool) (t : TId c.n)
    (h : t ∈ c.order v cands S) : S t = true := by
  unfold order at h
  split at h <;> exact (List.mem_filter.mp h).2

end WFChart

/-! ## Legality of microsteps and startup -/

theorem noMicrostep_config (v : Variant) (c : WFChart D) (m m' : Mach D c.n) (ev : Option String)
    (h : Spec.NoMicrostep v c m ev m') : m'.snap.config = m.snap.config := by
  obtain ⟨_, _, ⟨st, -, rfl, -⟩, -⟩ := h
  rfl

theorem finish_config (c : WFChart D) (m : Mach D c.n) (cfg : SSet c.n) :
    (finish c m cfg).snap.config = m.snap.config := by
  unfold finish; split <;> rfl

namespace Spec

/-- A microstep from a legal configuration reaches a legal configuration. -/
-- @tg: implements:: [[openspec:step-semantics#Legal Configurations]]
theorem microstep_legal (v : Variant) (c : WFChart D) (m m' : Mach D c.n) (ev : Option String)
    (h : Microstep v c m ev m') (hL : Legal c m.snap.config) : Legal c m'.snap.config := by
  obtain ⟨cands, S, m₁, hsel, -, happ⟩ := h
  have hsel' := (select_iff _ _ _ _ _ _ _).mp hsel
  obtain ⟨st, -, rfl, -⟩ := hsel
  obtain ⟨m₂, -, rfl⟩ := happ
  let C := m.snap.config
  let hist := m.snap.history
  let T := c.order v cands S
  let X := c.exitUnion C hist T
  let H := c.recordHistory C X hist
  let dom := c.domain hist
  let F : TId c.n → Fin c.n → EntryAcc c.n := fun t d => c.entryPass H d (c.targetsOf t)
  have hS : ∀ t ∈ T, S t = true := fun t ht => c.mem_order v cands S t ht
  have hdom : ∀ t ∈ T, ∀ d, dom t = some d →
      C.mem d = true ∧ c.kind d = .state ∧ c.isAtomic d = false := by
    intro t ht d hd
    obtain ⟨hk, ha, hds⟩ := c.domain_spec hist t d hd
    obtain ⟨-, a, hCa, -, tr, htr, -⟩ := Interp.select_enabled v c m ev cands S _ hsel' t (hS t ht)
    have hsrc : C.mem t.src = true := by
      rcases c.src_of_mem_chain a t tr htr with e | e
      · rw [e]; exact hCa
      · exact active_ancestor c C hL.parent a t.src hCa e
    refine ⟨?_, hk, ha⟩
    rcases hds with e | e
    · rw [e]; exact hsrc
    · exact active_ancestor c C hL.parent t.src d hsrc e
  have hinv : ∀ t ∈ T, ∀ d, dom t = some d → c.EntryInv d c.n (F t d) := by
    intro t ht d hd
    obtain ⟨hk, ha, -⟩ := c.domain_spec hist t d hd
    exact c.entryPass_inv H d hk ha _
  have hcf : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ∀ s, ∀ dt du, dom t = some dt → dom u = some du →
      ¬ (C.mem s = true ∧ c.isDescendant dt s = true ∧ c.isDescendant du s = true) := by
    intro t ht u hu hne s dt du hdt hdu ⟨h1, h2, h3⟩
    exact Interp.select_conflictFree v c m ev cands S _ hsel' t u (hS t ht) (hS u hu) hne s
      ⟨(c.mem_exitSet C hist t s).mpr ⟨dt, hdt, h1, h2⟩,
       (c.mem_exitSet C hist u s).mpr ⟨du, hdu, h1, h3⟩⟩
  apply legal_combine c C hL T dom F hdom hinv hcf
  intro x
  show ((C.diff X).union (c.entryOf hist H T).entered).mem x = true ↔ _
  simp only [SSet.mem_union, SSet.mem_diff, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  have hX : X.mem x = true ↔ Exited c C T dom x := by
    rw [c.mem_exitUnion]
    constructor
    · rintro ⟨t, ht, he⟩
      obtain ⟨d, hd, h1, h2⟩ := (c.mem_exitSet C hist t x).mp he
      exact ⟨t, ht, d, hd, h1, h2⟩
    · rintro ⟨t, ht, d, hd, h1, h2⟩
      exact ⟨t, ht, (c.mem_exitSet C hist t x).mpr ⟨d, hd, h1, h2⟩⟩
  have hE := c.mem_entryOf hist H T x
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · refine Or.inl ⟨h1, fun hx => ?_⟩
      rw [hX.mpr hx] at h2; cases h2
    · exact Or.inr (hE.mp h)
  · rintro (⟨h1, h2⟩ | h)
    · refine Or.inl ⟨h1, ?_⟩
      cases e : X.mem x
      · rfl
      · exact absurd (hX.mp e) h2
    · exact Or.inr (hE.mpr h)

/-- Stabilisation keeps the configuration legal. -/
theorem settle_legal (v : Variant) (c : WFChart D) {m : Mach D c.n} {k : Nat} {m' : Mach D c.n}
    (h : Settle v c m k m') (hL : Legal c m.snap.config) : Legal c m'.snap.config := by
  induction h with
  | halt _ hr =>
    rw [finish_config, ← (runI_iff _ _ _ _).mp hr, runInstrs_config]; exact hL
  | isDone _ => exact hL
  | eventless _ hm _ ih => exact ih (microstep_legal v c _ _ none hm hL)
  | @internal m₀ m₁ e _ _ _ _ _ hn _ hm _ ih =>
    have hc : (m₁.pop.bind e).snap.config = m₀.snap.config :=
      (rfl : (m₁.pop.bind e).snap.config = m₁.snap.config).trans (noMicrostep_config v c m₀ m₁ none hn)
    exact ih (microstep_legal v c _ _ _ hm (hc ▸ hL))
  | @internalIgnored m₀ m₁ e _ m₂ _ _ _ hn _ hn' _ ih =>
    have hc : m₂.snap.config = m₀.snap.config :=
      (noMicrostep_config v c _ _ _ hn').trans
        ((rfl : (m₁.pop.bind e).snap.config = m₁.snap.config).trans (noMicrostep_config v c m₀ m₁ none hn))
    exact ih (hc ▸ hL)
  | @invokeMore m₀ m₁ m₂ _ _ _ hn _ hr _ _ ih =>
    have hc : m₂.clearInvoke.snap.config = m₀.snap.config := by
      show m₂.snap.config = _
      rw [← (runI_iff _ _ _ _).mp hr, runInstrs_config, noMicrostep_config v c _ _ none hn]
    exact ih (hc ▸ hL)
  | @stable m₀ m₁ m₂ _ hn _ hr _ =>
    have hc : m₂.clearInvoke.snap.config = m₀.snap.config := by
      show m₂.snap.config = _
      rw [← (runI_iff _ _ _ _).mp hr, runInstrs_config, noMicrostep_config v c _ _ none hn]
    exact hc ▸ hL

/-- Startup reaches a legal configuration. -/
-- @tg: implements:: [[openspec:step-semantics#Legal Sessions In A System]]
theorem startFrom_legal (v : Variant) (c : WFChart D) (s₀ s : Snapshot D c.n)
    (effs : List (Effect D.Val)) (h : StartFrom v c s₀ s effs) : Legal c s.config := by
  obtain ⟨k, hs⟩ := h
  cases hs with
  | @mk m₁ m₂ k' m' _ _ hset =>
  apply settle_legal v c hset
  let F := startAcc c m₁
  have hk := c.root_kind_nonatomic
  have hinv : c.EntryInv c.root c.n F := c.entryPass_inv _ c.root hk.1 hk.2 _
  have hmem : ∀ x, (startPost c m₁ m₂).snap.config.mem x = true ↔
      x = c.root ∨ F.entered.mem x = true := by
    intro x
    show ((rootConfig c).union F.entered).mem x = true ↔ _
    simp only [rootConfig, SSet.mem_union, SSet.mem_insert, SSet.mem_empty, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq]
    exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl
  have hne : ∀ x, F.entered.mem x = true → x ≠ c.root := by
    intro x hx e; subst e
    have := (hinv.entered_parent _ hx).1; rw [c.not_desc_root] at this; cases this
  have hchild : ∀ j p, c.parent j = some p → j ≠ c.root := by
    intro j p hj e; subst e; rw [c.parent_root] at hj; cases hj
  refine ⟨(hmem _).mpr (Or.inl rfl), ?_, ?_, ?_, ?_⟩
  · intro x p hx hp
    rcases (hmem x).mp hx with e | e
    · subst e; rw [c.parent_root] at hp; cases hp
    · obtain ⟨-, -, p', hp', hpd⟩ := hinv.entered_parent x e
      rw [hp] at hp'; simp only [Option.some.injEq] at hp'; subst hp'
      exact (hmem p).mpr hpd
  · intro x hx
    rcases (hmem x).mp hx with e | e
    · subst e; show (c.kind c.root).isHistory = false; rw [c.kind_root]; rfl
    · exact (hinv.entered_parent x e).2.1
  · intro x ch hx hkx hp hh
    rcases (hmem x).mp hx with e | e
    · subst e; rw [c.kind_root] at hkx; cases hkx
    · exact (hmem ch).mpr (Or.inr (hinv.entered_parallel x ch e hkx hp hh))
  · intro x hx hkx hax
    have hchosen : ∃ ch, F.chosen[x] = some ch ∧ c.parent ch = some x ∧ c.isHistory ch = false ∧
        (x = c.root ∨ F.entered.mem x = true) := by
      rcases (hmem x).mp hx with e | e
      · subst e; obtain ⟨ch, h1, h2, h3⟩ := hinv.domain; exact ⟨ch, h1, h2, h3, Or.inl rfl⟩
      · obtain ⟨ch, h1, h2, h3⟩ := hinv.chosen x e hkx hax; exact ⟨ch, h1, h2, h3, Or.inr e⟩
    obtain ⟨ch, h1, h2, h3, h4⟩ := hchosen
    have hc := hinv.children_chosen x ch h4 hkx h1 h2 h3
    refine ⟨ch, h2, (hmem ch).mpr (Or.inr ((hc ch h2).mpr rfl)), fun j hj hjm => ?_⟩
    rcases (hmem j).mp hjm with e | e
    · exact absurd e (hchild j x hj)
    · exact (hc j hj).mp e

theorem start_legal (v : Variant) (c : WFChart D) (s : Snapshot D c.n)
    (effs : List (Effect D.Val)) (h : Start v c s effs) : Legal c s.config :=
  startFrom_legal v c _ s effs h

/-- A macrostep from a legal configuration reaches a legal configuration. -/
-- @tg: implements:: [[openspec:step-semantics#Legal Configurations]]
-- @tg: implements:: [[openspec:step-semantics#Legal Sessions In A System]]
theorem macrostep_legal (v : Variant) (c : WFChart D) (s s' : Snapshot D c.n) (e : Event D.Val)
    (effs : List (Effect D.Val)) (h : Macrostep v c s e s' effs) (hL : Legal c s.config) :
    Legal c s'.config := by
  obtain ⟨k, h⟩ := h
  cases h with
  | notRunning _ => exact hL
  | taken _ hr hm hset =>
    apply settle_legal v c hset
    apply microstep_legal v c _ _ _ hm
    rw [← (runI_iff _ _ _ _).mp hr, runInstrs_config]; exact hL
  | ignored _ hr hn hset =>
    apply settle_legal v c hset
    rw [noMicrostep_config v c _ _ _ hn, ← (runI_iff _ _ _ _).mp hr, runInstrs_config]; exact hL

end Spec

end Harel.Core
