import Harel.Core.WellFormed

/-!
# WFChart and its compiled tables

`WFChart D` is a chart with its proof of well-formedness. Its states are numbered in document
order (`Fin n`, the root `<scxml>` is `0`), and the semantics reads them through tables:
parent, children, depth, kind, document-order rank, subtree size and the least common compound
ancestor. The theorems in `Harel.Core.Compiled` prove that each table agrees with the tree.
-/

namespace Harel.Core

variable {D : Datamodel}

/-- A chart that carries its proof of well-formedness; the type every public API takes. -/
-- @tg: implements:: [[openspec:chart-model#WFChart With Compiled Tables]]
def WFChart (D : Datamodel) := {c : Chart D // WellFormed c}

namespace WFChart

variable (c : WFChart D)

/-- The number of states, the root `<scxml>` included. -/
def n : Nat := c.1.nodes.length

theorem nodes_eq : c.1.nodes = flat none 0 0 c.1.root := rfl

theorem n_eq : c.n = c.1.root.size := flat_length _ _ _ _

theorem n_pos : 0 < c.n := by rw [n_eq]; exact State.size_pos _

/-- The root, `<scxml>`. -/
def root : Fin c.n := ⟨0, c.n_pos⟩

def node (i : Fin c.n) : Node D := c.1.nodes[i.1]'i.2
def state (i : Fin c.n) : State D := (c.node i).state
def kind (i : Fin c.n) : Kind := (c.state i).kind
def size (i : Fin c.n) : Nat := (c.node i).size
def depth (i : Fin c.n) : Nat := (c.node i).depth

/-- The parent table. -/
def parent (i : Fin c.n) : Option (Fin c.n) :=
  match (c.node i).parent with
  | some p => if h : p < c.n then some ⟨p, h⟩ else none
  | none => none

/-- The children table, in document order. -/
def children (i : Fin c.n) : List (Fin c.n) :=
  (List.finRange c.n).filter (fun j => c.parent j == some i)

/-- The document-order rank of a state: states are numbered in document order. -/
def docOrder (i : Fin c.n) : Nat := i.1

/-- `j` is a proper descendant of `a`: it lies in `a`'s subtree interval. -/
def isDescendant (a j : Fin c.n) : Bool := a.1 < j.1 && j.1 < a.1 + c.size a

/-- `a` is a compound state for the purpose of transition domains: a `<state>` (or the root). -/
def isCompound (a : Fin c.n) : Bool := c.kind a == .state

/-- The least common compound ancestor of `i` and the states `js`: the deepest compound proper
ancestor of `i` that is an ancestor of, or equal to, every state in `js` (W3C `findLCCA`). -/
def lcca (i : Fin c.n) (js : List (Fin c.n)) : Fin c.n :=
  ((List.finRange c.n).filter (fun a =>
    c.isDescendant a i && js.all (fun j => a == j || c.isDescendant a j) && c.isCompound a)
  ).getLast?.getD c.root

/-! ## Structural facts -/

theorem good : Good none 0 c.1.nodes := flat_good _ _ _ _

theorem szAt_eq (i : Fin c.n) : szAt c.1.nodes i.1 = c.size i := by
  simp [szAt, size, node, List.getElem?_eq_getElem i.2]

theorem parAt_eq (i : Fin c.n) : parAt c.1.nodes i.1 = (c.node i).parent := by
  simp [parAt, node, List.getElem?_eq_getElem i.2]

theorem size_bound (i : Fin c.n) : 1 ≤ c.size i ∧ i.1 + c.size i ≤ c.n := by
  have := c.good.bound i.1 i.2; rw [szAt_eq] at this; exact this

theorem node_root : c.node c.root = ⟨c.1.root, none, c.1.root.size, 0⟩ := by
  simp only [node, root, nodes_eq, Chart.root, flat, List.getElem_cons_zero]

@[simp] theorem root_val : c.root.1 = 0 := rfl

theorem size_zero (h : 0 < c.n) : c.size ⟨0, h⟩ = c.n := by
  have : c.node ⟨0, h⟩ = c.node c.root := rfl
  rw [size, this, node_root, n_eq]

theorem size_root : c.size c.root = c.n := c.size_zero c.n_pos

theorem szAt_zero : szAt c.1.nodes 0 = c.n := by
  have := c.szAt_eq c.root; simp only [root_val] at this; rw [this, size_root]

theorem kind_root : c.kind c.root = .state := by
  simp only [kind, state, node_root, Chart.root, State.kind]

/-- The raw parent of a node lies before it, and the node lies in its parent's interval. -/
theorem node_parent_lt (i : Fin c.n) (p : Nat) (h : (c.node i).parent = some p) :
    p < i.1 ∧ i.1 < p + szAt c.1.nodes p := by
  rcases c.good.parent i.1 i.2 with ⟨h1, _⟩ | ⟨k', hk', h1, h2, _⟩
  · rw [parAt_eq, h] at h1; cases h1
  · rw [parAt_eq, h] at h1; simp at h1; subst h1; exact ⟨hk', h2⟩

theorem parent_some (i : Fin c.n) (p : Nat) (h : (c.node i).parent = some p) :
    ∃ hp : p < c.n, c.parent i = some ⟨p, hp⟩ := by
  have := c.node_parent_lt i p h
  have hp : p < c.n := by have := i.2; omega
  exact ⟨hp, by simp [parent, h, hp]⟩

/-- Every state but the root has a parent. -/
theorem parent_ne_none (i : Fin c.n) (hi : i ≠ c.root) : c.parent i ≠ none := by
  have hi' : i.1 ≠ 0 := by intro h; apply hi; ext; simp [h]
  rcases c.good.parent i.1 i.2 with ⟨_, h2⟩ | ⟨k', _, h1, _, _⟩
  · have := h2 0 (by omega)
    rw [szAt_zero] at this
    exact absurd i.2 (by omega)
  · rw [parAt_eq] at h1
    obtain ⟨_, h⟩ := c.parent_some i k' (by simpa using h1)
    simp [h]

/-- The root has no parent. -/
theorem parent_root : c.parent c.root = none := by
  simp [parent, node_root]

/-! ## Identifiers -/

theorem nodeOk (i : Fin c.n) : NodeOk c.1.nodes i.1 (c.node i) := by
  have h := c.2.2.2.2.2 (c.node i, i.1)
  apply h
  rw [List.mem_zipIdx_iff_getElem?]
  simp [node, List.getElem?_eq_getElem i.2]

theorem id_ncname (i : Fin c.n) (hi : i ≠ c.root) : NCName (c.state i).id :=
  (c.nodeOk i).1 (fun h => hi (Fin.ext h))

theorem id_root : (c.state c.root).id = "" := by
  simp [state, node_root, Chart.root, State.id]

/-- Distinct states have distinct ids. -/
theorem id_inj {i j : Fin c.n} (h : (c.state i).id = (c.state j).id) : i = j := by
  by_cases hi : i = c.root <;> by_cases hj : j = c.root
  · rw [hi, hj]
  · have := c.id_ncname j hj; rw [← h, hi, id_root] at this; simp [NCName, isNCName] at this
  · have := c.id_ncname i hi; rw [h, hj, id_root] at this; simp [NCName, isNCName] at this
  · have hi' : i.1 ≠ 0 := by intro h; apply hi; ext; simp [h]
    have hj' : j.1 ≠ 0 := by intro h; apply hj; ext; simp [h]
    have hnd := c.2.2.1
    have hl : (c.1.nodes.tail.map (·.state.id)).length = c.n - 1 := by simp [n]
    have hi2 : i.1 - 1 < (c.1.nodes.tail.map (·.state.id)).length := by rw [hl]; omega
    have hj2 : j.1 - 1 < (c.1.nodes.tail.map (·.state.id)).length := by rw [hl]; omega
    have e1 : (c.1.nodes.tail.map (·.state.id))[i.1 - 1] = (c.state i).id := by
      simp only [List.getElem_map, List.getElem_tail, state, node, show i.1 - 1 + 1 = i.1 by omega]; rfl
    have e2 : (c.1.nodes.tail.map (·.state.id))[j.1 - 1] = (c.state j).id := by
      simp only [List.getElem_map, List.getElem_tail, state, node, show j.1 - 1 + 1 = j.1 by omega]; rfl
    have := (List.Nodup.getElem_inj hnd (hi := hi2) (hj := hj2)).mp (e1.trans (h.trans e2.symm))
    exact Fin.ext (by omega)

end WFChart

theorem le_of_mem_getLast? {n : Nat} : ∀ {l : List (Fin n)}, l.Pairwise (· < ·) →
    ∀ {x y}, x ∈ l → l.getLast? = some y → x ≤ y
  | [], _, _, _, hx, _ => by simp at hx
  | [a], _, x, y, hx, hy => by simp at hx hy; subst hx hy; exact Nat.le_refl _
  | a :: b :: t, hp, x, y, hx, hy => by
    have hy' : (b :: t).getLast? = some y := by simpa [List.getLast?_cons_cons] using hy
    rcases List.mem_cons.mp hx with h | h
    · subst h
      have hym := List.mem_of_getLast? hy'
      exact Nat.le_of_lt ((List.pairwise_cons.mp hp).1 y hym)
    · exact le_of_mem_getLast? (List.pairwise_cons.mp hp).2 h hy'

namespace Compiled

variable (c : WFChart D)

/-- The parent table agrees with the tree: when `s` is a child of `p` in the chart's tree, the
compiled parent of the index of `s` is the index of `p`, and both occur. -/
theorem parent_spec {p s : State D} (hp : Sub p c.1.root) (hs : s ∈ p.children) :
    (∃ i j : Fin c.n, c.state i = p ∧ c.state j = s) ∧
    ∀ i j : Fin c.n, c.state i = p → c.state j = s → c.parent j = some i := by
  obtain ⟨k, hk, h1, h2⟩ := flat_occ none 0 0 c.1.root p hp
  obtain ⟨j, hj, h3, h4⟩ := h2 s hs
  have hk' : k < c.n := hk
  have hj' : j < c.n := hj
  have ek : c.state ⟨k, hk'⟩ = p := h1
  have ej : c.state ⟨j, hj'⟩ = s := h3
  refine ⟨⟨⟨k, hk'⟩, ⟨j, hj'⟩, ek, ej⟩, fun i j' hi hj'' => ?_⟩
  have e1 : i = ⟨k, hk'⟩ := c.id_inj (by rw [hi, ek])
  have e2 : j' = ⟨j, hj'⟩ := c.id_inj (by rw [hj'', ej])
  subst e1 e2
  obtain ⟨_, h⟩ := c.parent_some ⟨j, hj'⟩ k (by simpa [WFChart.node, WFChart.nodes_eq] using h4)
  exact h

/-- The document-order table agrees with the tree: the state of rank `r` is the `r`-th state
of the chart's preorder (document-order) traversal. -/
theorem docOrder_spec (i : Fin c.n) :
    c.1.root.preorder[c.docOrder i]? = some (c.state i) := by
  rw [← flat_states none 0 0 c.1.root]
  simp [WFChart.docOrder, WFChart.state, WFChart.node, WFChart.nodes_eq, List.getElem?_map,
    List.getElem?_eq_getElem (show i.1 < (flat none 0 0 c.1.root).length from i.2)]

/-- The least common compound ancestor table is correct: for a state `i` other than the root,
`lcca i js` is a compound proper ancestor of `i` and an ancestor of (or equal to) every state
in `js`, and every other such state is an ancestor of it. -/
theorem lcca_spec (i : Fin c.n) (js : List (Fin c.n)) (hi : i ≠ c.root) :
    let a := c.lcca i js
    c.isDescendant a i = true ∧ (∀ j ∈ js, a = j ∨ c.isDescendant a j = true) ∧
    c.isCompound a = true ∧
    ∀ a' : Fin c.n, c.isDescendant a' i = true → (∀ j ∈ js, a' = j ∨ c.isDescendant a' j = true) →
      c.isCompound a' = true → a' = a ∨ c.isDescendant a' a = true := by
  intro a
  let P : Fin c.n → Bool := fun a =>
    c.isDescendant a i && js.all (fun j => a == j || c.isDescendant a j) && c.isCompound a
  have hi' : i.1 ≠ 0 := by intro h; apply hi; ext; simp [h]
  have hroot : P c.root = true := by
    simp only [P, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨?_, fun j _ => ?_⟩, ?_⟩
    · simp only [WFChart.isDescendant, WFChart.root, WFChart.size_zero, Bool.and_eq_true,
        decide_eq_true_iff]
      exact ⟨decide_eq_true (Nat.pos_of_ne_zero hi'), by rw [Nat.zero_add]; exact i.2⟩
    · by_cases hj : j = c.root
      · exact Or.inl hj.symm
      · right
        have hj' : j.1 ≠ 0 := by intro h; apply hj; ext; simp [h]
        simp only [WFChart.isDescendant, WFChart.root, WFChart.size_zero, Bool.and_eq_true,
          decide_eq_true_iff]
        exact ⟨decide_eq_true (Nat.pos_of_ne_zero hj'), by rw [Nat.zero_add]; exact j.2⟩
    · simp [WFChart.isCompound, WFChart.kind_root]
  have hmem : c.root ∈ (List.finRange c.n).filter P :=
    List.mem_filter.mpr ⟨List.mem_finRange _, hroot⟩
  obtain ⟨y, hy⟩ : ∃ y, ((List.finRange c.n).filter P).getLast? = some y := by
    cases h : ((List.finRange c.n).filter P).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) (List.ne_nil_of_mem hmem)
    | some y => exact ⟨y, rfl⟩
  have ha : a = y := by simp only [a, WFChart.lcca]; rw [show (fun a => _) = P from rfl, hy]; rfl
  have hPy : P y = true := (List.mem_filter.mp (List.mem_of_getLast? hy)).2
  have hsorted := (List.pairwise_lt_finRange c.n).filter P
  rw [ha]
  simp only [P, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hPy
  refine ⟨hPy.1.1, hPy.1.2, hPy.2, fun a' h1 h2 h3 => ?_⟩
  have hPa' : P a' = true := by
    simp only [P, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨h1, h2⟩, h3⟩
  have hle : a' ≤ y := le_of_mem_getLast? hsorted (List.mem_filter.mpr ⟨List.mem_finRange _, hPa'⟩) hy
  by_cases heq : a' = y
  · exact Or.inl heq
  · right
    have hlt : a'.1 < y.1 := Nat.lt_of_le_of_ne hle (fun h => heq (Fin.ext h))
    have hyi := hPy.1.1
    simp only [WFChart.isDescendant, Bool.and_eq_true, decide_eq_true_eq] at h1 hyi ⊢
    exact ⟨hlt, by omega⟩

end Compiled

end Harel.Core
