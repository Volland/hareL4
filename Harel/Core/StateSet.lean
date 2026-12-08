/-!
# Canonical state sets

A set of states of a chart with `n` states is a `Vector Bool n` indexed by document order, so
set equality is `=`.
-/

namespace Harel.Core

/-- A set of states, canonical: one bit per state in document order. -/
abbrev SSet (n : Nat) := Vector Bool n

namespace SSet

variable {n : Nat}

def empty (n : Nat) : SSet n := Vector.replicate n false
def ofPred (p : Fin n → Bool) : SSet n := Vector.ofFn p
def mem (s : SSet n) (i : Fin n) : Bool := s[i]
def insert (s : SSet n) (i : Fin n) : SSet n := ofPred fun j => i == j || s.mem j
def erase (s : SSet n) (i : Fin n) : SSet n := ofPred fun j => i != j && s.mem j
def union (s t : SSet n) : SSet n := ofPred fun i => s.mem i || t.mem i
def diff (s t : SSet n) : SSet n := ofPred fun i => s.mem i && !t.mem i
/-- The members in document order. -/
def toList (s : SSet n) : List (Fin n) := (List.finRange n).filter s.mem
def isEmpty (s : SSet n) : Bool := s.toList.isEmpty

@[simp] theorem mem_ofPred (p : Fin n → Bool) (i : Fin n) : (ofPred p).mem i = p i := by
  simp [ofPred, mem]
@[simp] theorem mem_empty (i : Fin n) : (empty n).mem i = false := by simp [empty, mem]
@[simp] theorem mem_insert (s : SSet n) (i j : Fin n) :
    (s.insert i).mem j = (i == j || s.mem j) := by
  simp [insert]
@[simp] theorem mem_erase (s : SSet n) (i j : Fin n) :
    (s.erase i).mem j = (i != j && s.mem j) := by
  simp [erase]
@[simp] theorem mem_union (s t : SSet n) (i : Fin n) : (s.union t).mem i = (s.mem i || t.mem i) := by
  simp [union]
@[simp] theorem mem_diff (s t : SSet n) (i : Fin n) : (s.diff t).mem i = (s.mem i && !t.mem i) := by
  simp [diff]
@[simp] theorem mem_toList (s : SSet n) (i : Fin n) : i ∈ s.toList ↔ s.mem i = true := by
  simp [toList, List.mem_filter, List.mem_finRange]

theorem ext {s t : SSet n} (h : ∀ i, s.mem i = t.mem i) : s = t := by
  apply Vector.ext; intro i hi; exact h ⟨i, hi⟩

end SSet

end Harel.Core
