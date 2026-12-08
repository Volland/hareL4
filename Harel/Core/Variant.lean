/-!
# Variants and errata

A `Variant` is the semantic reading a chart runs under: a selection policy (the priority order
that resolves conflicting transitions) and one flag per `Erratum`, a recorded point where the
W3C prose and Appendix D disagree. The variant is part of a chart's identity.
-/

namespace Harel.Core

/-- The points where W3C SCXML's normative prose and its informative Appendix D disagree.
Each has a counterexample chart and a theorem in `Harel.Core.Errata`. -/
inductive Erratum where
  /-- Appendix D's `enterStates` checks only the grandparent of an entered `<final>` for parallel
  completion, so a parallel state whose region is itself a completed parallel state never
  raises `done.state`. The prose raises it whenever all children of a parallel state are in
  final states. -/
  | nestedParallelDone
  /-- W3C 3.13 executes the selected transitions' content "in document order"; Appendix D
  executes it in the order of the atomic states that selected the transitions. -/
  | transitionOrder
deriving DecidableEq, Repr, Inhabited

/-- Every erratum, for statements that quantify over them. -/
def Erratum.all : List Erratum := [.nestedParallelDone, .transitionOrder]

theorem Erratum.mem_all (e : Erratum) : e ∈ Erratum.all := by cases e <;> simp [Erratum.all]

/-- Named selection policies. `sourcePostorder` orders transitions by the post-order position
of their source state (descendants before ancestors, otherwise document order), then by their
own document order: the W3C priority of 3.13. -/
inductive Policy where
  | sourcePostorder
deriving DecidableEq, Repr, Inhabited

/-- A semantic variant: a selection policy and one flag per `Erratum`; a flag set to `true`
follows Appendix D at that point. -/
-- @tg: implements:: [[openspec:step-semantics#Variant]] {confidence: partial}
structure Variant where
  policy : Policy
  /-- `Erratum.nestedParallelDone` follows Appendix D. -/
  nestedParallelDone : Bool
  /-- `Erratum.transitionOrder` follows Appendix D. -/
  transitionOrder : Bool
deriving DecidableEq, Repr, Inhabited

/-- The value of an erratum flag. -/
def Variant.flag (v : Variant) : Erratum → Bool
  | .nestedParallelDone => v.nestedParallelDone
  | .transitionOrder => v.transitionOrder

/-- Set one erratum flag. -/
def Variant.setFlag (v : Variant) : Erratum → Bool → Variant
  | .nestedParallelDone, b => { v with nestedParallelDone := b }
  | .transitionOrder, b => { v with transitionOrder := b }

/-- The W3C prose: the default. -/
def Variant.prose : Variant := ⟨.sourcePostorder, false, false⟩

/-- W3C Appendix D, the reading vertep's Rust core follows. -/
def Variant.appendixD : Variant := ⟨.sourcePostorder, true, true⟩

/-- The `harel:variant` attribute value of a variant, when it is a named one. -/
def Variant.name? (v : Variant) : Option String :=
  if v = .prose then some "prose" else if v = .appendixD then some "appendixD" else none

end Harel.Core
