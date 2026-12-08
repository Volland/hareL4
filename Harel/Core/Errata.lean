import Harel.Core.Sound
import Harel.Core.Null

/-!
# Errata: counterexample charts

Each `Erratum` has a chart where `Variant.prose` and the prose variant with that one flag set
take different macrosteps. `variants_differ` is proved by cases on `Erratum`: a new erratum
without a counterexample breaks the build. The interpreter is evaluated in the kernel
(`decide +kernel`, no extra axioms) and the result is carried to the specification by
`Interp.start_sound` and `Interp.macrostep_sound`.
-/

namespace Harel.Core

namespace Errata

/-! ## Building charts -/

private def atomic (id : String) (ts : List (Transition Null) := []) : State Null :=
  .mk id .state none ts [] [] [] [] [] none []

private def final (id : String) : State Null :=
  .mk id .final none [] [] [] [] [] [] none []

private def compound (id : String) (kids : List (State Null)) (ts : List (Transition Null) := []) :
    State Null :=
  .mk id .state none ts [] [] kids [] [] none []

private def parallel (id : String) (kids : List (State Null)) (ts : List (Transition Null) := []) :
    State Null :=
  .mk id .parallel none ts [] [] kids [] [] none []

/-- The external event `e`. -/
def ev : Event Null.Val := { name := "e", type := .external }

/-- `Erratum.nestedParallelDone`: `P` is parallel with regions `Q` (itself parallel) and `r`.
When `e` completes `Q`, the prose raises `done.state.P` and the chart moves to `out`;
Appendix D checks only the grandparent of the entered final state and stays in `P`. -/
def nestChart : WFChart Null := ⟨{ states := [
  parallel "P" [
      parallel "Q" [
        compound "q1" [atomic "a" [{ events := ["e"], targets := ["f1"] }], final "f1"],
        compound "q2" [final "f2"]],
      compound "r" [final "fr"]]
    [{ events := ["done.state.P"], targets := ["out"] }],
  atomic "out"] }, by decide⟩

/-- `Erratum.transitionOrder`: on `e`, region `A`'s atomic state `a` selects its own targetless
transition and region `B`'s state `b` selects the parallel parent `P`'s. The prose logs `P` then
`a` (document order); Appendix D logs `a` then `P` (the order of the selecting states). -/
def orderChart : WFChart Null := ⟨{ states := [
  parallel "P" [
      compound "A" [atomic "a" [{ events := ["e"], body := [.log (some "a") none] }]],
      compound "B" [atomic "b"]]
    [{ events := ["e"], body := [.log (some "P") none] }]] }, by decide⟩

/-- The counterexample chart of each erratum. -/
def chartOf : Erratum → WFChart Null
  | .nestedParallelDone => nestChart
  | .transitionOrder => orderChart

/-! ## Checking a counterexample -/

/-- The labels of the `log` effects, in order. -/
def logLabels {V : Type} : List (Effect V) → List (Option String)
  | [] => []
  | .log l _ :: r => l :: logLabels r
  | _ :: r => logLabels r

/-- Start the chart under the prose, then run `ev` under the prose and under the prose with one
flag set: `true` when the configurations or the logs differ. -/
def differs (c : WFChart Null) (e : Erratum) (fuel : Nat) : Bool :=
  match Interp.start fuel .prose c with
  | .ok s _ =>
    match Interp.macrostep fuel .prose c s ev,
        Interp.macrostep fuel (Variant.prose.setFlag e true) c s ev with
    | .ok s₁ f₁, .ok s₂ f₂ => s₁.config != s₂.config || logLabels f₁ != logLabels f₂
    | _, _ => false
  | .outOfFuel => false

/-- The specification takes different macrosteps under the two variants. -/
def Witness (c : WFChart Null) (e : Erratum) : Prop :=
  ∃ (s : Snapshot Null c.n) (f : List (Effect Null.Val)) (s₁ s₂ : Snapshot Null c.n)
    (f₁ f₂ : List (Effect Null.Val)),
    Spec.Start .prose c s f ∧ Spec.Macrostep .prose c s ev s₁ f₁ ∧
    Spec.Macrostep (Variant.prose.setFlag e true) c s ev s₂ f₂ ∧
    (s₁.config ≠ s₂.config ∨ f₁ ≠ f₂)

theorem differs_sound (c : WFChart Null) (e : Erratum) (fuel : Nat)
    (h : differs c e fuel = true) : Witness c e := by
  unfold differs at h
  match hs : Interp.start fuel .prose c with
  | .outOfFuel => simp [hs] at h
  | .ok s f =>
    simp only [hs] at h
    match h₁ : Interp.macrostep fuel .prose c s ev,
        h₂ : Interp.macrostep fuel (Variant.prose.setFlag e true) c s ev with
    | .ok s₁ f₁, .ok s₂ f₂ =>
      simp only [h₁, h₂] at h
      obtain ⟨k, -, hk⟩ := Interp.start_sound fuel .prose c s f hs
      obtain ⟨k₁, -, hk₁⟩ := Interp.macrostep_sound fuel .prose c s s₁ ev f₁ h₁
      obtain ⟨k₂, -, hk₂⟩ := Interp.macrostep_sound fuel _ c s s₂ ev f₂ h₂
      refine ⟨s, f, s₁, s₂, f₁, f₂, ⟨k, hk⟩, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ?_⟩
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr fun e => h (by rw [e])
    | .ok _ _, .outOfFuel => simp [h₁, h₂] at h
    | .outOfFuel, _ => simp [h₁] at h

/-- Every erratum has a counterexample: toggling its flag alone on `Variant.prose` changes a
macrostep of its chart. -/
-- @tg: implements:: [[openspec:step-semantics#Errata Are Checked Artefacts]]
theorem variants_differ (e : Erratum) : Witness (chartOf e) e := by
  cases e with
  | nestedParallelDone => exact differs_sound _ _ 10 (by decide +kernel)
  | transitionOrder => exact differs_sound _ _ 10 (by decide +kernel)

end Errata

end Harel.Core
