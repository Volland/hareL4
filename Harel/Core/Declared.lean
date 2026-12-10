import Harel.Core.Step

/-!
# Declared data locations

Every `<data>` initialisation request a step issues names a `<data>` item of the chart: the
startup requests come from the chart's `<data>` items, and a microstep requests one only under
late binding, for a state entered for the first time. Assignment targets are not checked here:
they come from chart syntax, and an undeclared one raises `error.execution` when it runs.
-/

namespace Harel.Core

variable {D : Datamodel}

theorem WFChart.declare_not_mem_doneInstrs (c : WFChart D) (v : Variant) (cfg : SSet c.n)
    (s : Fin c.n) (cfg' : SSet c.n) (d : DataDecl D) :
    Instr.declare cfg' d ∉ c.doneInstrs v cfg s := by
  unfold WFChart.doneInstrs
  split
  · simp
  · split
    · simp
    · simp

theorem WFChart.declare_mem_entryInstrs (c : WFChart D) (v : Variant) (C1 entered : SSet c.n)
    (acc : EntryAcc c.n) (cfg : SSet c.n) (d : DataDecl D)
    (h : Instr.declare cfg d ∈ c.entryInstrs v C1 entered acc) :
    c.1.binding = .late ∧ ∃ s, entered.mem s = false ∧ d ∈ (c.state s).data := by
  simp only [WFChart.entryInstrs, List.mem_flatMap, List.mem_append] at h
  obtain ⟨s, _, h⟩ := h
  rcases h with (((h | h) | h) | h) | h
  · split at h
    · rename_i hb
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
      simp only [List.mem_map, Instr.declare.injEq] at h
      obtain ⟨d', hd', -, rfl⟩ := h
      exact ⟨hb.1, s, hb.2, (List.mem_filter.mp hd').1⟩
    · simp at h
  · simp at h
  · split at h <;> simp at h
  · simp at h
  · split at h
    · exact absurd h (c.declare_not_mem_doneInstrs v _ s cfg d)
    · simp at h

namespace Spec

/-- The `<data>` requests a step issues name the chart's `<data>` items: startup requests by
`id`, and microstep requests (late binding only) for a state not entered before. -/
-- @tg: implements:: [[openspec:step-semantics#No Undeclared Locations]]
theorem requests_declared (v : Variant) (c : WFChart D) :
    (∀ cfg d, Instr.declare cfg d ∈ startInstrs c →
      ∃ s, ∃ d' ∈ (c.state s).data, d'.id = d.id) ∧
    (∀ (m₁ : Mach D c.n) cfg d, Instr.declare cfg d ∈ startEntryInstrs v c m₁ →
      c.1.binding = .late ∧ ∃ s, m₁.snap.entered.mem s = false ∧ d ∈ (c.state s).data) ∧
    (∀ (s : Snapshot D c.n) cands S cfg d, Instr.declare cfg d ∈ (mkPlan v c s cands S).instrs →
      c.1.binding = .late ∧ ∃ st, s.entered.mem st = false ∧ d ∈ (c.state st).data) := by
  refine ⟨fun cfg d h => ?_, fun m₁ cfg d h => ?_, fun s cands S cfg d h => ?_⟩
  · simp only [startInstrs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at h
    rcases h with (⟨s, -, d', hd', he⟩ | ⟨s, -, d', ⟨hd', -⟩, he⟩) | h
    · refine ⟨s, d', hd', ?_⟩
      simp only [Instr.declare.injEq] at he; rw [← he.2]
    · refine ⟨s, d', hd', ?_⟩
      simp only [Instr.declare.injEq] at he; rw [he.2]
    · split at h <;> simp at h
  · exact c.declare_mem_entryInstrs v _ _ _ cfg d h
  · simp only [mkPlan, List.mem_append, List.mem_map] at h
    rcases h with (h | ⟨t, -, ht⟩) | h
    · simp only [WFChart.exitInstrs, List.mem_flatMap, List.mem_append, List.mem_map] at h
      obtain ⟨_, _, h⟩ := h
      rcases h with ⟨_, _, h⟩ | h <;> simp at h
    · cases ht
    · exact c.declare_mem_entryInstrs v _ _ _ cfg d h

end Spec

end Harel.Core
