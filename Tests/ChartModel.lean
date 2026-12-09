import Harel.Core

/-! Tests for the `chart-model` capability. -/

open Harel.Core

namespace ChartModelTests

/-- A small datamodel standing in for Native (milestone M3) in the generic-chart test. -/
def Toy : Datamodel where
  Expr := Nat
  Loc := String
  Val := Nat
  Store := List (String × Nat)
  init := []
  evalCond s _ e := (.ok (e != 0), s)
  evalExpr s _ e := (.ok e, s)
  read s _ l := match s.lookup l with | some v => (.ok v, s) | none => (.error { message := "undeclared" }, s)
  assign s _ l v := if (s.lookup l).isSome then (.ok (), (l, v) :: s) else (.error { message := "undeclared" }, s)
  bindLoc s l v := (.ok (), (l, v) :: s)
  declare s id v := (.ok (), (id, v.getD 0) :: s)
  bindEvent s _ := s
  items _ := .ok []
  evalContent s _ := (.ok 0, s)
  ofString _ := 0
  ofNat n := n
  toStr _ := none
  locName l := l
  record _ := 0

def atomic {D : Datamodel} (id : String) (ts : List (Transition D) := []) : State D :=
  .mk id .state none ts [] [] [] [] [] none []

/-- `s1 → s2` on `go`, the same shape over any datamodel. -/
def shape (D : Datamodel) : Chart D :=
  { states := [atomic "s1" [{ events := ["go"], targets := ["s2"] }], atomic "s2"] }

-- @tg: verifies:: [[openspec:chart-model#Chart IR#Datamodel-generic chart]]
example : Chart Null := shape Null
example : Chart Toy := shape Toy
#guard wellFormed (shape Null)
#guard wellFormed (shape Toy)
example : WFChart Null := ⟨shape Null, by decide⟩

-- @tg: verifies:: [[openspec:chart-model#Extensions Preserved#vertep attribute kept]]
def decideState : State Null :=
  .mk "pick" .state none [] [] [] [] [] [] none
    [{ ns := "https://w3id.org/vertep/vt#", name := "decide", value := .attr "true" }]
#guard decideState.extensions.map (fun x => (x.ns, x.name, x.value)) ==
  [("https://w3id.org/vertep/vt#", "decide", .attr "true")]
#guard wellFormed ({ states := [decideState] } : Chart Null)
-- an extension in the SCXML namespace is not foreign
#guard !wellFormed ({ states := [.mk "pick" .state none [] [] [] [] [] [] none
    [{ ns := scxmlNs, name := "decide", value := .attr "true" }]] } : Chart Null)

-- @tg: verifies:: [[openspec:chart-model#WellFormed Decision Procedure#Decider agrees]]
example (c : Chart Null) : wellFormed c = true ↔ WellFormed c := wellFormed_iff c
example : WellFormed (shape Null) := (wellFormed_iff _).mp (by decide)

-- @tg: verifies:: [[openspec:chart-model#WellFormed Decision Procedure#Duplicate identifier rejected]]
#guard !wellFormed ({ states := [atomic "s1", atomic "s1"] } : Chart Null)
-- other rejections: an unresolved target, a non-NCName id, an illegal target set
#guard !wellFormed ({ states := [atomic "s1" [{ targets := ["nowhere"] }]] } : Chart Null)
#guard !wellFormed ({ states := [atomic "1bad"] } : Chart Null)
#guard !wellFormed ({ states := [.mk "p" .state none [] [] [] [atomic "a", atomic "b"] [] [] none [],
    atomic "t" [{ targets := ["a", "b"] }]] } : Chart Null)
#guard wellFormed ({ states := [.mk "p" .parallel none [] [] [] [atomic "a", atomic "b"] [] [] none [],
    atomic "t" [{ targets := ["a", "b"] }]] } : Chart Null)

/-- `p` with children `a` and `b`, then `q`. -/
def nested : WFChart Null :=
  ⟨{ states := [.mk "p" .state none [] [] [] [atomic "a", atomic "b"] [] [] none [], atomic "q"] },
    by decide⟩

-- @tg: verifies:: [[openspec:chart-model#WFChart With Compiled Tables#Parent table]]
#guard nested.n == 5
#guard (List.finRange nested.n).map (fun i => (nested.state i).id) == ["", "p", "a", "b", "q"]
#guard (List.finRange nested.n).map (fun i => (nested.parent i).map Fin.val) ==
  [none, some 0, some 1, some 1, some 0]
#guard (nested.children ⟨1, by decide⟩).map Fin.val == [2, 3]
#guard (nested.lcca ⟨2, by decide⟩ [⟨4, by decide⟩]).val == 0
#guard (nested.lcca ⟨2, by decide⟩ [⟨3, by decide⟩]).val == 1
#guard (nested.lcca ⟨2, by decide⟩ [⟨1, by decide⟩]).val == 0
example {p s : State Null} (hp : Sub p nested.1.root) (hs : s ∈ p.children) (i j : Fin nested.n)
    (hi : nested.state i = p) (hj : nested.state j = s) : nested.parent j = some i :=
  (Compiled.parent_spec nested hp hs).2 i j hi hj

-- @tg: verifies:: [[openspec:chart-model#Chart Identity Includes Variant#Variant distinguishes charts]]
example : ({ shape Null with variant := .prose } : Chart Null) ≠
    { shape Null with variant := .appendixD } := by
  intro h; have := congrArg Chart.variant h; simp [Variant.prose, Variant.appendixD] at this

end ChartModelTests

namespace ChartModelTests

def withHistory (deep : Bool) (target : String) : Chart Null :=
  { states := [.mk "p" .state none [] [] []
      [.mk "h" (.history deep) none [{ targets := [target] }] [] [] [] [] [] none [],
       .mk "h2" (.history false) none [{ targets := ["a"] }] [] [] [] [] [] none [],
       .mk "a" .state none [] [] [] [atomic "a1"] [] [] none [], atomic "b"] [] [] none []] }

#guard wellFormed (withHistory false "b")
-- @tg: verifies:: [[openspec:chart-model#History Default Targets#History default to a history state]]
#guard !wellFormed (withHistory false "h2")
-- @tg: verifies:: [[openspec:chart-model#History Default Targets#Shallow default below the parent]]
#guard !wellFormed (withHistory false "a1")
#guard wellFormed (withHistory true "a1")

end ChartModelTests
