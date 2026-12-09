import Harel.Termination
import Harel.Native
import Harel.Scxml

/-! Tests for the `termination` capability (milestone M5). -/

open Harel.Core Harel.Termination

namespace TerminationTests

def atomic (id : String) (ts : List (Transition Null) := []) : State Null :=
  .mk id .state none ts [] [] [] [] [] none []

def ev (e : String) : Event Null.Val := { name := e, type := .external }

/-- `go` raises `x`, whose handler raises `y`; `y` is handled without raising: ranks y < x. -/
def chain : WFChart Null := ⟨{ states := [
  atomic "a" [{ events := ["go"], targets := ["b"], body := [.raise "x"] }],
  atomic "b" [{ events := ["x"], targets := ["c"], body := [.raise "y"] }],
  atomic "c" [{ events := ["y"], targets := ["a"] }]] }, by decide⟩

-- @tg: verifies:: [[openspec:termination#Termination Certificate#Acyclic chart certified]]
#guard (certify chain).isSome

-- @tg: verifies:: [[openspec:termination#Termination Certificate#Unprovable chart refused]]
/-- `x` raises `x` again: a cycle in the internal causal graph. -/
def loop : WFChart Null := ⟨{ states := [
  atomic "a" [{ events := ["go"], targets := ["a"], body := [.raise "x"] },
    { events := ["x"], targets := ["a"], body := [.raise "x"] }]] }, by decide⟩
#guard (certify loop).isNone

/-- An eventless transition is refused. -/
def eventless : WFChart Null := ⟨{ states := [
  atomic "a" [{ targets := ["b"] }], atomic "b"] }, by decide⟩
#guard (certify eventless).isNone

/-- A raise inside `<foreach>` is accepted: the ranks bound what one body queues, however
many times its loop runs. -/
def inForeach : Option (WFChart Harel.Native.Native) :=
  match Harel.Scxml.parse (D := Harel.Native.Native) ("<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" " ++
      "datamodel=\"native\" initial=\"a\"><state id=\"a\"><transition event=\"go\" target=\"b\">" ++
      "<foreach array=\"[1, 2, 3]\" item=\"i\"><raise event=\"x\"/></foreach></transition></state>" ++
      "<state id=\"b\"><transition event=\"x\" target=\"b\"/></state></scxml>") with
  | .ok c => if h : WellFormed c then some ⟨c, h⟩ else none
  | .error _ => none
#guard (inForeach.bind certify).isSome

#guard certify chain == some ⟨[("x", 1), ("y", 0)]⟩

theorem chainCheck : check chain ⟨[("x", 1), ("y", 0)]⟩ = true := by decide +kernel

-- @tg: verifies:: [[openspec:termination#Total Macrostep For Certified Charts#No fuel for the caller]]
#guard
  let (s, _) := startTotal .prose chain _ chainCheck
  let (s, _) := macrostepTotal .prose chain _ chainCheck s (ev "go")
  s.config.toList.map (chain.state · |>.id) == ["", "a"]

-- @tg: verifies:: [[openspec:termination#Termination Certificate#Bound used]]
example (s : Snapshot Null chain.n) (e : Event Null.Val) :
    ∃ fuel, ∀ f, fuel ≤ f → (Interp.macrostep f .prose chain s e).isOk = true :=
  (certify_sound (cert := ⟨[("x", 1), ("y", 0)]⟩) (by decide +kernel) .prose).2 s e

end TerminationTests
