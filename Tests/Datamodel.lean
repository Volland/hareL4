import Harel.Core

/-! Tests for the `datamodel` capability (Tape and its scenarios come with milestone M2). -/

open Harel.Core

namespace DatamodelTests

/-- Conditions: `ok b` or an error; locations `"x"` declared, anything else undeclared. -/
inductive Cond where
  | val (b : Bool)
  | fail
deriving DecidableEq

def Toy : Datamodel where
  Expr := Cond
  Loc := String
  Val := Nat
  Store := List (String × Nat)
  init := [("x", 0)]
  evalCond s _ e := match e with | .val b => (.ok b, s) | .fail => (.error { message := "boom" }, s)
  evalExpr s _ _ := (.ok 1, s)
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

def atomic {D : Datamodel} (id : String) (ts : List (Transition D) := [])
    (en : List (Block D) := []) : State D :=
  .mk id .state none ts en [] [] [] [] none []

def ext {V : Type} (e : String) : Event V := { name := e, type := .external }

def ids {D : Datamodel} (c : WFChart D) (cfg : SSet c.n) : List String :=
  cfg.toList.map fun i => (c.state i).id

def logs {V : Type} : List (Effect V) → List String
  | [] => []
  | .log (some l) _ :: r => l :: logs r
  | _ :: r => logs r

/-- Start, then one external event: the configuration and the log labels. -/
def runOn {D : Datamodel} (c : WFChart D) (e : Event D.Val) : Option (List String × List String) :=
  match Interp.start 10 .prose c with
  | .outOfFuel => none
  | .ok s effs => match Interp.macrostep 10 .prose c s e with
    | .ok s' effs' => some (ids c s'.config, logs (effs ++ effs'))
    | .outOfFuel => none

-- @tg: verifies:: [[openspec:datamodel#Datamodel Interface#Pure evaluation]]
example (D : Datamodel) (s : D.Store) (ctx : Ctx) (e : D.Expr) :
    D.evalCond s ctx e = D.evalCond s ctx e := rfl
example (fuel : Nat) (v : Variant) (c : WFChart Toy) (s : Snapshot Toy c.n) (e : Event Nat) :
    Interp.macrostep fuel v c s e = Interp.macrostep fuel v c s e := rfl

/-- `a` takes `go` only through a failing guard; `error.execution` leads to `err`. -/
def failingGuard : WFChart Toy := ⟨{ states := [
  atomic "a" [{ events := ["go"], cond := some .fail, targets := ["b"] },
    { events := ["error.execution"], targets := ["err"] }],
  atomic "b", atomic "err"] }, by decide⟩

-- @tg: verifies:: [[openspec:datamodel#Errors Become Events#Failing guard]]
#guard (runOn failingGuard (ext "go")).map (·.1) == some ["", "err"]

/-- Entering `b` logs `1`, assigns to an undeclared location, then would log `3`. -/
def failingAssign : WFChart Toy := ⟨{ states := [
  atomic "a" [{ events := ["go"], targets := ["b"] }],
  atomic "b" [{ events := ["error.execution"], targets := ["err"] }]
    [[.log (some "1") none, .assign "nowhere" (.expr (.val true)), .log (some "3") none]],
  atomic "err"] }, by decide⟩

-- @tg: verifies:: [[openspec:datamodel#Errors Become Events#Failing assignment]]
#guard runOn failingAssign (ext "go") == some (["", "err"], ["1"])

/-- A Null chart whose guard is `In('b1')`, answered by the core. -/
def inChart : WFChart Null := ⟨{ states := [
  .mk "P" .parallel none [] [] [] [
    .mk "A" .state none [] [] [] [
      atomic "a1" [{ events := ["go"], cond := some (.inState "b1"), targets := ["a2"] }],
      atomic "a2"] [] [] none [],
    .mk "B" .state none [] [] [] [atomic "b1"] [] [] none []] [] [] none []] }, by decide⟩

-- @tg: verifies:: [[openspec:datamodel#Null Datamodel#Null chart runs natively]]
#guard (runOn inChart (ext "go")).map (·.1) == some ["", "P", "A", "a2", "B", "b1"]

end DatamodelTests
