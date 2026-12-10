import Harel.Core

/-! Tests for the `step-semantics` capability (and the chart-model scenarios that need a step). -/

open Harel.Core

namespace StepSemanticsTests

def atomic {D : Datamodel} (id : String) (ts : List (Transition D) := [])
    (en : List (Block D) := []) : State D :=
  .mk id .state none ts en [] [] [] [] none []

def compound {D : Datamodel} (id : String) (kids : List (State D)) (ts : List (Transition D) := []) :
    State D :=
  .mk id .state none ts [] [] kids [] [] none []

def parallel {D : Datamodel} (id : String) (kids : List (State D)) (ts : List (Transition D) := []) :
    State D :=
  .mk id .parallel none ts [] [] kids [] [] none []

def ext (e : String) : Event Null.Val := { name := e, type := .external }

/-- The ids of the active states. -/
def ids {D : Datamodel} (c : WFChart D) (cfg : SSet c.n) : List String :=
  cfg.toList.map fun i => (c.state i).id

/-- Start, then feed external events; the final configuration and all effects, or `none` when
out of fuel. -/
def runOn {D : Datamodel} (v : Variant) (c : WFChart D) (evs : List (Event D.Val)) :
    Option (List String × List (Effect D.Val)) :=
  match Interp.start 10 v c with
  | .outOfFuel => none
  | .ok s effs =>
    let step (acc : Option (Snapshot D c.n × List (Effect D.Val))) (e : Event D.Val) :=
      acc.bind fun (s, effs) => match Interp.macrostep 10 v c s e with
        | .ok s' effs' => some (s', effs ++ effs')
        | .outOfFuel => none
    (evs.foldl step (some (s, effs))).map fun (s, effs) => (ids c s.config, effs)

def sends {V : Type} : List (Effect V) → List (String × Option String × String × Nat)
  | [] => []
  | .send e _ _ id d _ _ :: r => (e, none, id, d) :: sends r
  | _ :: r => sends r

-- @tg: verifies:: [[openspec:step-semantics#Effect-Pure Session#Delayed send is an effect]]
def delayed : WFChart Null := ⟨{ states := [
  atomic "a" [{ events := ["go"], targets := ["b"], body := [.send
    { event := some (.lit "t"), delay := some (.lit "5s"), id := .lit "x" }] }],
  atomic "b"] }, by decide⟩
#guard (runOn .prose delayed [ext "go"]).map (fun r => (r.1, sends r.2)) ==
  some (["", "b"], [("t", none, "x", 5000)])

-- @tg: verifies:: [[openspec:step-semantics#Relational Specification#Optimal set is declarative]]
example (v : Variant) (c : WFChart Null) (cfg : SSet c.n) (hist : Vector (SSet c.n) c.n)
    (cands : List (TId c.n)) (S : TId c.n → Bool) :
    Spec.Optimal v c cfg hist cands S ↔
      (∀ t, S t = true → t ∈ cands) ∧
      (∀ t u, S t = true → S u = true → t ≠ u → c.conflict cfg hist t u = false) ∧
      (∀ t ∈ cands, S t = false →
        ∃ u, S u = true ∧ c.conflict cfg hist t u = true ∧ v.policy.before c u t = true) :=
  Iff.rfl

-- @tg: verifies:: [[openspec:step-semantics#Variant#Variant fields]]
example (v : Variant) : Policy × Bool × Bool := (v.policy, v.nestedParallelDone, v.transitionOrder)
#guard Erratum.all.all fun e => (Variant.prose.setFlag e true).flag e

-- @tg: verifies:: [[openspec:step-semantics#Shipped Variants Lawful#Two shipped variants]]
example : Variant.prose.Lawful ∧ Variant.appendixD.Lawful :=
  ⟨Variant.prose_lawful, Variant.appendixD_lawful⟩
#guard Variant.prose.policy == Variant.appendixD.policy &&
  Erratum.all.all fun e => Variant.prose.flag e != Variant.appendixD.flag e

-- @tg: verifies:: [[openspec:step-semantics#Errata Are Checked Artefacts#Erratum without counterexample]]
example (e : Erratum) : Errata.Witness (Errata.chartOf e) e := Errata.variants_differ e

-- @tg: verifies:: [[openspec:step-semantics#Executable Interpreter#Out of fuel]]
def cycle : WFChart Null := ⟨{ states := [
  atomic "s0" [{ events := ["go"], targets := ["a"] }],
  atomic "a" [{ targets := ["b"] }], atomic "b" [{ targets := ["a"] }]] }, by decide⟩
#guard match Interp.start 10 .prose cycle with
  | .ok s _ => match Interp.macrostep 10 .prose cycle s (ext "go") with
    | .outOfFuel => true
    | .ok _ _ => false
  | .outOfFuel => false

-- @tg: verifies:: [[openspec:step-semantics#Interpreter Soundness#Soundness]]
example (fuel : Nat) (v : Variant) (c : WFChart Null) (s s' : Snapshot Null c.n) (e : Event Unit)
    (effs : List (Effect Unit)) (h : Interp.macrostep fuel v c s e = .ok s' effs) :
    Spec.Macrostep v c s e s' effs :=
  let ⟨k, _, hk⟩ := Interp.macrostep_sound fuel v c s s' e effs h; ⟨k, hk⟩

-- @tg: verifies:: [[openspec:step-semantics#Interpreter Completeness#Completeness]]
example (fuel n : Nat) (v : Variant) (c : WFChart Null) (s s' : Snapshot Null c.n) (e : Event Unit)
    (effs : List (Effect Unit)) (h : Spec.MacrostepN v c s e n s' effs) (hf : n ≤ fuel) :
    Interp.macrostep fuel v c s e = .ok s' effs :=
  Interp.macrostep_complete fuel n v c s s' e effs h hf

-- @tg: verifies:: [[openspec:step-semantics#Determinism#Effects included]]
example (v : Variant) (c : WFChart Null) (s s₁ s₂ : Snapshot Null c.n) (e : Event Unit)
    (f₁ f₂ : List (Effect Unit)) (h₁ : Spec.Macrostep v c s e s₁ f₁)
    (h₂ : Spec.Macrostep v c s e s₂ f₂) : s₁ = s₂ ∧ f₁ = f₂ :=
  Spec.macrostep_deterministic v c s e s₁ s₂ f₁ f₂ h₁ h₂

/-- `P` is parallel with regions `A` (`a1 → a2` on `go`) and `B` (`b1`, `b2`). -/
def regions : WFChart Null := ⟨{ states := [
  parallel "P" [
    compound "A" [atomic "a1" [{ events := ["go"], targets := ["a2"] }], atomic "a2"],
    compound "B" [atomic "b1" [{ events := ["go"], targets := ["b2"] }], atomic "b2"]]] }, by decide⟩

-- @tg: verifies:: [[openspec:step-semantics#Legal Configurations#Compound exclusivity]]
example (v : Variant) (c : WFChart Null) (m m' : Mach Null c.n) (ev : Option String)
    (h : Spec.Microstep v c m ev m') (hL : Legal c m.snap.config) : Legal c m'.snap.config :=
  Spec.microstep_legal v c m m' ev h hL
#guard (runOn .prose regions [ext "go"]).map (·.1) == some ["", "P", "A", "a2", "B", "b2"]

-- @tg: verifies:: [[openspec:step-semantics#Legal Configurations#Parallel completeness]]
example (v : Variant) (c : WFChart Null) (s : Snapshot Null c.n) (effs : List (Effect Unit))
    (h : Spec.Start v c s effs) : Legal c s.config :=
  Spec.start_legal v c s effs h
#guard (runOn .prose regions []).map (·.1) == some ["", "P", "A", "a1", "B", "b1"]

/-- `p` holds `a`; both `a` and `p` take `go`, to different targets. -/
def nested : WFChart Null := ⟨{ states := [
  compound "p" [atomic "a" [{ events := ["go"], targets := ["x"] }]]
    [{ events := ["go"], targets := ["y"] }],
  atomic "x", atomic "y"] }, by decide⟩

-- @tg: verifies:: [[openspec:step-semantics#Transition Selection#Conflict-free set]]
example (v : Variant) (c : WFChart Null) (m m' : Mach Null c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (h : Interp.select v c m ev = (cands, S, m'))
    (t u : TId c.n) (ht : S t = true) (hu : S u = true) (hne : t ≠ u) (s : Fin c.n) :
    ¬ ((c.exitSet m.snap.config m.snap.history t).mem s = true ∧
      (c.exitSet m.snap.config m.snap.history u).mem s = true) :=
  Interp.select_conflictFree v c m ev cands S m' h t u ht hu hne s
#guard (runOn .prose regions [ext "go"]).isSome

-- @tg: verifies:: [[openspec:step-semantics#Transition Selection#Priority respected]]
example (v : Variant) (c : WFChart Null) (m m' : Mach Null c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (h : Interp.select v c m ev = (cands, S, m')) :
    Spec.Optimal v c m.snap.config m.snap.history cands S :=
  Interp.select_optimal v c m ev cands S m' h
-- the descendant's transition preempts its ancestor's
#guard (runOn .prose nested [ext "go"]).map (·.1) == some ["", "x"]

/-- A datamodel whose one condition is `amount > 0` on the bound event's payload. -/
def Pay : Datamodel where
  Expr := Unit
  Loc := String
  Val := Nat
  Store := Option Nat
  init := none
  evalCond s _ _ := (.ok (decide (0 < s.getD 0)), s)
  evalExpr s _ _ := (.ok (s.getD 0), s)
  read s _ _ := (.error { message := "undeclared" }, s)
  assign s _ _ _ := (.error { message := "undeclared" }, s)
  bindLoc s _ _ := (.error { message := "undeclared" }, s)
  declare s _ _ := (.ok (), s)
  bindEvent _ e := e.data
  items _ := .ok []
  evalContent s _ := (.ok 0, s)
  ofString _ := 0
  ofNat n := n
  toStr _ := none
  locName l := l
  record _ := 0

def cart : WFChart Pay := ⟨{ states := [
  atomic "cart" [{ events := ["pay"], cond := some (), targets := ["paid"] },
    { events := ["undo"], targets := ["cart"] }],
  atomic "paid"] }, by decide⟩

def cartStart : Option (Snapshot Pay cart.n) :=
  match Interp.start 10 .prose cart with | .ok s _ => some s | .outOfFuel => none

-- @tg: verifies:: [[openspec:step-semantics#Enabled Events#Payload-dependent guard]]
#guard cartStart.any fun s => (enabledEvents .prose cart s [(10 : Nat)]).contains "pay"
#guard cartStart.any fun s => !(enabledEventsExact .prose cart s (0 : Nat)).contains "pay"
#guard cartStart.any fun s => (candidateEvents cart s.config).contains "pay"

/-- `<assign>` to an undeclared location raises `error.execution`. -/
def assigning : WFChart Pay := ⟨{ states := [
  atomic "a" [{ events := ["go"], targets := ["b"], body := [.assign "nowhere" (.expr ())] }],
  atomic "b" [{ events := ["error.execution"], targets := ["err"] }],
  atomic "err"] }, by decide⟩

-- @tg: verifies:: [[openspec:step-semantics#No Undeclared Locations#Assignment target]]
example (v : Variant) (c : WFChart Pay) (s : Snapshot Pay c.n) cands S cfg d
    (h : Instr.declare cfg d ∈ (mkPlan v c s cands S).instrs) :
    c.1.binding = .late ∧ ∃ st, s.entered.mem st = false ∧ d ∈ (c.state st).data :=
  (Spec.requests_declared v c).2.2 s cands S cfg d h
#guard (runOn .prose assigning [{ name := "go", type := .external }]).map (·.1) == some ["", "err"]

/-! ## chart-model scenarios that need a step -/

def vt (name value : String) : Extension :=
  { ns := "https://w3id.org/vertep/vt#", name := name, value := .attr value }

def plainChart : WFChart Null := ⟨{ states := [
  atomic "s1" [{ events := ["go"], targets := ["s2"] }], atomic "s2"] }, by decide⟩
def decoratedChart : WFChart Null := ⟨{ states := [
  .mk "s1" .state none [{ events := ["go"], targets := ["s2"], extensions := [vt "note" "x"] }]
    [] [] [] [] [] none
    [{ ns := "https://w3id.org/vertep/vt#", name := "decide", value := .attr "true" }],
  atomic "s2"] }, by decide⟩

-- @tg: verifies:: [[openspec:chart-model#Extensions Preserved#Semantics ignores extensions]]
#guard (runOn .prose plainChart [ext "go"]).map (·.1) ==
  (runOn .prose decoratedChart [ext "go"]).map (·.1)
#guard (runOn .prose plainChart [ext "go"]).map (·.2.length) ==
  (runOn .prose decoratedChart [ext "go"]).map (·.2.length)

-- @tg: verifies:: [[openspec:chart-model#WFChart With Compiled Tables#Public API takes WFChart]]
example : Nat → Variant → WFChart Null → Result Null plainChart.n := fun f v _ =>
  Interp.start f v plainChart
example {D : Datamodel} : (fuel : Nat) → (v : Variant) → (c : WFChart D) → Snapshot D c.n →
    Event D.Val → Result D c.n := Interp.macrostep

/-- The send effects' ids, and whether each is exposed as the events' `sendid`. -/
def sendIdsOf {V : Type} : List (Effect V) → List (String × Bool)
  | [] => []
  | .send _ _ _ id _ _ x :: r => (id, x) :: sendIdsOf r
  | _ :: r => sendIdsOf r

-- Generated ids are numbered from 1 per session; an author-named id is the events' `sendid`.
-- @tg: verifies:: [[openspec:step-semantics#Generated Identifiers#Author-named id is the sendid]]
def generated : WFChart Null := ⟨{ states := [
  atomic "a" [{ events := ["go"], targets := ["b"], body := [
    .send { event := some (.lit "t") }, .send { event := some (.lit "u"), id := .lit "x" },
    .send { event := some (.lit "v") }] }],
  atomic "b"] }, by decide⟩
#guard (runOn .prose generated [ext "go"]).map (fun r => sendIdsOf r.2) ==
  some [("send.1", false), ("x", true), ("send.2", false)]

def sendChart (type target : Option String) : Chart Null := { states := [
  atomic "a" [{ events := ["go"], targets := ["b"], body := [
    .send { event := some (.lit "t"), type := type.map .lit, target := target.map .lit }] }],
  atomic "b" [{ events := ["error.execution"], targets := ["err"] }],
  atomic "err"] }
def otherType : WFChart Null := ⟨sendChart (some "http://example.org/other") none, by decide⟩
def noWhere : WFChart Null := ⟨sendChart none (some "nowhere"), by decide⟩
def toParent : WFChart Null := ⟨sendChart (some "scxml") (some "#_parent"), by decide⟩

-- @tg: verifies:: [[openspec:step-semantics#SCXML Event I/O Processor#Unsupported send type]]
#guard (runOn .prose otherType [ext "go"]).map
  (fun r => (r.1, sends r.2)) == some (["", "err"], [])
-- @tg: verifies:: [[openspec:step-semantics#SCXML Event I/O Processor#Unsupported target]]
#guard (runOn .prose noWhere [ext "go"]).map
  (fun r => (r.1, sends r.2)) == some (["", "err"], [])
#guard (runOn .prose toParent [ext "go"]).map
  (fun r => (r.1, sends r.2)) == some (["", "b"], [("t", none, "send.1", 0)])

-- @tg: verifies:: [[openspec:step-semantics#Effect-Pure Session#Delay with no whole part]]
#guard parseDelay ".5s" == some 500 && parseDelay "1.5s" == some 1500 && parseDelay "." == none

/-- The `uninvoke` effects' ids. -/
def uninvokes {V : Type} : List (Effect V) → List String
  | [] => []
  | .uninvoke i :: r => i :: uninvokes r
  | _ :: r => uninvokes r

def invoking : WFChart Null := ⟨{ states := [
  .mk "a" .state none [{ events := ["done.invoke"], targets := ["b"] }, { events := ["leave"], targets := ["b"] }]
    [] [] [] [] [{ type := some (.lit "scxml") }] none [],
  atomic "b"] }, by decide⟩

def doneA : Event Null.Val := { name := "done.invoke.a.1", type := .external, invokeid := some "a.1" }

-- @tg: verifies:: [[openspec:step-semantics#Finished Invocations#Done invocation is not cancelled]]
#guard (runOn .prose invoking [doneA]).map (fun r => (r.1, uninvokes r.2)) == some (["", "b"], [])
#guard (runOn .prose invoking [ext "leave"]).map (fun r => (r.1, uninvokes r.2)) == some (["", "b"], ["a.1"])

def forwarding : WFChart Null := ⟨{ states := [
  .mk "a" .state none [{ events := ["leave"], targets := ["b"] }] [] [] [] []
    [{ type := some (.lit "scxml"), autoforward := true }] none [],
  atomic "b"] }, by decide⟩

/-- The `forward` effects' event names. -/
def forwards {V : Type} : List (Effect V) → List String
  | [] => []
  | .forward _ e :: r => e.name :: forwards r
  | _ :: r => forwards r

-- An autoforwarding invocation gets external events, but not the one reporting it finished.
-- @tg: verifies:: [[openspec:step-semantics#Finished Invocations#Finished invocation is not forwarded to]]
#guard (runOn .prose forwarding [ext "ping", doneA]).map (fun r => forwards r.2) == some ["ping"]

/-! ## The budgeted macrostep -/

/-- A budgeted macrostep summarised: exhausted or not, active state ids and records. -/
def budgeted {D : Datamodel} (c : WFChart D) : Interp.BResult D c.n → Option (Bool × List String × Nat)
  | .ok s _ rs => some (false, ids c s.config, rs.length)
  | .exhausted s _ rs => some (true, ids c s.config, rs.length)
  | .outOfFuel => none

-- `go` is charged, then `a → b` and `b → a`; the fourth charge would exceed the budget, so the
-- macrostep stops in `a` with three records.
-- @tg: verifies:: [[openspec:step-semantics#Budgeted Macrostep#Partial macrostep]]
#guard match Interp.start 10 .prose cycle with
  | .ok s _ => budgeted cycle (Interp.macrostepB 100 3 .prose cycle s (ext "go")) == some (true, ["", "a"], 3)
  | .outOfFuel => false

-- An event that enables nothing is recorded free of charge; one that fires is charged.
#guard match Interp.start 10 .prose cycle with
  | .ok s _ => budgeted cycle (Interp.macrostepB 100 0 .prose cycle s (ext "stay")) == some (false, ["", "s0"], 1) &&
      budgeted cycle (Interp.macrostepB 100 0 .prose cycle s (ext "go")) == some (true, ["", "s0"], 0)
  | .outOfFuel => false

def chain : WFChart Null := ⟨{ states := [
  atomic "s0" [{ events := ["go"], targets := ["a"] }],
  atomic "a" [{ targets := ["b"] }], atomic "b"] }, by decide⟩

-- Two charges fit in a budget of 2, and the result is the traced macrostep's.
-- @tg: verifies:: [[openspec:step-semantics#Budget Agreement#Within the budget]]
#guard match Interp.start 10 .prose chain with
  | .ok s _ =>
    match Interp.macrostepB 10 2 .prose chain s (ext "go"), Interp.macrostepT 10 .prose chain s (ext "go") with
    | .ok s₁ _ r₁, .ok s₂ _ r₂ => ids chain s₁.config == ids chain s₂.config && r₁ == r₂ &&
        Interp.charges r₂ == 2
    | _, _ => false
  | .outOfFuel => false

example (fuel B : Nat) (v : Variant) (c : WFChart Null) (s s' : Snapshot Null c.n) (e : Event Unit)
    (effs : List (Effect Unit)) (rs : List (MicroRec c.n)) (h : Interp.macrostepT fuel v c s e = .ok s' effs rs)
    (hb : Interp.charges rs ≤ B) : Interp.macrostepB fuel B v c s e = .ok s' effs rs :=
  Interp.macrostepB_enough fuel B v c s e s' effs rs h hb

/-! ## Session cancellation -/

/-- Effects as tags: `log` labels and `uninvoke` ids. -/
def exitTags {V : Type} : List (Effect V) → List String
  | [] => []
  | .log (some l) _ :: r => ("log " ++ l) :: exitTags r
  | .uninvoke i :: r => ("uninvoke " ++ i) :: exitTags r
  | _ :: r => exitTags r

def cancelling : WFChart Null := ⟨{ states := [
  .mk "p" .state none [] [] [[.log (some "p") none]] [
    .mk "c" .state none [] [] [[.log (some "c") none]] [] [] [{ type := some (.lit "scxml") }] none []]
    [] [] none []] }, by decide⟩

-- The child's `onexit` and its invocation's `uninvoke` come before the parent's `onexit`; the
-- session is then done with an empty internal queue.
-- @tg: verifies:: [[openspec:step-semantics#Session Cancellation#Cancel exits every state]]
#guard match Interp.start 10 .prose cancelling with
  | .ok s _ =>
    let (s', effs) := Interp.cancel cancelling s
    ids cancelling s.config == ["", "p", "c"] &&
    exitTags effs == ["log c", "uninvoke c.1", "log p"] &&
    (match s'.status with | .done _ => true | _ => false) && s'.internal.isEmpty
  | .outOfFuel => false

def finished : WFChart Null := ⟨{ states := [.mk "f" .final none [] [] [] [] [] [] none []] }, by decide⟩

-- @tg: verifies:: [[openspec:step-semantics#Session Cancellation#Cancel of a finished session]]
#guard match Interp.start 10 .prose finished with
  | .ok s _ =>
    (match s.status with | .done _ => true | _ => false) &&
    (let (s', effs) := Interp.cancel finished s; ids finished s'.config == ids finished s.config && effs.isEmpty)
  | .outOfFuel => false

-- @tg: verifies:: [[openspec:step-semantics#Cancellation Specified#Interpreter and rule agree]]
example (c : WFChart Null) (s s' : Snapshot Null c.n) (effs : List (Effect Unit)) :
    Spec.Cancel c s (Interp.cancel c s).1 (Interp.cancel c s).2 ∧
      (Spec.Cancel c s s' effs → Interp.cancel c s = (s', effs)) :=
  ⟨Interp.cancel_sound c s, Interp.cancel_complete c⟩

end StepSemanticsTests
