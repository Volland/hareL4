import Lean
import Harel.Core.Compiled

/-!
# `wf!`: structure literals as `WFChart`s

`wf! c` turns a `Chart D` term into a `WFChart D` whose `WellFormed` proof is `decide`, checked
by the kernel. When the chart is not well formed, `wf!` evaluates `wfFailures` and reports the
first rule that fails, with the state it fails at, instead of a bare `decide` failure.

`wfFailures` walks the same rules as `WellFormed` (`Harel.Core.WellFormed`), each decided on its
own. It only produces messages; the proof is always `decide` on `WellFormed` itself.
-/

namespace Harel.Dsl

open Harel.Core

variable {D : Datamodel}

/-- A rule that fails: the id of the state it fails at (none for the whole chart) and what the
rule asks. -/
structure WfFailure where
  state : Option String
  rule : String

/-- The first element that occurs twice. -/
def firstDup : List String → Option String
  | [] => none
  | x :: xs => if xs.contains x then some x else firstDup xs

/-- The rules of `TargetsOk` that fail for the ids `ids`. -/
def targetFailures (G : List (Node D)) (what : String) (ids : List String) : List String :=
  match ids.find? (fun id => (nodeIdx G id).isNone) with
  | some id => [s!"{what} '{id}' is not a state of the chart"]
  | none =>
    if decide (LegalTargets G (ids.filterMap (nodeIdx G))) then []
    else [s!"{what}s {ids} are not a legal target set: two of them are nested, or do not meet in a parallel state"]

/-- The rules of `StateOk` that fail for the state `s` at index `k`. -/
def stateFailures (G : List (Node D)) (k : Nat) (s : State D) : List String :=
  (if k ≠ 0 && !isNCName s.id then [s!"the state id '{s.id}' is not an XML NCName"] else []) ++
  (s.transitions.flatMap fun t =>
    (if t.events.any (· == "") then ["a transition has an empty event descriptor"] else []) ++
    targetFailures G "the target" t.targets ++
    (if Action.okList t.body then []
     else ["a transition's content raises an empty event name or has <else> before an <elseif>"]) ++
    (if t.extensions.all Extension.wf then [] else ["a transition has an ill-formed extension"])) ++
  (if s.onentry.all Action.okList && s.onexit.all Action.okList then []
   else ["an <onentry> or <onexit> raises an empty event name or has <else> before an <elseif>"]) ++
  (if s.extensions.all Extension.wf && s.data.all (·.extensions.all Extension.wf) &&
      s.invokes.all (fun i => Action.okList i.finalize && i.extensions.all Extension.wf) then []
   else ["an extension is ill-formed, or a <finalize> is malformed"]) ++
  (s.initial.toList.flatMap fun ini =>
    (if s.kind = .state && !s.children.isEmpty then []
     else ["only a compound <state> can have initial states"]) ++
    targetFailures G "the initial state" ini.targets ++
    (if (ini.targets.filterMap (nodeIdx G)).all (isDesc G k) then []
     else ["an initial state is not a descendant of the state"]) ++
    (if ini.extensions.all Extension.wf && Action.okList ini.body then []
     else ["the <initial> transition is malformed"])) ++
  (if s.kind = .state && !s.children.isEmpty && s.children.all (·.kind.isHistory) then
    ["a compound state needs a child that is not a history state"] else []) ++
  (if s.kind = .final && !(s.children.isEmpty && s.transitions.isEmpty && s.invokes.isEmpty) then
    ["a final state has no children, transitions or invocations"] else []) ++
  (if s.kind ≠ .final && s.donedata.isSome then ["only a final state has <donedata>"] else []) ++
  (if decide (HistoryOk G k s) then []
   else ["a history state sits in a compound state other than <scxml>, has no content of its own, " ++
     "and has one default transition, without event or condition, to non-history states inside its parent " ++
     "(children of it when shallow)"])

/-- **The rules of `WellFormed` that fail**, in the order `WellFormed` states them. -/
def wfFailures (c : Chart D) : List WfFailure :=
  let G := c.nodes
  let dataIds := (G.flatMap (·.state.data)).map (·.id)
  (if c.states.isEmpty then [⟨none, "the chart has no states"⟩] else []) ++
  ((firstDup (G.tail.map (·.state.id))).toList.map fun id => ⟨some id, s!"the state id '{id}' is used twice"⟩) ++
  ((dataIds.filter (!isNCName ·)).map fun id => ⟨none, s!"the data id '{id}' is not an XML NCName"⟩) ++
  ((firstDup dataIds).toList.map fun id => ⟨none, s!"the data id '{id}' is declared twice"⟩) ++
  (G.zipIdx.flatMap fun (nd, k) =>
    (stateFailures G k nd.state).map fun r =>
      ⟨if k = 0 then none else some nd.state.id, r⟩)

/-- A failure as a message. -/
def WfFailure.message (f : WfFailure) : String :=
  match f.state with
  | some s => s!"state '{s}': {f.rule}"
  | none => f.rule

/-- The first failing rule as a message. -/
def wfMessage? (c : Chart D) : Option String := (wfFailures c).head?.map WfFailure.message

open Lean Elab Term Meta

/-- Evaluate a `wfMessage?` term (compiled code). -/
unsafe def evalWfMessageUnsafe (e : Lean.Expr) : TermElabM (Option String) := do
  evalExpr (Option String) (← elabType (← `(Option String))) e

/-- Evaluate a `wfMessage?` term. -/
@[implemented_by evalWfMessageUnsafe]
opaque evalWfMessage (e : Lean.Expr) : TermElabM (Option String)

/-- The `WFChart D` of a well-formed chart term, with a `decide` proof the kernel checks; an
error naming the first failed rule otherwise. -/
def wfChartOf (D c : Lean.Expr) (ref : Syntax) : TermElabM Lean.Expr := do
  let msg? ← try evalWfMessage (mkAppN (mkConst ``wfMessage?) #[D, c]) catch _ => pure none
  if let some msg := msg? then
    throwErrorAt ref "wf!: the chart is not well formed: {msg}"
  let proof ← mkDecideProof (mkApp2 (mkConst ``WellFormed) D c)
  return mkApp4 (mkConst ``Subtype.mk [Level.one]) (mkApp (mkConst ``Chart) D)
    (mkApp (mkConst ``WellFormed) D) c proof

/-- `wf! c`: the chart `c` as a `WFChart`, well-formedness proven by `decide`. -/
syntax (name := wfBang) "wf! " term:max : term

/-- Elaborate `wf!`. -/
-- @tg: implements:: [[openspec:authoring#Structure Literals]]
@[term_elab wfBang] def elabWfBang : TermElab := fun stx expected? => do
  let D ← mkFreshExprMVar (mkConst ``Datamodel)
  if let some expected := expected? then
    let expected ← whnfR (← instantiateMVars expected)
    if expected.isAppOfArity ``WFChart 1 then
      discard <| isDefEq D expected.appArg!
  let c ← elabTermEnsuringType stx[1] (mkApp (mkConst ``Chart) D)
  synthesizeSyntheticMVarsNoPostponing
  let c ← instantiateMVars c
  let D ← instantiateMVars D
  if c.hasMVar || D.hasMVar then
    throwErrorAt stx[1] "wf!: the chart and its datamodel must be known"
  wfChartOf D c stx[1]

end Harel.Dsl
