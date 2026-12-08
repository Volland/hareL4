import Harel.Core.Tree

/-!
# Well-formed charts

`WellFormed c` collects the rules of W3C SCXML 3 and the XML naming rules that the semantics
relies on. Every quantifier ranges over a finite list, so `WellFormed` is decidable and the
Boolean `wellFormed` decides it.
-/

namespace Harel.Core

variable {D : Datamodel}

/-- The flattened state tree of a chart: index 0 is the `<scxml>` root. -/
def Chart.nodes (c : Chart D) : List (Node D) := flat none 0 0 c.root

def Kind.isHistory : Kind → Bool
  | .history _ => true
  | _ => false

/-- The index of the state with a given id. -/
def nodeIdx (G : List (Node D)) (id : String) : Option Nat :=
  G.findIdx? (fun nd => nd.state.id == id)

/-- `j` is a proper descendant of `a`. -/
def isDesc (G : List (Node D)) (a j : Nat) : Bool := a < j && j < a + szAt G a

/-- The kind of the state at index `k`. -/
def kindAt (G : List (Node D)) (k : Nat) : Option Kind := G[k]?.map (·.state.kind)

/-- The deepest proper ancestor of both `a` and `b`. -/
def lcaOf (G : List (Node D)) (a b : Nat) : Option Nat :=
  ((List.range G.length).filter (fun k => isDesc G k a && isDesc G k b)).getLast?

/-- A legal set of transition targets: no target is a descendant of another, and any two
distinct targets meet in a parallel state, so all can be active together. -/
def LegalTargets (G : List (Node D)) (ts : List Nat) : Prop :=
  ∀ a ∈ ts, ∀ b ∈ ts, a = b ∨
    (isDesc G a b = false ∧ isDesc G b a = false ∧
      ((lcaOf G a b).bind (kindAt G)) = some .parallel)

instance (G : List (Node D)) (ts : List Nat) : Decidable (LegalTargets G ts) := by
  unfold LegalTargets; infer_instance

/-- Every id resolves, and the resolved states form a legal target set. -/
def TargetsOk (G : List (Node D)) (ids : List String) : Prop :=
  (∀ id ∈ ids, (nodeIdx G id).isSome) ∧ LegalTargets G (ids.filterMap (nodeIdx G))

instance (G : List (Node D)) (ids : List String) : Decidable (TargetsOk G ids) := by
  unfold TargetsOk; infer_instance

def Initial.targets : Initial D → List String
  | .attr ts => ts
  | .elem ts _ _ => ts

def Initial.body : Initial D → List (Action D)
  | .attr _ => []
  | .elem _ b _ => b

def Initial.extensions : Initial D → List Extension
  | .attr _ => []
  | .elem _ _ xs => xs

mutual
/-- Executable content is well formed: extensions are foreign and well formed, and an `<if>`
has its condition-less `<else>` clause, if any, last. -/
def Action.ok : Action D → Bool
  | .raise e => e != ""
  | .log _ _ => true
  | .assign _ _ => true
  | .script _ => true
  | .cond cl => Clause.okList cl && Clause.elseLast cl && (match cl with | [] => false | .mk g _ :: _ => g.isSome)
  | .foreach _ _ _ body => Action.okList body
  | .send s => s.extensions.all Extension.wf && s.params.all (fun p => p.extensions.all Extension.wf)
  | .cancel _ => true
  | .foreign x => x.wf
def Action.okList : List (Action D) → Bool
  | [] => true
  | a :: as => Action.ok a && Action.okList as
def Clause.okList : List (Clause D) → Bool
  | [] => true
  | .mk _ body :: cs => Action.okList body && Clause.okList cs
def Clause.elseLast : List (Clause D) → Bool
  | [] => true
  | [_] => true
  | .mk g _ :: cs => g.isSome && Clause.elseLast cs
end

/-- A transition is well formed: event descriptors are non-empty, its targets resolve to a
legal set, its content is well formed, and its extensions are foreign. -/
def TransitionOk (G : List (Node D)) (t : Transition D) : Prop :=
  (∀ e ∈ t.events, e ≠ "") ∧ TargetsOk G t.targets ∧ Action.okList t.body = true ∧
    (∀ x ∈ t.extensions, x.wf = true)

instance (G : List (Node D)) (t : Transition D) : Decidable (TransitionOk G t) := by
  unfold TransitionOk; infer_instance

/-- The default transition of a history state: no event or condition, and non-history targets
that are children of its parent (shallow) or descendants of it (deep). -/
-- @tg: implements:: [[openspec:chart-model#History Default Targets]]
def HistoryDefaultOk (G : List (Node D)) (k : Nat) (deep : Bool) : List (Transition D) → Prop
  | [t] => t.events = [] ∧ t.cond = none ∧ t.targets ≠ [] ∧
      ∀ a ∈ t.targets.filterMap (nodeIdx G),
        (kindAt G a).map Kind.isHistory = some false ∧
        (if deep then ∃ p ∈ (parAt G k).toList, isDesc G p a = true
         else parAt G a = parAt G k)
  | _ => False

instance (G : List (Node D)) (k : Nat) (deep : Bool) :
    (ts : List (Transition D)) → Decidable (HistoryDefaultOk G k deep ts)
  | [] => isFalse id
  | [_] => by unfold HistoryDefaultOk; infer_instance
  | _ :: _ :: _ => isFalse id

/-- The rules for a history state at index `k`. -/
def HistoryOk (G : List (Node D)) (k : Nat) (s : State D) : Prop :=
  match s.kind with
  | .history deep =>
    k ≠ 0 ∧ parAt G k ≠ some 0 ∧ s.children = [] ∧ s.onentry = [] ∧ s.onexit = [] ∧
      s.data = [] ∧ s.invokes = [] ∧ HistoryDefaultOk G k deep s.transitions
  | _ => True

instance (G : List (Node D)) (k : Nat) (s : State D) : Decidable (HistoryOk G k s) := by
  unfold HistoryOk; split <;> infer_instance

/-- The rules for the state `s` at index `k` of the flattened tree `G`. -/
def StateOk (G : List (Node D)) (k : Nat) (s : State D) : Prop :=
  (k ≠ 0 → NCName s.id) ∧
  (∀ t ∈ s.transitions, TransitionOk G t) ∧
  (∀ b ∈ s.onentry, Action.okList b = true) ∧ (∀ b ∈ s.onexit, Action.okList b = true) ∧
  (∀ x ∈ s.extensions, x.wf = true) ∧
  (∀ d ∈ s.data, ∀ x ∈ d.extensions, x.wf = true) ∧
  (∀ i ∈ s.invokes, Action.okList i.finalize = true ∧ ∀ x ∈ i.extensions, x.wf = true) ∧
  -- initial states: only on a compound `<state>`, legal and below it
  (∀ ini ∈ s.initial.toList,
      s.kind = .state ∧ s.children ≠ [] ∧ TargetsOk G ini.targets ∧
      (∀ a ∈ ini.targets.filterMap (nodeIdx G), isDesc G k a = true) ∧
      (∀ x ∈ ini.extensions, x.wf = true) ∧ Action.okList ini.body = true) ∧
  -- a compound state has a child that can be its default initial state
  (s.kind = .state → s.children ≠ [] → ∃ ch ∈ s.children, ch.kind.isHistory = false) ∧
  -- final states are childless and have no transitions or invocations
  (s.kind = .final → s.children = [] ∧ s.transitions = [] ∧ s.invokes = []) ∧
  (s.kind ≠ .final → s.donedata = none) ∧
  HistoryOk G k s

instance (G : List (Node D)) (k : Nat) (s : State D) : Decidable (StateOk G k s) := by
  unfold StateOk; infer_instance

/-- The rules for the node at index `k`. -/
def NodeOk (G : List (Node D)) (k : Nat) (nd : Node D) : Prop := StateOk G k nd.state

instance (G : List (Node D)) (k : Nat) (nd : Node D) : Decidable (NodeOk G k nd) :=
  inferInstanceAs (Decidable (StateOk G k nd.state))

/-- Well-formed charts (W3C SCXML 3 and XML naming): unique `NCName` state and data ids,
resolvable and legal targets, legal initial states, well-formed history defaults, childless
final states, well-formed executable content, and foreign-only well-formed extensions. -/
-- @tg: implements:: [[openspec:chart-model#WellFormed Decision Procedure]]
def WellFormed (c : Chart D) : Prop :=
  c.states ≠ [] ∧
  ((c.nodes.tail.map (·.state.id)).Nodup) ∧
  (∀ d ∈ c.nodes.flatMap (·.state.data), NCName d.id) ∧
  ((c.nodes.flatMap (·.state.data)).map (·.id)).Nodup ∧
  (∀ p ∈ c.nodes.zipIdx, NodeOk c.nodes p.2 p.1)

instance (c : Chart D) : Decidable (WellFormed c) := by
  unfold WellFormed; infer_instance

/-- The Boolean decision procedure for `WellFormed`. -/
def wellFormed (c : Chart D) : Bool := decide (WellFormed c)

/-- `wellFormed` decides `WellFormed`. -/
theorem wellFormed_iff (c : Chart D) : wellFormed c = true ↔ WellFormed c := by
  simp [wellFormed]

end Harel.Core
