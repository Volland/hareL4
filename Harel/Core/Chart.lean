import Harel.Core.Basic
import Harel.Core.Datamodel
import Harel.Core.Variant

/-!
# The chart IR

`Chart D` is an SCXML 1.0 document over a datamodel `D`: states (atomic, compound, parallel,
final, shallow and deep history), transitions, `onentry`, `onexit`, `donedata`, `<data>` with
the binding mode, executable content, and `<invoke>` with `<finalize>`. Expressions, locations
and conditions are values of `D`'s types. External `src` URIs are kept as passive strings and
resolved outside `Harel.Core`. Nodes that SCXML allows foreign attributes or elements on carry
`extensions`.
-/

namespace Harel.Core

variable (D : Datamodel)

/-- An attribute given either literally or as an expression (`event` / `eventexpr`, ...). -/
inductive LitOrExpr where
  | lit (s : String)
  | expr (e : D.Expr)

/-- An identifier attribute given literally (`id`) or as a location to store a generated one
(`idlocation`). -/
inductive IdSpec where
  | none
  | lit (id : String)
  | loc (l : D.Loc)

/-- `<content>`: an expression, inline text, or inline markup (children of which at least one is
an element, such as an inline `<scxml>` child document). -/
inductive Content where
  | expr (e : D.Expr)
  | text (s : String)
  | markup (nodes : List XNode)

/-- `<param name expr|location>`. -/
structure Param where
  name : String
  value : Sum D.Expr D.Loc
  extensions : List Extension := []

/-- `<send>`. -/
structure Send where
  event : Option (LitOrExpr D) := none
  target : Option (LitOrExpr D) := none
  type : Option (LitOrExpr D) := none
  id : IdSpec D := .none
  /-- A CSS2 duration such as `5s` or `500ms`, or an expression evaluating to one. -/
  delay : Option (LitOrExpr D) := none
  namelist : List D.Loc := []
  params : List (Param D) := []
  content : Option (Content D) := none
  extensions : List Extension := []

mutual
/-- Executable content. -/
inductive Action where
  | raise (event : String)
  | log (label : Option String) (expr : Option D.Expr)
  /-- `<assign>` with `expr`, or with its children as the value. -/
  | assign (loc : D.Loc) (value : Content D)
  /-- `<script>`, evaluated for its effect on the store. -/
  | script (expr : D.Expr)
  /-- `<if>` with its `<elseif>` and `<else>` clauses, in order; `<else>` has no condition. -/
  | cond (clauses : List Clause)
  | foreach (array : D.Expr) (item : D.Loc) (index : Option D.Loc) (body : List Action)
  | send (s : Send D)
  | cancel (sendid : LitOrExpr D)
  /-- Executable content in a foreign namespace, ignored by the core. -/
  | foreign (ext : Extension)
/-- One clause of `<if>`: the `cond` of `<if>` or `<elseif>`, or none for `<else>`. -/
inductive Clause where
  | mk (guard : Option D.Expr) (body : List Action)
end

/-- A block of executable content, such as one `<onentry>` element. -/
abbrev Block := List (Action D)

/-- `<transition>`. `events` holds the descriptors of the `event` attribute (empty for an
eventless transition). -/
structure Transition where
  events : List String := []
  cond : Option D.Expr := none
  targets : List String := []
  internal : Bool := false
  body : Block D := []
  extensions : List Extension := []

/-- `<data id expr|src|content>`. -/
structure DataDecl where
  id : String
  expr : Option D.Expr := none
  src : Option String := none
  content : Option (Content D) := none
  extensions : List Extension := []

/-- `<donedata>`: either `<content>` or `<param>`s. -/
structure DoneData where
  content : Option (Content D) := none
  params : List (Param D) := []

/-- `<invoke>` with its `<finalize>`. -/
structure Invoke where
  type : Option (LitOrExpr D) := none
  src : Option (LitOrExpr D) := none
  id : IdSpec D := .none
  namelist : List D.Loc := []
  params : List (Param D) := []
  content : Option (Content D) := none
  autoforward : Bool := false
  finalize : Block D := []
  extensions : List Extension := []

/-- How a state's initial states are given: the `initial` attribute, or an `<initial>` child
with a transition. -/
inductive Initial where
  | attr (targets : List String)
  | elem (targets : List String) (body : Block D) (extensions : List Extension)

/-- The kind of a state element. A `<state>` without child states is atomic. -/
inductive Kind where
  | state
  | parallel
  | final
  | history (deep : Bool)
deriving DecidableEq, Repr, Inhabited

/-- A state element with its children. A history state's default transition is its single
transition. -/
inductive State where
  | mk (id : String) (kind : Kind) (initial : Option (Initial D))
      (transitions : List (Transition D)) (onentry : List (Block D)) (onexit : List (Block D))
      (children : List State) (data : List (DataDecl D)) (invokes : List (Invoke D))
      (donedata : Option (DoneData D)) (extensions : List Extension)

/-- The `binding` attribute of `<scxml>`. -/
inductive Binding where
  | early
  | late
deriving DecidableEq, Repr, Inhabited

/-- An SCXML document over datamodel `D`, with the semantic variant it runs under. -/
-- @tg: implements:: [[openspec:chart-model#Chart IR]]
-- @tg: implements:: [[openspec:chart-model#Chart Identity Includes Variant]]
structure Chart where
  name : Option String := none
  initial : List String := []
  binding : Binding := .early
  variant : Variant := .prose
  data : List (DataDecl D) := []
  script : Option D.Expr := none
  states : List (State D) := []
  extensions : List Extension := []

variable {D}

namespace State

def id : State D → String | mk i .. => i
def kind : State D → Kind | mk _ k .. => k
def initial : State D → Option (Initial D) | mk _ _ i .. => i
def transitions : State D → List (Transition D) | mk _ _ _ t .. => t
def onentry : State D → List (Block D) | mk _ _ _ _ e .. => e
def onexit : State D → List (Block D) | mk _ _ _ _ _ x .. => x
def children : State D → List (State D) | mk _ _ _ _ _ _ c .. => c
def data : State D → List (DataDecl D) | mk _ _ _ _ _ _ _ d .. => d
def invokes : State D → List (Invoke D) | mk _ _ _ _ _ _ _ _ i .. => i
def donedata : State D → Option (DoneData D) | mk _ _ _ _ _ _ _ _ _ d _ => d
def extensions : State D → List Extension | mk _ _ _ _ _ _ _ _ _ _ x => x

@[simp] theorem children_mk (i k ini t en ex c d inv dd x) :
    (mk i k ini t en ex c d inv dd x : State D).children = c := rfl

end State

/-- The `<scxml>` element as the root state of the tree (index 0 once compiled): a compound
state with the document's top-level states, `initial` and `<data>`. Its id is empty, which is
not an `NCName`, so no transition can target it. -/
def Chart.root (c : Chart D) : State D :=
  .mk "" .state (if c.initial.isEmpty then none else some (.attr c.initial)) [] [] []
    c.states c.data [] none c.extensions

end Harel.Core
