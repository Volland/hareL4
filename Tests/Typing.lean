import Harel.Native
import Harel.Scxml

/-! Tests for the static type system of the `native-datamodel` capability (milestone M4). -/

open Harel.Core Harel.Native

namespace TypingTests

/-- A Native document imported and checked well-formed. -/
def chart (body : String) : Option (WFChart Native) :=
  match Harel.Scxml.parse (D := Native) ("<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" " ++
      "datamodel=\"native\" initial=\"s0\">" ++ body ++ "</scxml>") with
  | .ok c => if h : WellFormed c then some ⟨c, h⟩ else none
  | .error _ => none

/-- Whether the document imports and type-checks against `T`. -/
def checks (T : Sig) (body : String) : Bool :=
  match chart body with
  | some c => check T c
  | none => false

def payTy : Ty := .record [("amount", .int)]

/-- `x : int`, and `pay` carries `{amount : int}`; the platform's errors carry their records. -/
def T : Sig :=
  { data := [("x", .int)]
    events := [("pay", payTy), ("error.execution", errorTy)] }

def dm : String := "<datamodel><data id=\"x\" expr=\"0\"/></datamodel>"

-- A well-typed chart: `x` stays an integer, and the payload field is read as an integer.
#guard checks T (dm ++ "<state id=\"s0\">" ++
  "<transition event=\"pay\" cond=\"_event.data.amount > 0\" target=\"s1\">" ++
  "<assign location=\"x\" expr=\"x + _event.data.amount\"/></transition></state>" ++
  "<final id=\"s1\"/>")

-- @tg: verifies:: [[openspec:native-datamodel#Static Type System#Ill-typed assignment]]
#guard !checks T (dm ++ "<state id=\"s0\"><onentry>" ++
  "<assign location=\"x\" expr=\"'ten'\"/></onentry></state>")

-- An expression the checker cannot type is rejected too: `y` is not declared.
#guard !checks T (dm ++ "<state id=\"s0\"><onentry>" ++
  "<assign location=\"x\" expr=\"y\"/></onentry></state>")

-- @tg: verifies:: [[openspec:native-datamodel#Typed Event Payloads#Payload field typed]]
#guard match exprTy T.data (transRho T ["pay"]) (Expr.ofSrc "_event.data.amount") with
  | some .int => true
  | _ => false

-- A transition on any event knows nothing of its payload (`any`), and a field of a value that
-- may not be a record cannot be read in typed content.
#guard (exprTy T.data (transRho T ["*"]) (Expr.ofSrc "_event.data")).isSome
#guard (exprTy T.data (transRho T ["*"]) (Expr.ofSrc "_event.data.amount")).isNone

-- @tg: verifies:: [[openspec:native-datamodel#Typed Event Payloads#Wrong payload sent]]
#guard !checks T (dm ++ "<state id=\"s0\"><onentry>" ++
  "<send event=\"pay\" target=\"#_internal\"><param name=\"amount\" expr=\"'ten'\"/></send>" ++
  "</onentry></state>")

-- The same send with an integer amount conforms.
#guard checks T (dm ++ "<state id=\"s0\"><onentry>" ++
  "<send event=\"pay\" target=\"#_internal\"><param name=\"amount\" expr=\"10\"/></send>" ++
  "</onentry></state>")

-- `<raise>` carries no data, so raising an event whose signature requires a record is rejected.
#guard !checks T (dm ++ "<state id=\"s0\"><onentry><raise event=\"pay\"/></onentry></state>")

-- A signature for `error.execution` that does not admit its record is rejected.
-- @tg: verifies:: [[openspec:native-datamodel#Typed Event Payloads#Platform events]]
#guard !checks { T with events := [("error.execution", .int)] } (dm ++ "<state id=\"s0\"/>")

-- An item not declared yet is a value fault, not a type fault.
-- @tg: verifies:: [[openspec:native-datamodel#Fault Classification#Undeclared item]]
#guard match evalE {} ⟨fun _ => false⟩ (Expr.ofSrc "y") with
  | .error f => f.message == "'y' is not declared" && !f.message.startsWith "type error: "
  | .ok _ => false
#guard match evalE {} ⟨fun _ => false⟩ (Expr.ofSrc "1 + 'a'") with
  | .error f => f.message.startsWith "type error: "
  | .ok _ => false

/-- Start the chart, then process `e`: whether some queued or processed `error.execution`
came from a type fault, observed as the final state reached. -/
def runOn (body : String) (e : Event Value) : Option (List String) :=
  (chart body).bind fun c =>
    match Interp.start 100 .appendixD c with
    | .ok s _ =>
      match Interp.macrostep 100 .appendixD c s e with
      | .ok s' _ => some (s'.config.toList.map fun i => (c.state i).id)
      | .outOfFuel => none
    | .outOfFuel => none

def payBody : String := dm ++ "<state id=\"s0\">" ++
  "<transition event=\"pay\" target=\"s1\">" ++
  "<assign location=\"x\" expr=\"x + _event.data.amount\"/></transition></state>" ++
  "<state id=\"s1\"><transition event=\"error.execution\" target=\"bad\"/>" ++
  "<transition cond=\"x == 5\" target=\"good\"/></state>" ++
  "<final id=\"good\"/><final id=\"bad\"/>"

-- @tg: verifies:: [[openspec:native-datamodel#Type Soundness#No type errors at run time]]
#guard checks T payBody
#guard runOn payBody { name := "pay", type := .external, data := some (.record [("amount", .int 5)]) }
  == some ["", "good"]

-- The theorem behind it, for this chart.
example (c : WFChart Native) (hc : ChartOk T c) {s s' : Snapshot Native c.n} {e : Event Value}
    {k : Nat} {effs : List (Effect Value)}
    (hs : Typing.SessionTyped T none s.store s.internal []) (he : Typing.Conforms T e)
    (h : Spec.MacrostepN .appendixD c s e k s' effs) : StoreOk T.data s'.store :=
  Typing.store_preserved hc hs he h

/-! ## Macrostep invariants (step-semantics) -/

-- A transition body's obligation assumes only events the transition matches.
-- @tg: verifies:: [[openspec:step-semantics#Macrostep Invariants#Transition bodies]]
example {D : Datamodel} {c : WFChart D} {I : Invariant D} {Good : Event D.Val → Prop}
    (hp : Preserves c I Good) (ev : Option String) (ctx : Ctx) (s : Fin c.n) (tr : Transition D)
    (st : ExState D) (hm : tr ∈ (c.state s).transitions) (hmatch : tr.matches ev = true)
    (h : st.Holds I ev) : (execBlock ctx tr.body st).Holds I ev :=
  hp.body ev ctx s tr st hm hmatch h

-- The Native type system proves only the per-construct obligations (`Typing.preserves`); the
-- invariant of whole macrosteps then comes from the core, with no induction of its own.
-- @tg: verifies:: [[openspec:step-semantics#Macrostep Invariants#Datamodel invariant]]
example {T : Sig} {c : WFChart Native} (hc : ChartOk T c) {fuel : Nat} {v : Variant}
    {s s' : Snapshot Native c.n} {e : Event Value} {effs : List (Effect Value)}
    (hs : Typing.SessionTyped T none s.store s.internal []) (he : Typing.Conforms T e)
    (h : Interp.macrostep fuel v c s e = .ok s' effs) :
    Typing.SessionTyped T none s'.store s'.internal effs :=
  Spec.macrostep_preserves_interp (Typing.preserves hc) hs he h

end TypingTests
