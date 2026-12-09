import Harel.Tape
import Harel.Scxml

/-! Tests for the Tape datamodel and replay (`datamodel` capability, milestone M2). -/

open Harel.Core Harel.Core.Interp Harel.Tape

namespace TapeTests

def doc (body : String) : String :=
  "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" datamodel=\"ecmascript\">" ++ body ++ "</scxml>"

/-- A document imported into the Tape datamodel for ECMAScript. -/
def chartOf (s : String) : Option (WFChart (Tape "ecmascript")) :=
  match Harel.Scxml.parse (D := Tape "ecmascript") s with
  | .ok c => if h : WellFormed c then some ⟨c, h⟩ else none
  | .error _ => none

/-- Start a session from a tape: the active state ids and the entries consumed, or the error. -/
def startWith (s : String) (t : List Entry) : Option (Except ReplayError (List String × Nat)) :=
  (chartOf s).map fun c =>
    match replayStart 100 .prose c "" t with
    | .ok r => .ok (r.snap.config.toList.map (fun i => (c.state i).id), (tapeOf r.snap).pos)
    | .error e => .error e

def okWith (r : Option (Except ReplayError (List String × Nat))) (ids : List String) (n : Nat) : Bool :=
  match r with
  | some (.ok (ids', n')) => ids' == ids && n' == n
  | _ => false

def errWith (r : Option (Except ReplayError (List String × Nat))) (e : ReplayError) : Bool :=
  match r with
  | some (.error e') => e' == e
  | _ => false

/-- An ECMAScript chart keeps its expressions and locations as source strings. -/
def guarded : String :=
  doc "<state id=\"a\"><onentry><if cond=\"x &gt; 0\"><assign location=\"y\" expr=\"1\"/></if></onentry></state>"

#guard (chartOf guarded).isSome
-- @tg: verifies:: [[openspec:scxml-format#Datamodel Selection On Import#ECMAScript chart into Tape]]
#guard match Harel.Scxml.parse (D := Tape "ecmascript") guarded with
  | .ok c => match (c.states.head?.map (·.onentry) : Option (List (List (Action (Tape "ecmascript"))))) with
    | some [[Action.cond [Clause.mk (some g) [Action.assign l e]]]] =>
      (show String from g) == "x > 0" && (show String from l) == "y" && (show String from e) == "1"
    | _ => false
  | .error _ => false

-- @tg: verifies:: [[openspec:datamodel#Tape Datamodel#Answers consumed in order]]
#guard okWith (startWith guarded
  [⟨.cond "x > 0", .bool true⟩, ⟨.expr "1", .value (.num 1 0)⟩, ⟨.assign "y" (.num 1 0), .unit⟩]) ["", "a"] 3

-- @tg: verifies:: [[openspec:datamodel#Tape Datamodel#Tape mismatch]]
#guard errWith (startWith guarded [⟨.assign "y" (.num 1 0), .unit⟩, ⟨.cond "x > 0", .bool true⟩])
  (.fault (.mismatch 0 (.assign "y" (.num 1 0)) (.cond "x > 0")))
-- A tape that runs out, and one with entries the step never requested, are errors too.
#guard errWith (startWith guarded [⟨.cond "x > 0", .bool true⟩]) (.fault (.exhausted 1 (.expr "1")))
#guard errWith (startWith guarded [⟨.cond "x > 0", .bool false⟩, ⟨.expr "2", .unit⟩]) (.unread 1 (.expr "2"))

-- @tg: verifies:: [[openspec:datamodel#In Predicate Is Native#In with Tape]]
#guard okWith (startWith (doc "<state id=\"a\"><transition cond=\"In('a')\" target=\"b\"/></state><state id=\"b\"/>") [])
  ["", "b"] 0

def errBoom : Event TVal :=
  { name := "error.execution", type := .platform, data := some (.obj [("kind", .str "execution"), ("message", .str "boom")]) }

-- An error answer consumes its entry and becomes `error.execution`, whose binding is the next
-- request.
-- @tg: verifies:: [[openspec:datamodel#Datamodel Interface#Failing operation keeps its store]]
#guard okWith (startWith (doc ("<state id=\"a\"><onentry><log expr=\"bad\"/></onentry>" ++
    "<transition event=\"error.execution\" target=\"b\"/></state><state id=\"b\"/>"))
  [⟨.expr "bad", .error "boom"⟩, ⟨.event errBoom, .unit⟩])
  ["", "b"] 2

-- @tg: verifies:: [[openspec:datamodel#Tape Replay Determinism#Equal tapes]]
example (v : Variant) (c : WFChart (Tape "ecmascript")) (s : Snapshot (Tape "ecmascript") c.n)
    (e : Event TVal) (s₁ s₂ : Snapshot (Tape "ecmascript") c.n) (f₁ f₂ : List (Effect TVal))
    (h₁ : Spec.Macrostep v c s e s₁ f₁) (h₂ : Spec.Macrostep v c s e s₂ f₂) : s₁ = s₂ ∧ f₁ = f₂ :=
  step_deterministic v c s e s₁ s₂ f₁ f₂ h₁ h₂
example (c : WFChart (Tape "ecmascript")) (s : Snapshot (Tape "ecmascript") c.n) (e : Event TVal)
    (t : List Entry) : replayStep 10 .appendixD c s e t = replayStep 10 .appendixD c s e t :=
  replayStep_deterministic 10 .appendixD c s s e e t t rfl rfl rfl

-- The traced interpreter computes what the interpreter does.
-- @tg: verifies:: [[openspec:step-semantics#Traced Interpreter#Same result]]
example (D : Datamodel) (c : WFChart D) : (startT 10 .prose c D.init "").plain = start 10 .prose c :=
  startT_plain 10 .prose c
example (D : Datamodel) (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) :
    (macrostepT 10 .prose c s e).plain = macrostep 10 .prose c s e :=
  macrostepT_plain 10 .prose c s e

-- Every `<data>` item is declared unbound first; initial values follow in document order.
-- @tg: verifies:: [[openspec:datamodel#Errors Become Events#Data declared before values]]
#guard okWith (startWith (doc ("<datamodel><data id=\"a\" expr=\"1\"/><data id=\"b\"/>" ++
    "<data id=\"c\">text</data></datamodel><state id=\"s\"/>"))
  [⟨.declare "a" none, .unit⟩, ⟨.declare "b" none, .unit⟩, ⟨.declare "c" none, .unit⟩,
   ⟨.expr "1", .value (.num 1 0)⟩, ⟨.declare "a" (some (.num 1 0)), .unit⟩,
   ⟨.content "text", .value (.str "text")⟩, ⟨.declare "c" (some (.str "text")), .unit⟩])
  ["", "s"] 7

def doneP : Event TVal := { name := "done.state.p", type := .platform }

-- @tg: verifies:: [[openspec:step-semantics#Platform Events#done.state is a platform event]]
#guard okWith (startWith (doc ("<state id=\"p\"><final id=\"f\"/>" ++
    "<transition event=\"done.state.p\" target=\"b\"/></state><state id=\"b\"/>"))
  [⟨.event doneP, .unit⟩]) ["", "b"] 1

-- The generated id is stored at `idlocation` before anything else of the `<send>` is evaluated.
-- @tg: verifies:: [[openspec:step-semantics#Generated Identifiers#Generated send ids]]
#guard okWith (startWith (doc "<state id=\"a\"><onentry><send event=\"t\" idlocation=\"v\"/></onentry></state>")
  [⟨.assign "v" (.str "send.1"), .unit⟩]) ["", "a"] 1

def errSend : Event TVal :=
  { name := "error.execution", type := .platform, sendid := some "send.1",
    data := some (.obj [("kind", .str "execution"), ("message", .str "execution error")]) }

-- A send of an unsupported type fails after its id is generated, and the error names the id.
-- @tg: verifies:: [[openspec:step-semantics#Platform Events#Failing send names its id]]
#guard okWith (startWith (doc ("<state id=\"a\"><onentry><send event=\"t\" idlocation=\"v\" " ++
    "type=\"http://example.org/other\"/></onentry>" ++
    "<transition event=\"error.execution\" target=\"b\"/></state><state id=\"b\"/>"))
  [⟨.assign "v" (.str "send.1"), .unit⟩, ⟨.event errSend, .unit⟩]) ["", "b"] 2

end TapeTests
