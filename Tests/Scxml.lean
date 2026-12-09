import Harel.Scxml
import Harel.Core
import Lean

/-! Tests for the `scxml-format` capability. -/

open Harel.Core Harel.Scxml

namespace ScxmlTests

def scxmlNsAttr : String := "xmlns=\"http://www.w3.org/2005/07/scxml\""

/-- The chart a document imports as over the Null datamodel, or the error offset and message. -/
def imp (s : String) : Except (Nat × String) (Chart Null) :=
  match parse (D := Null) s with
  | .ok c => .ok c
  | .error e => .error (e.offset, e.msg)

/-- The printed form of a document's chart, for comparisons (charts have no `BEq`). -/
def printed (s : String) : Option String :=
  match imp s with
  | .ok c => some (print c)
  | .error _ => none

/-- The ids of the active states. -/
def ids {D : Datamodel} (c : WFChart D) (cfg : SSet c.n) : List String :=
  cfg.toList.map fun i => (c.state i).id

/-- The configuration after startup. -/
def startIds {D : Datamodel} (c : WFChart D) : Option (List String) :=
  match Interp.start 10 .prose c with
  | .ok s _ => some (ids c s.config)
  | .outOfFuel => none

def defaultInitial : WFChart Null := scxml_file% "scxml/default-initial.scxml"

-- @tg: verifies:: [[openspec:scxml-format#SCXML Import#Default initial]]
#guard (defaultInitial.val.states.head?.map (·.initial.isNone)) == some true
#guard startIds defaultInitial == some ["", "p", "a"]

/-- A state with a foreign element. -/
def foreignDoc : String :=
  "<scxml " ++ scxmlNsAttr ++ " xmlns:vt=\"https://w3id.org/vertep/vt#\" datamodel=\"null\">" ++
  "<state id=\"s\"><transition event=\"go\" target=\"s\"/><vt:decide k=\"1\"/></state></scxml>"

-- @tg: verifies:: [[openspec:scxml-format#SCXML Import#Foreign element kept]]
#guard match imp foreignDoc with
  | .ok c => c.states.map (fun s => s.extensions.map fun x => (x.ns, x.name, x.position)) ==
      [[("https://w3id.org/vertep/vt#", "decide", 1)]]
  | .error _ => false
-- Kept at its position: it is printed back after the transition.
#guard printed foreignDoc == printed (print (match imp foreignDoc with | .ok c => c | .error _ => {}))

-- @tg: verifies:: [[openspec:scxml-format#Variant Attribute#Default variant]]
#guard match imp ("<scxml " ++ scxmlNsAttr ++ "><state id=\"a\"/></scxml>") with
  | .ok c => c.variant == .prose
  | .error _ => false
#guard match imp ("<scxml " ++ scxmlNsAttr ++ " xmlns:h=\"https://w3id.org/harel#\" h:variant=\"appendixD\">" ++
    "<state id=\"a\"/></scxml>") with
  | .ok c => c.variant == .appendixD
  | .error _ => false

-- @tg: verifies:: [[openspec:scxml-format#Variant Attribute#vertep export]]
#guard ((print ({ states := [.mk "a" .state none [] [] [] [] [] [] none []], variant := .appendixD } :
    Chart Null)).splitOn "variant=\"appendixD\"").length == 2

/-- A `<send>` with literal attributes and inline content. -/
def aSend : Send Null :=
  { event := some (.lit "ev"), id := .lit "s1", delay := some (.lit "1s"), content := some (.text "hi & bye") }

/-- A transition with every attribute and a body of executable content. -/
def aTransition : Transition Null where
  events := ["e.*", "f"]
  cond := some (.inState "q")
  targets := ["q"]
  internal := true
  body := [.raise "r", .log (some "l") none,
    .cond [.mk (some (.inState "p")) [.raise "x"], .mk none [.cancel (.lit "s1")]], .send aSend]

/-- An `<invoke>` with a `<finalize>`. -/
def anInvoke : Invoke Null where
  type := some (.lit "scxml")
  src := some (.lit "child.scxml")
  autoforward := true
  finalize := [.raise "fin"]

/-- A chart using every kind of element the Null datamodel allows. -/
def full : Chart Null where
  name := some "full"
  initial := ["p"]
  variant := .appendixD
  states := [
    .mk "p" .parallel none [aTransition] [[.raise "entered"]] [[.raise "left"]]
      [.mk "q" .state (some (.elem ["q1"] [.raise "init"] [])) [] [] [] [
          .mk "q1" .state none [] [] [] [] [] [] none [],
          .mk "h" (.history true) none [{ targets := ["q1"] }] [] [] [] [] [] none []] [] [] none [],
       .mk "z" .final none [] [] [] [] [] [] (some { content := some (.text "done") }) []]
      [] [anInvoke] none []]

-- @tg: verifies:: [[openspec:scxml-format#SCXML Round Trip#Round trip]]
#guard printed (print full) == some (print full)
example (c : Chart Null) (h : Exportable c) : parse (D := Null) (print c) = .ok c := parse_print c h
example (c : Chart Null) (h : Exportable c) : «elab» (exportChart c) = .ok c := elab_print c h

-- An event list with a space in one token is not exportable, and it does not survive the trip.
-- @tg: verifies:: [[openspec:scxml-format#SCXML Round Trip#Exportable charts]]
#guard (imp (print { full with states := [.mk "a" .state none [{ aTransition with events := ["a b"] }]
  [] [] [] [] [] none []] })).toOption.map (·.states.map (·.transitions.map Transition.events))
  == some [[["a", "b"]]]
example (h : Exportable full) : parse (D := Null) (print full) = .ok full := parse_print full h

-- @tg: verifies:: [[openspec:scxml-format#SCXML Export#Export accepted]]
#guard Harel.Xml.wfXml (exportChart full)
example (c : Chart Null) (h : Exportable c) : Harel.Xml.WFXml (exportChart c) := print_wfXml c h

def order : WFChart Null := scxml_file% "scxml/order.scxml"

-- @tg: verifies:: [[openspec:scxml-format#SCXML Files As Lean Definitions#Chart from a file]]
theorem order_states : order.val.states.map State.id = ["placed", "paid", "cancelled"] := by decide
#guard startIds order == some ["", "placed"]

-- Import errors carry the offset of the offending element.
#guard match imp ("<scxml " ++ scxmlNsAttr ++ "><state id=\"a\"><bogus/></state></scxml>") with
  | .error (o, _) => o == 61
  | .ok _ => false
#guard match imp ("<scxml " ++ scxmlNsAttr ++ " datamodel=\"ecmascript\"><state id=\"a\"/></scxml>") with
  | .error (o, _) => o == 0
  | .ok _ => false
-- Anonymous states get fresh identifiers that no element uses.
#guard match imp ("<scxml " ++ scxmlNsAttr ++ "><state id=\"s1\"/><state/></scxml>") with
  | .ok c => c.states.map State.id == ["s1", "s2"]
  | .error _ => false

/-- A small corpus: import, export, import again gives the same chart. -/
def corpus : List String := [
  "<scxml " ++ scxmlNsAttr ++ " initial=\"a b\"><parallel id=\"a\"><state id=\"x\"/></parallel>" ++
    "<state id=\"b\"><onentry><if cond=\"In('a')\"><raise event=\"e\"/><elseif cond=\"In('b')\"/>" ++
    "<else/><log label=\"l\"/></if></onentry></state></scxml>",
  "<scxml " ++ scxmlNsAttr ++ "><!-- c --><state id=\"a\"><initial><transition target=\"b\">" ++
    "<raise event=\"go\"/></transition></initial><state id=\"b\"/><history id=\"h\" type=\"deep\">" ++
    "<transition target=\"b\"/></history></state><final id=\"f\"><donedata><content>x</content>" ++
    "</donedata></final></scxml>",
  "<?xml version=\"1.0\"?><scxml " ++ scxmlNsAttr ++ " binding=\"late\"><state id=\"a\">" ++
    "<transition event=\"t\" type=\"internal\"><send event=\"x\" delay=\"2s\" target=\"#_parent\"/>" ++
    "</transition><invoke type=\"scxml\" src=\"c.scxml\"><finalize><raise event=\"f\"/></finalize>" ++
    "</invoke></state></scxml>"]

-- @tg: verifies:: [[openspec:scxml-format#Document Normalisation Tested#IRP corpus]]
#guard corpus.all fun s => match printed s with
  | some p => printed p == some p
  | none => false

-- No unsafe or opaque declarations in `Harel.Scxml` outside the `scxml_file%` evaluator.
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``Harel.Scxml.evalLoad, ``Harel.Scxml.evalLoadUnsafe]
  let bad := env.constants.toList.filterMap fun (n, ci) =>
    if (`Harel.Scxml).isPrefixOf n && !n.isInternal && !allowed.contains n &&
        (ci.isUnsafe || ci matches .opaqueInfo _)
    then some n
    else none
  unless bad.isEmpty do throwError m!"unsafe or opaque declarations in Harel.Scxml: {bad}"

/-- Inline markup in `<content>`: an inline child document of `<invoke>` and a no-namespace value
of `<send>`. -/
def markupDoc : String :=
  "<scxml " ++ scxmlNsAttr ++ " datamodel=\"null\"><state id=\"a\"><onentry><send event=\"t\">" ++
  "<content><books xmlns=\"\"><book title=\"t1\"/></books></content></send></onentry>" ++
  "<invoke><content> <scxml version=\"1.0\"><final id=\"f\"/></scxml> </content></invoke></state></scxml>"

-- @tg: verifies:: [[openspec:scxml-format#Inline Markup Content#Inline child document]]
#guard match imp markupDoc with
  | .ok c => match c.states with
    | [.mk _ _ _ _ [[.send s]] _ _ _ [i] _ _] =>
      (s.content.map fun | .markup m => markupText m | _ => "") ==
        some "<books xmlns=\"\"><book title=\"t1\"/></books>" &&
      (i.content.map fun | .markup m => markupText m | _ => "") ==
        some "<scxml version=\"1.0\"><final id=\"f\"/></scxml>"
    | _ => false
  | .error _ => false
-- @tg: verifies:: [[openspec:scxml-format#Inline Markup Content#Markup round trip]]
#guard match printed markupDoc with
  | some p => printed p == some p
  | none => false

end ScxmlTests
