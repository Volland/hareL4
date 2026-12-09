import Harel.Native
import Harel.Scxml
import Harel.System

/-! Tests for the `system-layer` capability (milestone M3): Native charts run as systems. -/

open Harel.Core Harel.Native Harel.System

namespace SystemTests

/-- A Native document, checked well-formed. -/
def chartOf (doc : String) : Option (WFChart Native) :=
  match Harel.Scxml.parse (D := Native) doc with
  | .ok c => if h : WellFormed c then some ⟨c, h⟩ else none
  | .error _ => none

/-- A Native `<scxml>` document with initial state `s0` around `body`. -/
def doc (body : String) : String :=
  "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" datamodel=\"native\" initial=\"s0\">" ++
    body ++ "</scxml>"

/-- Inline `<content>` is written without the SCXML namespace it inherits; restore it. -/
def withNs (t : String) : String :=
  if t.startsWith "<scxml" then
    "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\"" ++ String.ofList (t.toList.drop 6)
  else t

/-- Children come from inline `<content>`; params are not used by these tests. -/
def host : Host Native where
  resolve _ content := match content with
    | some (.str t) => chartOf (withNs t)
    | _ => none
  initStore sid c _ := Store.initFor sid c.1.name

/-- Run a document as a system: its trace, oldest first, and why it stopped. -/
def runDoc (body : String) : Option (List (Note Value) × Stop) :=
  (chartOf (doc body)).map fun c =>
    let (σ, stop) := runChart host 200 .appendixD 500 c
    (σ.trace.reverse, stop)

/-- The values the root session logged. -/
def rootLogs (body : String) : Option (List Value) :=
  (runDoc body).map fun (tr, _) => tr.filterMap fun
    | .log 0 _ (some v) => some v
    | _ => none

/-- The final states log their own names. -/
def finals : String :=
  "<final id=\"pass\"><onentry><log label=\"outcome\" expr=\"'pass'\"/></onentry></final>" ++
  "<final id=\"fail\"><onentry><log label=\"outcome\" expr=\"'fail'\"/></onentry></final>"

def passes (body : String) : Bool := rootLogs (body ++ finals) == some [.str "pass"]

-- An undelayed send to the session itself arrives on its external queue.
-- @tg: verifies:: [[openspec:system-layer#System State#Effects performed by the system]]
#guard passes ("<state id=\"s0\"><onentry><send event=\"go\"/></onentry>" ++
  "<transition event=\"go\" target=\"pass\"/><transition event=\"*\" target=\"fail\"/></state>")

-- A send to `#_internal` never reaches the system.
-- @tg: verifies:: [[openspec:system-layer#System State#Internal sends stay in the core]]
#guard passes ("<state id=\"s0\"><onentry><send event=\"ext\"/><send event=\"int\" target=\"#_internal\"/>" ++
  "</onentry><transition event=\"int\" target=\"s1\"/><transition event=\"*\" target=\"fail\"/></state>" ++
  "<state id=\"s1\"><transition event=\"ext\" target=\"pass\"/><transition event=\"*\" target=\"fail\"/></state>")

-- A delayed send cancelled before its due time is never delivered.
-- @tg: verifies:: [[openspec:system-layer#Delays And Cancel#Cancel before due]]
#guard passes ("<state id=\"s0\"><onentry><send id=\"x\" event=\"t\" delay=\"5s\"/>" ++
  "<send event=\"later\" delay=\"2s\"/></onentry>" ++
  "<transition event=\"later\" target=\"s1\"><cancel sendid=\"x\"/></transition>" ++
  "<transition event=\"*\" target=\"fail\"/></state>" ++
  "<state id=\"s1\"><onentry><send event=\"end\" delay=\"10s\"/></onentry>" ++
  "<transition event=\"end\" target=\"pass\"/><transition event=\"*\" target=\"fail\"/></state>")

#guard match runDoc ("<state id=\"s0\"><onentry><send id=\"x\" event=\"t\" delay=\"5s\"/>" ++
    "<cancel sendid=\"x\"/></onentry></state>") with
  | some (tr, .idle) => tr.any (fun | .cancel 0 => true | _ => false) &&
      !tr.any (fun | .deliver 0 => true | _ => false)
  | _ => false

-- Sends due at the same time arrive in the order they were sent.
-- @tg: verifies:: [[openspec:system-layer#Delays And Cancel#Equal due times]]
#guard passes ("<state id=\"s0\"><onentry><send event=\"a\" delay=\"1s\"/><send event=\"b\" delay=\"1s\"/>" ++
  "</onentry><transition event=\"a\" target=\"s1\"/><transition event=\"*\" target=\"fail\"/></state>" ++
  "<state id=\"s1\"><transition event=\"b\" target=\"pass\"/><transition event=\"*\" target=\"fail\"/></state>")

-- An unreachable target raises `error.communication` before the next internal event.
-- @tg: verifies:: [[openspec:system-layer#Event Routing#Unreachable target]]
-- @tg: verifies:: [[openspec:step-semantics#Unreachable Targets In A System#Unreachable target in a system]]
#guard passes ("<state id=\"s0\"><onentry><send event=\"e\" target=\"#_scxml_foo\"/>" ++
  "<raise event=\"foo\"/></onentry>" ++
  "<transition event=\"error.communication\" target=\"pass\"/><transition event=\"*\" target=\"fail\"/></state>")

/-- A child that sends `hello` to its parent and finishes with donedata. -/
def child : String :=
  "<content><scxml xmlns=\"http://www.w3.org/2005/07/scxml\" datamodel=\"native\" initial=\"c0\">" ++
  "<state id=\"c0\"><onentry><send event=\"hello\" target=\"#_parent\"/></onentry>" ++
  "<transition target=\"cdone\"/></state>" ++
  "<final id=\"cdone\"><donedata><param name=\"r\" expr=\"7\"/></donedata></final></scxml></content>"

-- The child's event reaches the parent before `done.invoke`, which carries the donedata.
-- @tg: verifies:: [[openspec:system-layer#Event Routing#Send to parent]]
-- @tg: verifies:: [[openspec:system-layer#SCXML Invoke#Child finishes]]
#guard passes ("<state id=\"s0\"><invoke id=\"kid\">" ++ child ++ "</invoke>" ++
  "<transition event=\"hello\" cond=\"_event.invokeid == 'kid' &amp;&amp; _event.origintype != null\" " ++
  "target=\"s1\"/><transition event=\"*\" target=\"fail\"/></state>" ++
  "<state id=\"s1\"><transition event=\"done.invoke.kid\" cond=\"_event.data.r == 7\" target=\"pass\"/>" ++
  "<transition event=\"*\" target=\"fail\"/></state>")

#guard match runDoc ("<state id=\"s0\"><invoke id=\"kid\">" ++ child ++ "</invoke>" ++
    "<transition event=\"done.invoke.kid\" target=\"end\"/></state><final id=\"end\"/>") with
  | some (tr, .idle) => (tr.filter fun | .done 1 => true | _ => false).length == 1
  | _ => false

/-- A child that waits for ever, echoing `ping` back to its parent. -/
def waiter : String :=
  "<content><scxml xmlns=\"http://www.w3.org/2005/07/scxml\" datamodel=\"native\" initial=\"w\">" ++
  "<state id=\"w\"><onentry><send event=\"ready\" target=\"#_parent\"/></onentry>" ++
  "<transition event=\"ping\"><send event=\"pong\" target=\"#_parent\"/></transition></state>" ++
  "<final id=\"never\"/></scxml></content>"

-- A send to `#_<invokeid>` reaches the child.
#guard passes ("<state id=\"s0\"><invoke id=\"w1\">" ++ waiter ++ "</invoke>" ++
  "<transition event=\"ready\"><send event=\"ping\" target=\"#_w1\"/></transition>" ++
  "<transition event=\"pong\" target=\"pass\"/><transition event=\"*\" target=\"fail\"/></state>")

-- Exiting the invoking state cancels the child, which never reports `done.invoke`.
-- @tg: verifies:: [[openspec:system-layer#SCXML Invoke#Invoking state exited]]
#guard match runDoc ("<state id=\"s0\"><invoke id=\"w1\">" ++ waiter ++ "</invoke>" ++
    "<transition event=\"ready\" target=\"s1\"/></state>" ++
    "<state id=\"s1\"><onentry><send event=\"ping\" target=\"#_w1\"/></onentry>" ++
    "<transition event=\"error.communication\" target=\"end\"/></state><final id=\"end\"/>") with
  | some (tr, .idle) => tr.any (fun | .cancelled 1 => true | _ => false) &&
      !tr.any (fun | .done 1 => true | _ => false) && tr.any (fun | .done 0 => true | _ => false)
  | _ => false

-- A child that finishes drops its pending delayed sends.
-- @tg: verifies:: [[openspec:system-layer#Ended Sessions Send Nothing#Child ends before its delayed send]]
#guard passes ("<state id=\"s0\"><onentry><send event=\"timeout\" delay=\"1s\"/></onentry>" ++
  "<invoke id=\"k\"><content><scxml xmlns=\"http://www.w3.org/2005/07/scxml\" datamodel=\"native\" " ++
  "initial=\"c\"><state id=\"c\"><onentry><send event=\"childToParent\" target=\"#_parent\" " ++
  "delay=\"500ms\"/></onentry><transition target=\"cf\"/></state><final id=\"cf\"/></scxml></content></invoke>" ++
  "<transition event=\"childToParent\" target=\"fail\"/><transition event=\"timeout\" target=\"pass\"/></state>")

-- An invoke of another type without a handler raises `error.execution`.
-- @tg: verifies:: [[openspec:system-layer#Other Invoke Types#HTTP invoke without handler]]
#guard passes ("<state id=\"s0\">" ++
  "<invoke type=\"http://www.w3.org/TR/scxml/#BasicHTTPEventProcessor\" src=\"http://example.org\"/>" ++
  "<transition event=\"error.execution\" target=\"pass\"/><transition event=\"*\" target=\"fail\"/></state>")

-- Outside a system every target is dispatched.
-- @tg: verifies:: [[openspec:step-semantics#Unreachable Targets In A System#Outside a system]]
#guard match chartOf (doc "<state id=\"s0\"><onentry><send event=\"e\" target=\"#_scxml_foo\"/></onentry></state>") with
  | some c => match Interp.start 50 .appendixD c with
    | .ok _ effs => effs.any fun | .send "e" (some "#_scxml_foo") .. => true | _ => false
    | .outOfFuel => false
  | none => false

-- A child session starts legally from the store its system gives it.
-- @tg: verifies:: [[openspec:step-semantics#Legal Sessions In A System#Child session start]]
example (v : Variant) (c : WFChart Native) (s : Snapshot Native c.n) (effs : List (Effect Value))
    (h : Spec.StartFrom v c (Snapshot.fresh c (Store.initFor "session1" none) "session1" (some [])) s effs) :
    Legal c s.config := Spec.startFrom_legal v c _ s effs h

-- Every system step, including the ones that start, step or cancel a child, keeps every
-- session of the tree legal.
-- @tg: verifies:: [[openspec:system-layer#Session Legality#Child sessions legal]]
example (fuel : Nat) (v : Variant) (σ σ' : Sys Native) (h : step host fuel v σ = .step σ')
    (hl : AllLegal σ) : AllLegal σ' :=
  step_legal (step_sound host fuel v σ σ' h) hl

/-- The external handler of `httpHost`: HTTP invokes answer with `reply`. -/
def httpHandler (type : String) (_ : Option String) (_ : Option Value) : Option (List (Event Value)) :=
  if type == "http://www.w3.org/TR/scxml/#BasicHTTPEventProcessor" then
    some [{ name := "reply", type := .external }]
  else none

/-- `host` with the HTTP handler. -/
def httpHost : Host Native := { host with other := httpHandler }

-- An invoke of another type goes to the handler, and its events come back tagged with the
-- invoke id.
#guard match chartOf (doc ("<state id=\"s0\">" ++
    "<invoke id=\"h\" type=\"http://www.w3.org/TR/scxml/#BasicHTTPEventProcessor\" src=\"http://example.org\"/>" ++
    "<transition event=\"reply\" cond=\"_event.invokeid == 'h'\" target=\"pass\"/>" ++
    "<transition event=\"*\" target=\"fail\"/></state><final id=\"pass\"/><final id=\"fail\"/>")) with
  | some c =>
    let (σ, _) := runChart httpHost 200 .appendixD 500 c
    σ.trace.any fun | .done 0 => true | _ => false
  | none => false

-- The executable step is a relational step.
example (fuel : Nat) (v : Variant) (σ σ' : Sys Native) (h : step host fuel v σ = .step σ') :
    SystemStep host v σ σ' := step_sound host fuel v σ σ' h

end SystemTests
