import Harel.Conformance.Records
import Harel.Scxml

/-!
# The differential oracle

`harel-oracle` replays vertep's recorded runs of its Rust core. It imports the chart into the
Tape datamodel of the chart's own `datamodel` language, replays every record's input with the
record's translated tape, and writes the macrostep trace in vertep's form:

- `index`, `input` (the record's input as recorded);
- `microsteps`: each `{event, transitions}`, a transition named by its source state's id and its
  position among that state's `<transition>` children;
- `configuration`: the active state ids in document order, without the `<scxml>` root, and empty
  once the session has terminated;
- `effects`, with `SessionDone` added when the session terminates (`cancelled` when a `Cancel`
  input terminated it);
- `terminated`: whether the session terminated in this macrostep.

A macrostep that runs out of the run's microstep budget is written as
`{"budgetExceeded": B, "trace": PARTIAL}`, as vertep writes it.

A record that fails replays as `{"error": message}`; the next record continues from the last
session that replayed.
-/

namespace Harel.Conformance

open Lean Harel.Core Harel.Core.Interp Harel.Tape

/-- The Tape language of an SCXML document: its `datamodel` attribute (`null` when absent). -/
def languageOf (text : String) : Except String String :=
  match Harel.Xml.parse text with
  | .error e => .error s!"{e.offset}: {e.msg}"
  | .ok (.elem _ _ attrs _) =>
    .ok ((attrs.find? fun a => a.ns == "" && a.name == "datamodel").map (·.value) |>.getD "null")
  | .ok (.text _) => .error "not an element"

/-- A chart under the Tape datamodel of language `lang`. -/
structure Loaded where
  lang : String
  chart : WFChart (Tape lang)

/-- Import a chart for replay. -/
def loadTapeChart (text : String) : Except String Loaded :=
  match languageOf text with
  | .error m => .error m
  | .ok lang =>
    match Harel.Scxml.parse (D := Tape lang) text with
    | .error e => .error s!"{e.offset}: {e.msg}"
    | .ok c =>
      if h : WellFormed c then .ok ⟨lang, ⟨c, h⟩⟩
      else .error "the chart is not well-formed"

section Render

variable {lang : String} (c : WFChart (Tape lang))

def transitionJson (t : TId c.n) : Json :=
  Json.mkObj [("source", (c.state t.src).id), ("index", t.pos)]

def microJson (r : MicroRec c.n) : Json :=
  Json.mkObj [("event", optJson r.event), ("transitions", .arr (r.transitions.map (transitionJson c)).toArray)]

/-- Active state ids in document order, without the root. -/
def configIds (cfg : SSet c.n) : List String :=
  ((List.finRange c.n).filter fun i => i != c.root && cfg.mem i).map fun i => (c.state i).id

def optValueJson : Option TVal → Json
  | some v => valueJson v
  | none => .null

/-- The SCXML Event I/O Processor's type URI. -/
def scxmlProcessor : String := "http://www.w3.org/TR/scxml/#SCXMLEventProcessor"

/-- An effect in vertep's form; a sent event is built as the SCXML I/O processor delivers it,
from session `sid`. -/
def effectJson (sid : String) (stateOf : String → Json) : Effect TVal → Json
  | .log label value => Json.mkObj [("Log", Json.mkObj [("label", optJson label), ("value", optValueJson value)])]
  | .send ev target type sendid delay data exposed =>
    let shown := if exposed then some sendid else none
    let origin := some ("#_scxml_" ++ sid)
    let event := eventJson
      { name := ev, type := .external, sendid := shown, origin, origintype := some scxmlProcessor, data }
    Json.mkObj [("Send", Json.mkObj [("sendid", sendid),
      ("event", event.setObjVal! "originverified" false),
      ("target", optJson target),
      ("type_", type.getD scxmlProcessor),
      ("delay_ms", delay)])]
  | .cancel sid => Json.mkObj [("Cancel", Json.mkObj [("sendid", sid)])]
  | .invoke id type src data content auto =>
    Json.mkObj [("Invoke", Json.mkObj [("invokeid", id), ("state", stateOf id),
      ("type_", type.getD "http://www.w3.org/TR/scxml/"),
      ("src", optJson src), ("content", (content.map valueJson).getD .null),
      ("params", valueJson (data.getD .undefined)),
      ("autoforward", auto)])]
  | .uninvoke id => Json.mkObj [("CancelInvoke", Json.mkObj [("invokeid", id)])]
  | .forward id ev => Json.mkObj [("Forward", Json.mkObj [("invokeid", id),
      ("event", (eventJson ev).setObjVal! "originverified" false)])]

def isDone {n : Nat} (s : Snapshot (Tape lang) n) : Bool :=
  match s.status with
  | .done _ => true
  | _ => false

def doneData {n : Nat} (s : Snapshot (Tape lang) n) : Json :=
  match s.status with
  | .done d => valueJson (d.getD .undefined)
  | _ => .null

/-- The trace of a replayed macrostep; `was` is whether the session had terminated before, and
`cancelled` whether the macrostep cancelled it. -/
def traceJson (index : Nat) (input : Json) (was : Bool) (r : Replayed lang c.n)
    (cancelled : Bool := false) : Json :=
  let terminated := isDone r.snap && !was
  let stateOf (id : String) : Json :=
    match r.snap.invocations.find? (·.invokeid == id) with
    | some inv => (c.state inv.state).id
    | none => .null
  let effects := r.effects.map (effectJson r.snap.sessionid stateOf) ++
    (if terminated then [Json.mkObj [("SessionDone", Json.mkObj [("data", doneData r.snap), ("cancelled", cancelled)])]]
     else [])
  Json.mkObj [("index", index), ("input", input),
    ("microsteps", .arr (r.micro.map (microJson c)).toArray),
    ("configuration", .arr ((if isDone r.snap then [] else configIds c r.snap.config).map Json.str).toArray),
    ("effects", .arr effects.toArray), ("terminated", terminated)]

end Render

def replayErrorMsg : ReplayError → String
  | .fault (.mismatch p e g) => s!"tape mismatch at entry {p}: recorded {repr e}, requested {repr g}"
  | .fault (.exhausted p g) => s!"tape exhausted at entry {p}: requested {repr g}"
  | .fault (.badAnswer p r a) => s!"bad answer at entry {p} to {repr r}: {repr a}"
  | .unread p r => s!"entry {p} not requested: {repr r}"
  | .outOfFuel => "microstep budget exceeded"

/-- The fuel a budgeted replay runs with: every iteration but an invocation round is charged,
and an invocation round that loops is followed by a charged one. -/
def fuelFor (budget : Nat) : Nat := 2 * budget + 2

/-- A replayed macrostep's line: its trace, or `{"budgetExceeded": B, "trace": …}` when it ran
out of the microstep budget `B` (vertep's `BudgetExceeded { partial }`). -/
def lineJson (budget : Nat) (trace : Json) : Bool → Json
  | false => trace
  | true => Json.mkObj [("budgetExceeded", budget), ("trace", trace)]

/-- Replay every record of a run; one trace or error per record. Each macrostep runs under the
microstep budget of the run's start options, or `budget` when they give none; a `Cancel` input
cancels the session. -/
-- @tg: implements:: [[openspec:conformance#Oracle Budget And Cancel]]
def replayRecords (budget : Nat) (v : Variant) (L : Loaded) (recs : List Record) : List Json :=
  go budget 0 none recs
where
  go (B i : Nat) (s : Option (Snapshot (Tape L.lang) L.chart.n)) : List Record → List Json
    | [] => []
    | r :: rest =>
      let fail (m : String) := Json.mkObj [("error", m)] :: go B (i + 1) s rest
      match translate r.tape with
      | .error m => fail m
      | .ok t =>
        match r.input with
        | .start sid b =>
          let B := b.getD budget
          match replayStartB (fuelFor B) B v L.chart sid t with
          | .error e => Json.mkObj [("error", replayErrorMsg e)] :: go B (i + 1) s rest
          | .ok (out, ex) =>
            lineJson B (traceJson L.chart i (Json.mkObj [("Start", Json.mkObj [("sessionid", sid)])]) false out) ex ::
              go B (i + 1) (some out.snap) rest
        | .event e raw =>
          match s with
          | none => fail "a step before the session started"
          | some s₀ =>
            match replayStepB (fuelFor B) B v L.chart s₀ e t with
            | .error err => fail (replayErrorMsg err)
            | .ok (out, ex) =>
              lineJson B (traceJson L.chart i (Json.mkObj [("Event", raw)]) (isDone s₀) out) ex ::
                go B (i + 1) (some out.snap) rest
        | .cancel =>
          match s with
          | none => fail "a cancel before the session started"
          | some s₀ =>
            match replayCancel L.chart s₀ t with
            | .error err => fail (replayErrorMsg err)
            | .ok out =>
              traceJson L.chart i (Json.str "Cancel") (isDone s₀) out (cancelled := true) ::
                go B (i + 1) (some out.snap) rest

/-- The first record whose trace differs from the recorded one, with both traces. -/
def firstDifference (recs : List Record) (traces : List Json) : Option (Nat × Json × Json) :=
  go 0 recs traces
where
  go (i : Nat) : List Record → List Json → Option (Nat × Json × Json)
    | r :: rs, t :: ts =>
      if jsonEq (r.trace.compress.length + t.compress.length + 1) t r.trace then go (i + 1) rs ts
      else some (i, t, r.trace)
    | _, _ => none

/-- The oracle: import the chart, then replay the records. -/
-- @tg: implements:: [[openspec:conformance#Differential Oracle]]
def oracle (budget : Nat) (v : Variant) (chart : String) (recs : List Record) :
    Except String (List Json) :=
  match loadTapeChart chart with
  | .error m => .error m
  | .ok L => .ok (replayRecords budget v L recs)

end Harel.Conformance
