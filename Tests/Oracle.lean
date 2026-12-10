import Harel.Conformance

/-! Tests for `harel-oracle` against vertep's recorded corpus (`conformance` capability, M2).

`Tests/oracle/` holds vertep's differential corpus: each `NAME.jsonl` is vertep's record of its
Rust core running `NAME.scxml` (copied from vertep's `VertepTests/data` and conformance suite). -/

open Lean Harel.Core Harel.Conformance

namespace OracleTests

/-- Replay one corpus entry under `appendixD` and fail unless every macrostep agrees. -/
-- @tg: implements:: [[openspec:conformance#vertep Migration Gate]]
def agrees (name : String) : IO Unit := do
  let chart ← IO.FS.readFile s!"Tests/oracle/{name}.scxml"
  let lines := ((← IO.FS.readFile s!"Tests/oracle/{name}.jsonl").splitOn "\n").filter
    fun (l : String) => l.toList.any fun c => !c.isWhitespace
  let recs ← IO.ofExcept (lines.mapM recordOf)
  let traces ← IO.ofExcept (oracle 10000 .appendixD chart recs)
  if traces.length != recs.length then throw (IO.userError s!"{name}: missing traces")
  if let some (i, h, r) := firstDifference recs traces then
    throw (IO.userError s!"{name}: record {i} differs\nharel: {h.compress}\nrust: {r.compress}")

-- @tg: verifies:: [[openspec:conformance#Differential Oracle#Agreement]]
-- @tg: verifies:: [[openspec:conformance#vertep Migration Gate#Corpus agreement]]
#eval agrees "144-ecmascript-0"
#eval agrees "436-null-0"

/-- A changed recorded trace is reported as the first differing record. -/
def detects : IO Unit := do
  let chart ← IO.FS.readFile "Tests/oracle/144-ecmascript-0.scxml"
  let line ← IO.FS.readFile "Tests/oracle/144-ecmascript-0.jsonl"
  let bad := (line.replace "\"terminated\":true" "\"terminated\":false").trimAscii.toString
  let recs ← IO.ofExcept ([bad].mapM recordOf)
  let traces ← IO.ofExcept (oracle 10000 .appendixD chart recs)
  match firstDifference recs traces with
  | some (0, _, _) => pure ()
  | _ => throw (IO.userError "the changed trace was not reported")

#eval detects

-- vertep's request stream, translated: session requests and `In()` conditions are dropped, an
-- assignment from an expression is an expression read of a symbolic value and its assignment.
#guard match translate [(.initSession, .unit), (.evalCond "In('a')", .bool true),
    (.assignExpr "x" "1 + 1", .unit)] with
  | .ok [⟨.expr "1 + 1", .value (.sym "1 + 1")⟩, ⟨.assign "x" (.sym "1 + 1"), .unit⟩] => true
  | _ => false
#guard match translate [(.declare "d", .unit), (.evalValue "1", .value (.num 1 0)),
    (.assignValue "d" (.num 1 0), .unit), (.assignValue "i" (.str "vt0.send.1"), .unit)] with
  | .ok [⟨.declare "d" none, .unit⟩, ⟨.expr "1", .value (.num 1 0)⟩, ⟨.declare "d" (some (.num 1 0)), .unit⟩,
      ⟨.assign "i" (.str "vt0.send.1"), .unit⟩] => true
  | _ => false
#guard (translate [(.isLocation "x", .bool true)]).toOption.isNone

/-! ## Budget and cancellation -/

/-- A start record's budget comes from its options. -/
def readsBudget : IO Unit := do
  let line := ((← IO.FS.readFile "Tests/oracle/144-ecmascript-0.jsonl").splitOn "\n").head!
  match (← IO.ofExcept (recordOf line)).input with
  | .start "vt0" (some 10000) => pure ()
  | _ => throw (IO.userError "the start record's microstep budget was not read")

#eval readsBudget

def nullDoc (body : String) : String :=
  "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\" datamodel=\"null\">" ++ body ++ "</scxml>"

def goEvent : Event TVal := { name := "go", type := .external }

/-- The oracle's lines for a run of hand-made records (traces are not compared). -/
def linesOf (chart : String) (inputs : List (Input × List (VReq × Harel.Tape.Ans))) : IO (List Json) :=
  IO.ofExcept (oracle 10000 .appendixD chart (inputs.map fun (i, t) => { input := i, tape := t, trace := .null }))

-- `go` and four eventless microsteps use the budget of 5 the start record gives; the sixth charge
-- would exceed it, so the line carries the budget and the partial trace.
-- @tg: verifies:: [[openspec:conformance#Oracle Budget And Cancel#Budget exhausted]]
def budgetLine : IO Unit := do
  let chart := nullDoc ("<state id=\"s0\"><transition event=\"go\" target=\"a\"/></state>" ++
    "<state id=\"a\"><transition target=\"b\"/></state><state id=\"b\"><transition target=\"a\"/></state>")
  let ls ← linesOf chart [(.start "vt0" (some 5), []), (.event goEvent .null, [(.setEvent goEvent, .unit)])]
  match ls with
  | [start, step] =>
    unless (start.getObjVal? "budgetExceeded").toOption.isNone do throw (IO.userError "start exhausted")
    unless (step.getObjValAs? Nat "budgetExceeded").toOption == some 5 do throw (IO.userError s!"no budgetExceeded: {step.compress}")
    let t := step.getObjValD "trace"
    unless (t.getObjValD "microsteps").getArr?.toOption.map (·.size) == some 5 do
      throw (IO.userError s!"partial trace: {t.compress}")
    unless (t.getObjValD "configuration").compress == "[\"a\"]" do throw (IO.userError s!"configuration: {t.compress}")
  | _ => throw (IO.userError s!"lines: {ls.map (·.compress)}")

#eval budgetLine

-- A cancel exits the configuration (its `onexit` logs) and reports the session done, cancelled.
-- @tg: verifies:: [[openspec:conformance#Oracle Budget And Cancel#Cancelled session]]
def cancelLine : IO Unit := do
  let chart := nullDoc "<state id=\"s\"><onexit><log label=\"bye\"/></onexit></state>"
  let ls ← linesOf chart [(.start "vt0", []), (.cancel, [])]
  match ls with
  | [_, t] =>
    let expected := "[{\"Log\":{\"label\":\"bye\",\"value\":null}}," ++
      "{\"SessionDone\":{\"cancelled\":true,\"data\":\"Undefined\"}}]"
    unless (t.getObjValD "effects").compress == expected do throw (IO.userError s!"effects: {t.compress}")
    unless (t.getObjValAs? Bool "terminated").toOption == some true do throw (IO.userError "not terminated")
    unless (t.getObjValD "configuration").compress == "[]" do throw (IO.userError "configuration")
    unless (t.getObjValD "input").compress == "\"Cancel\"" do throw (IO.userError "input")
  | _ => throw (IO.userError s!"lines: {ls.map (·.compress)}")

#eval cancelLine

end OracleTests
