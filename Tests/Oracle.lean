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

end OracleTests
