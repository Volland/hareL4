import Lean.Data.Json
import Harel.Tape

/-!
# vertep oracle records

vertep's conformance host records each root-session macrostep of its Rust core as one JSON line
`{"input": ..., "tape": [...], "trace": ...}` (vertep `crates/vertep-core/src/tape.rs`). Enums
use serde's external tagging: a unit variant is a string (`"Unit"`), any other an object with
one key (`{"Bool": true}`). This module reads those lines and translates vertep's datamodel
requests into the Tape datamodel's.

Recursion over JSON values takes fuel (the line's length bounds their depth), so every function
here is total and structural.
-/

namespace Harel.Conformance

open Lean Harel.Core Harel.Tape

/-- The variant name and payload of an externally tagged enum value. -/
def tagged (j : Json) : Except String (String × Json) :=
  match j with
  | .str s => .ok (s, .null)
  | .obj m =>
    match m.toList with
    | [(k, v)] => .ok (k, v)
    | _ => .error s!"expected a tagged value: {j.compress}"
  | _ => .error s!"expected a tagged value: {j.compress}"

/-- An optional string field (`null` or missing is `none`). -/
def optStr (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjValD k with
  | .null => .ok none
  | v => some <$> v.getStr?

/-- A decimal without trailing zeros, so that numbers compare by value (`0.0` is `0`). -/
def numOf (m : Int) : Nat → TVal
  | 0 => .num m 0
  | e + 1 => if m % 10 == 0 then numOf (m / 10) e else .num m (e + 1)

/-- A vertep `Value` as a Tape value. -/
def valueOf : Nat → Json → Except String TVal
  | 0, _ => .error "value nested too deeply"
  | f + 1, j => do
    let (tag, p) ← tagged j
    match tag with
    | "Undefined" => return .undefined
    | "Null" => return .null
    | "Bool" => return .bool (← p.getBool?)
    | "Number" => let n ← p.getNum?; return numOf n.mantissa n.exponent
    | "String" => return .str (← p.getStr?)
    | "Array" => return .arr (← (← p.getArr?).toList.mapM (valueOf f))
    | "Object" =>
      let kvs ← (← p.getArr?).toList.mapM fun kv => do
        let a ← kv.getArr?
        match a.toList with
        | [k, v] => return (← k.getStr?, ← valueOf f v)
        | _ => throw s!"expected a [key, value] pair: {kv.compress}"
      return .obj kvs
    | t => throw s!"unknown value variant {t}"

mutual
/-- A Tape value in vertep's encoding. A symbolic value has none; it is written `{"Symbolic": e}`,
which no recorded trace contains. -/
def valueJson : TVal → Json
  | .undefined => "Undefined"
  | .null => "Null"
  | .bool b => Json.mkObj [("Bool", b)]
  | .num m e => Json.mkObj [("Number", .num ⟨m, e⟩)]
  | .str s => Json.mkObj [("String", s)]
  | .arr vs => Json.mkObj [("Array", .arr (valuesJson vs).toArray)]
  | .obj kvs => Json.mkObj [("Object", .arr (fieldsJson kvs).toArray)]
  | .sym e => Json.mkObj [("Symbolic", e)]
def valuesJson : List TVal → List Json
  | [] => []
  | v :: vs => valueJson v :: valuesJson vs
def fieldsJson : List (String × TVal) → List Json
  | [] => []
  | (k, v) :: kvs => .arr #[k, valueJson v] :: fieldsJson kvs
end

/-- Event data: vertep writes "no data" as `Undefined`. -/
def dataOf (f : Nat) (j : Json) : Except String (Option TVal) := do
  match ← valueOf f j with
  | .undefined => return none
  | v => return some v

def eventTypeOf : String → Except String EventType
  | "Platform" => .ok .platform
  | "Internal" => .ok .internal
  | "External" => .ok .external
  | t => .error s!"unknown event type {t}"

def eventTypeName : EventType → String
  | .platform => "Platform"
  | .internal => "Internal"
  | .external => "External"

/-- A vertep `Event`. -/
def eventOf (f : Nat) (j : Json) : Except String (Event TVal) := do
  return { name := ← (j.getObjValD "name").getStr?
           type := ← eventTypeOf (← (j.getObjValD "type_").getStr?)
           sendid := ← optStr j "sendid"
           origin := ← optStr j "origin"
           origintype := ← optStr j "origintype"
           invokeid := ← optStr j "invokeid"
           data := ← dataOf f (j.getObjValD "data") }

def optJson : Option String → Json
  | some s => s
  | none => .null

/-- An event in vertep's encoding. -/
def eventJson (e : Event TVal) : Json :=
  Json.mkObj [("name", e.name), ("type_", eventTypeName e.type), ("sendid", optJson e.sendid),
    ("origin", optJson e.origin), ("origintype", optJson e.origintype),
    ("invokeid", optJson e.invokeid), ("data", valueJson (e.data.getD .undefined))]

/-- vertep's datamodel requests (`tape.rs` `Request`). -/
inductive VReq where
  | initSession
  | setEnvironment
  | declare (id : String)
  | setEvent (e : Event TVal)
  | evalCond (expr : String)
  | evalValue (expr : String)
  | evalContent (content : String)
  | assignExpr (loc expr : String)
  | assignValue (loc : String) (v : TVal)
  | bindVar (name : String) (v : TVal)
  | isLocation (loc : String)
  | execScript (script : String)
  | foreachItems (array : String)
  | restore
deriving Repr

def reqOf (f : Nat) (j : Json) : Except String VReq := do
  let (tag, p) ← tagged j
  let s (k : String) : Except String String := (p.getObjValD k).getStr?
  match tag with
  | "InitSession" => return .initSession
  | "SetEnvironment" => return .setEnvironment
  | "Declare" => return .declare (← s "id")
  | "SetEvent" => return .setEvent (← eventOf f p)
  | "EvalCond" => return .evalCond (← s "expr")
  | "EvalValue" => return .evalValue (← s "expr")
  | "EvalContent" => return .evalContent (← s "content")
  | "AssignExpr" => return .assignExpr (← s "location") (← s "expr")
  | "AssignValue" => return .assignValue (← s "location") (← valueOf f (p.getObjValD "value"))
  | "BindVar" => return .bindVar (← s "name") (← valueOf f (p.getObjValD "value"))
  | "IsLocation" => return .isLocation (← s "location")
  | "ExecScript" => return .execScript (← s "script")
  | "ForeachItems" => return .foreachItems (← s "array")
  | "Restore" => return .restore
  | t => throw s!"unknown request {t}"

/-- vertep's answers (`tape.rs` `Answer`); `Values` becomes an array value. -/
def ansOf (f : Nat) (j : Json) : Except String Ans := do
  let (tag, p) ← tagged j
  match tag with
  | "Unit" => return .unit
  | "Bool" => return .bool (← p.getBool?)
  | "Value" => return .value (← valueOf f p)
  | "Values" => return .value (.arr (← (← p.getArr?).toList.mapM (valueOf f)))
  | "Error" => return .error (← (p.getObjValD "message").getStr?)
  | t => throw s!"unknown answer {t}"

/-- Translate vertep's request stream into Tape entries, in the order hareL4 makes requests:
- `InitSession` and `SetEnvironment` belong to the session host and are dropped;
- `EvalCond` of exactly `In('id')` is dropped: the core answers `In` from the configuration;
- `AssignExpr l e` is an expression read whose value is `sym e`, then an assignment of `sym e`
  (an error answer belongs to the assignment);
- `Declare id` declares `id` unbound; `EvalValue e` answered `x` followed by `AssignValue l x`
  (the value just computed) sets an initial value: the expression, then the declaration of `l`
  with it (`<data>` items are all declared before any initial value is set);
- `ForeachItems a` is an expression read whose value is the array of items;
- `ExecScript s` is the evaluation of `s` as an expression, as hareL4 runs `<script>`;
- `IsLocation` and `Restore` have no Tape counterpart. -/
def translate : List (VReq × Ans) → Except String (List Entry)
  | [] => .ok []
  | (.initSession, _) :: rest => translate rest
  | (.setEnvironment, _) :: rest => translate rest
  | (.setEvent e, a) :: rest => (⟨.event e, a⟩ :: ·) <$> translate rest
  | (.evalCond e, a) :: rest =>
    if (inStateId e).isSome then translate rest else (⟨.cond e, a⟩ :: ·) <$> translate rest
  | (.evalValue e, .value x) :: (.assignValue l v, c) :: rest =>
    if v == x then ([⟨.expr e, .value x⟩, ⟨.declare l (some v), c⟩] ++ ·) <$> translate rest
    else ([⟨.expr e, .value x⟩, ⟨.assign l v, c⟩] ++ ·) <$> translate rest
  | (.evalContent t, .value x) :: (.assignValue l v, c) :: rest =>
    if v == x then ([⟨.content t, .value x⟩, ⟨.declare l (some v), c⟩] ++ ·) <$> translate rest
    else ([⟨.content t, .value x⟩, ⟨.assign l v, c⟩] ++ ·) <$> translate rest
  | (.evalValue e, a) :: rest => (⟨.expr e, a⟩ :: ·) <$> translate rest
  | (.declare id, a) :: rest => (⟨.declare id none, a⟩ :: ·) <$> translate rest
  | (.assignExpr l e, a) :: rest =>
    ([⟨.expr e, .value (.sym e)⟩, ⟨.assign l (.sym e), a⟩] ++ ·) <$> translate rest
  | (.assignValue l v, a) :: rest => (⟨.assign l v, a⟩ :: ·) <$> translate rest
  | (.bindVar n v, a) :: rest => (⟨.bindLoc n v, a⟩ :: ·) <$> translate rest
  | (.foreachItems arr, a) :: rest => (⟨.expr arr, a⟩ :: ·) <$> translate rest
  | (.evalContent t, a) :: rest => (⟨.content t, a⟩ :: ·) <$> translate rest
  | (.execScript t, .unit) :: rest => (⟨.expr t, .value .undefined⟩ :: ·) <$> translate rest
  | (.execScript t, a) :: rest => (⟨.expr t, a⟩ :: ·) <$> translate rest
  | (r, _) :: _ => .error s!"no Tape counterpart for {repr r}"

/-- A record's input. -/
inductive Input where
  /-- Start the session `sessionid`, with the microstep budget of its options when given. -/
  | start (sessionid : String) (budget : Option Nat := none)
  /-- Deliver an external event; `raw` is its JSON as recorded. -/
  | event (e : Event TVal) (raw : Json)
  /-- Cancel the session. -/
  | cancel

/-- One recorded macrostep. -/
structure Record where
  input : Input
  tape : List (VReq × Ans)
  trace : Json

def inputOf (f : Nat) (j : Json) : Except String Input := do
  let (tag, p) ← tagged j
  match tag with
  | "Start" =>
    let budget := ((p.getObjValD "options").getObjValD "microstep_budget").getNat?.toOption
    return .start (← ((p.getObjValD "info").getObjValD "sessionid").getStr?) budget
  | "Step" =>
    let (k, ev) ← tagged (p.getObjValD "kind")
    match k with
    | "Event" => return .event (← eventOf f ev) ev
    | "Cancel" => return .cancel
    | t => throw s!"unknown step kind {t}"
  | t => throw s!"unknown input {t}"

/-- Read one JSONL line. -/
def recordOf (line : String) : Except String Record := do
  let j ← Json.parse line
  let f := line.length + 1
  let tape ← (← (j.getObjValD "tape").getArr?).toList.mapM fun e => do
    return (← reqOf f (e.getObjValD "request"), ← ansOf f (e.getObjValD "answer"))
  return { input := ← inputOf f (j.getObjValD "input"), tape, trace := j.getObjValD "trace" }

/-- JSON equality with numbers compared by value and object keys in any order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | f + 1, a, b =>
    match a, b with
    | .null, .null => true
    | .bool x, .bool y => x == y
    | .num x, .num y => x.normalize == y.normalize
    | .str x, .str y => x == y
    | .arr xs, .arr ys => xs.size == ys.size && (xs.toList.zip ys.toList).all fun (x, y) => jsonEq f x y
    | .obj xs, .obj ys =>
      let xl := xs.toList
      let yl := ys.toList
      xl.length == yl.length && (xl.zip yl).all fun ((k, x), (l, y)) => k == l && jsonEq f x y
    | _, _ => false

end Harel.Conformance
