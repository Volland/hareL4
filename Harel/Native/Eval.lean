import Harel.Core.Datamodel
import Harel.Native.Syntax

/-!
# The Native datamodel

The store holds the declared data items (an unbound item holds `null`), `_event`, `_sessionid` and
`_name`; `_ioprocessors` is derived from the session id. The evaluator is total: every failure
(an undeclared name, a type mismatch, a field of a non-record, a malformed expression) is a
`DmError`, which the core turns into `error.execution`.

An expression keeps its source text together with the result of parsing it, so the codec prints
the source and reads it back unchanged (`LawfulDmCodec`), and an expression that does not parse
fails when it is evaluated, as W3C SCXML requires of an illegal expression.
-/

namespace Harel.Native

open Harel.Core

/-- The SCXML event I/O processor's type URI. -/
def scxmlProcessor : String := "http://www.w3.org/TR/scxml/#SCXMLEventProcessor"

/-- The Native store. -/
structure Store where
  data : List (String × Value) := []
  event : Value := .null
  sessionid : String := ""
  name : Value := .null
  /-- The values an `<invoke>` passed by `namelist` and `<param>`: they override the `<data>`
  items of the same name (W3C SCXML 6.4.4). -/
  -- @tg: implements:: [[openspec:native-datamodel#Invoke Params Override Data]]
  params : List (String × Value) := []
deriving Inhabited

/-- The store of a session with id `sessionid` and chart name `name`. -/
def Store.initFor (sessionid : String) (name : Option String) : Store :=
  { sessionid, name := (name.map Value.str).getD .null }

/-- `_ioprocessors`: the SCXML event I/O processor and its location. -/
def ioprocessors (sid : String) : Value :=
  let loc := Value.record [("location", .str ("#_scxml_" ++ sid))]
  .record [(scxmlProcessor, loc), ("scxml", loc)]

/-- The value of a system variable. -/
def sysVar (s : Store) : String → Option Value
  | "_event" => some s.event
  | "_sessionid" => some (.str s.sessionid)
  | "_name" => some s.name
  | "_ioprocessors" => some (ioprocessors s.sessionid)
  | _ => none

/-- Field `f` of a value: a record's field, `null` when it has none. -/
def getField (f : String) : Value → Except String Value
  | .record fs => .ok ((lookupField f fs).getD .null)
  | v => .error s!"cannot read field '{f}' of {v}"

/-- `v[i]`: a list position or a record key; `null` when absent. -/
def getIndex : Value → Value → Except String Value
  | .list vs, .int i => .ok (if i < 0 then .null else vs.getD i.toNat .null)
  | .record fs, .str k => .ok ((lookupField k fs).getD .null)
  | v, i => .error s!"cannot index {v} by {i}"

/-- The built-in functions. -/
def callFn (ctx : Ctx) : String → List Value → Except String Value
  | "In", [.str id] => .ok (.bool (ctx.inState id))
  | "len", [.list vs] => .ok (.int vs.length)
  | "len", [.str s] => .ok (.int s.length)
  | "concat", [.list a, .list b] => .ok (.list (a ++ b))
  | "startsWith", [.str a, .str b] => .ok (.bool (a.startsWith b))
  | f, _ => .error s!"no function '{f}' for these arguments"

def unop : String → Value → Except String Value
  | "!", .bool b => .ok (.bool !b)
  | "-", .int i => .ok (.int (-i))
  | op, v => .error s!"'{op}' does not apply to {v}"

def binop : String → Value → Value → Except String Value
  | "+", .int a, .int b => .ok (.int (a + b))
  | "+", .str a, .str b => .ok (.str (a ++ b))
  | "-", .int a, .int b => .ok (.int (a - b))
  | "*", .int a, .int b => .ok (.int (a * b))
  | "/", .int a, .int b => if b == 0 then .error "division by zero" else .ok (.int (a / b))
  | "%", .int a, .int b => if b == 0 then .error "division by zero" else .ok (.int (a % b))
  | "==", a, b => .ok (.bool (a == b))
  | "!=", a, b => .ok (.bool !(a == b))
  | "<", .int a, .int b => .ok (.bool (decide (a < b)))
  | "<=", .int a, .int b => .ok (.bool (decide (a ≤ b)))
  | ">", .int a, .int b => .ok (.bool (decide (a > b)))
  | ">=", .int a, .int b => .ok (.bool (decide (a ≥ b)))
  | "<", .str a, .str b => .ok (.bool (decide (a < b)))
  | "<=", .str a, .str b => .ok (.bool (decide (a ≤ b)))
  | ">", .str a, .str b => .ok (.bool (decide (a > b)))
  | ">=", .str a, .str b => .ok (.bool (decide (a ≥ b)))
  | "in", .str k, .record fs => .ok (.bool (lookupField k fs).isSome)
  | "in", v, .list vs => .ok (.bool (vs.any (· == v)))
  | op, a, b => .error s!"'{op}' does not apply to {a} and {b}"

mutual
/-- Evaluate an expression. -/
def eval (s : Store) (ctx : Ctx) : Ast → Except String Value
  | .lit v => .ok v
  | .var n =>
    match sysVar s n with
    | some v => .ok v
    | none => match lookupField n s.data with
      | some v => .ok v
      | none => .error s!"'{n}' is not declared"
  | .field e f => do getField f (← eval s ctx e)
  | .index e i => do getIndex (← eval s ctx e) (← eval s ctx i)
  | .call f args => do callFn ctx f (← evalList s ctx args)
  | .list es => .list <$> evalList s ctx es
  | .record fs => .record <$> evalFields s ctx fs
  | .un op e => do unop op (← eval s ctx e)
  | .bin "&&" a b => do
    match ← eval s ctx a with
    | .bool false => .ok (.bool false)
    | .bool true => do
      match ← eval s ctx b with
      | .bool x => .ok (.bool x)
      | v => .error s!"'&&' needs Booleans, not {v}"
    | v => .error s!"'&&' needs Booleans, not {v}"
  | .bin "||" a b => do
    match ← eval s ctx a with
    | .bool true => .ok (.bool true)
    | .bool false => do
      match ← eval s ctx b with
      | .bool x => .ok (.bool x)
      | v => .error s!"'||' needs Booleans, not {v}"
    | v => .error s!"'||' needs Booleans, not {v}"
  | .bin op a b => do binop op (← eval s ctx a) (← eval s ctx b)
/-- Evaluate expressions in order. -/
def evalList (s : Store) (ctx : Ctx) : List Ast → Except String (List Value)
  | [] => .ok []
  | e :: es => do return (← eval s ctx e) :: (← evalList s ctx es)
/-- Evaluate record fields in order. -/
def evalFields (s : Store) (ctx : Ctx) : List (String × Ast) → Except String (List (String × Value))
  | [] => .ok []
  | (k, e) :: fs => do return (k, ← eval s ctx e) :: (← evalFields s ctx fs)
end

/-- Set the part of `v` that `steps` lead to. -/
def setPath (s : Store) (ctx : Ctx) : Value → List Step → Value → Except String Value
  | _, [], w => .ok w
  | .record fs, .field f :: rest, w => do
    let inner ← setPath s ctx ((lookupField f fs).getD .null) rest w
    return .record (setField f inner fs)
  | v, .index i :: rest, w => do
    match v, ← eval s ctx i with
    | .record fs, .str k => do
      let inner ← setPath s ctx ((lookupField k fs).getD .null) rest w
      return .record (setField k inner fs)
    | .list vs, .int n =>
      if 0 ≤ n ∧ n.toNat < vs.length then do
        let inner ← setPath s ctx (vs.getD n.toNat .null) rest w
        return .list (vs.set n.toNat inner)
      else throw s!"index {n} is out of range"
    | v, k => throw s!"cannot assign into {v} at {k}"
  | v, .field f :: _, _ => .error s!"cannot assign field '{f}' of {v}"

/-- Read the value at a path. -/
def readPath (s : Store) (ctx : Ctx) (p : Path) : Except String Value := do
  let v₀ ← eval s ctx (.var p.base)
  p.steps.foldlM (init := v₀) fun v st =>
    match st with
    | .field f => getField f v
    | .index i => do getIndex v (← eval s ctx i)

/-- Assign at a path: the base must be a declared data item (system variables are read-only). -/
def assignPath (s : Store) (ctx : Ctx) (p : Path) (w : Value) : Except String Store := do
  if (sysVar s p.base).isSome then throw s!"'{p.base}' is read-only"
  match lookupField p.base s.data with
  | none => throw s!"'{p.base}' is not declared"
  | some v => return { s with data := setField p.base (← setPath s ctx v p.steps w) s.data }

mutual
/-- Whether an expression is a constant (no names, no calls). -/
def Ast.isConst : Ast → Bool
  | .lit _ => true
  | .list es => Ast.allConst es
  | .record fs => Ast.allConstFields fs
  | .un _ e => e.isConst
  | .bin _ a b => a.isConst && b.isConst
  | _ => false
def Ast.allConst : List Ast → Bool
  | [] => true
  | e :: es => e.isConst && Ast.allConst es
def Ast.allConstFields : List (String × Ast) → Bool
  | [] => true
  | (_, e) :: fs => e.isConst && Ast.allConstFields fs
end

/-- Whitespace runs as single spaces, without leading or trailing whitespace. -/
def normalizeSpace (t : String) : String :=
  let words := (t.toList.splitBy fun a b => a.isWhitespace == b.isWhitespace).filter fun w =>
    !w.all Char.isWhitespace
  " ".intercalate (words.map String.ofList)

/-- The value of inline text: a constant expression's value, otherwise the text with its
whitespace normalised. -/
-- @tg: implements:: [[openspec:native-datamodel#Native Inline Text]]
def contentValue (t : String) : Value :=
  match parseAst t with
  | .ok a => if a.isConst then (eval {} ⟨fun _ => false⟩ a).toOption.getD (.str (normalizeSpace t))
             else .str (normalizeSpace t)
  | .error _ => .str (normalizeSpace t)

/-- `_event.type`. -/
def typeName : EventType → String
  | .platform => "platform"
  | .internal => "internal"
  | .external => "external"

/-- `_event` as a record whose fields are all present. -/
def eventValue (e : Event Value) : Value :=
  let opt (o : Option String) : Value := (o.map Value.str).getD .null
  .record [("name", .str e.name),
    ("type", .str (typeName e.type)),
    ("sendid", opt e.sendid), ("origin", opt e.origin), ("origintype", opt e.origintype),
    ("invokeid", opt e.invokeid), ("data", e.data.getD .null)]

/-- A Native expression: its source text and the result of parsing it. -/
structure Expr where
  src : String
  ast : Except String Ast
  parsed : ast = parseAst src

/-- A Native location: its source text and the result of reading it as a path. -/
structure Loc where
  src : String
  path : Except String Path
  parsed : path = parsePath src

def Expr.ofSrc (t : String) : Expr := ⟨t, parseAst t, rfl⟩
def Loc.ofSrc (t : String) : Loc := ⟨t, parsePath t, rfl⟩

def err (m : String) : DmError := { message := m }

/-- Evaluate an expression in a store, as a datamodel result. -/
def evalE (s : Store) (ctx : Ctx) (e : Expr) : Except DmError Value :=
  match e.ast with
  | .error m => .error (err s!"illegal expression '{e.src}': {m}")
  | .ok a => (eval s ctx a).mapError err

def locPath (l : Loc) : Except DmError Path :=
  l.path.mapError fun m => err s!"illegal location '{l.src}': {m}"

end Harel.Native

namespace Harel.Native

open Harel.Core

/-- The Native datamodel. -/
-- @tg: implements:: [[openspec:native-datamodel#Native Values And Expressions]]
def Native : Datamodel where
  Expr := Expr
  Loc := Loc
  Val := Value
  Store := Store
  init := {}
  evalCond s ctx e := (do
    match ← evalE s ctx e with
    | .bool b => return b
    | v => throw (err s!"condition '{e.src}' is {v}, not a Boolean"), s)
  evalExpr s ctx e := (evalE s ctx e, s)
  read s ctx l := ((do readPath s ctx (← locPath l) |>.mapError err), s)
  assign s ctx l v :=
    match (do (assignPath s ctx (← locPath l) v).mapError err) with
    | .ok s' => (.ok (), s')
    | .error e => (.error e, s)
  bindLoc s l v :=
    let ctx : Ctx := ⟨fun _ => false⟩
    match locPath l with
    | .error e => (.error e, s)
    | .ok p =>
      if (sysVar s p.base).isSome then (.error (err s!"'{p.base}' is read-only"), s)
      else if p.steps.isEmpty then (.ok (), { s with data := setField p.base v s.data })
      else match (assignPath s ctx p v).mapError err with
        | .ok s' => (.ok (), s')
        | .error e => (.error e, s)
  declare s id v := (.ok (), { s with data := setField id ((lookupField id s.params).getD (v.getD .null)) s.data })
  bindEvent s e := { s with event := eventValue e }
  evalContent s t := (.ok (contentValue t), s)
  items v := match v with
    | .list vs => .ok vs
    | v => .error (err s!"{v} is not a list")
  ofString := .str
  ofNat n := .int n
  toStr v := match v with
    | .str s => some s
    | _ => none
  locName l := l.src.trimAscii.toString
  record kvs := .record kvs

/-- Conditions never change the store. -/
theorem readOnlyCond : Native.ReadOnlyCond := fun _ _ _ => rfl

/-- Native expressions and locations are written as their source text. -/
-- @tg: implements:: [[openspec:scxml-format#Datamodel Selection On Import]] {note: "Native"}
-- @tg: implements:: [[openspec:native-datamodel#Native Codec]]
instance : DmCodec Native where
  name := "native"
  printExpr e := e.src
  parseExpr t := .ok (Expr.ofSrc t)
  printLoc l := l.src
  parseLoc t := .ok (Loc.ofSrc t)

instance : LawfulDmCodec Native where
  parse_printExpr e := by
    obtain ⟨src, ast, h⟩ := e
    subst h; rfl
  parse_printLoc l := by
    obtain ⟨src, p, h⟩ := l
    subst h; rfl

end Harel.Native
