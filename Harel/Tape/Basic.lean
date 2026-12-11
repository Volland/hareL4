import Harel.Core

/-!
# The Tape datamodel

A datamodel whose answers come from a recorded tape. Expressions and locations are kept as their
source strings, so a chart in any SCXML datamodel language imports into `Tape lang`. Every
datamodel operation names a request (`Req`); the tape holds the expected request with its
answer. A matching entry is consumed; a missing or different one latches a `Fault` in the store
and the operation fails. Replay (`Harel.Tape.Replay`) surfaces a latched fault as an error, so a
tape mismatch is never mistaken for SCXML's `error.execution`.

`In('id')` conditions are answered by the core from the configuration and take no tape entry.

A value read from the tape is a JSON-like `TVal`. `sym e` stands for the value of expression `e`
when the recording names the expression but not its value, as an assignment from an expression
does: the assignment's request then carries `sym e`.
-/

namespace Harel.Tape

open Harel.Core

/-- Datamodel values on a tape. Numbers are exact decimals `mantissa × 10^-exponent`. -/
inductive TVal where
  | undefined
  | null
  | bool (b : Bool)
  | num (mantissa : Int) (exponent : Nat)
  | str (s : String)
  | arr (vs : List TVal)
  | obj (kvs : List (String × TVal))
  | sym (expr : String)
deriving BEq, Repr, Inhabited

deriving instance BEq for Harel.Core.EventType
deriving instance BEq for Harel.Core.Event

/-- A datamodel operation, as the tape records it. -/
inductive Req where
  | cond (expr : String)
  | expr (expr : String)
  | read (loc : String)
  | assign (loc : String) (v : TVal)
  | bindLoc (loc : String) (v : TVal)
  | declare (id : String) (v : Option TVal)
  | event (e : Event TVal)
  | content (text : String)
deriving BEq, Repr

/-- The recorded answer to a request. -/
inductive Ans where
  | unit
  | bool (b : Bool)
  | value (v : TVal)
  | error (message : String)
deriving BEq, Repr

/-- One tape entry: the request the step is expected to make, and its answer. -/
structure Entry where
  req : Req
  ans : Ans
deriving BEq, Repr

/-- Why replay stopped trusting the tape. Positions count the entries consumed before. -/
inductive Fault where
  /-- The step requested `got` where the tape holds `expected`. -/
  | mismatch (pos : Nat) (expected got : Req)
  /-- The step requested `got` after the last entry. -/
  | exhausted (pos : Nat) (got : Req)
  /-- The answer does not fit the request. -/
  | badAnswer (pos : Nat) (req : Req) (ans : Ans)
deriving BEq, Repr

/-- The Tape datamodel's store: the entries left, how many were consumed, and a latched fault. -/
structure Store where
  tape : List Entry
  pos : Nat := 0
  fault : Option Fault := none
deriving BEq, Repr

namespace Store

/-- Latch a fault, unless one is latched already. -/
def latch (s : Store) (f : Fault) : Store :=
  { s with fault := s.fault <|> some f }

end Store

/-- Whether entry request `e` answers request `r`: they are equal; or `r` reads a location and `e`
evaluates the same text as an expression (engines that read locations by evaluating them); or `r`
assigns a value and `e` initialises the same location with it (engines that record `<data>`
initialisation and assignment alike). -/
def Req.answers (e r : Req) : Bool :=
  e == r || match e, r with
    | .expr x, .read y => x == y
    | .declare x (some v), .assign y w => x == y && v == w
    | _, _ => false

/-- Run request `r` against the tape and read its answer with `f`. A matching entry is consumed;
an `error` answer is an SCXML runtime error. A missing or different entry, or an answer that
does not fit, latches a fault; after a fault no entry is consumed. -/
def op {α : Type} (s : Store) (r : Req) (f : Ans → Option α) : Except DmError α × Store :=
  match s.fault with
  | some _ => (.error { message := "tape fault" }, s)
  | none =>
    match s.tape with
    | [] => (.error { message := "tape exhausted" }, s.latch (.exhausted s.pos r))
    | e :: rest =>
      if e.req.answers r then
        let s' := { s with tape := rest, pos := s.pos + 1 }
        match e.ans with
        | .error m => (.error { message := m }, s')
        | a => match f a with
          | some x => (.ok x, s')
          | none => (.error { message := "bad tape answer" }, s'.latch (.badAnswer s.pos r a))
      else (.error { message := "tape mismatch" }, s.latch (.mismatch s.pos e.req r))

def unitAns : Ans → Option Unit
  | .unit => some ()
  | _ => none

def boolAns : Ans → Option Bool
  | .bool b => some b
  | _ => none

def valAns : Ans → Option TVal
  | .value v => some v
  | _ => none

/-- `In('id')` read from a condition, when the condition is exactly that call. -/
def inStateId (e : String) : Option String :=
  match parseInState e e.toList with
  | .ok (.inState id) => if id.toList.contains '\'' then none else some id
  | .error _ => none

end Harel.Tape

namespace Harel.Tape

open Harel.Core

/-- The Tape datamodel. -/
-- @tg: implements:: [[openspec:datamodel#Tape Datamodel]]
def TapeDm : Datamodel where
  Expr := String
  Loc := String
  Val := TVal
  Store := Store
  init := { tape := [] }
  evalCond s ctx e :=
    match inStateId e with
    | some id => (.ok (ctx.inState id), s)
    | none => op s (.cond e) boolAns
  evalExpr s _ e := op s (.expr e) valAns
  read s _ l := op s (.read l) valAns
  assign s _ l v := op s (.assign l v) unitAns
  bindLoc s l v := op s (.bindLoc l v) unitAns
  declare s id v := op s (.declare id v) unitAns
  -- @tg: implements:: [[openspec:datamodel#Tape Event Data]]
  bindEvent s ev :=
    -- vertep writes "no data" as `Undefined`, so an `undefined` value and no data are one request
    (op s (.event { ev with data := ev.data.filter (· != .undefined) }) unitAns).2
  items v := match v with
    | .arr vs => .ok vs
    | _ => .error { message := "not an array" }
  evalContent s t := op s (.content t) valAns
  ofString := .str
  ofNat k := .num k 0
  toStr v := match v with
    | .str s => some s
    | _ => none
  locName l := l
  record kvs := .obj kvs

/-- The Tape datamodel for charts written in datamodel language `lang` (`ecmascript`, `null`, ...):
the language is only the name its codec reads and writes. -/
def Tape (_lang : String) : Datamodel := TapeDm

/-- Expressions and locations are their source strings. -/
-- @tg: implements:: [[openspec:scxml-format#Datamodel Selection On Import]] {note: "Tape"}
instance (lang : String) : DmCodec (Tape lang) where
  name := lang
  printExpr e := e
  parseExpr t := .ok t
  printLoc l := l
  parseLoc t := .ok t

instance (lang : String) : LawfulDmCodec (Tape lang) where
  parse_printExpr _ := rfl
  parse_printLoc _ := rfl

end Harel.Tape
