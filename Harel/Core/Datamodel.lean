/-!
# The datamodel interface

Charts are generic over a `Datamodel`: the types of expressions, locations, values and stores,
and pure, total, `Store`-threading operations that return `Except DmError`. The core turns a
`DmError` into an `error.execution` event, and answers `In(stateId)` itself through `Ctx`.
-/

namespace Harel.Core

/-- A runtime error of a datamodel operation; the core turns it into `error.execution`. -/
structure DmError where
  message : String
deriving DecidableEq, Repr, Inhabited

/-- SCXML event types (`_event.type`). -/
inductive EventType where
  | platform
  | internal
  | external
deriving DecidableEq, Repr, Inhabited

/-- An SCXML event (`_event`), with its data as a datamodel value. -/
structure Event (V : Type) where
  name : String
  type : EventType := .internal
  sendid : Option String := none
  origin : Option String := none
  origintype : Option String := none
  invokeid : Option String := none
  data : Option V := none
deriving DecidableEq, Repr, Inhabited

/-- What the core tells the datamodel while it evaluates: `In(stateId)` is answered by the core
from the current configuration, never by the datamodel. -/
structure Ctx where
  inState : String → Bool

/-- A datamodel: the types an SCXML chart's expressions are written in, and the pure, total,
`Store`-threading operations the core calls. -/
-- @tg: implements:: [[openspec:datamodel#Datamodel Interface]] {confidence: partial}
structure Datamodel where
  /-- Expressions and conditions. -/
  Expr : Type
  /-- Locations (`<assign location>`, `<foreach item>`, `idlocation`, `namelist`). -/
  Loc : Type
  /-- Runtime values. -/
  Val : Type
  /-- The datamodel's state. -/
  Store : Type
  /-- The store before any `<data>` is declared. -/
  init : Store
  /-- Evaluate a condition (`cond`). -/
  evalCond : Store → Ctx → Expr → Except DmError (Bool × Store)
  /-- Evaluate an expression. -/
  evalExpr : Store → Ctx → Expr → Except DmError (Val × Store)
  /-- Read a location. -/
  read : Store → Ctx → Loc → Except DmError (Val × Store)
  /-- Assign a value to a location; an undeclared location is an error. -/
  assign : Store → Ctx → Loc → Val → Except DmError (Unit × Store)
  /-- Bind a `<foreach>` item or index location, declaring it if it does not exist. -/
  bindLoc : Store → Loc → Val → Except DmError (Unit × Store)
  /-- Declare a `<data>` item with an optional initial value. -/
  declare : Store → String → Option Val → Except DmError (Unit × Store)
  /-- Bind `_event`. -/
  bindEvent : Store → Event Val → Store
  /-- The items a `<foreach array>` value iterates over. -/
  items : Val → Except DmError (List Val)
  /-- A string as a value (inline `<content>`, generated ids, `_sessionid`). -/
  ofString : String → Val
  /-- A natural number as a value (`<foreach index>`). -/
  ofNat : Nat → Val
  /-- A value as a string, when it is one (`eventexpr`, `targetexpr`, `delayexpr`). -/
  toStr : Val → Option String
  /-- The name a location contributes to a `namelist` payload. -/
  locName : Loc → String
  /-- Name-value pairs as one value (`<send>` and `<donedata>` payloads). -/
  record : List (String × Val) → Val

/-- Conditions never change the store: the law of datamodels with pure guards (Null, Native),
which `enabledEvents` relies on. -/
def Datamodel.ReadOnlyCond (D : Datamodel) : Prop :=
  ∀ (s : D.Store) (ctx : Ctx) (e : D.Expr) (b : Bool) (s' : D.Store),
    D.evalCond s ctx e = .ok (b, s') → s' = s

/-- The text codec of a datamodel: how its expressions and locations are written in SCXML. -/
class DmCodec (D : Datamodel) where
  /-- The value of SCXML's `datamodel` attribute. -/
  name : String
  printExpr : D.Expr → String
  parseExpr : String → Except String D.Expr
  printLoc : D.Loc → String
  parseLoc : String → Except String D.Loc

/-- A codec whose parser inverts its printer. -/
class LawfulDmCodec (D : Datamodel) [DmCodec D] : Prop where
  parse_printExpr : ∀ e : D.Expr, DmCodec.parseExpr (D := D) (DmCodec.printExpr e) = Except.ok e
  parse_printLoc : ∀ l : D.Loc, DmCodec.parseLoc (D := D) (DmCodec.printLoc l) = Except.ok l

end Harel.Core
