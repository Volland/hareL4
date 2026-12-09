import Harel.Core.Datamodel

/-!
# The Null datamodel

SCXML's `null` datamodel: no store and no data; its only condition is `In(stateId)`, which the
core answers. A chart over it runs with no input other than events.
-/

namespace Harel.Core

/-- Conditions of the Null datamodel: `In(stateId)`. -/
inductive NullExpr where
  | inState (id : String)
deriving DecidableEq, Repr, Inhabited

/-- The Null datamodel has no locations. -/
inductive NullLoc where
deriving DecidableEq, Repr

/-- SCXML's `null` datamodel. -/
-- @tg: implements:: [[openspec:datamodel#Null Datamodel]]
def Null : Datamodel where
  Expr := NullExpr
  Loc := NullLoc
  Val := Unit
  Store := Unit
  init := ()
  evalCond s ctx e := match e with | .inState id => (.ok (ctx.inState id), s)
  evalExpr s _ _ := (.error { message := "the null datamodel has no expressions" }, s)
  read _ _ l := nomatch l
  assign _ _ l _ := nomatch l
  bindLoc _ l _ := nomatch l
  declare s _ _ := (.error { message := "the null datamodel has no data" }, s)
  bindEvent s _ := s
  items _ := .error { message := "the null datamodel has no arrays" }
  evalContent s _ := (.ok (), s)
  ofString _ := ()
  ofNat _ := ()
  toStr _ := none
  locName l := nomatch l
  record _ := ()

/-- Null conditions are read-only. -/
theorem Null.readOnlyCond : Null.ReadOnlyCond := by
  intro s ctx e
  cases e; rfl

/-- Read `In('id')` from the characters after `In('`. -/
def parseInState (t : String) : List Char → Except String NullExpr
  | 'I' :: 'n' :: '(' :: '\'' :: rest =>
    if 2 ≤ rest.length ∧ rest.drop (rest.length - 2) = ['\'', ')'] then
      .ok (.inState (String.ofList (rest.take (rest.length - 2))))
    else .error s!"not a null-datamodel condition: {t}"
  | _ => .error s!"not a null-datamodel condition: {t}"

/-- The Null codec: `In('id')`. -/
instance : DmCodec Null where
  name := "null"
  printExpr e := match e with | .inState id => "In('" ++ id ++ "')"
  parseExpr t := parseInState t t.toList
  printLoc l := nomatch l
  parseLoc t := .error s!"the null datamodel has no locations: {t}"

/-- The Null codec reads back what it prints. -/
instance : LawfulDmCodec Null where
  parse_printExpr e := by
    cases e with
    | inState id =>
      show parseInState _ ("In('" ++ id ++ "')").toList = _
      have h : ("In('" ++ id ++ "')").toList = 'I' :: 'n' :: '(' :: '\'' :: (id.toList ++ ['\'', ')']) := by
        simp [String.toList_append]
      rw [h]
      simp [parseInState, List.drop_left', List.take_left']
      rfl
  parse_printLoc l := nomatch l

end Harel.Core
