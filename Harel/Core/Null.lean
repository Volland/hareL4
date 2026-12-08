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
  evalCond s ctx e := match e with | .inState id => .ok (ctx.inState id, s)
  evalExpr _ _ _ := .error ⟨"the null datamodel has no expressions"⟩
  read _ _ l := nomatch l
  assign _ _ l _ := nomatch l
  bindLoc _ l _ := nomatch l
  declare _ _ _ := .error ⟨"the null datamodel has no data"⟩
  bindEvent s _ := s
  items _ := .error ⟨"the null datamodel has no arrays"⟩
  ofString _ := ()
  ofNat _ := ()
  toStr _ := none
  locName l := nomatch l
  record _ := ()

/-- Null conditions are read-only. -/
theorem Null.readOnlyCond : Null.ReadOnlyCond := by
  intro s ctx e b s' h
  cases e; simp only [Null, Except.ok.injEq] at h; cases h; rfl

/-- The Null codec: `In('id')`. -/
instance : DmCodec Null where
  name := "null"
  printExpr e := match e with | .inState id => "In('" ++ id ++ "')"
  parseExpr t :=
    if t.startsWith "In('" && t.endsWith "')" then
      .ok (NullExpr.inState ((t.drop 4).dropEnd 2).toString)
    else .error s!"not a null-datamodel condition: {t}"
  printLoc l := nomatch l
  parseLoc t := .error s!"the null datamodel has no locations: {t}"

end Harel.Core
