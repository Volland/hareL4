import Harel.Scxml.Basic

/-!
# Export

`exportChart` writes a chart as an `XmlTree` in the SCXML namespace, and `print` as text. Every
field of the IR is written explicitly, in a fixed order: a state's children are its `<onentry>`,
`<onexit>`, `<transition>`, `<initial>`, child states, `<datamodel>`, `<invoke>` and `<donedata>`
elements. Foreign attributes follow the SCXML ones, and foreign elements are placed by their
positions among the SCXML children. The `<scxml>` element carries `harel:variant`.
-/

namespace Harel.Scxml

open Harel.Core
open Harel.Xml (XmlTree Attr)

variable {D : Datamodel} [DmCodec D]

/-- An attribute with no namespace. -/
def sAttr (name value : String) : Attr := ⟨"", name, value⟩

/-- An optional attribute. -/
def optA (name : String) : Option String → List Attr
  | none => []
  | some v => [sAttr name v]

/-- An element in the SCXML namespace. -/
def el (name : String) (attrs : List Attr) (kids : List XmlTree) : XmlTree :=
  .elem scxmlNs name attrs kids

/-- The foreign attributes among extensions. -/
def extAttrs (xs : List Extension) : List Attr :=
  xs.filterMap fun x => match x.value with
    | .attr v => some ⟨x.ns, x.name, v⟩
    | .elem _ => none

/-- The foreign elements among extensions, with their positions. -/
def extElems (xs : List Extension) : List (Nat × XmlTree) :=
  xs.filterMap fun x => match x.value with
    | .attr _ => none
    | .elem n => some (x.position, toXml n)

/-- A text child, if the text is not empty. -/
def textKid (s : String) : List XmlTree := if s.isEmpty then [] else [.text s]

/-- An SCXML element with its extensions: foreign attributes after `attrs`, text first, and
foreign elements placed among `kids`. -/
def node (name : String) (attrs : List Attr) (text : String) (kids : List XmlTree)
    (xs : List Extension) : XmlTree :=
  el name (attrs ++ extAttrs xs) (textKid text ++ weave 0 kids (extElems xs))

/-- An expression as text. -/
def pE (e : D.Expr) : String := DmCodec.printExpr e

/-- A location as text. -/
def pL (l : D.Loc) : String := DmCodec.printLoc l

/-- An attribute given literally (`lit`) or as an expression (`expr`). -/
def litOrExpr (lit expr : String) : Option (LitOrExpr D) → List Attr
  | none => []
  | some (.lit s) => [sAttr lit s]
  | some (.expr e) => [sAttr expr (pE e)]

/-- `id` or `idlocation`. -/
def idSpecA (lit loc : String) : IdSpec D → List Attr
  | .none => []
  | .lit s => [sAttr lit s]
  | .loc l => [sAttr loc (pL l)]

/-- A token list attribute, omitted when empty. -/
def listA (name : String) (ws : List String) : List Attr :=
  if ws.isEmpty then [] else [sAttr name (unwords ws)]

/-- `<content>`. -/
def contentX : Content D → XmlTree
  | .expr e => el "content" [sAttr "expr" (pE e)] []
  | .text s => el "content" [] (textKid s)
  | .markup m => el "content" [] (toXmlList m)

/-- `<param>`. -/
def paramX (p : Param D) : XmlTree :=
  node "param" (sAttr "name" p.name :: match p.value with
    | .inl e => [sAttr "expr" (pE e)]
    | .inr l => [sAttr "location" (pL l)]) "" [] p.extensions

/-- `<send>`. -/
def sendX (s : Send D) : XmlTree :=
  node "send" (litOrExpr "event" "eventexpr" s.event ++ litOrExpr "target" "targetexpr" s.target ++
      litOrExpr "type" "typeexpr" s.type ++ idSpecA "id" "idlocation" s.id ++
      litOrExpr "delay" "delayexpr" s.delay ++ listA "namelist" (s.namelist.map pL))
    "" (s.params.map paramX ++ s.content.toList.map contentX) s.extensions

/-- A foreign element of executable content. -/
def foreignX (x : Extension) : XmlTree :=
  match x.value with
  | .elem n => toXml n
  | .attr _ => el "foreign" [] []

/-- The marker of a clause after the first: `<elseif cond>` or `<else/>`. -/
def markerX : Option D.Expr → XmlTree
  | some g => el "elseif" [sAttr "cond" (pE g)] []
  | none => el "else" [] []

mutual
/-- Executable content. -/
def actionX : Action D → XmlTree
  | .raise e => el "raise" [sAttr "event" e] []
  | .log l e => el "log" (optA "label" l ++ optA "expr" (e.map pE)) []
  | .assign l (.expr e) => el "assign" [sAttr "location" (pL l), sAttr "expr" (pE e)] []
  | .assign l (.text s) => el "assign" [sAttr "location" (pL l)] (textKid s)
  | .assign l (.markup m) => el "assign" [sAttr "location" (pL l)] (toXmlList m)
  | .script e => el "script" [] (textKid (pE e))
  | .cond [] => el "if" [] []
  | .cond (.mk g b :: cs) => el "if" (optA "cond" (g.map pE)) (actionsX b ++ clausesX cs)
  | .foreach a i x b =>
    el "foreach" ([sAttr "array" (pE a), sAttr "item" (pL i)] ++ optA "index" (x.map pL))
      (actionsX b)
  | .send s => sendX s
  | .cancel s => el "cancel" (litOrExpr "sendid" "sendidexpr" (some s)) []
  | .foreign x => foreignX x
/-- A block of executable content. -/
def actionsX : List (Action D) → List XmlTree
  | [] => []
  | a :: as => actionX a :: actionsX as
/-- The clauses of an `<if>` after the first. -/
def clausesX : List (Clause D) → List XmlTree
  | [] => []
  | .mk g b :: cs => markerX g :: (actionsX b ++ clausesX cs)
end

/-- `<transition>`. -/
def transitionX (t : Transition D) : XmlTree :=
  node "transition" (listA "event" t.events ++ optA "cond" (t.cond.map pE) ++
      listA "target" t.targets ++ (if t.internal then [sAttr "type" "internal"] else []))
    "" (actionsX t.body) t.extensions

/-- `<data>`. -/
def dataX (d : DataDecl D) : XmlTree :=
  node "data" (sAttr "id" d.id :: optA "expr" (d.expr.map pE) ++ optA "src" d.src)
    (match d.content with | some (.text s) => s | _ => "")
    (match d.content with
      | some (.expr e) => [contentX (.expr e)]
      | some (.markup m) => [contentX (D := D) (.markup m)]
      | _ => []) d.extensions

/-- `<datamodel>`, omitted when there is no data. -/
def datamodelX (ds : List (DataDecl D)) : List XmlTree :=
  if ds.isEmpty then [] else [el "datamodel" [] (ds.map dataX)]

/-- `<donedata>`. -/
def donedataX (d : DoneData D) : XmlTree :=
  el "donedata" [] (d.content.toList.map contentX ++ d.params.map paramX)

/-- `<invoke>`. -/
def invokeX (i : Invoke D) : XmlTree :=
  node "invoke" (litOrExpr "type" "typeexpr" i.type ++ litOrExpr "src" "srcexpr" i.src ++
      idSpecA "id" "idlocation" i.id ++ listA "namelist" (i.namelist.map pL) ++
      (if i.autoforward then [sAttr "autoforward" "true"] else []))
    "" (i.params.map paramX ++ i.content.toList.map contentX ++
      (if i.finalize.isEmpty then [] else [el "finalize" [] (actionsX i.finalize)])) i.extensions

/-- The element name of a state kind. -/
def kindName : Kind → String
  | .state => "state"
  | .parallel => "parallel"
  | .final => "final"
  | .history _ => "history"

/-- The attributes a state's kind and initial states add. -/
def stateAttrs (k : Kind) (ini : Option (Initial D)) : List Attr :=
  (match ini with | some (.attr ts) => [sAttr "initial" (unwords ts)] | _ => []) ++
  (match k with | .history deep => [sAttr "type" (if deep then "deep" else "shallow")] | _ => [])

/-- An `<initial>` child. -/
def initialX : Option (Initial D) → List XmlTree
  | some (.elem ts b xs) =>
    [node "initial" [] "" [el "transition" (listA "target" ts) (actionsX b)] xs]
  | _ => []

mutual
/-- A state element and its descendants. -/
def stateX : State D → XmlTree
  | .mk id k ini ts en ex cs ds is dd xs =>
    node (kindName k) (sAttr "id" id :: stateAttrs k ini) ""
      (en.map (fun b => el "onentry" [] (actionsX b)) ++ ex.map (fun b => el "onexit" [] (actionsX b)) ++
        ts.map transitionX ++ initialX ini ++ statesX cs ++ datamodelX ds ++ is.map invokeX ++
        dd.toList.map donedataX) xs
/-- State elements. -/
def statesX : List (State D) → List XmlTree
  | [] => []
  | s :: ss => stateX s :: statesX ss
end

/-- The `harel:variant` value of a variant (`prose` unless it is Appendix D). -/
def variantName (v : Variant) : String := if v = .appendixD then "appendixD" else "prose"

/-- The `binding` attribute value of a binding. -/
def bindingName : Binding → String
  | .early => "early"
  | .late => "late"

/-- The `<scxml>` element of a chart. -/
-- @tg: implements:: [[openspec:scxml-format#SCXML Export]]
-- @tg: implements:: [[openspec:scxml-format#Variant Attribute]]
def exportChart (c : Chart D) : XmlTree :=
  node "scxml" ([sAttr "version" "1.0"] ++ optA "name" c.name ++ listA "initial" c.initial ++
      [sAttr "datamodel" (DmCodec.name D),
       sAttr "binding" (bindingName c.binding),
       ⟨harelNs, "variant", variantName c.variant⟩])
    "" (datamodelX c.data ++ (c.script.toList.map fun e => el "script" [] (textKid (pE e))) ++
      statesX c.states) c.extensions

/-- A chart as SCXML text. -/
def print (c : Chart D) : String := Harel.Xml.print (exportChart c)

end Harel.Scxml
