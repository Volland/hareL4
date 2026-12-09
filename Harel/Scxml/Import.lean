import Harel.Scxml.Export

/-!
# Import

`elab` reads an `XmlTree` in the SCXML namespace as a `Chart D`, through the datamodel's codec.
Attributes are read by name and children grouped by element name, so their order among different
kinds does not matter. A state without `id` gets a fresh identifier that no element of the
document uses; transitions are external unless `type="internal"`; `binding` defaults to `early`
and `harel:variant` to `prose`. Foreign attributes and elements become extensions, foreign
elements in executable content become `Action.foreign`. Errors name the preorder index of the
element they are about; `parse` turns it into a byte offset. Nesting is bounded by fuel, which
`elab` takes from the tree's element count.
-/

namespace Harel.Scxml

open Harel.Core
open Harel.Xml (XmlTree Attr)

/-- An import error: the preorder index of the element (the root is 0) and a message. -/
structure ImportError where
  elem : Nat
  msg : String
deriving Repr

/-- The import monad. -/
abbrev Imp := Except ImportError

/-- Fail at element `i`. -/
def err {α : Type} (i : Nat) (m : String) : Imp α := .error ⟨i, m⟩

/-- The parts of an element: no-namespace attributes, `harel:` attributes, child elements with
their indices, text, and extensions. -/
structure Parts where
  attrs : List (String × String)
  harel : List (String × String)
  kids : List (XmlTree × Nat)
  text : String
  exts : List Extension

/-- Split attributes into no-namespace, hareL4 and foreign ones. -/
def splitAttrs : List Attr → List (String × String) × List (String × String) × List Extension
  | [] => ([], [], [])
  | a :: as =>
    let r := splitAttrs as
    if a.ns == "" then ((a.name, a.value) :: r.1, r.2.1, r.2.2)
    else if a.ns == harelNs then (r.1, (a.name, a.value) :: r.2.1, r.2.2)
    else (r.1, r.2.1, ⟨a.ns, a.name, .attr a.value, 0⟩ :: r.2.2)

/-- The extension a foreign element is kept as. -/
def extOf (p : Nat × XmlTree) : Extension :=
  match p.2 with
  | .elem ns name _ _ => ⟨ns, name, .elem (ofXml p.2), p.1⟩
  | .text _ => ⟨"", "", .elem (ofXml p.2), p.1⟩

/-- The parts of element `i`, foreign elements becoming extensions. -/
def partsOf (i : Nat) (attrs : List Attr) (kids : List XmlTree) : Parts :=
  let a := splitAttrs attrs
  let k := splitKids 0 (indexed (i + 1) kids)
  ⟨a.1, a.2.1, k.1, k.2.1, a.2.2 ++ k.2.2.map extOf⟩

/-- Elements and text of a block of executable content, foreign elements kept in place. -/
def blockKids : List (XmlTree × Nat) → List (XmlTree × Nat) × String
  | [] => ([], "")
  | (.text s, _) :: ts => let r := blockKids ts; (r.1, s ++ r.2)
  | k :: ts => let r := blockKids ts; (k :: r.1, r.2)

/-- The parts of element `i` holding executable content. -/
def blockParts (i : Nat) (attrs : List Attr) (kids : List XmlTree) : Parts :=
  let a := splitAttrs attrs
  let k := blockKids (indexed (i + 1) kids)
  ⟨a.1, a.2.1, k.1, k.2, a.2.2⟩

/-- The local name of an element. -/
def nameOf : XmlTree → String
  | .elem _ name _ _ => name
  | .text _ => ""

/-- Whether a tree is an element. -/
def isElement : XmlTree → Bool
  | .elem .. => true
  | .text _ => false

/-- The children with a given name. -/
def named (n : String) (ks : List (XmlTree × Nat)) : List (XmlTree × Nat) :=
  ks.filter fun k => nameOf k.1 == n

/-- An attribute's value. -/
def Parts.get (p : Parts) (n : String) : Option String := p.attrs.lookup n

/-- Check the element's attributes and children against the allowed names, that it has no
`harel:` attributes, and (unless `text`) that its text is white space. The children of a block
of executable content (`block`) are checked as they are read. -/
def Parts.check (p : Parts) (i : Nat) (attrs kids : List String) (text : Bool := false)
    (block : Bool := false) : Imp Unit :=
  match p.attrs.find? (fun a => !attrs.contains a.1) with
  | some a => err i s!"attribute '{a.1}' is not allowed here"
  | none =>
    match (if block then [] else p.kids).find? (fun k => !kids.contains (nameOf k.1)) with
    | some k => err k.2 s!"element '{nameOf k.1}' is not allowed here"
    | none =>
      if !p.harel.isEmpty then err i "hareL4 attributes are only allowed on <scxml>"
      else if !text && !p.text.toList.all Harel.Xml.isWs then err i "text is not allowed here"
      else .ok ()

/-- A required attribute. -/
def Parts.req (p : Parts) (i : Nat) (n : String) : Imp String :=
  match p.get n with
  | some v => .ok v
  | none => err i s!"attribute '{n}' is required"

variable {D : Datamodel} [DmCodec D]

/-- Parse an expression of element `i`. -/
def pe (i : Nat) (s : String) : Imp D.Expr :=
  match DmCodec.parseExpr (D := D) s with
  | .ok e => .ok e
  | .error m => err i m

/-- Parse a location of element `i`. -/
def pl (i : Nat) (s : String) : Imp D.Loc :=
  match DmCodec.parseLoc (D := D) s with
  | .ok l => .ok l
  | .error m => err i m

/-- An optional expression attribute. -/
def optE (i : Nat) : Option String → Imp (Option D.Expr)
  | none => .ok none
  | some s => some <$> pe i s

/-- An optional location attribute. -/
def optL (i : Nat) : Option String → Imp (Option D.Loc)
  | none => .ok none
  | some s => some <$> pl i s

/-- An attribute given literally or as an expression. -/
def litOrExprI (p : Parts) (i : Nat) (lit expr : String) : Imp (Option (LitOrExpr D)) :=
  match p.get lit, p.get expr with
  | none, none => .ok none
  | some s, none => .ok (some (.lit s))
  | none, some s => (some ∘ .expr) <$> pe i s
  | some _, some _ => err i s!"'{lit}' and '{expr}' are exclusive"

/-- `id` or `idlocation`. -/
def idSpecI (p : Parts) (i : Nat) (lit loc : String) : Imp (IdSpec D) :=
  match p.get lit, p.get loc with
  | none, none => .ok .none
  | some s, none => .ok (.lit s)
  | none, some s => .loc <$> pl i s
  | some _, some _ => err i s!"'{lit}' and '{loc}' are exclusive"

/-- A token-list attribute of locations. -/
def locsI (p : Parts) (i : Nat) (n : String) : Imp (List D.Loc) :=
  ((p.get n).map tokens).getD [] |>.mapM (pl i)

/-- Run an element reader on a child. -/
def onElem {α : Type} (f : Nat → List Attr → List XmlTree → Imp α) : XmlTree × Nat → Imp α
  | (.elem _ _ attrs kids, i) => f i attrs kids
  | (.text _, i) => err i "expected an element"

/-- At most one child. -/
def optOne {α : Type} (f : XmlTree × Nat → Imp α) : List (XmlTree × Nat) → Imp (Option α)
  | [] => .ok none
  | [k] => some <$> f k
  | _ :: k :: _ => err k.2 "only one such element is allowed"

/-- `<content>`. -/
-- @tg: implements:: [[openspec:scxml-format#Inline Markup Content]]
def elabContent (i : Nat) (attrs : List Attr) (kids : List XmlTree) : Imp (Content D) := do
  if kids.any isElement then
    if attrs.isEmpty then .ok (.markup (ofXmlList kids))
    else err i "<content> holding markup takes no attributes"
  else
  let p := partsOf i attrs kids
  p.check i ["expr"] [] (text := true)
  if !p.exts.isEmpty then err i "foreign markup is not allowed in <content>"
  else match p.get "expr" with
    | some s =>
      if p.text.toList.all Harel.Xml.isWs then .expr <$> pe i s
      else err i "<content> has both 'expr' and text"
    | none => .ok (.text p.text)

/-- `<param>`. -/
def elabParam (i : Nat) (attrs : List Attr) (kids : List XmlTree) : Imp (Param D) := do
  let p := partsOf i attrs kids
  p.check i ["name", "expr", "location"] []
  let name ← p.req i "name"
  let value ← match p.get "expr", p.get "location" with
    | some e, none => Sum.inl <$> pe i e
    | none, some l => Sum.inr <$> pl i l
    | _, _ => err i "<param> needs one of 'expr' and 'location'"
  return ⟨name, value, p.exts⟩

/-- `<send>`. -/
def elabSend (i : Nat) (attrs : List Attr) (kids : List XmlTree) : Imp (Send D) := do
  let p := partsOf i attrs kids
  p.check i ["event", "eventexpr", "target", "targetexpr", "type", "typeexpr", "id",
    "idlocation", "delay", "delayexpr", "namelist"] ["param", "content"]
  let event ← litOrExprI p i "event" "eventexpr"
  let target ← litOrExprI p i "target" "targetexpr"
  let type ← litOrExprI p i "type" "typeexpr"
  let id ← idSpecI p i "id" "idlocation"
  let delay ← litOrExprI p i "delay" "delayexpr"
  let namelist ← locsI p i "namelist"
  let params ← (named "param" p.kids).mapM (onElem elabParam)
  let content ← optOne (onElem elabContent) (named "content" p.kids)
  return ⟨event, target, type, id, delay, namelist, params, content, p.exts⟩

/-- Is this child an `<elseif>` or `<else>`? -/
def isMarker (k : XmlTree × Nat) : Bool :=
  match k.1 with
  | .elem ns name _ _ => ns == scxmlNs && (name == "elseif" || name == "else")
  | .text _ => false

/-- Split a list at the elements satisfying `p`: the part before the first, then each with the
part after it. -/
def segments {α : Type} (p : α → Bool) : List α → List α × List (α × List α)
  | [] => ([], [])
  | x :: xs =>
    let r := segments p xs
    if p x then ([], (x, r.1) :: r.2) else (x :: r.1, r.2)

/-- The guard of a clause marker. -/
def markerGuard : XmlTree × Nat → Imp (Option D.Expr)
  | (.elem _ name attrs kids, i) => do
    let p := partsOf i attrs kids
    if name == "else" then do p.check i [] []; return none
    else do p.check i ["cond"] []; some <$> (pe i (← p.req i "cond"))
  | (.text _, i) => err i "expected an element"

/-- Executable content, nested at most `n` deep. -/
def elabAction : Nat → XmlTree × Nat → Imp (Action D)
  | 0, (_, i) => err i "executable content nested too deeply"
  | _ + 1, (.text _, i) => err i "expected an element"
  | n + 1, (t@(.elem ns name attrs kids), i) =>
    if ns != scxmlNs then .ok (.foreign ⟨ns, name, .elem (ofXml t), 0⟩)
    else
      let p := partsOf i attrs kids
      let block := fun (ks : List (XmlTree × Nat)) => ks.mapM (elabAction n)
      match name with
      | "raise" => do
        p.check i ["event"] []
        return .raise (← p.req i "event")
      | "log" => do
        p.check i ["label", "expr"] []
        return .log (p.get "label") (← optE i (p.get "expr"))
      | "assign" =>
        -- The value is `expr`, or the children: markup when one is an element, else text.
        if kids.any isElement then do
          let q := partsOf i attrs []
          q.check i ["location"] []
          return .assign (← pl i (← q.req i "location")) (.markup (ofXmlList kids))
        else do
          p.check i ["location", "expr"] [] (text := true)
          let l ← pl i (← p.req i "location")
          match p.get "expr" with
          | some e =>
            if p.text.toList.all Harel.Xml.isWs then return .assign l (.expr (← pe i e))
            else err i "<assign> has both 'expr' and children"
          | none =>
            if p.text.toList.all Harel.Xml.isWs then err i "<assign> needs 'expr' or children"
            else return .assign l (.text p.text)
      | "script" => do
        p.check i [] [] (text := true)
        if !p.exts.isEmpty then err i "foreign markup is not allowed in <script>"
        else return .script (← pe i p.text)
      | "if" => do
        let q := blockParts i attrs kids
        q.check i ["cond"] [] (block := true)
        if !q.exts.isEmpty then err i "foreign attributes are not allowed on <if>"
        else
          let s := segments isMarker q.kids
          let g ← optE i (q.get "cond")
          let b ← block s.1
          let rest ← s.2.mapM fun (m, ks) => do return Clause.mk (← markerGuard m) (← block ks)
          return .cond (.mk g b :: rest)
      | "foreach" => do
        let q := blockParts i attrs kids
        q.check i ["array", "item", "index"] [] (block := true)
        if !q.exts.isEmpty then err i "foreign attributes are not allowed on <foreach>"
        else
          return .foreach (← pe i (← q.req i "array")) (← pl i (← q.req i "item"))
            (← optL i (q.get "index")) (← block q.kids)
      | "send" => .send <$> elabSend i attrs kids
      | "cancel" => do
        p.check i ["sendid", "sendidexpr"] []
        match ← litOrExprI p i "sendid" "sendidexpr" with
        | some s => return .cancel s
        | none => err i "<cancel> needs one of 'sendid' and 'sendidexpr'"
      | _ => err i s!"'{name}' is not executable content"

/-- A block of executable content: an element's children. -/
def elabBlock (n i : Nat) (attrs : List Attr) (kids : List XmlTree) : Imp (List (Action D)) := do
  let q := blockParts i attrs kids
  q.check i [] [] (block := true)
  if !q.exts.isEmpty then err i "foreign attributes are not allowed here"
  else q.kids.mapM (elabAction n)

/-- `<transition>`. -/
def elabTransition (n i : Nat) (attrs : List Attr) (kids : List XmlTree) :
    Imp (Transition D) := do
  let q := blockParts i attrs kids
  q.check i ["event", "cond", "target", "type"] [] (block := true)
  let internal ← match q.get "type" with
    | none | some "external" => .ok false
    | some "internal" => .ok true
    | some t => err i s!"unknown transition type '{t}'"
  return ⟨((q.get "event").map tokens).getD [], ← optE i (q.get "cond"),
    ((q.get "target").map tokens).getD [], internal, ← q.kids.mapM (elabAction n), q.exts⟩

/-- `<data>`. -/
def elabData (i : Nat) (attrs : List Attr) (kids : List XmlTree) : Imp (DataDecl D) := do
  let p := partsOf i attrs kids
  p.check i ["id", "expr", "src"] ["content"] (text := true)
  -- Elements in no namespace make the children a markup value (W3C SCXML 5.3).
  if p.exts.any (·.ns == "") then
    return ⟨← p.req i "id", ← optE i (p.get "expr"), p.get "src", some (.markup (ofXmlList kids)),
      p.exts.filter (·.ns != "")⟩
  let content ← match named "content" p.kids with
    | [] => .ok (if p.text.isEmpty then none else some (.text p.text))
    | [k] =>
      if p.text.isEmpty then some <$> onElem elabContent k
      else err i "<data> has both text and <content>"
    | _ :: k :: _ => err k.2 "only one <content> is allowed"
  return ⟨← p.req i "id", ← optE i (p.get "expr"), p.get "src", content, p.exts⟩

/-- The `<data>` of `<datamodel>` children. -/
def elabDatamodel (ks : List (XmlTree × Nat)) : Imp (List (DataDecl D)) := do
  let dss ← ks.mapM (onElem fun i attrs kids => do
    let p := partsOf i attrs kids
    p.check i [] ["data"]
    if !p.exts.isEmpty then err i "foreign markup is not allowed in <datamodel>"
    else p.kids.mapM (onElem elabData))
  return dss.flatten

/-- `<donedata>`. -/
def elabDoneData (i : Nat) (attrs : List Attr) (kids : List XmlTree) : Imp (DoneData D) := do
  let p := partsOf i attrs kids
  p.check i [] ["content", "param"]
  if !p.exts.isEmpty then err i "foreign markup is not allowed in <donedata>"
  else
    return ⟨← optOne (onElem elabContent) (named "content" p.kids),
      ← (named "param" p.kids).mapM (onElem elabParam)⟩

/-- `<invoke>`. -/
def elabInvoke (n i : Nat) (attrs : List Attr) (kids : List XmlTree) : Imp (Invoke D) := do
  let p := partsOf i attrs kids
  p.check i ["type", "typeexpr", "src", "srcexpr", "id", "idlocation", "namelist", "autoforward"]
    ["param", "content", "finalize"]
  let autoforward ← match p.get "autoforward" with
    | none | some "false" => .ok false
    | some "true" => .ok true
    | some v => err i s!"'autoforward' must be true or false, not '{v}'"
  let finalize ← optOne (onElem (elabBlock n)) (named "finalize" p.kids)
  return ⟨← litOrExprI p i "type" "typeexpr", ← litOrExprI p i "src" "srcexpr",
    ← idSpecI p i "id" "idlocation", ← locsI p i "namelist",
    ← (named "param" p.kids).mapM (onElem elabParam),
    ← optOne (onElem elabContent) (named "content" p.kids), autoforward, finalize.getD [], p.exts⟩

/-- An `<initial>` child. -/
def elabInitial (n i : Nat) (attrs : List Attr) (kids : List XmlTree) : Imp (Initial D) := do
  let p := partsOf i attrs kids
  p.check i [] ["transition"]
  match p.kids with
  | [(.elem _ _ tattrs tkids, j)] =>
    let q := blockParts j tattrs tkids
    q.check j ["target"] [] (block := true)
    if !q.exts.isEmpty then err j "foreign attributes are not allowed on this <transition>"
    else
      return .elem (((q.get "target").map tokens).getD []) (← q.kids.mapM (elabAction n)) p.exts
  | _ => err i "<initial> needs exactly one <transition>"

/-- The state kind of an element name. -/
def kindOf : String → Option Kind
  | "state" => some .state
  | "parallel" => some .parallel
  | "final" => some .final
  | "history" => some (.history false)
  | _ => none

/-- The element names of states. -/
def stateNames : List String := ["state", "parallel", "final", "history"]

/-- A fresh state identifier for the element at index `i`: `s<i>`, with underscores appended
until no identifier of the document (`ids`) is equal to it. -/
def freshId (ids : List String) (i : Nat) : String :=
  go (ids.length + 1) s!"s{i}"
where
  go : Nat → String → String
    | 0, s => s
    | k + 1, s => if ids.contains s then go k (s ++ "_") else s

/-- A state element and its descendants, nested at most `n` deep; `ids` are the document's
identifiers. -/
def elabState (ids : List String) : Nat → XmlTree × Nat → Imp (State D)
  | 0, (_, i) => err i "states nested too deeply"
  | _ + 1, (.text _, i) => err i "expected a state"
  | n + 1, (.elem _ name attrs kids, i) => do
    let p := partsOf i attrs kids
    let kind ← match kindOf name with
      | some (.history _) => match p.get "type" with
        | none | some "shallow" => .ok (.history false)
        | some "deep" => .ok (.history true)
        | some t => err i s!"unknown history type '{t}'"
      | some k => .ok k
      | none => err i s!"'{name}' is not a state"
    p.check i (if name == "history" then ["id", "type"] else ["id", "initial"])
      (["onentry", "onexit", "transition", "initial", "datamodel", "invoke", "donedata"] ++
        stateNames)
    let initElem ← optOne (onElem (elabInitial n)) (named "initial" p.kids)
    let initial ← match p.get "initial", initElem with
      | none, ini => .ok ini
      | some ts, none => .ok (some (.attr (tokens ts)))
      | some _, some _ => err i "both an 'initial' attribute and an <initial> element"
    return .mk ((p.get "id").getD (freshId ids i)) kind initial
      (← (named "transition" p.kids).mapM (onElem (elabTransition n)))
      (← (named "onentry" p.kids).mapM (onElem (elabBlock n)))
      (← (named "onexit" p.kids).mapM (onElem (elabBlock n)))
      (← (p.kids.filter fun k => stateNames.contains (nameOf k.1)).mapM (elabState ids n))
      (← elabDatamodel (named "datamodel" p.kids))
      (← (named "invoke" p.kids).mapM (onElem (elabInvoke n)))
      (← optOne (onElem elabDoneData) (named "donedata" p.kids))
      p.exts

mutual
/-- The `id` attribute values of a tree's elements. -/
def idsOf : XmlTree → List String
  | .elem _ _ attrs kids => (attrs.filter (fun a => a.ns == "" && a.name == "id")).map (·.value) ++
      idsOfList kids
  | .text _ => []
/-- The `id` attribute values of trees. -/
def idsOfList : List XmlTree → List String
  | [] => []
  | t :: ts => idsOf t ++ idsOfList ts
end

/-- The variant named by `harel:variant`. -/
def variantOf (i : Nat) : Option String → Imp Variant
  | none | some "prose" => .ok .prose
  | some "appendixD" => .ok .appendixD
  | some v => err i s!"unknown variant '{v}'"

/-- Import an `<scxml>` element, nesting bounded by `n`. -/
def elabChart (n : Nat) (t : XmlTree) : Imp (Chart D) :=
  match t with
  | .text _ => err 0 "expected <scxml>"
  | .elem ns name attrs kids =>
    if ns != scxmlNs || name != "scxml" then err 0 "the document element must be <scxml>"
    else do
      let p := partsOf 0 attrs kids
      if p.harel.any (·.1 != "variant") then err 0 "unknown hareL4 attribute"
      else
      let p' : Parts := { p with harel := [] }
      p'.check 0 ["version", "name", "initial", "datamodel", "binding"]
        (["datamodel", "script"] ++ stateNames)
      if (p.get "datamodel").any (· != DmCodec.name D) then
        err 0 s!"the document's datamodel is not '{DmCodec.name D}'"
      else
      let binding ← match p.get "binding" with
        | none | some "early" => .ok .early
        | some "late" => .ok .late
        | some b => err 0 s!"unknown binding '{b}'"
      let script ← optOne (onElem fun i attrs kids => do
        let q := partsOf i attrs kids
        q.check i [] [] (text := true)
        if !q.exts.isEmpty then err i "foreign markup is not allowed in <script>"
        else pe i q.text) (named "script" p.kids)
      return { name := p.get "name", initial := ((p.get "initial").map tokens).getD [],
               binding, variant := ← variantOf 0 (p.harel.lookup "variant"),
               data := ← elabDatamodel (named "datamodel" p.kids), script,
               states := ← (p.kids.filter fun k => stateNames.contains (nameOf k.1)).mapM
                 (elabState (idsOf t) n),
               extensions := p.exts }

/-- Import an `<scxml>` tree. -/
-- @tg: implements:: [[openspec:scxml-format#SCXML Import]]
def «elab» (t : XmlTree) : Imp (Chart D) := elabChart (count t + 1) t

end Harel.Scxml
