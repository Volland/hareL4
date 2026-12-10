/-!
# Names, XML fragments and extensions

The pieces of the chart IR that do not depend on a datamodel: XML `NCName`s, the small XML tree
`XNode` that foreign-namespace extension elements are kept as, and `Extension`.

`Harel.Core` may not import `Harel.Xml`, so it keeps its own minimal XML tree; `Harel.Scxml`
converts between the two.
-/

namespace Harel.Core

/-- The SCXML namespace. -/
def scxmlNs : String := "http://www.w3.org/2005/07/scxml"

/-- The hareL4 namespace, used for `harel:variant`. -/
def harelNs : String := "https://w3id.org/harel#"

/-- XML 1.0 (fifth edition) `NameStartChar`, without `:` (so an `NCName` start character). -/
def isNameStartChar (c : Char) : Bool :=
  let n := c.toNat
  c.isAlpha || c == '_' ||
  (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- XML 1.0 `NameChar`, without `:`. -/
def isNameChar (c : Char) : Bool :=
  let n := c.toNat
  isNameStartChar c || c.isDigit || c == '-' || c == '.' || n == 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

/-- Decides whether a string is an XML `NCName` (Namespaces in XML 1.0). -/
def isNCName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isNameStartChar c && cs.all isNameChar

/-- A string that is an XML `NCName`. -/
def NCName (s : String) : Prop := isNCName s = true

instance (s : String) : Decidable (NCName s) := inferInstanceAs (Decidable (_ = true))

/-- XML 1.0 `Char`: the characters a document may contain. -/
def isXmlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x9 || n == 0xA || n == 0xD || (0x20 ≤ n && n ≤ 0xD7FF) ||
  (0xE000 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0x10FFFF)

/-- A string whose characters are all XML `Char`s. -/
def isXmlText (s : String) : Bool := s.toList.all isXmlChar

/-- A namespaced attribute of an XML fragment: namespace URI (`""` for none), local name, value. -/
structure XAttr where
  ns : String
  name : String
  value : String
deriving DecidableEq, Repr, Inhabited

/-- A small XML tree: the form foreign extension elements are kept in. -/
inductive XNode where
  | elem (ns : String) (name : String) (attrs : List XAttr) (children : List XNode)
  | text (s : String)
deriving Repr, Inhabited

mutual
/-- Decidable equality of XML fragments. -/
def XNode.decEq : (a b : XNode) → Decidable (a = b)
  | .elem n₁ m₁ a₁ c₁, .elem n₂ m₂ a₂ c₂ =>
    if h₁ : n₁ = n₂ then if h₂ : m₁ = m₂ then if h₃ : a₁ = a₂ then
      match XNode.decEqList c₁ c₂ with
      | isTrue h₄ => isTrue (by subst h₁ h₂ h₃ h₄; rfl)
      | isFalse h₄ => isFalse (by intro h; cases h; exact h₄ rfl)
    else isFalse (by intro h; cases h; exact h₃ rfl)
    else isFalse (by intro h; cases h; exact h₂ rfl)
    else isFalse (by intro h; cases h; exact h₁ rfl)
  | .text s₁, .text s₂ =>
    if h : s₁ = s₂ then isTrue (by subst h; rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .elem .., .text _ => isFalse (by intro h; cases h)
  | .text _, .elem .. => isFalse (by intro h; cases h)
/-- Decidable equality of lists of XML fragments. -/
def XNode.decEqList : (a b : List XNode) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match XNode.decEq x y, XNode.decEqList xs ys with
    | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ h₂; rfl)
    | isFalse h, _ => isFalse (by intro h'; cases h'; exact h rfl)
    | _, isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq XNode := XNode.decEq

/-- XML text with `&` and `<` escaped, and `"` too when `attr`. -/
def escapeXml (attr : Bool) (s : String) : String :=
  s.foldl (fun acc ch => acc ++ match ch with
    | '&' => "&amp;"
    | '<' => "&lt;"
    | '"' => if attr then "&quot;" else "\""
    | c => c.toString) ""

mutual
/-- An XML fragment as text, in default namespace `dflt`: an element declares its namespace only
where it differs from the one in scope, and an element without children is written `<x/>`. -/
def XNode.render (dflt : String) : XNode → String
  | .text s => escapeXml false s
  | .elem ns name attrs children =>
    let decl := if ns == dflt then "" else " xmlns=\"" ++ escapeXml true ns ++ "\""
    let as := attrs.foldl (fun acc a => acc ++ " " ++ a.name ++ "=\"" ++ escapeXml true a.value ++ "\"") ""
    match children with
    | [] => "<" ++ name ++ decl ++ as ++ "/>"
    | _ => "<" ++ name ++ decl ++ as ++ ">" ++ XNode.renderList ns children ++ "</" ++ name ++ ">"
/-- XML fragments as text, in default namespace `dflt`. -/
def XNode.renderList (dflt : String) : List XNode → String
  | [] => ""
  | x :: xs => XNode.render dflt x ++ XNode.renderList dflt xs
end

/-- A fragment string without the surrounding whitespace. -/
def trimWs (s : String) : String :=
  String.ofList (((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse)

/-- Inline markup as text: its fragments written in the SCXML namespace, without the surrounding
whitespace. A lone text node is not markup, so it is the text itself, with its whitespace, and `<`
and `&` stay as written; this is how an inline `<invoke>` body that does not parse as markup reaches the effect
(vertep passes it on raw). -/
-- @tg: implements:: [[openspec:step-semantics#Inline Child Documents]]
def markupText (nodes : List XNode) : String :=
  match nodes with
  | [.text s] => s
  | _ => trimWs (XNode.renderList scxmlNs nodes)

/-- Whether a fragment is an element. -/
def XNode.isElem : XNode → Bool
  | .elem .. => true
  | .text _ => false

/-- No two attributes share a namespace and local name. -/
def attrsDistinct : List XAttr → Bool
  | [] => true
  | a :: as => as.all (fun b => !(a.ns == b.ns && a.name == b.name)) && attrsDistinct as

/-- No text node is empty and no two text nodes are adjacent. -/
def textsNormal : List XNode → Bool
  | [] => true
  | [.text s] => !s.isEmpty
  | .text s :: .text _ :: _ => !s.isEmpty && false
  | .text s :: rest => !s.isEmpty && textsNormal rest
  | .elem .. :: rest => textsNormal rest

mutual
/-- Well-formedness of an XML fragment: `NCName` names, distinct attributes, XML characters, and
normalised text (no empty or adjacent text nodes). -/
def XNode.wf : XNode → Bool
  | .elem _ name attrs children =>
    isNCName name && attrs.all (fun a => isNCName a.name && isXmlText a.value) &&
    attrsDistinct attrs && textsNormal children && XNode.wfList children
  | .text s => isXmlText s
/-- Well-formedness of every fragment in a list. -/
def XNode.wfList : List XNode → Bool
  | [] => true
  | x :: xs => XNode.wf x && XNode.wfList xs
end

/-- The content of an extension: a foreign attribute value or a foreign element. -/
inductive ExtValue where
  | attr (value : String)
  | elem (node : XNode)
deriving DecidableEq, Repr, Inhabited

/-- A foreign-namespace attribute or element kept on an IR node, with the position among the
node's children it was found at (attributes use position 0). The core semantics ignores it. -/
-- @tg: implements:: [[openspec:chart-model#Extensions Preserved]]
structure Extension where
  ns : String
  name : String
  value : ExtValue
  position : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- An extension is well formed when its namespace is foreign (not empty, SCXML or hareL4), its
local name is an `NCName`, and its value is XML text or a well-formed element in a foreign
namespace. -/
def Extension.wf (x : Extension) : Bool :=
  x.ns != "" && x.ns != scxmlNs && x.ns != harelNs && isNCName x.name &&
  match x.value with
  | .attr v => isXmlText v
  | .elem n@(.elem ns _ _ _) => ns != "" && ns != scxmlNs && ns != harelNs && n.wf
  | .elem (.text _) => false

end Harel.Core
