/-!
# XML trees and their well-formedness

`XmlTree` is an XML element tree with namespaces resolved to URIs (`""` for no namespace) and
comments and processing instructions dropped. `WFXml` is well-formedness: `NCName` names, legal
XML characters, non-empty non-adjacent text nodes, distinct expanded attribute names, and
namespaces that can be bound (not the reserved `xmlns` namespace, `xml` only on attributes).
`wfXml` decides it (`wfXml_iff`).
-/

namespace Harel.Xml

/-- The namespace the `xml` prefix is bound to. -/
def xmlNs : String := "http://www.w3.org/XML/1998/namespace"

/-- The namespace of namespace declarations; no element or attribute may use it. -/
def xmlnsNs : String := "http://www.w3.org/2000/xmlns/"

/-- XML 1.0 (fifth edition) `NameStartChar`, without `:`. -/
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

theorem isNameChar_of_start {c : Char} (h : isNameStartChar c = true) : isNameChar c = true := by
  simp [isNameChar, h]

/-- An `NCName` as a list of characters. -/
def isNCNameList : List Char → Bool
  | [] => false
  | c :: cs => isNameStartChar c && cs.all isNameChar

/-- Decides whether a string is an XML `NCName` (Namespaces in XML 1.0). -/
def isNCName (s : String) : Bool := isNCNameList s.toList

/-- XML 1.0 `Char`: the characters a document may contain. -/
def isXmlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x9 || n == 0xA || n == 0xD || (0x20 ≤ n && n ≤ 0xD7FF) ||
  (0xE000 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0x10FFFF)

/-- A string of XML characters. -/
def isXmlText (s : String) : Bool := s.toList.all isXmlChar

/-- XML white space. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- A qualified name as written: an optional prefix and a local part. -/
abbrev QName := Option (List Char) × List Char

/-- A raw attribute as written: its qualified name and its decoded value. -/
abbrev RawAttr := QName × List Char

/-- `xmlns`, the name and prefix of namespace declarations. -/
def xmlnsL : List Char := ['x', 'm', 'l', 'n', 's']

/-- `xml`, the reserved prefix of `xmlNs`. -/
def xmlL : List Char := ['x', 'm', 'l']

/-- An attribute: namespace URI (`""` for none), local name and value. -/
structure Attr where
  ns : String
  name : String
  value : String
deriving DecidableEq, Repr, Inhabited

/-- An XML element tree with resolved namespaces. -/
inductive XmlTree where
  | elem (ns : String) (name : String) (attrs : List Attr) (children : List XmlTree)
  | text (s : String)
deriving Inhabited

mutual
/-- A tree as Lean source text, by structural recursion (a derived `Repr` would be `partial`). -/
def XmlTree.toSource : XmlTree → String
  | .elem ns name attrs children =>
    s!"XmlTree.elem {ns.quote} {name.quote} {repr attrs} {XmlTree.listSource children}"
  | .text s => s!"XmlTree.text {s.quote}"
/-- A list of trees as Lean source text. -/
def XmlTree.listSource : List XmlTree → String
  | [] => "[]"
  | t :: ts => s!"{XmlTree.toSource t} :: {XmlTree.listSource ts}"
end

instance : Repr XmlTree := ⟨fun t _ => XmlTree.toSource t⟩

mutual
def XmlTree.decEq : (a b : XmlTree) → Decidable (a = b)
  | .elem n₁ m₁ a₁ c₁, .elem n₂ m₂ a₂ c₂ =>
    if h₁ : n₁ = n₂ then if h₂ : m₁ = m₂ then if h₃ : a₁ = a₂ then
      match XmlTree.decEqList c₁ c₂ with
      | isTrue h₄ => isTrue (by subst h₁ h₂ h₃ h₄; rfl)
      | isFalse h₄ => isFalse (by intro h; cases h; exact h₄ rfl)
    else isFalse (by intro h; cases h; exact h₃ rfl)
    else isFalse (by intro h; cases h; exact h₂ rfl)
    else isFalse (by intro h; cases h; exact h₁ rfl)
  | .text s₁, .text s₂ =>
    if h : s₁ = s₂ then isTrue (by subst h; rfl) else isFalse (by intro h'; cases h'; exact h rfl)
  | .elem .., .text _ => isFalse (by intro h; cases h)
  | .text _, .elem .. => isFalse (by intro h; cases h)
def XmlTree.decEqList : (a b : List XmlTree) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match XmlTree.decEq x y, XmlTree.decEqList xs ys with
    | isTrue h₁, isTrue h₂ => isTrue (by subst h₁ h₂; rfl)
    | isFalse h, _ => isFalse (by intro h'; cases h'; exact h rfl)
    | _, isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
end

instance : DecidableEq XmlTree := XmlTree.decEq

/-! ## Well-formedness -/

/-- An attribute that can be written: `NCName` local name, XML characters, a bindable
namespace, and not a namespace declaration. -/
def attrOk (a : Attr) : Bool :=
  isNCName a.name && isXmlText a.value && isXmlText a.ns && a.ns != xmlnsNs &&
  !(a.ns == "" && a.name == "xmlns")

/-- The expanded names of a list of attributes. -/
def attrKeys (as : List Attr) : List (String × String) := as.map fun a => (a.ns, a.name)

/-- No text node is empty and no two text nodes are adjacent. -/
def textsNormal : List XmlTree → Bool
  | [] => true
  | .text s :: rest =>
    !s.isEmpty && (match rest with | .text _ :: _ => false | _ => true) && textsNormal rest
  | .elem .. :: rest => textsNormal rest

mutual
/-- Well-formedness of a node, as a proposition. -/
def WFNode : XmlTree → Prop
  | .elem ns name attrs children =>
    isNCName name = true ∧ isXmlText ns = true ∧ ns ≠ xmlNs ∧ ns ≠ xmlnsNs ∧
    (∀ a ∈ attrs, attrOk a = true) ∧ (attrKeys attrs).Nodup ∧
    textsNormal children = true ∧ WFList children
  | .text s => isXmlText s = true
/-- Well-formedness of every node of a list. -/
def WFList : List XmlTree → Prop
  | [] => True
  | x :: xs => WFNode x ∧ WFList xs
end

/-- A well-formed document element. -/
def WFXml : XmlTree → Prop
  | t@(.elem ..) => WFNode t
  | .text _ => False

mutual
/-- Decides `WFNode`. -/
def wfNode : XmlTree → Bool
  | .elem ns name attrs children =>
    isNCName name && isXmlText ns && ns != xmlNs && ns != xmlnsNs && attrs.all attrOk &&
    decide (attrKeys attrs).Nodup && textsNormal children && wfList children
  | .text s => isXmlText s
/-- Decides `WFList`. -/
def wfList : List XmlTree → Bool
  | [] => true
  | x :: xs => wfNode x && wfList xs
end

/-- Decides `WFXml`. -/
def wfXml : XmlTree → Bool
  | t@(.elem ..) => wfNode t
  | .text _ => false

mutual
theorem wfNode_iff : (t : XmlTree) → wfNode t = true ↔ WFNode t
  | .elem ns name attrs children => by
    simp only [wfNode, WFNode, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
      decide_eq_true_eq, wfList_iff children]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  | .text s => by simp [wfNode, WFNode]
theorem wfList_iff : (ts : List XmlTree) → wfList ts = true ↔ WFList ts
  | [] => by simp [wfList, WFList]
  | t :: ts => by simp only [wfList, WFList, Bool.and_eq_true, wfNode_iff t, wfList_iff ts]
end

/-- `wfXml` decides `WFXml`. -/
-- @tg: implements:: [[openspec:xml#XML Round Trip]]
theorem wfXml_iff (t : XmlTree) : wfXml t = true ↔ WFXml t := by
  cases t with
  | elem => exact wfNode_iff _
  | text => simp [wfXml, WFXml]

instance (t : XmlTree) : Decidable (WFXml t) := decidable_of_iff _ (wfXml_iff t)

end Harel.Xml
