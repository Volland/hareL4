import Harel.Core
import Harel.Xml

/-!
# Shared pieces of SCXML import and export

Conversions between the core's `XNode` (the form extensions are kept in) and `Harel.Xml`'s
`XmlTree`, white-space separated token lists, and the placement of foreign extension elements
among an element's SCXML children by position (`weave`) and its inverse (`splitKids`).
-/

namespace Harel.Scxml

open Harel.Core
open Harel.Xml (XmlTree Attr)

/-! ## Extension fragments -/

mutual
/-- An extension fragment as an XML tree. -/
def toXml : XNode → XmlTree
  | .elem ns name attrs children => .elem ns name (attrs.map fun a => ⟨a.ns, a.name, a.value⟩)
      (toXmlList children)
  | .text s => .text s
/-- A list of extension fragments as XML trees. -/
def toXmlList : List XNode → List XmlTree
  | [] => []
  | x :: xs => toXml x :: toXmlList xs
end

mutual
/-- An XML tree as an extension fragment. -/
def ofXml : XmlTree → XNode
  | .elem ns name attrs children => .elem ns name (attrs.map fun a => ⟨a.ns, a.name, a.value⟩)
      (ofXmlList children)
  | .text s => .text s
/-- XML trees as extension fragments. -/
def ofXmlList : List XmlTree → List XNode
  | [] => []
  | x :: xs => ofXml x :: ofXmlList xs
end

/-! ## Tokens -/

/-- The tokens of a character list, `w` being the token read so far. -/
def tokensAux : List Char → List Char → List String
  | [], w => if w.isEmpty then [] else [String.ofList w]
  | c :: cs, w =>
    if Harel.Xml.isWs c then (if w.isEmpty then tokensAux cs [] else String.ofList w :: tokensAux cs [])
    else tokensAux cs (w ++ [c])

/-- The white-space separated tokens of an attribute value. -/
def tokens (s : String) : List String := tokensAux s.toList []

/-- Tokens joined by single spaces. -/
def unwords : List String → String
  | [] => ""
  | [w] => w
  | w :: ws => w ++ " " ++ unwords ws

/-- A string that is a token: non-empty, XML characters, no white space. -/
def isToken (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => Harel.Xml.isXmlChar c && !Harel.Xml.isWs c

/-! ## Children and extensions -/

mutual
/-- The number of elements in a tree. -/
def count : XmlTree → Nat
  | .elem _ _ _ children => countList children + 1
  | .text _ => 0
/-- The number of elements in a list of trees. -/
def countList : List XmlTree → Nat
  | [] => 0
  | t :: ts => count t + countList ts
end

/-- Children paired with their preorder element indices, the first element at `i`. -/
def indexed : Nat → List XmlTree → List (XmlTree × Nat)
  | _, [] => []
  | i, t :: ts => (t, i) :: indexed (i + count t) ts

/-- Place foreign elements, each with the number of SCXML children before it, among the SCXML
children `ks`, starting from position `i`. -/
def weave (i : Nat) : List XmlTree → List (Nat × XmlTree) → List XmlTree
  | ks, xs =>
    let now := xs.takeWhile (·.1 ≤ i)
    let later := xs.dropWhile (·.1 ≤ i)
    now.map (·.2) ++
      match ks with
      | [] => later.map (·.2)
      | k :: ks => k :: weave (i + 1) ks later

/-- An element's children split into its SCXML child elements (with their preorder indices),
its text, and its foreign elements with the number of SCXML elements before each. -/
def splitKids : Nat → List (XmlTree × Nat) → List (XmlTree × Nat) × String × List (Nat × XmlTree)
  | _, [] => ([], "", [])
  | j, (.text s, _) :: ts =>
    let r := splitKids j ts
    (r.1, s ++ r.2.1, r.2.2)
  | j, (e@(.elem ns _ _ _), i) :: ts =>
    if ns == scxmlNs then
      let r := splitKids (j + 1) ts
      ((e, i) :: r.1, r.2.1, r.2.2)
    else
      let r := splitKids j ts
      (r.1, r.2.1, (j, e) :: r.2.2)

end Harel.Scxml
