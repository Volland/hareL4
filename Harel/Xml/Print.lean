import Harel.Xml.Basic

/-!
# The normal-form printer

`print` writes a tree as XML text in a normal form the round-trip theorem is about: every element
declares its default namespace (`xmlns="…"`, `xmlns=""` for none), the namespaces of its
attributes are bound on the element itself to the prefixes `n`, `nn`, `nnn`, … (`xml:` for the
`xml` namespace), attributes are double-quoted, and `&`, `<`, `>` and carriage returns (plus `"`,
tab and line feed in attributes) are written as references.
-/

namespace Harel.Xml

/-- Escape one character of text (`attr = false`) or of an attribute value (`attr = true`). -/
def escChar (attr : Bool) (c : Char) : List Char :=
  if c == '&' then ['&', 'a', 'm', 'p', ';']
  else if c == '<' then ['&', 'l', 't', ';']
  else if c == '>' then ['&', 'g', 't', ';']
  else if c == '\r' then ['&', '#', '1', '3', ';']
  else if attr && c == '"' then ['&', 'q', 'u', 'o', 't', ';']
  else if attr && c == '\t' then ['&', '#', '9', ';']
  else if attr && c == '\n' then ['&', '#', '1', '0', ';']
  else [c]

/-- Escape text or an attribute value. -/
def esc (attr : Bool) (s : List Char) : List Char := s.flatMap (escChar attr)

/-- Add to a list of distinct strings. -/
def addUniq (acc : List String) (u : String) : List String := if u ∈ acc then acc else acc ++ [u]

/-- The namespaces an element's attributes need prefixes for, in order of first use. -/
def attrNss (as : List Attr) : List String :=
  ((as.map (·.ns)).filter fun u => u != "" && u != xmlNs).foldl addUniq []

/-- The position of `u` in `us` (its length if absent). -/
def indexIn (u : String) : List String → Nat
  | [] => 0
  | v :: vs => if v == u then 0 else indexIn u vs + 1

/-- The `k`-th generated prefix: `n`, `nn`, `nnn`, …. -/
def pfx (k : Nat) : List Char := List.replicate (k + 1) 'n'

/-- A qualified name as text. -/
def qtext : QName → List Char
  | (none, l) => l
  | (some p, l) => p ++ ':' :: l

/-- ` name="value"`. -/
def printRaw (a : RawAttr) : List Char := ' ' :: qtext a.1 ++ '=' :: '"' :: esc true a.2 ++ ['"']

/-- The declarations `xmlns:p="uri"` of the generated prefixes, from the `k`-th. -/
def declRaws : Nat → List String → List RawAttr
  | _, [] => []
  | k, u :: us => ((some xmlnsL, pfx k), u.toList) :: declRaws (k + 1) us

/-- The qualified name an attribute is written with, given the element's attribute namespaces. -/
def attrQ (us : List String) (a : Attr) : QName :=
  if a.ns == "" then (none, a.name.toList)
  else if a.ns == xmlNs then (some xmlL, a.name.toList)
  else (some (pfx (indexIn a.ns us)), a.name.toList)

/-- An attribute as written. -/
def attrRaw (us : List String) (a : Attr) : RawAttr := (attrQ us a, a.value.toList)

/-- The attributes of a start tag in normal form: the default namespace declaration, the prefix
declarations, then the element's attributes. -/
def startRaws (ns : String) (as : List Attr) : List RawAttr :=
  ((none, xmlnsL), ns.toList) :: (declRaws 0 (attrNss as) ++ as.map (attrRaw (attrNss as)))

mutual
/-- Print a node in normal form. -/
def printNode : XmlTree → List Char
  | .elem ns name attrs children =>
    '<' :: name.toList ++ ((startRaws ns attrs).flatMap printRaw ++
      (match children with
       | [] => ['/', '>']
       | _ :: _ => '>' :: printList children ++ '<' :: '/' :: name.toList ++ ['>']))
  | .text s => esc false s.toList
/-- Print nodes one after another. -/
def printList : List XmlTree → List Char
  | [] => []
  | t :: ts => printNode t ++ printList ts
end

/-- The normal-form text of a tree. -/
-- @tg: implements:: [[openspec:xml#Normal-Form Print]]
def print (t : XmlTree) : String := String.ofList (printNode t)

end Harel.Xml
