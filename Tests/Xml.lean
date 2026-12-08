import Harel.Xml
import Lean

/-! Tests for the `xml` capability. -/

open Harel.Xml

namespace XmlTests

/-- The tree, or `none` on an error. -/
def tree? (s : String) : Option XmlTree :=
  match parse s with
  | .ok t => some t
  | .error _ => none

/-- The error offset, or `none` on success. -/
def errAt? (s : String) : Option Nat :=
  match parse s with
  | .ok _ => none
  | .error e => some e.offset

-- @tg: verifies:: [[openspec:xml#XML Subset#Namespaces resolved]]
#guard tree? "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" \
    xmlns:vt=\"https://w3id.org/vertep/vt#\"><state id=\"a\" vt:decide=\"true\"/></scxml>" ==
  some (.elem "http://www.w3.org/2005/07/scxml" "scxml" []
    [.elem "http://www.w3.org/2005/07/scxml" "state"
      [⟨"", "id", "a"⟩, ⟨"https://w3id.org/vertep/vt#", "decide", "true"⟩] []])

-- Declaration, comments, processing instructions, CDATA, references and line ends.
#guard tree? "<?xml version=\"1.0\"?>\r\n<!-- c --><a><?pi x?>x &amp;&#x41;&#66;<![CDATA[<y>]]>\r\nz<!-- d --></a>" ==
  some (.elem "" "a" [] [.text "x &AB<y>\nz"])
-- Attribute values: single quotes, normalised white space, references.
#guard tree? "<a b='x\ty&quot;&#10;'/>" == some (.elem "" "a" [⟨"", "b", "x y\"\n"⟩] [])
-- The `xml` prefix is always bound; a default namespace is inherited.
#guard tree? "<a xmlns=\"u\" xml:lang=\"en\"><b/></a>" ==
  some (.elem "u" "a" [⟨xmlNs, "lang", "en"⟩] [.elem "u" "b" [] []])

-- @tg: verifies:: [[openspec:xml#Hostile Input Rejected#Entity expansion refused]]
#guard errAt? "<!DOCTYPE x [<!ENTITY a \"aaaa\">]><x/>" == some 0
#guard errAt? "<?xml version=\"1.0\"?>\n<!DOCTYPE x [<!ENTITY a \"aaaa\">]><x/>" == some 22
-- Undeclared entities and prefixes, at their byte offsets (`é` is two bytes).
#guard errAt? "<x>&a;</x>" == some 3
#guard errAt? "<é>&a;</é>" == some 4
#guard errAt? "<x><y:z/></x>" == some 3
#guard errAt? "<x a='1' a='2'/>" == some 0
#guard errAt? "<x></y>" == some 5

-- @tg: verifies:: [[openspec:xml#Total Parser#No partial definitions]]
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let bad := env.constants.toList.filterMap fun (n, ci) =>
    if (`Harel.Xml).isPrefixOf n && !n.isInternal && (ci.isUnsafe || ci matches .opaqueInfo _)
    then some n
    else none
  unless bad.isEmpty do throwError m!"partial or unsafe declarations in Harel.Xml: {bad}"

-- @tg: verifies:: [[openspec:xml#Normal-Form Print#Attribute namespace bound locally]]
#guard print (.elem "" "a" [⟨"v", "k", "1"⟩] []) == "<a xmlns=\"\" xmlns:n=\"v\" n:k=\"1\"/>"

/-- A tree using every printer feature: namespaces, the `xml` prefix, escapes, nesting. -/
def sample : XmlTree :=
  .elem "u" "a" [⟨"", "id", "x\"y\n\t<&>"⟩, ⟨"v", "k", "1"⟩, ⟨xmlNs, "lang", "en"⟩, ⟨"w", "k", "2"⟩]
    [.text "hi <&> \r\n]]>", .elem "" "b" [⟨"v", "q", ""⟩] [.elem "u" "c" [] []], .text "é"]

-- @tg: verifies:: [[openspec:xml#XML Round Trip#Round trip]]
example : parse (print sample) = .ok sample := parse_print sample (by decide)
#guard tree? (print sample) == some sample
example (t : XmlTree) (h : WFXml t) : parse (print t) = .ok t := parse_print t h
example (s : String) (t : XmlTree) (h : parse s = .ok t) : WFXml t := parse_wf h

end XmlTests
