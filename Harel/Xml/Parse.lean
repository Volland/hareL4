import Harel.Xml.Basic

/-!
# The parser

A recursive-descent parser over the characters of the document. It reads an optional XML
declaration, comments, processing instructions, one element with attributes, namespace
declarations, character data, CDATA sections, the five predefined entity references and numeric
character references; it normalises line ends and attribute white space as XML 1.0 requires,
resolves namespaces, and drops comments and processing instructions. A DOCTYPE, any other entity
reference and an undeclared prefix are errors, reported at their byte offset. Every function is
total: loops over characters are bounded by the input length and element nesting by a fuel
argument that the input length bounds.
-/

namespace Harel.Xml

/-- An error: the input remaining where it was found, and a message. -/
structure PErr where
  rest : List Char
  msg : String

/-- Fail at `rest`. -/
def fail {α : Type} (rest : List Char) (msg : String) : Except PErr α := .error ⟨rest, msg⟩

/-! ## Lexical pieces -/

/-- The longest prefix of name characters. -/
def takeName : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if isNameChar c then ((c :: (takeName cs).1), (takeName cs).2) else ([], c :: cs)

/-- An `NCName`. -/
def ncname : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs => if isNameStartChar c then some (takeName (c :: cs)) else none

/-- A qualified name `prefix:local` or `local`. -/
def qname (cs : List Char) : Option (QName × List Char) :=
  match ncname cs with
  | none => none
  | some (a, r) =>
    match r with
    | c :: r' =>
      if c == ':' then
        match ncname r' with
        | some (b, r'') => some ((some a, b), r'')
        | none => none
      else some ((none, a), r)
    | [] => some ((none, a), [])

/-- Skip white space. -/
def skipWs : List Char → List Char
  | [] => []
  | c :: cs => if isWs c then skipWs cs else c :: cs

/-- Expect a literal. -/
def expect : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | c :: s, d :: cs => if c == d then expect s cs else none
  | _ :: _, [] => none

/-- The longest prefix of characters satisfying `p`. -/
def takeWhileP (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then (c :: (takeWhileP p cs).1, (takeWhileP p cs).2) else ([], c :: cs)

/-- The value of a hexadecimal digit. -/
def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The number written by digits in a base (16 or 10). -/
def digitsVal (base : Nat) : List Char → Option Nat :=
  List.foldl (fun acc c => acc.bind fun a => (hexVal c).bind fun d =>
    if d < base then some (base * a + d) else none) (some 0)

/-- A numeric character reference after `&#` or `&#x`, up to and including `;`. -/
def numRef (base : Nat) (r : List Char) : Except String (Char × List Char) :=
  match takeWhileP (fun c => (hexVal c).isSome) r with
  | ([], _) => .error "empty character reference"
  | (ds, ';' :: r') =>
    match digitsVal base ds with
    | some v => if v < 0x110000 && isXmlChar (Char.ofNat v) then .ok (Char.ofNat v, r')
      else .error "character reference to an illegal character"
    | none => .error "malformed character reference"
  | _ => .error "unterminated character reference"

/-- A reference after `&`: one of the five predefined entities or a character reference. -/
def decodeRef : List Char → Except String (Char × List Char)
  | 'a' :: 'm' :: 'p' :: ';' :: r => .ok ('&', r)
  | 'l' :: 't' :: ';' :: r => .ok ('<', r)
  | 'g' :: 't' :: ';' :: r => .ok ('>', r)
  | 'q' :: 'u' :: 'o' :: 't' :: ';' :: r => .ok ('"', r)
  | 'a' :: 'p' :: 'o' :: 's' :: ';' :: r => .ok ('\'', r)
  | '#' :: 'x' :: r => numRef 16 r
  | '#' :: r => numRef 10 r
  | _ => .error "undeclared entity reference"

/-- Prepend a character to a successful result. -/
def consOk (c : Char) : Except PErr (List Char × List Char) → Except PErr (List Char × List Char)
  | .ok (t, r) => .ok (c :: t, r)
  | .error e => .error e

/-- Character data up to the next `<` (or the end), with references decoded and line ends
normalised. -/
def textRun : Nat → List Char → Except PErr (List Char × List Char)
  | 0, cs => fail cs "input too long"
  | _ + 1, [] => .ok ([], [])
  | n + 1, c :: cs =>
    if c == '<' then .ok ([], c :: cs)
    else if c == '&' then
      match decodeRef cs with
      | .ok (d, r) => consOk d (textRun n r)
      | .error m => fail (c :: cs) m
    else if c == '\r' then
      match cs with
      | '\n' :: r => consOk '\n' (textRun n r)
      | _ => consOk '\n' (textRun n cs)
    else if c == ']' && cs.take 2 == [']', '>'] then fail (c :: cs) "']]>' in character data"
    else if isXmlChar c then consOk c (textRun n cs)
    else fail (c :: cs) "illegal character"

/-- An attribute value after its opening quote `q`, up to and including the closing quote, with
references decoded and white space normalised. -/
def attrVal : Nat → Char → List Char → Except PErr (List Char × List Char)
  | 0, _, cs => fail cs "input too long"
  | _ + 1, _, [] => fail [] "unterminated attribute value"
  | n + 1, q, c :: cs =>
    if c == q then .ok ([], cs)
    else if c == '<' then fail (c :: cs) "'<' in an attribute value"
    else if c == '&' then
      match decodeRef cs with
      | .ok (d, r) => consOk d (attrVal n q r)
      | .error m => fail (c :: cs) m
    else if c == '\r' then
      match cs with
      | '\n' :: r => consOk ' ' (attrVal n q r)
      | _ => consOk ' ' (attrVal n q cs)
    else if c == '\t' || c == '\n' then consOk ' ' (attrVal n q cs)
    else if isXmlChar c then consOk c (attrVal n q cs)
    else fail (c :: cs) "illegal character"

/-- Skip to just after the terminator `term`. -/
def skipPast (term : List Char) (what : String) : Nat → List Char → Except PErr (List Char)
  | 0, cs => fail cs "input too long"
  | _ + 1, [] => fail [] s!"unterminated {what}"
  | n + 1, c :: cs =>
    match expect term (c :: cs) with
    | some r => .ok r
    | none => skipPast term what n cs

/-- The text of a CDATA section, up to and including `]]>`, with line ends normalised. -/
def cdata : Nat → List Char → Except PErr (List Char × List Char)
  | 0, cs => fail cs "input too long"
  | _ + 1, [] => fail [] "unterminated CDATA section"
  | n + 1, c :: cs =>
    match expect [']', ']', '>'] (c :: cs) with
    | some r => .ok ([], r)
    | none =>
      if c == '\r' then
        match cs with
        | '\n' :: r => consOk '\n' (cdata n r)
        | _ => consOk '\n' (cdata n cs)
      else if isXmlChar c then consOk c (cdata n cs) else fail (c :: cs) "illegal character"

/-- The attributes of a start tag, up to `/` or `>`; each is preceded by white space. -/
def attrs : Nat → List Char → Except PErr (List RawAttr × List Char)
  | 0, cs => fail cs "input too long"
  | n + 1, cs =>
    match skipWs cs with
    | [] => fail [] "unterminated start tag"
    | c :: r =>
      if c == '/' || c == '>' then .ok ([], c :: r)
      else if (cs.head?.map isWs) != some true then fail cs "expected white space"
      else match qname (c :: r) with
      | none => fail (c :: r) "expected an attribute name"
      | some (qn, r) =>
        match skipWs r with
        | '=' :: r =>
          match skipWs r with
          | q :: r =>
            if q == '"' || q == '\'' then
              match attrVal (r.length + 1) q r with
              | .error e => .error e
              | .ok (v, r) =>
                match attrs n r with
                | .error e => .error e
                | .ok (as, r) => .ok ((qn, v) :: as, r)
            else fail (q :: r) "expected a quote"
          | [] => fail [] "expected a quote"
        | r => fail r "expected '='"

/-! ## Namespaces -/

/-- In-scope namespace bindings, innermost first: prefix (`[]` for the default) and URI. -/
abbrev Scope := List (List Char × String)

/-- The URI bound to a prefix; `xml` is always bound. -/
def lookupNs (scope : Scope) (p : List Char) : Option String :=
  if p == xmlL then some xmlNs else (scope.find? (·.1 == p)).map (·.2)

/-- The namespace declarations among raw attributes, as bindings. -/
def declsOf : List RawAttr → Except String Scope
  | [] => .ok []
  | ((none, l), v) :: as =>
    if l == xmlnsL then
      match declsOf as with
      | .ok ds => .ok (([], String.ofList v) :: ds)
      | .error m => .error m
    else declsOf as
  | ((some p, l), v) :: as =>
    if p == xmlnsL then
      if v.isEmpty then .error "empty namespace declaration"
      else if l == xmlnsL || String.ofList v == xmlnsNs then .error "reserved namespace"
      else if (l == xmlL) != (String.ofList v == xmlNs) then .error "the xml prefix is reserved"
      else
        match declsOf as with
        | .ok ds => .ok ((l, String.ofList v) :: ds)
        | .error m => .error m
    else declsOf as

/-- Resolve the regular attributes, skipping namespace declarations. -/
def resolveAttrs (scope : Scope) : List RawAttr → Except String (List Attr)
  | [] => .ok []
  | ((none, l), v) :: as =>
    if l == xmlnsL then resolveAttrs scope as
    else
      match resolveAttrs scope as with
      | .ok r => .ok (⟨"", String.ofList l, String.ofList v⟩ :: r)
      | .error m => .error m
  | ((some p, l), v) :: as =>
    if p == xmlnsL then resolveAttrs scope as
    else
      match lookupNs scope p with
      | some u =>
        match resolveAttrs scope as with
        | .ok r => .ok (⟨u, String.ofList l, String.ofList v⟩ :: r)
        | .error m => .error m
      | none => .error "undeclared namespace prefix"

/-- The namespace of an element with prefix `p?`: the default namespace (`""` if none) or the
prefix's binding. -/
def elemNs (scope : Scope) : Option (List Char) → Option String
  | none => some (((scope.find? (·.1 == [])).map (·.2)).getD "")
  | some p => lookupNs scope p

/-- Resolve a start tag: the new scope, the element's namespace and local name, its attributes. -/
def resolveStart (scope : Scope) (qn : QName) (raw : List RawAttr) :
    Except String (Scope × String × String × List Attr) :=
  match declsOf raw with
  | .error m => .error m
  | .ok ds =>
    if (ds.map (·.1)).Nodup then
      match elemNs (ds ++ scope) qn.1 with
      | none => .error "undeclared namespace prefix"
      | some ns =>
        match resolveAttrs (ds ++ scope) raw with
        | .error m => .error m
        | .ok as => .ok (ds ++ scope, ns, String.ofList qn.2, as)
    else .error "duplicate namespace declaration"

/-! ## Elements and content -/

/-- Append character data to the children, merging with a preceding text node. -/
def pushText (acc : List XmlTree) (t : List Char) : List XmlTree :=
  if t.isEmpty then acc
  else match acc.getLast? with
    | some (.text s) => acc.dropLast ++ [.text (s ++ String.ofList t)]
    | _ => acc ++ [.text (String.ofList t)]

mutual
/-- An element, from its `<` to the end of its end tag. -/
def element : Nat → Scope → List Char → Except PErr (XmlTree × List Char)
  | 0, _, cs => fail cs "elements nested too deeply"
  | n + 1, scope, cs =>
    match cs with
    | '<' :: r =>
      match qname r with
      | none => fail r "expected an element name"
      | some (qn, r) =>
        match attrs (r.length + 1) r with
        | .error e => .error e
        | .ok (raw, r) =>
          match resolveStart scope qn raw with
          | .error m => fail cs m
          | .ok (scope', ns, name, as) =>
            match r with
            | '/' :: '>' :: r => .ok (.elem ns name as [], r)
            | '>' :: r =>
              match content n scope' [] r with
              | .error e => .error e
              | .ok (kids, r) =>
                match r with
                | '<' :: '/' :: r =>
                  match qname r with
                  | some (qn', r') =>
                    if qn' == qn then
                      match skipWs r' with
                      | '>' :: r'' => .ok (.elem ns name as kids, r'')
                      | r'' => fail r'' "expected '>'"
                    else fail r "mismatched end tag"
                  | none => fail r "expected an element name"
                | r => fail r "expected an end tag"
            | r => fail r "expected '>' or '/>'"
    | _ => fail cs "expected '<'"
/-- The content of an element, up to its end tag `</`. -/
def content : Nat → Scope → List XmlTree → List Char → Except PErr (List XmlTree × List Char)
  | 0, _, _, cs => fail cs "too much content"
  | n + 1, scope, acc, cs =>
    match textRun (cs.length + 1) cs with
    | .error e => .error e
    | .ok (t, r) =>
      let acc := pushText acc t
      match r with
      | '<' :: c :: r' =>
        if isNameStartChar c then
          match element n scope ('<' :: c :: r') with
          | .ok (e, r'') => content n scope (acc ++ [e]) r''
          | .error e => .error e
        else if c == '/' then .ok (acc, '<' :: '/' :: r')
        else if c == '?' then
          match skipPast ['?', '>'] "processing instruction" (r'.length + 1) r' with
          | .ok r'' => content n scope acc r''
          | .error e => .error e
        else if c == '!' then
          match r' with
          | '-' :: '-' :: r'' =>
            match skipPast ['-', '-', '>'] "comment" (r''.length + 1) r'' with
            | .ok r''' => content n scope acc r'''
            | .error e => .error e
          | '[' :: 'C' :: 'D' :: 'A' :: 'T' :: 'A' :: '[' :: r'' =>
            match cdata (r''.length + 1) r'' with
            | .ok (t', r''') => content n scope (pushText acc t') r'''
            | .error e => .error e
          | _ => fail ('<' :: '!' :: r') "declarations are not allowed here"
        else fail (c :: r') "expected an element name"
      | r => fail r "unclosed element"
end

/-! ## Documents -/

/-- Skip white space, comments and processing instructions; a DOCTYPE is an error. -/
def misc : Nat → List Char → Except PErr (List Char)
  | 0, cs => fail cs "input too long"
  | n + 1, cs =>
    match skipWs cs with
    | '<' :: c :: r =>
      if c == '!' then
        match r with
        | '-' :: '-' :: r' =>
          match skipPast ['-', '-', '>'] "comment" (r'.length + 1) r' with
          | .ok r'' => misc n r''
          | .error e => .error e
        | _ => fail ('<' :: '!' :: r) "DOCTYPE declarations are not supported"
      else if c == '?' then
        match skipPast ['?', '>'] "processing instruction" (r.length + 1) r with
        | .ok r' => misc n r'
        | .error e => .error e
      else .ok ('<' :: c :: r)
    | r => .ok r

/-- Skip the XML declaration, if the document starts with one. -/
def xmlDecl (cs : List Char) : Except PErr (List Char) :=
  match cs with
  | '<' :: c :: r =>
    if c == '?' then
      match r with
      | 'x' :: 'm' :: 'l' :: w :: r' =>
        if isWs w then skipPast ['?', '>'] "XML declaration" (r'.length + 1) r' else .ok cs
      | _ => .ok cs
    else .ok cs
  | _ => .ok cs

/-- A document: an optional XML declaration, then one element among comments, processing
instructions and white space. Every loop below it is bounded by fuel. -/
-- @tg: implements:: [[openspec:xml#Total Parser]]
def document (cs : List Char) : Except PErr XmlTree :=
  match xmlDecl cs with
  | .error e => .error e
  | .ok r =>
    match misc (r.length + 1) r with
    | .error e => .error e
    | .ok r =>
      match element (r.length + 1) [] r with
      | .error e => .error e
      | .ok (t, r) =>
        match misc (r.length + 1) r with
        | .error e => .error e
        | .ok r => if r.isEmpty then .ok t else fail r "content after the document element"

/-- A parse error: the byte offset where it was found and a message. -/
structure ParseError where
  offset : Nat
  msg : String
deriving Repr

/-- The byte offset of the suffix `rest` of `input`. -/
def byteOffset (input rest : List Char) : Nat :=
  ((input.take (input.length - rest.length)).map Char.utf8Size).sum

/-- Parse an XML document into a well-formed tree. -/
-- @tg: implements:: [[openspec:xml#XML Subset]]
-- @tg: implements:: [[openspec:xml#Hostile Input Rejected]]
def parse (s : String) : Except ParseError XmlTree :=
  match document s.toList with
  | .error e => .error ⟨byteOffset s.toList e.rest, e.msg⟩
  | .ok t => if wfXml t then .ok t else .error ⟨0, "the document is not well formed"⟩

end Harel.Xml
