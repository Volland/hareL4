import Harel.Scxml.Import

/-!
# SCXML text

`parse` reads SCXML text with the proven XML parser and imports the tree. An import error names
an element by its preorder index; `startOffsets` finds the byte offset of each start tag, so the
error is reported at the offending element's `<`.
-/

namespace Harel.Scxml

open Harel.Core

/-- An SCXML parse error: a byte offset and a message. -/
structure ParseError where
  offset : Nat
  msg : String
deriving Repr

/-- Skip past `term`, counting bytes from `o`. -/
def skipTo (term : List Char) : Nat → Nat → List Char → Nat × List Char
  | 0, o, cs => (o, cs)
  | _ + 1, o, [] => (o, [])
  | n + 1, o, c :: cs =>
    match Harel.Xml.expect term (c :: cs) with
    | some r => (o + (term.map Char.utf8Size).sum, r)
    | none => skipTo term n (o + c.utf8Size) cs

/-- Skip a start tag after its name, past quoted attribute values, to just after `>`. -/
def skipTag : Nat → Nat → Option Char → List Char → Nat × List Char
  | 0, o, _, cs => (o, cs)
  | _ + 1, o, _, [] => (o, [])
  | n + 1, o, none, c :: cs =>
    if c == '>' then (o + 1, cs)
    else if c == '"' || c == '\'' then skipTag n (o + 1) (some c) cs
    else skipTag n (o + c.utf8Size) none cs
  | n + 1, o, some q, c :: cs =>
    skipTag n (o + c.utf8Size) (if c == q then none else some q) cs

/-- The byte offsets of the start tags of a document's elements, in document order. -/
def scanTags : Nat → Nat → List Char → List Nat
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, o, '<' :: cs =>
    match cs with
    | '!' :: '-' :: '-' :: r => let (o', r') := skipTo ['-', '-', '>'] r.length (o + 4) r; scanTags n o' r'
    | '!' :: '[' :: r => let (o', r') := skipTo [']', ']', '>'] r.length (o + 3) r; scanTags n o' r'
    | '?' :: r => let (o', r') := skipTo ['?', '>'] r.length (o + 2) r; scanTags n o' r'
    | '!' :: r | '/' :: r => let (o', r') := skipTo ['>'] r.length (o + 2) r; scanTags n o' r'
    | r => let (o', r') := skipTag r.length (o + 1) none r; o :: scanTags n o' r'
  | n + 1, o, c :: cs => scanTags n (o + c.utf8Size) cs

/-- The byte offsets of a document's start tags. -/
def startOffsets (s : String) : List Nat := scanTags (s.toList.length + 1) 0 s.toList

variable {D : Datamodel} [DmCodec D]

/-- Parse SCXML text into a chart, reporting errors at byte offsets. -/
-- @tg: implements:: [[openspec:scxml-format#SCXML Import]]
def parse (s : String) : Except ParseError (Chart D) :=
  match Harel.Xml.parse s with
  | .error e => .error ⟨e.offset, e.msg⟩
  | .ok t =>
    match «elab» (D := D) t with
    | .ok c => .ok c
    | .error e => .error ⟨((startOffsets s)[e.elem]?).getD 0, e.msg⟩

end Harel.Scxml
