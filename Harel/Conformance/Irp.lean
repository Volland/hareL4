import Harel.Native
import Harel.Scxml
import Harel.System

/-!
# The W3C IRP suite, run natively

An IRP test is an SCXML document written with the conformance vocabulary (`conf:` attributes and
elements, namespace `http://www.w3.org/2005/scxml-conformance`), which each datamodel translates
into its own expressions. `translate` is that translation for the Native datamodel, on the XML
tree; it follows the meaning of each name in the W3C's `confEcma.xsl` and fails on a name it
does not know.

`runTest` loads a test and the files beside it, translates them, and runs the test as a system
(`Harel.System`) with the Native datamodel. The test passes when the root session logs
`Outcome` `'pass'`, which `<conf:pass/>` does on entry.
-/

namespace Harel.Conformance.Irp

open Harel.Xml Harel.Core Harel.Native Harel.System

/-- The conformance vocabulary's namespace. -/
def confNs : String := "http://www.w3.org/2005/scxml-conformance"

/-- The SCXML namespace. -/
def scNs : String := "http://www.w3.org/2005/07/scxml"

/-- An attribute in no namespace. -/
def attr (name value : String) : Attr := ⟨"", name, value⟩

/-- An SCXML element. -/
def el (name : String) (attrs : List Attr) (kids : List XmlTree) : XmlTree :=
  .elem scNs name attrs kids

/-- The data item a test numbers `v`. -/
def var (v : String) : String := "Var" ++ v

/-- Space-separated test numbers as data item names. -/
def vars (v : String) : String :=
  " ".intercalate (((v.splitOn " ").filter (· != "")).map var)

/-- `n`, a comparison and the rest, as `1=1` or `4<=5`: the test's `([0-9]+)([=<>]=?)(.*)`. -/
def splitIdOp (v : String) : Option (String × String × String) :=
  let cs := v.toList
  let ds := cs.takeWhile Char.isDigit
  match ds, cs.dropWhile Char.isDigit with
  | [], _ => none
  | _, c :: '=' :: r =>
    if c == '=' || c == '<' || c == '>' then some (String.ofList ds, String.ofList [c, '='], String.ofList r)
    else none
  | _, c :: r =>
    if c == '=' || c == '<' || c == '>' then some (String.ofList ds, String.singleton c, String.ofList r)
    else none
  | _, [] => none

/-- A comparison operator in Native: `=` is equality. -/
def eqOp (op : String) : String := if op == "=" || op == "===" then "==" else op

/-- Two word parts around a separator, as `1 2` or `1=2`. -/
def splitWords (v : String) : Option (String × String) :=
  let cs := v.toList
  let w := cs.takeWhile fun c => c.isAlphanum || c == '_'
  let r := (cs.dropWhile fun c => c.isAlphanum || c == '_').dropWhile fun c => !(c.isAlphanum || c == '_')
  if w.isEmpty || r.isEmpty then none else some (String.ofList w, String.ofList r)

/-- The Native attributes that a `conf:` attribute stands for. -/
def confAttr (name v : String) : Except String (List Attr) :=
  let one (n x : String) : Except String (List Attr) := .ok [attr n x]
  let cmp (f : String → String → String → String) : Except String (List Attr) :=
    match splitIdOp v with
    | some (n, op, rest) => one "cond" (f n (eqOp op) rest)
    | none => .error s!"conf:{name}=\"{v}\" is not a comparison"
  match name with
  | "datamodel" => one "datamodel" "native"
  | "targetpass" => one "target" "pass"
  | "targetfail" => one "target" "fail"
  | "id" => one "id" (var v)
  | "location" => one "location" (var v)
  | "name" => one "name" (var v)
  | "idlocation" => one "idlocation" (var v)
  | "arrayVar" | "arrayTextVar" => one "array" (var v)
  | "item" => one "item" (var v)
  | "index" => one "index" (var v)
  | "varExpr" | "varChildExpr" => one "expr" (var v)
  | "namelist" => one "namelist" (vars v)
  | "targetVar" | "targetExpr" => one "targetexpr" (var v)
  | "eventExpr" => one "eventexpr" (var v)
  | "typeExpr" => one "typeexpr" (var v)
  | "sendIDExpr" => one "sendidexpr" (var v)
  | "srcExpr" => one "srcexpr" (var v)
  | "delayFromVar" => one "delayexpr" (var v)
  | "expr" | "systemVarExpr" => one "expr" v
  | "quoteExpr" => one "expr" ("'" ++ v ++ "'")
  | "systemVarLocation" => one "location" v
  | "delay" => one "delayexpr" ("'" ++ v ++ "s'")
  | "eventField" => one "expr" ("_event." ++ v)
  | "eventName" => one "expr" "_event.name"
  | "eventType" => one "expr" "_event.type"
  | "eventSendid" => one "expr" "_event.sendid"
  | "eventRaw" => one "expr" "_event.raw"
  | "eventDataFieldValue" | "eventDataParamValue" => one "expr" ("_event.data." ++ v)
  | "eventDataNamelistValue" => one "expr" ("_event.data." ++ var v)
  | "varNonexistentStruct" => one "expr" (var v ++ ".bar")
  | "scxmlEventIOLocation" =>
    one "expr" "_ioprocessors['http://www.w3.org/TR/scxml/#SCXMLEventProcessor'].location"
  | "illegalExpr" => one "expr" "return"
  | "illegalArray" => one "expr" "7"
  | "illegalItem" => one "item" "'continue'"
  | "illegalTarget" => one "target" "baz"
  | "unreachableTarget" => one "target" "#_scxml_foo"
  | "invalidLocation" => one "location" "foo.bar.baz "
  | "invalidNamelist" => one "namelist" "\"foo"
  | "invalidSendType" => one "type" "27"
  | "invalidSendTypeExpr" | "invalidSessionID" => one "expr" "27"
  | "scriptBadSrc" => one "src" "D:\\foo"
  | "true" => one "cond" "true"
  | "false" => one "cond" "false"
  | "nonBoolean" => one "cond" "return"
  | "inState" => one "cond" ("In('" ++ v ++ "')")
  | "isBound" => one "cond" (var v ++ " != null")
  | "unboundVar" | "noValue" => one "cond" (var v ++ " == null")
  | "systemVarIsBound" => one "cond" (v ++ " != null")
  | "emptyEventData" => one "cond" "_event.data == null"
  | "eventFieldHasNoValue" => one "cond" ("_event." ++ v ++ " == null")
  | "eventFieldsAreBound" =>
    one "cond" ("'name' in _event && 'type' in _event && 'sendid' in _event && " ++
      "'origin' in _event && 'origintype' in _event && 'invokeid' in _event && 'data' in _event")
  | "eventdataVal" => one "cond" ("_event.data == " ++ v)
  | "eventdataSomeVal" => one "cond" "_event.data == 123"
  | "idSomeVal" => one "cond" (var v ++ " == 123")
  | "eventNameVal" => one "cond" ("_event.name == '" ++ v ++ "'")
  | "nameVarVal" => one "cond" ("_name == '" ++ v ++ "'")
  | "originTypeEq" => one "cond" ("_event.origintype == '" ++ v ++ "'")
  | "idVal" | "idSystemVarVal" | "namelistIdVal" => cmp fun n op r => var n ++ " " ++ op ++ " " ++ r
  | "idQuoteVal" => cmp fun n op r => var n ++ " " ++ op ++ " '" ++ r ++ "'"
  | "compareIDVal" => cmp fun n op r => var n ++ " " ++ op ++ " " ++ var r
  | "eventvarVal" => cmp fun n op r => "_event.data." ++ var n ++ " " ++ op ++ " " ++ r
  | "VarEqVar" | "VarEqVarStruct" =>
    match splitWords v with
    | some (a, b) => one "cond" (var a ++ " == " ++ var b)
    | none => .error s!"conf:{name}=\"{v}\" is not two numbers"
  | "varPrefix" =>
    match splitWords v with
    | some (a, b) => one "cond" ("startsWith(" ++ var b ++ ", " ++ var a ++ ")")
    | none => .error s!"conf:{name}=\"{v}\" is not two numbers"
  | _ => .error s!"no Native translation for conf:{name}"

/-- The value of attribute `n`, or `""`. -/
def attrOf (attrs : List Attr) (n : String) : String :=
  ((attrs.find? (·.name == n)).map (·.value)).getD ""

/-- An `<assign>` of `expr` to the test's data item `v`. -/
def assignVar (v expr : String) : XmlTree := el "assign" [attr "location" (var v), attr "expr" expr] []

/-- The Native markup that a `conf:` element stands for; `top` when its parent is `<scxml>`. In
a document for the Null datamodel, which has no string expressions, the outcome is the `<log>`
label alone. -/
def confElem (top : Bool) (name : String) (attrs : List Attr) (null : Bool := false) :
    Except String (List XmlTree) :=
  let outcome (o : String) :=
    [el "final" [attr "id" o] [el "onentry" [] [el "log"
      (if null then [attr "label" ("Outcome " ++ o)] else [attr "label" "Outcome", attr "expr" ("'" ++ o ++ "'")]) []]]]
  match name with
  | "pass" => .ok (outcome "pass")
  | "fail" => .ok (outcome "fail")
  | "incrementID" => let v := attrOf attrs "id"; .ok [assignVar v (var v ++ " + 1")]
  | "sumVars" | "concatVars" =>
    let a := attrOf attrs "id1"; .ok [assignVar a (var a ++ " + " ++ var (attrOf attrs "id2"))]
  | "extendArray" => let v := attrOf attrs "id"; .ok [assignVar v ("concat(" ++ var v ++ ", [4])")]
  -- `var Var1 = 1`: a declaration at the top level, an assignment in executable content.
  | "script" =>
    if top then .ok [el "datamodel" [] [el "data" [attr "id" (var "1"), attr "expr" "1"] []]]
    else .ok [assignVar "1" "1"]
  | "contentFoo" => .ok [el "content" [] [.text "foo"]]
  | "someInlineVal" => .ok [.text "123"]
  | "array123" => .ok [.text "[1,2,3]"]
  | "sendToSender" =>
    .ok [el "send" [attr "event" (attrOf attrs "name"), attr "targetexpr" "_event.origin",
      attr "typeexpr" "_event.origintype"] []]
  | _ => .error s!"no Native translation for conf:{name}"

/-- The text of the file a `src="file:NAME"` names, among the test's files. -/
def fileOf (files : List (String × String)) (src : String) : Option String :=
  let name := if src.startsWith "file:" then String.ofList (src.toList.drop 5) else src
  let txml := if name.endsWith ".scxml" then String.ofList (name.toList.take (name.length - 6)) ++ ".txml"
    else name
  ((files.find? fun (n, _) => n == name || n == txml).map (·.2))

/-- Translate attributes: `conf:` ones to their Native meaning, the rest as they are. -/
def trAttrs : List Attr → Except String (List Attr)
  | [] => .ok []
  | a :: as => do
    let rest ← trAttrs as
    if a.ns == confNs then return (← confAttr a.name a.value) ++ rest
    else return a :: rest

mutual
/-- Translate a node; `top` when its parent is `<scxml>`. A `<data src>` naming one of the test's
files takes that file's text as its value. -/
def trNode (files : List (String × String)) (null top : Bool) :
    XmlTree → Except String (List XmlTree)
  | .text s => .ok [.text s]
  | .elem ns name attrs kids => do
    if ns == confNs then confElem top name attrs null
    else
      let attrs ← trAttrs attrs
      let kids ← trList files null (ns == scNs && name == "scxml") kids
      if ns == scNs && name == "data" then
        if let some src := attrs.find? (·.name == "src") then
          if let some text := fileOf files src.value then
            return [.elem ns name (attrs.filter (·.name != "src")) [.text text]]
      return [.elem ns name attrs kids]
/-- Translate nodes. -/
def trList (files : List (String × String)) (null top : Bool) :
    List XmlTree → Except String (List XmlTree)
  | [] => .ok []
  | t :: ts => do return (← trNode files null top t) ++ (← trList files null top ts)
end

/-- Whether a document is written for the Null datamodel (`datamodel="null"`). -/
def isNull : XmlTree → Bool
  | .elem _ _ attrs _ => attrs.any fun a => a.ns == "" && a.name == "datamodel" && a.value == "null"
  | .text _ => false

/-- Translate a test document and import it for datamodel `D`. -/
def loadFor (D : Datamodel) [DmCodec D] (files : List (String × String)) (text : String) :
    Except String (WFChart D) := do
  let t ← (Harel.Xml.parse text).mapError (fun e => s!"XML: {e.msg}")
  match ← trNode files (isNull t) false t with
  | [t'] =>
    let c ← (Harel.Scxml.«elab» (D := D) t').mapError (fun e => s!"import: {e.msg}")
    if h : WellFormed c then return ⟨c, h⟩ else .error "the chart is not well-formed"
  | _ => .error "the document is not one element"

/-- Translate a test document into a Native chart. -/
-- @tg: implements:: [[openspec:conformance#Native IRP Run]]
def loadWF (files : List (String × String)) (text : String) : Except String (WFChart Native) :=
  loadFor Native files text

/-- Inline `<content>` is written without the SCXML namespace it inherits; restore it. -/
def withNs (t : String) : String :=
  if t.startsWith "<scxml" then
    "<scxml xmlns=\"" ++ scNs ++ "\"" ++ String.ofList (t.toList.drop 6)
  else t

/-- The host of a test: children come from inline `<content>` or from the test's files, and
start with their invoke's params. -/
def host (files : List (String × String)) : Host Native where
  resolve src content :=
    match content, src with
    | some (.str t), _ => (loadWF files (withNs t)).toOption
    | _, some s => (fileOf files s).bind fun t => (loadWF files t).toOption
    | _, _ => none
  initStore sid c params :=
    { Store.initFor sid c.1.name with
      params := match params with | some (.record fs) => fs | _ => [] }

/-- Import, export and import again: the chart's SCXML text, and whether the second import
prints the same. Export normalises whitespace, attribute order, defaults and comments, so the
first import is compared with the second, not with the source text. -/
def normalisesFor (D : Datamodel) [DmCodec D] (c : Chart D) : Except String Bool :=
  let p := Harel.Scxml.print c
  match Harel.Scxml.parse (D := D) p with
  | .ok c' => .ok (Harel.Scxml.print c' == p)
  | .error e => .error s!"re-import: {e.msg}"

/-- `normalisesFor` on a document: an IRP test document (translated first, `irp`) or a plain
SCXML file, in the Null datamodel when it says so and the Native datamodel otherwise. `.error`
when the document does not import; `.ok false` when the two imports differ. -/
-- @tg: implements:: [[openspec:scxml-format#Document Normalisation Tested]]
def normalises (files : List (String × String)) (irp : Bool) (text : String) : Except String Bool := do
  let t ← (Harel.Xml.parse text).mapError (fun e => s!"XML: {e.msg}")
  let null := isNull t
  if irp then
    if null then normalisesFor Null (← loadFor Null files text).1
    else normalisesFor Native (← loadFor Native files text).1
  else
    if null then normalisesFor Null (← (Harel.Scxml.parse (D := Null) text).mapError (·.msg))
    else normalisesFor Native (← (Harel.Scxml.parse (D := Native) text).mapError (·.msg))

/-- How a test ended. -/
inductive Verdict where
  | pass
  | fail (why : String)
deriving Repr, DecidableEq

/-- The microstep fuel of each macrostep and the step budget of a run. -/
def fuel : Nat := 10000
def budget : Nat := 20000

/-- Whether the root session logged outcome `o`: `Outcome` with value `'o'`, or (in the Null
datamodel) the label `Outcome o`. -/
def logged {V : Type} (isStr : V → String → Bool) (tr : List (Note V)) (o : String) : Bool :=
  tr.any fun
    | .log 0 (some l) v => (l == "Outcome" && v.any (isStr · o)) || l == "Outcome " ++ o
    | _ => false

/-- Run a chart as a system and read its outcome. -/
def verdict {D : Datamodel} (host : Host D) (isStr : D.Val → String → Bool) (c : WFChart D) :
    Verdict :=
  let (σ, stop) := runChart host fuel .appendixD budget c
  if logged isStr σ.trace "pass" then .pass
  else if logged isStr σ.trace "fail" then .fail "reached fail"
  else .fail s!"no outcome ({repr stop})"

/-- Run a test document with its sibling files, in the Native datamodel, or in the Null
datamodel when the document says so. -/
-- @tg: implements:: [[openspec:conformance#Native IRP Run]]
def runTest (files : List (String × String)) (text : String) : Verdict :=
  match Harel.Xml.parse text with
  | .ok t =>
    if isNull t then
      match loadFor Null files text with
      | .error e => .fail e
      | .ok c => verdict { resolve := fun _ _ => none, initStore := fun _ _ _ => Null.init }
          (fun _ _ => false) c
    else
      match loadWF files text with
      | .error e => .fail e
      | .ok c => verdict (host files) (fun (v : Value) o => v == .str o) c
  | .error e => .fail s!"XML: {e.msg}"

/-- Whether a `conf:` name has a Native translation. -/
-- @tg: implements:: [[openspec:native-datamodel#IRP Vocabulary Covered]]
def known (name : String) : Bool :=
  let ok {α : Type} : Except String α → Bool := fun
    | .ok _ => true
    | .error e => !e.startsWith "no Native translation"
  ok (confAttr name "1=2") || ok (confElem false name [])

/-- The `conf:` names of a document, attributes and elements. -/
def confNames : XmlTree → List String
  | .text _ => []
  | .elem ns name attrs kids =>
    (if ns == confNs then [name] else []) ++ (attrs.filter (·.ns == confNs)).map (·.name) ++
      confNamesList kids
where
  confNamesList : List XmlTree → List String
    | [] => []
    | t :: ts => confNames t ++ confNamesList ts

end Harel.Conformance.Irp
