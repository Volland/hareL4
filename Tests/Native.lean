import Harel.Native
import Harel.Scxml

/-! Tests for the `native-datamodel` capability (milestone M3: the dynamic datamodel). -/

open Harel.Core Harel.Native

namespace NativeTests

def ctx : Ctx := ⟨fun s => s == "a"⟩

def store : Store :=
  { data := [("x", .int 2), ("s", .str "ab"), ("l", .list [.int 1, .int 2, .int 3]),
      ("r", .record [("f", .int 7)]), ("u", .null)], sessionid := "sid", name := .str "chart" }

/-- The value of an expression, or the error message. -/
def ev (t : String) : Except String Value := (evalE store ctx (Expr.ofSrc t)).mapError (·.message)

def is (t : String) (v : Value) : Bool :=
  match ev t with
  | .ok w => w == v
  | .error _ => false

def fails (t : String) : Bool := (ev t).toOption.isNone

#guard is "1 + 2 * 3" (.int 7)
#guard is "(1 + 2) * 3" (.int 9)
#guard is "x + 1 == 3 && s == 'ab'" (.bool true)
#guard is "'a' + \"b\"" (.str "ab")
#guard is "l[1] + r.f" (.int 9)
#guard is "r['f']" (.int 7)
#guard is "r.g" .null
#guard is "u == null" (.bool true)
#guard is "!(x < 2) || false" (.bool true)
#guard is "In('a') && !In('b')" (.bool true)
#guard is "len(concat(l, [4]))" (.int 4)
#guard is "'f' in r && 2 in l" (.bool true)
#guard is "[1, {'k': 'v'}]" (.list [.int 1, .record [("k", .str "v")]])
#guard is "-x" (.int (-2))
#guard is "x === 2 && x !== 3" (.bool true)
#guard is "_sessionid" (.str "sid")
#guard is "_name" (.str "chart")
#guard is "_ioprocessors['http://www.w3.org/TR/scxml/#SCXMLEventProcessor'].location"
  (.str "#_scxml_sid")

-- @tg: verifies:: [[openspec:native-datamodel#Native Values And Expressions#Run-time type error]]
#guard fails "\"a\" + 1"
#guard fails "y"
-- @tg: verifies:: [[openspec:native-datamodel#Native Codec#Illegal expression]]
#guard fails "1 +"
#guard fails "return"
#guard fails "x.f"
#guard fails "1 / 0"
#guard fails "x && true"

-- Conditions must be Booleans; a condition never changes the store.
#guard match (Native.evalCond store ctx (Expr.ofSrc "x")).1 with
  | .error _ => true
  | .ok _ => false
example : Native.ReadOnlyCond := readOnlyCond

/-- The store after assigning `v` (an expression) to `l`. -/
def assigned (l v : String) : Option Store :=
  match evalE store ctx (Expr.ofSrc v) with
  | .ok w => match Native.assign store ctx (Loc.ofSrc l) w with
    | (.ok (), s) => some s
    | (.error _, _) => none
  | .error _ => none

def readAfter (l v r : String) : Option Value :=
  (assigned l v).bind fun s => (evalE s ctx (Expr.ofSrc r)).toOption

#guard readAfter "x" "x + 1" "x" == some (.int 3)
#guard readAfter "r.f" "'new'" "r" == some (.record [("f", .str "new")])
#guard readAfter "r.g" "1" "r.g" == some (.int 1)
#guard readAfter "l[0]" "9" "l" == some (.list [.int 9, .int 2, .int 3])
#guard (assigned "nowhere" "1").isNone
#guard (assigned "foo.bar.baz" "1").isNone
#guard (assigned "_sessionid" "'x'").isNone
#guard (assigned "_event" "1").isNone
#guard (assigned "l[5]" "1").isNone

-- Inline text: a constant is its value, anything else a string with normalised whitespace.
-- @tg: verifies:: [[openspec:native-datamodel#Native Inline Text#Number and string]]
#guard contentValue " 123 " == .int 123
#guard contentValue "[1, 2]" == .list [.int 1, .int 2]
#guard contentValue "\nthis  is \na string " == .str "this is a string"
#guard contentValue "foo" == .str "foo"

-- The event's fields are all bound; absent ones are `null`.
#guard eventValue { name := "e", type := .external } ==
  .record [("name", .str "e"), ("type", .str "external"), ("sendid", .null), ("origin", .null),
    ("origintype", .null), ("invokeid", .null), ("data", .null)]

-- The codec keeps the source text.
example (e : Native.Expr) :
    DmCodec.parseExpr (D := Native) (DmCodec.printExpr e) = .ok e := LawfulDmCodec.parse_printExpr e

/-- A Native document imported and started: the active state ids. -/
def startIds (body : String) : Option (List String) :=
  match Harel.Scxml.parse (D := Native) ("<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" " ++
      "datamodel=\"native\" initial=\"s0\">" ++ body ++ "</scxml>") with
  | .ok c =>
    if h : WellFormed c then
      match Interp.start 100 .appendixD ⟨c, h⟩ with
      | .ok s _ => some (s.config.toList.map fun i => (WFChart.state ⟨c, h⟩ i).id)
      | .outOfFuel => none
    else none
  | .error _ => none

-- @tg: verifies:: [[openspec:native-datamodel#Untyped Charts Still Run#Imported chart without types]]
#guard startIds ("<datamodel><data id=\"Var1\" expr=\"0\"/></datamodel>" ++
  "<state id=\"s0\"><onentry><assign location=\"Var1\" expr=\"Var1 + 1\"/>" ++
  "<assign location=\"Var1\" expr=\"'a' + 1\"/></onentry>" ++
  "<transition event=\"error.execution\" cond=\"Var1 == 1\" target=\"pass\"/>" ++
  "<transition event=\"*\" target=\"fail\"/></state>" ++
  "<final id=\"pass\"/><final id=\"fail\"/>") == some ["", "pass"]

end NativeTests
