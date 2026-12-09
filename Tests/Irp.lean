import Harel.Conformance

/-! Tests for the native IRP run (milestone M3): the `conf:` translation and a test run. -/

open Harel.Xml Harel.Conformance.Irp

namespace IrpTests

-- Comparisons read `n`, an operator and the rest.
#guard splitIdOp "1=1" == some ("1", "=", "1")
#guard splitIdOp "4<=5" == some ("4", "<=", "5")
#guard splitIdOp "x=1" == none

#guard (confAttr "idVal" "1=1").toOption == some [attr "cond" "Var1 == 1"]
#guard (confAttr "idQuoteVal" "2=s0").toOption == some [attr "cond" "Var2 == 's0'"]
#guard (confAttr "isBound" "4").toOption == some [attr "cond" "Var4 != null"]
#guard (confAttr "delay" "1").toOption == some [attr "delayexpr" "'1s'"]
#guard (confAttr "namelist" "1 2").toOption == some [attr "namelist" "Var1 Var2"]
#guard (confAttr "varPrefix" "2 1").toOption == some [attr "cond" "startsWith(Var1, Var2)"]

-- A name with no translation is reported.
-- @tg: verifies:: [[openspec:native-datamodel#IRP Vocabulary Covered#New conf name in the corpus]]
#guard !known "someNewName" && known "idVal" && known "pass" && known "incrementID"
#guard match confAttr "someNewName" "1" with
  | .error e => e == "no Native translation for conf:someNewName"
  | .ok _ => false

/-- An IRP-style document. -/
def doc (body : String) : String :=
  "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" " ++
  "xmlns:conf=\"http://www.w3.org/2005/scxml-conformance\" conf:datamodel=\"\" initial=\"s0\">" ++
  body ++ "<conf:pass/><conf:fail/></scxml>"

-- A test runs as a system and reaches `pass`.
-- @tg: verifies:: [[openspec:conformance#Native IRP Run#Mandatory test passes]]
#guard runTest [] (doc ("<datamodel><data conf:id=\"1\" conf:expr=\"0\"/></datamodel>" ++
  "<state id=\"s0\"><onentry><conf:incrementID id=\"1\"/><send event=\"go\" conf:delay=\"1\"/></onentry>" ++
  "<transition event=\"go\" conf:idVal=\"1=1\" conf:targetpass=\"\"/>" ++
  "<transition event=\"*\" conf:targetfail=\"\"/></state>")) == .pass

#guard runTest [] (doc ("<state id=\"s0\"><transition conf:false=\"\" conf:targetpass=\"\"/>" ++
  "<transition conf:targetfail=\"\"/></state>")) == .fail "reached fail"

-- An invoked child gets its params over its own `<data>`.
-- @tg: verifies:: [[openspec:native-datamodel#Invoke Params Override Data#Param overrides data]]
#guard runTest [] (doc ("<state id=\"s0\"><invoke type=\"scxml\"><param name=\"Var1\" expr=\"5\"/><content>" ++
  "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" datamodel=\"native\" initial=\"c\">" ++
  "<datamodel><data id=\"Var1\" expr=\"0\"/></datamodel>" ++
  "<state id=\"c\"><transition cond=\"Var1 == 5\" target=\"cf\"/></state><final id=\"cf\"/></scxml>" ++
  "</content></invoke><transition event=\"done.invoke\" conf:targetpass=\"\"/>" ++
  "<transition event=\"*\" conf:targetfail=\"\"/></state>")) == .pass

end IrpTests
