/-!
# Native values

hareL4's own datamodel computes with six kinds of value: `null` (the one representation of
absence: an unbound data item, a missing field, an event without data), Booleans, integers,
strings, lists and records. Records keep their fields in order.
-/

namespace Harel.Native

/-- A Native value. -/
inductive Value where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  | list (vs : List Value)
  | record (fs : List (String × Value))
deriving Repr, Inhabited

mutual
/-- Structural equality of values; records compare field by field, in order. -/
def Value.beq : Value → Value → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .list a, .list b => Value.beqList a b
  | .record a, .record b => Value.beqFields a b
  | _, _ => false
/-- Equality of value lists. -/
def Value.beqList : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => Value.beq a b && Value.beqList as bs
  | _, _ => false
/-- Equality of record fields. -/
def Value.beqFields : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (k, a) :: as, (l, b) :: bs => k == l && Value.beq a b && Value.beqFields as bs
  | _, _ => false
end

instance : BEq Value := ⟨Value.beq⟩

/-- A string literal in Native syntax: single quotes, with `\\` and `\'` escaped. -/
def quote (s : String) : String :=
  "'" ++ s.foldl (fun acc c => acc ++ match c with
    | '\\' => "\\\\"
    | '\'' => "\\'"
    | '\n' => "\\n"
    | c => c.toString) "" ++ "'"

mutual
/-- A value written in Native syntax (which reads back as the same value). -/
def Value.render : Value → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int i => toString i
  | .str s => quote s
  | .list vs => "[" ++ Value.renderList vs ++ "]"
  | .record fs => "{" ++ Value.renderFields fs ++ "}"
/-- Values separated by commas. -/
def Value.renderList : List Value → String
  | [] => ""
  | [v] => Value.render v
  | v :: vs => Value.render v ++ ", " ++ Value.renderList vs
/-- Fields separated by commas. -/
def Value.renderFields : List (String × Value) → String
  | [] => ""
  | [(k, v)] => quote k ++ ": " ++ Value.render v
  | (k, v) :: fs => quote k ++ ": " ++ Value.render v ++ ", " ++ Value.renderFields fs
end

instance : ToString Value := ⟨Value.render⟩

/-- The field `k` of a record's fields. -/
def lookupField (k : String) : List (String × Value) → Option Value
  | [] => none
  | (k', v) :: fs => if k == k' then some v else lookupField k fs

/-- Set field `k`, in place when it exists and at the end otherwise. -/
def setField (k : String) (v : Value) : List (String × Value) → List (String × Value)
  | [] => [(k, v)]
  | (k', w) :: fs => if k == k' then (k, v) :: fs else (k', w) :: setField k v fs

end Harel.Native
