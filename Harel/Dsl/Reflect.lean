import Harel.Scxml.File
import Harel.Native

/-!
# Native charts as Lean terms

`ReflectDm Native` writes a Native expression or location as `Expr.ofSrc` / `Loc.ofSrc` of its
source text, so `Harel.Scxml.Reflect.chart` turns a `Chart Native` into a term: the `statechart`
DSL uses it, and with it `scxml_file%` reads Native documents. `tyE` and `sigE` do the same for
static types and signatures.
-/

namespace Harel.Dsl

open Lean Harel.Core Harel.Native Harel.Scxml

/-- Native expressions and locations as terms: their source text, parsed again by `ofSrc`. -/
instance : ReflectDm Native where
  dm := mkConst ``Harel.Native.Native
  expr e := mkApp (mkConst ``Harel.Native.Expr.ofSrc) (toExpr e.src)
  loc l := mkApp (mkConst ``Harel.Native.Loc.ofSrc) (toExpr l.src)

/-- The type of `String × Ty` pairs. -/
def pairT : Lean.Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``String) (mkConst ``Ty)

mutual
/-- A static type as a term. -/
def tyE : Ty → Lean.Expr
  | .never => mkConst ``Ty.never
  | .null => mkConst ``Ty.null
  | .bool => mkConst ``Ty.bool
  | .int => mkConst ``Ty.int
  | .str => mkConst ``Ty.str
  | .list τ => mkApp (mkConst ``Ty.list) (tyE τ)
  | .record fs => mkApp (mkConst ``Ty.record) (fieldsE fs)
  | .opt τ => mkApp (mkConst ``Ty.opt) (tyE τ)
  | .any => mkConst ``Ty.any
/-- Named types as a list term. -/
def fieldsE : List (String × Ty) → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) pairT
  | (k, τ) :: fs => mkApp3 (mkConst ``List.cons [Level.zero]) pairT
      (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``String) (mkConst ``Ty) (toExpr k) (tyE τ))
      (fieldsE fs)
end

/-- A signature as a term. -/
def sigE (T : Sig) : Lean.Expr := mkApp2 (mkConst ``Sig.mk) (fieldsE T.data) (fieldsE T.events)

mutual
/-- A static type as the DSL writes it. -/
def tyText : Ty → String
  | .never => "Never"
  | .null => "Null"
  | .bool => "Bool"
  | .int => "Int"
  | .str => "String"
  | .list τ => s!"List {tyArg τ}"
  | .record fs => "{" ++ fieldsText fs ++ "}"
  | .opt τ => s!"Option {tyArg τ}"
  | .any => "Any"
/-- A type in argument position. -/
def tyArg : Ty → String
  | .list τ => s!"(List {tyArg τ})"
  | .opt τ => s!"(Option {tyArg τ})"
  | τ => tyText τ
/-- Record fields as the DSL writes them. -/
def fieldsText : List (String × Ty) → String
  | [] => ""
  | [(k, τ)] => s!"{k} : {tyText τ}"
  | (k, τ) :: fs => s!"{k} : {tyText τ}, " ++ fieldsText fs
end

end Harel.Dsl
