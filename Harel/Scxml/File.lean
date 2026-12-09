import Lean
import Harel.Scxml.Parse

/-!
# SCXML files as Lean definitions

`scxml_file% "order.scxml"` reads an SCXML file at compile time, relative to the Lean file that
uses it. The expected type `WFChart D` fixes the datamodel; `[DmCodec D]` and `[ReflectDm D]` are
synthesized from it. The file is run through the proven `parse` (XML parser and importer), the
chart is checked with `wellFormed`, and the result is written back as a Lean term whose
well-formedness proof is `decide`, checked by the kernel. Parse and import errors are reported at
the file's line and column, well-formedness errors at the file.

`ReflectDm D` says how the datamodel's expressions and locations are written as Lean terms; the
Null datamodel has an instance here, Tape and Native get theirs with their milestones.
-/

namespace Harel.Scxml

open Lean Elab Term Meta Harel.Core

/-- How a datamodel's expressions and locations are written as Lean terms, for `scxml_file%`. -/
class ReflectDm (D : Datamodel) where
  /-- The datamodel as a term. -/
  dm : Lean.Expr
  /-- An expression as a term. -/
  expr : D.Expr → Lean.Expr
  /-- A location as a term. -/
  loc : D.Loc → Lean.Expr

instance : ReflectDm Null where
  dm := mkConst ``Null
  expr e := match e with | .inState id => mkApp (mkConst ``NullExpr.inState) (toExpr id)
  loc l := nomatch l

namespace Reflect

/-- `Option` as a term. -/
def opt {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) : Option α → Lean.Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) ty
  | some a => mkApp2 (mkConst ``Option.some [Level.zero]) ty (f a)

/-- A list of terms as a list term. -/
def listLit (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- `List` as a term. -/
def list {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) (xs : List α) : Lean.Expr :=
  listLit ty (xs.map f)

/-- `String` as a type. -/
def strT : Lean.Expr := mkConst ``String

mutual
/-- An extension fragment as a term. -/
def xnode : XNode → Lean.Expr
  | .elem ns name attrs kids =>
    mkApp4 (mkConst ``XNode.elem) (toExpr ns) (toExpr name)
      (listLit (mkConst ``XAttr) (attrs.map fun a =>
        mkApp3 (mkConst ``XAttr.mk) (toExpr a.ns) (toExpr a.name) (toExpr a.value)))
      (xnodes kids)
  | .text s => mkApp (mkConst ``XNode.text) (toExpr s)
/-- Extension fragments as a list term. -/
def xnodes : List XNode → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``XNode)
  | x :: xs => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``XNode) (xnode x) (xnodes xs)
end

/-- An extension as a term. -/
def ext (x : Extension) : Lean.Expr :=
  mkApp4 (mkConst ``Extension.mk) (toExpr x.ns) (toExpr x.name)
    (match x.value with
     | .attr v => mkApp (mkConst ``ExtValue.attr) (toExpr v)
     | .elem n => mkApp (mkConst ``ExtValue.elem) (xnode n))
    (toExpr x.position)

/-- Extensions as a list term. -/
def exts (xs : List Extension) : Lean.Expr := list (mkConst ``Extension) ext xs

variable {D : Datamodel} [R : ReflectDm D]

/-- A type of the IR applied to the datamodel. -/
def ty (n : Name) : Lean.Expr := mkApp (mkConst n) (ReflectDm.dm D)

/-- A constructor of the IR applied to the datamodel and arguments. -/
def ctor (n : Name) (args : Array Lean.Expr) : Lean.Expr := mkAppN (mkConst n) (#[ReflectDm.dm D] ++ args)

/-- A literal-or-expression attribute. -/
def litOrExpr : LitOrExpr D → Lean.Expr
  | .lit s => ctor (D := D) ``LitOrExpr.lit #[toExpr s]
  | .expr e => ctor (D := D) ``LitOrExpr.expr #[R.expr e]

/-- An optional literal-or-expression attribute. -/
def optLit (o : Option (LitOrExpr D)) : Lean.Expr := opt (ty (D := D) ``LitOrExpr) litOrExpr o

/-- An identifier specification. -/
def idSpec : IdSpec D → Lean.Expr
  | .none => ctor (D := D) ``IdSpec.none #[]
  | .lit s => ctor (D := D) ``IdSpec.lit #[toExpr s]
  | .loc l => ctor (D := D) ``IdSpec.loc #[R.loc l]

/-- The expression type of the datamodel. -/
def exprT : Lean.Expr := mkApp (mkConst ``Datamodel.Expr) (ReflectDm.dm D)

/-- The location type of the datamodel. -/
def locT : Lean.Expr := mkApp (mkConst ``Datamodel.Loc) (ReflectDm.dm D)

/-- `<content>`. -/
def content : Content D → Lean.Expr
  | .expr e => ctor (D := D) ``Content.expr #[R.expr e]
  | .text s => ctor (D := D) ``Content.text #[toExpr s]
  | .markup m => ctor (D := D) ``Content.markup #[xnodes m]

/-- `<param>`. -/
def param (p : Param D) : Lean.Expr :=
  ctor (D := D) ``Param.mk #[toExpr p.name,
    match p.value with
    | .inl e => mkApp3 (mkConst ``Sum.inl [Level.zero, Level.zero]) (exprT (D := D)) (locT (D := D)) (R.expr e)
    | .inr l => mkApp3 (mkConst ``Sum.inr [Level.zero, Level.zero]) (exprT (D := D)) (locT (D := D)) (R.loc l),
    exts p.extensions]

/-- `<send>`. -/
def send (s : Send D) : Lean.Expr :=
  ctor (D := D) ``Send.mk #[optLit s.event, optLit s.target, optLit s.type, idSpec s.id, optLit s.delay,
    list (locT (D := D)) R.loc s.namelist, list (ty (D := D) ``Param) param s.params,
    opt (ty (D := D) ``Content) content s.content, exts s.extensions]

mutual
/-- Executable content. -/
def action : Action D → Lean.Expr
  | .raise e => ctor (D := D) ``Action.raise #[toExpr e]
  | .log l e => ctor (D := D) ``Action.log #[opt strT toExpr l, opt (exprT (D := D)) R.expr e]
  | .assign l c => ctor (D := D) ``Action.assign #[R.loc l, content c]
  | .script e => ctor (D := D) ``Action.script #[R.expr e]
  | .cond cs => ctor (D := D) ``Action.cond #[clauses cs]
  | .foreach a i x b => ctor (D := D) ``Action.foreach #[R.expr a, R.loc i, opt (locT (D := D)) R.loc x, actions b]
  | .send s => ctor (D := D) ``Action.send #[send s]
  | .cancel s => ctor (D := D) ``Action.cancel #[litOrExpr s]
  | .foreign x => ctor (D := D) ``Action.foreign #[ext x]
/-- A block of executable content. -/
def actions : List (Action D) → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (ty (D := D) ``Action)
  | a :: as => mkApp3 (mkConst ``List.cons [Level.zero]) (ty (D := D) ``Action) (action a) (actions as)
/-- `<if>` clauses. -/
def clauses : List (Clause D) → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (ty (D := D) ``Clause)
  | .mk g b :: cs => mkApp3 (mkConst ``List.cons [Level.zero]) (ty (D := D) ``Clause)
      (ctor (D := D) ``Clause.mk #[opt (exprT (D := D)) R.expr g, actions b]) (clauses cs)
end

/-- `<transition>`. -/
def transition (t : Transition D) : Lean.Expr :=
  ctor (D := D) ``Transition.mk #[list strT toExpr t.events, opt (exprT (D := D)) R.expr t.cond,
    list strT toExpr t.targets, toExpr t.internal, actions t.body, exts t.extensions]

/-- `<data>`. -/
def data (d : DataDecl D) : Lean.Expr :=
  ctor (D := D) ``DataDecl.mk #[toExpr d.id, opt (exprT (D := D)) R.expr d.expr, opt strT toExpr d.src,
    opt (ty (D := D) ``Content) content d.content, exts d.extensions]

/-- `<donedata>`. -/
def doneData (d : DoneData D) : Lean.Expr :=
  ctor (D := D) ``DoneData.mk #[opt (ty (D := D) ``Content) content d.content,
    list (ty (D := D) ``Param) param d.params]

/-- `<invoke>`. -/
def invoke (v : Invoke D) : Lean.Expr :=
  ctor (D := D) ``Invoke.mk #[optLit v.type, optLit v.src, idSpec v.id, list (locT (D := D)) R.loc v.namelist,
    list (ty (D := D) ``Param) param v.params, opt (ty (D := D) ``Content) content v.content,
    toExpr v.autoforward, actions v.finalize, exts v.extensions]

/-- An `initial` attribute or `<initial>` child. -/
def initial : Initial D → Lean.Expr
  | .attr ts => ctor (D := D) ``Initial.attr #[list strT toExpr ts]
  | .elem ts b xs => ctor (D := D) ``Initial.elem #[list strT toExpr ts, actions b, exts xs]

/-- A state kind. -/
def kind : Kind → Lean.Expr
  | .state => mkConst ``Kind.state
  | .parallel => mkConst ``Kind.parallel
  | .final => mkConst ``Kind.final
  | .history d => mkApp (mkConst ``Kind.history) (toExpr d)

mutual
/-- A state and its descendants. -/
def state : State D → Lean.Expr
  | .mk id k ini ts en ex cs ds is dd xs =>
    ctor (D := D) ``Harel.Core.State.mk #[toExpr id, kind k, opt (ty (D := D) ``Initial) initial ini,
      list (ty (D := D) ``Transition) transition ts,
      list (mkApp (mkConst ``List [Level.zero]) (ty (D := D) ``Action)) actions en,
      list (mkApp (mkConst ``List [Level.zero]) (ty (D := D) ``Action)) actions ex,
      states cs, list (ty (D := D) ``DataDecl) data ds, list (ty (D := D) ``Invoke) invoke is,
      opt (ty (D := D) ``DoneData) doneData dd, exts xs]
/-- States. -/
def states : List (State D) → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (ty (D := D) ``Harel.Core.State)
  | s :: ss => mkApp3 (mkConst ``List.cons [Level.zero]) (ty (D := D) ``Harel.Core.State) (state s) (states ss)
end

/-- A variant. -/
def variant (v : Variant) : Lean.Expr :=
  if v = .prose then mkConst ``Variant.prose
  else if v = .appendixD then mkConst ``Variant.appendixD
  else mkApp3 (mkConst ``Variant.mk) (mkConst ``Policy.sourcePostorder) (toExpr v.nestedParallelDone)
    (toExpr v.transitionOrder)

/-- A chart. -/
def chart (c : Chart D) : Lean.Expr :=
  ctor (D := D) ``Chart.mk #[opt strT toExpr c.name, list strT toExpr c.initial,
    (match c.binding with | .early => mkConst ``Binding.early | .late => mkConst ``Binding.late),
    variant c.variant, list (ty (D := D) ``DataDecl) data c.data, opt (exprT (D := D)) R.expr c.script,
    states c.states, exts c.extensions]

end Reflect

/-- Parse, import and check SCXML text, giving the chart as a term, or an error with the byte
offset it is at (`none` for a well-formedness error). -/
def loadChart (D : Datamodel) [DmCodec D] [ReflectDm D] (s : String) :
    Except (Option Nat × String) Lean.Expr :=
  match parse (D := D) s with
  | .error e => .error (some e.offset, e.msg)
  | .ok c =>
    if wellFormed c then .ok (Reflect.chart c)
    else .error (none, "the chart is not well-formed (WellFormed fails)")

/-- The line and column (both from 1) of a byte offset. -/
def lineCol (s : String) (offset : Nat) : Nat × Nat :=
  go s.toList 0 1 1
where
  go : List Char → Nat → Nat → Nat → Nat × Nat
    | [], _, l, c => (l, c)
    | ch :: cs, o, l, c =>
      if o ≥ offset then (l, c)
      else if ch == '\n' then go cs (o + ch.utf8Size) (l + 1) 1
      else go cs (o + ch.utf8Size) l (c + 1)

/-- Evaluate a `loadChart` term (compiled code). -/
unsafe def evalLoadUnsafe (e : Lean.Expr) : TermElabM (Except (Option Nat × String) Lean.Expr) := do
  let ty ← elabType (← `(Except (Option Nat × String) Lean.Expr))
  evalExpr (Except (Option Nat × String) Lean.Expr) ty e

/-- Evaluate a `loadChart` term. -/
@[implemented_by evalLoadUnsafe]
opaque evalLoad (e : Lean.Expr) : TermElabM (Except (Option Nat × String) Lean.Expr)

/-- `scxml_file% "path"`: an SCXML file, relative to this Lean file, as a `WFChart D`. -/
syntax (name := scxmlFile) "scxml_file% " str : term

/-- Elaborate `scxml_file%`. -/
-- @tg: implements:: [[openspec:scxml-format#SCXML Files As Lean Definitions]]
@[term_elab scxmlFile] def elabScxmlFile : TermElab := fun stx expected? => do
  let some rel := stx[1].isStrLit? | throwUnsupportedSyntax
  let some expected := expected?
    | throwError "scxml_file%: the expected type must be known and be `WFChart D`"
  let expected ← instantiateMVars expected
  unless expected.isAppOfArity ``WFChart 1 do
    throwError "scxml_file%: the expected type is{indentExpr expected}\nnot `WFChart D`"
  let D := expected.appArg!
  let codec ← synthInstance (mkApp (mkConst ``DmCodec) D)
  let refl ← synthInstance (mkApp (mkConst ``ReflectDm) D)
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let path := dir / rel
  let text ← try IO.FS.readFile path
    catch e => throwErrorAt stx[1] "scxml_file%: cannot read {path}: {e.toMessageData}"
  match ← evalLoad (mkAppN (mkConst ``loadChart) #[D, codec, refl, mkStrLit text]) with
  | .error (some off, msg) =>
    let (l, c) := lineCol text off
    throwErrorAt stx[1] "{path}:{l}:{c}: {msg}"
  | .error (none, msg) => throwErrorAt stx[1] "{path}: {msg}"
  | .ok chart =>
    let wf := mkApp2 (mkConst ``WellFormed) D chart
    let proof ← mkDecideProof wf
    return mkApp4 (mkConst ``Subtype.mk [Level.one]) (mkApp (mkConst ``Chart) D)
      (mkApp (mkConst ``WellFormed) D) chart proof

end Harel.Scxml
