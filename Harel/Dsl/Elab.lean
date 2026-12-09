import Harel.Dsl.Syntax
import Harel.Dsl.Reflect
import Harel.Dsl.Wf
import Harel.Dsl.Export

/-!
# Elaborating `statechart`

The elaborator reads the syntax into a `Chart Native` and a `Sig`, then checks, in this order,
reporting each error at the element it is about:

1. every state id is declared once, and every target names a declared state;
2. every data item has a type, declared or that of its initial value;
3. every condition, action and data item is well typed (`Harel.Native.actOk` and friends);
4. the chart is `WellFormed` (the failed rule, at the state it fails at);
5. the whole chart type-checks (`Harel.Native.check`), and it can be written as SCXML
   (`Harel.Dsl.exportable`).

`statechart order where …` then declares `order : WFChart Native` (well-formedness by `decide`),
`order.sig : Sig`, `order.typed : ChartOk order.sig order` and `order.roundTrip`, the SCXML round
trip of the chart; the kernel checks all three proofs by evaluation.
-/

namespace Harel.Dsl

open Lean Elab Command Meta Harel.Core Harel.Native

/-! ## Expressions and types -/

/-- A string as a single-quoted Native string literal. -/
def quoteStr (s : String) : String :=
  "'" ++ s.foldl (fun acc c => acc ++ match c with
    | '\\' => "\\\\" | '\'' => "\\'" | '\n' => "\\n" | '\t' => "\\t" | c => c.toString) "" ++ "'"

/-- The text of an identifier. -/
def identText (stx : Syntax) : String := stx.getId.toString (escape := false)

/-- Binary operators: syntax kind, Native operator and precedence. -/
def binOps : List (SyntaxNodeKind × String × Nat) :=
  [(``eMul, "*", 60), (``eDiv, "/", 60), (``eMod, "%", 60), (``eAdd, "+", 50), (``eSub, "-", 50),
   (``eLt, "<", 40), (``eLe, "<=", 40), (``eGt, ">", 40), (``eGe, ">=", 40), (``eIn, "in", 40),
   (``eEq, "==", 30), (``eNe, "!=", 30), (``eAnd, "&&", 20), (``eOr, "||", 10)]

/-- An expression as Native source text, parenthesised where its context `ctx` binds tighter;
`fuel` bounds the nesting depth. -/
def renderExpr : Nat → Syntax → Nat → CommandElabM String
  | 0, stx, _ => throwErrorAt stx "statechart: expression nested too deeply"
  | f + 1, stx, ctx => do
    let k := stx.getKind
    let wrap (p : Nat) (s : String) : String := if p < ctx then s!"({s})" else s
    if k == ``eNum then return toString (stx[0].isNatLit?.getD 0)
    else if k == ``eStr then return quoteStr (stx[0].isStrLit?.getD "")
    else if k == ``eName then return identText stx[0]
    else if k == ``eCall then
      let args ← stx[2].getSepArgs.mapM (renderExpr f · 0)
      return s!"{identText stx[0]}({", ".intercalate args.toList})"
    else if k == ``eList then
      let es ← stx[1].getSepArgs.mapM (renderExpr f · 0)
      return s!"[{", ".intercalate es.toList}]"
    else if k == ``eRecord then
      let fs ← stx[1].getSepArgs.mapM fun fld => do
        return s!"{identText fld[0]}: {← renderExpr f fld[2] 0}"
      return "{" ++ ", ".intercalate fs.toList ++ "}"
    else if k == ``eParen then return s!"({← renderExpr f stx[1] 0})"
    else if k == ``eIndex then return s!"{← renderExpr f stx[0] 100}[{← renderExpr f stx[2] 0}]"
    else if k == ``eField then return s!"{← renderExpr f stx[0] 100}.{identText stx[2]}"
    else if k == ``eNot then return wrap 70 s!"!{← renderExpr f stx[1] 70}"
    else if k == ``eNeg then return wrap 70 s!"-{← renderExpr f stx[1] 70}"
    else match binOps.find? (·.1 == k) with
      | some (_, op, p) =>
        return wrap p s!"{← renderExpr f stx[0] p} {op} {← renderExpr f stx[2] (p + 1)}"
      | none => throwErrorAt stx "statechart: unexpected expression"

/-- The fuel for nested syntax. -/
def depth : Nat := 10000

/-- An expression as a Native expression. -/
def toExpr' (stx : Syntax) : CommandElabM Native.Expr := return Expr.ofSrc (← renderExpr depth stx 0)

/-- An expression as a Native location. -/
def toLoc (stx : Syntax) : CommandElabM Native.Loc := return Loc.ofSrc (← renderExpr depth stx 0)

/-- A string attribute: a string literal is literal, anything else an expression. -/
def toLitOrExpr (stx : Syntax) : CommandElabM (LitOrExpr Native) := do
  if stx.getKind == ``eStr then return .lit (stx[0].isStrLit?.getD "")
  return .expr (← toExpr' stx)

/-- A static type. -/
def toTy : Nat → Syntax → CommandElabM Ty
  | 0, stx => throwErrorAt stx "statechart: type nested too deeply"
  | f + 1, stx => do
    let k := stx.getKind
    if k == ``tyName then
      match identText stx[0] with
      | "Int" => return .int | "Bool" => return .bool | "String" => return .str
      | "Null" => return .null | "Any" => return .any | "Never" => return .never
      | n => throwErrorAt stx[0] s!"statechart: unknown type '{n}' (Int, Bool, String, Null, Any, Never, List τ, Option τ or a record)"
    else if k == ``tyApp then
      let τ ← toTy f stx[1]
      match identText stx[0] with
      | "List" => return .list τ | "Option" => return .opt τ
      | n => throwErrorAt stx[0] s!"statechart: unknown type constructor '{n}' (List or Option)"
    else if k == ``tyRecord then
      return .record (← stx[1].getSepArgs.mapM fun g => return (identText g[0], ← toTy f g[2])).toList
    else if k == ``tyParen then toTy f stx[1]
    else throwErrorAt stx "statechart: unexpected type"

/-- An event name. -/
def eventName (stx : Syntax) : String :=
  let x := stx[0]
  if x.isIdent then identText x else (x.isStrLit?.getD "*")

/-! ## Walking the chart -/

/-- A check to run once the signature is known, with the syntax its error is reported at. -/
inductive Pending where
  /-- An action, in a transition on `events` (`[]` outside transitions). -/
  | act (events : List String) (a : Action Native) (ref : Syntax)
  /-- A condition, in a transition on `events`. -/
  | cond (events : List String) (e : Native.Expr) (ref : Syntax)
  /-- A data item. -/
  | data (d : DataDecl Native) (ref : Syntax)

/-- What the walk gathers. -/
structure Acc where
  events : Array (String × Ty) := #[]
  /-- Data items: id, declared type, initial value, syntax. -/
  dataItems : Array (String × Option Ty × Option Native.Expr × Syntax) := #[]
  /-- Declared states and the syntax of their ids. -/
  states : Array (String × Syntax) := #[]
  /-- Targets and their syntax. -/
  targets : Array (String × Syntax) := #[]
  /-- Checks, innermost first within an action. -/
  pending : Array Pending := #[]

abbrev M := StateT Acc CommandElabM

/-- Record a declared state id. -/
def declare (idStx : Syntax) : M String := do
  let id := identText idStx
  if (← get).states.any (·.1 == id) then
    throwErrorAt idStx s!"statechart: the state '{id}' is declared twice"
  modify fun a => { a with states := a.states.push (id, idStx) }
  return id

/-- Record targets. -/
def targetsOf (stxs : Array Syntax) : M (List String) := do
  for t in stxs do modify fun a => { a with targets := a.targets.push (identText t, t) }
  return (stxs.map identText).toList

mutual
/-- An action (its nested actions and conditions are checked before it). -/
def toAction (events : List String) : Nat → Syntax → M (Action Native)
  | 0, stx => throwErrorAt stx "statechart: actions nested too deeply"
  | f + 1, stx => do
    let k := stx.getKind
    let a ← if k == ``actRaise then pure (.raise (eventName stx[1]))
      else if k == ``actLog then pure (.log none (some (← toExpr' stx[1])))
      else if k == ``actAssign then pure (.assign (← toLoc stx[0]) (.expr (← toExpr' stx[2])))
      else if k == ``actSend then do
        let target ← if stx[2].getNumArgs == 0 then pure none else some <$> toLitOrExpr stx[2][1]
        let delay ← if stx[3].getNumArgs == 0 then pure none else some <$> toLitOrExpr stx[3][1]
        let params ← if stx[4].getNumArgs == 0 then pure #[] else
          stx[4][1].getSepArgs.mapM fun p => do
            return ({ name := identText p[0], value := .inl (← toExpr' p[2]) } : Param Native)
        pure (.send { event := some (.lit (eventName stx[1])), target, delay, params := params.toList })
      else if k == ``actCancel then pure (.cancel (← toLitOrExpr stx[1]))
      else if k == ``actIf then do
        let first ← clause events f stx[1] stx[3]
        let elifs ← stx[4].getArgs.mapM fun e => clause events f e[1] e[3]
        let els ← if stx[5].getNumArgs == 0 then pure [] else do
          pure [Clause.mk none (← toActions events f stx[5][1])]
        pure (.cond (first :: elifs.toList ++ els))
      else throwErrorAt stx "statechart: unexpected action"
    modify fun acc => { acc with pending := acc.pending.push (.act events a stx) }
    return a
/-- A guarded clause of `if`. -/
def clause (events : List String) : Nat → Syntax → Syntax → M (Clause Native)
  | 0, g, _ => throwErrorAt g "statechart: actions nested too deeply"
  | f + 1, g, body => do
    let e ← toExpr' g
    modify fun acc => { acc with pending := acc.pending.push (.cond events e g) }
    return .mk (some e) (← toActions events f body)
/-- A `;`-separated block of actions. -/
def toActions (events : List String) : Nat → Syntax → M (List (Action Native))
  | 0, stx => throwErrorAt stx "statechart: actions nested too deeply"
  | f + 1, stx => return (← stx.getSepArgs.mapM (toAction events f)).toList
end

/-- Where an item is. -/
inductive Where where
  | chart | state | parallel | final
deriving BEq

/-- The parts of a state (or of the chart) gathered from its items. -/
structure Parts where
  initial : Option (List String) := none
  transitions : Array (Transition Native) := #[]
  onentry : Array (List (Action Native)) := #[]
  onexit : Array (List (Action Native)) := #[]
  children : Array (State Native) := #[]
  data : Array (DataDecl Native) := #[]

/-- A transition item (`on` or `always`); its condition, actions and targets follow index `i`. -/
def toTransition (stx : Syntax) (events : List String) (i : Nat) : M (Transition Native) := do
  let cond ← if stx[i + 1].getNumArgs == 0 then pure none else do
    let g := stx[i + 1][1]
    let e ← toExpr' g
    modify fun acc => { acc with pending := acc.pending.push (.cond events e g) }
    pure (some e)
  let body ← if stx[i + 2].getNumArgs == 0 then pure [] else toActions events depth stx[i + 2][1]
  let targets ← if stx[i + 3].getNumArgs == 0 then pure [] else targetsOf stx[i + 3][1].getArgs
  return { events, cond, targets, internal := stx[0].getNumArgs != 0, body }

mutual
/-- The items of a block. -/
def toParts (w : Where) : Nat → Array Syntax → M Parts
  | 0, items => throwErrorAt (items[0]?.getD .missing) "statechart: states nested too deeply"
  | f + 1, items => items.foldlM (init := {}) fun p item => do
    let k := item.getKind
    let only (ok : Bool) (what : String) : M Unit :=
      unless ok do throwErrorAt item s!"statechart: {what}"
    if k == ``itemEvent then
      only (w == .chart) "events are declared at the top of the chart"
      let τ ← toTy depth item[3]
      modify fun a => { a with events := a.events.push (eventName item[1], τ) }
      return p
    else if k == ``itemData then
      let id := identText item[1]
      let τ ← if item[2].getNumArgs == 0 then pure none else some <$> toTy depth item[2][1]
      let e ← if item[3].getNumArgs == 0 then pure none else some <$> toExpr' item[3][1]
      if τ.isNone && e.isNone then
        throwErrorAt item "statechart: give the data item a type or an initial value"
      let d : DataDecl Native := { id, expr := e }
      modify fun a => { a with dataItems := a.dataItems.push (id, τ, e, item),
                               pending := a.pending.push (.data d item) }
      return { p with data := p.data.push d }
    else if k == ``itemInitial then
      only (w == .chart || w == .state) "only the chart and a compound state have initial states"
      if p.initial.isSome then throwErrorAt item "statechart: initial states are given twice"
      return { p with initial := some (← targetsOf item[1].getArgs) }
    else if k == ``itemState || k == ``itemParallel || k == ``itemFinal || k == ``itemHistory then
      only (w != .final) "a final state has no child states"
      return { p with children := p.children.push (← toState f item) }
    else if k == ``itemEntry || k == ``itemExit then
      only (w != .chart) "entry and exit actions belong to a state"
      let b ← toActions [] depth item[2]
      return if k == ``itemEntry then { p with onentry := p.onentry.push b }
        else { p with onexit := p.onexit.push b }
    else if k == ``itemOn then
      only (w == .state || w == .parallel) "transitions belong to a state or a parallel state"
      let events := (item[2].getArgs.map eventName).toList
      return { p with transitions := p.transitions.push (← toTransition item events 2) }
    else if k == ``itemAlways then
      only (w == .state || w == .parallel) "transitions belong to a state or a parallel state"
      return { p with transitions := p.transitions.push (← toTransition item [] 1) }
    else throwErrorAt item "statechart: unexpected item"
/-- A state item. -/
def toState : Nat → Syntax → M (State Native)
  | 0, stx => throwErrorAt stx "statechart: states nested too deeply"
  | f + 1, stx => do
    let k := stx.getKind
    if k == ``itemHistory then
      let id ← declare stx[2]
      let targets ← targetsOf stx[4].getArgs
      return .mk id (.history (stx[0].getNumArgs != 0)) none [{ targets }] [] [] [] [] [] none []
    let id ← declare stx[1]
    let (kind, w, items) :=
      if k == ``itemParallel then (Kind.parallel, Where.parallel, stx[3].getArgs)
      else if k == ``itemFinal then (.final, .final, if stx[2].getNumArgs == 0 then #[] else stx[2][1].getArgs)
      else (.state, .state, if stx[2].getNumArgs == 0 then #[] else stx[2][1].getArgs)
    let p ← toParts w f items
    return .mk id kind (p.initial.map .attr) p.transitions.toList p.onentry.toList p.onexit.toList
      p.children.toList p.data.toList [] none []
end

/-! ## Checks -/

/-- The data types of the chart, in declaration order: declared, or the type of the initial
value in the items declared before. -/
def dataTypes (items : Array (String × Option Ty × Option Native.Expr × Syntax)) :
    CommandElabM (List (String × Ty)) := do
  let mut Γ : List (String × Ty) := []
  for (id, τ?, e?, ref) in items do
    match τ?, e? with
    | some τ, _ => Γ := Γ ++ [(id, τ)]
    | none, some e =>
      match exprTy Γ none e with
      | some τ => Γ := Γ ++ [(id, τ)]
      | none => throwErrorAt ref s!"statechart: cannot infer the type of '{id}' from its initial value; declare it"
    | none, none => throwErrorAt ref "statechart: give the data item a type or an initial value"
  return Γ

/-- Why an action is ill-typed. -/
def actWhy (T : Sig) (ρ : Option Ty) : Action Native → String
  | .raise n => s!"the event '{n}' is declared to carry data, and `raise` sends none"
  | .assign l (.expr e) =>
    match locAssignTy T.data ρ l, exprTy T.data ρ e with
    | none, _ => s!"'{l.src}' is not a declared, typed data item or a field of one"
    | _, none => s!"cannot type '{e.src}'"
    | some τ, some σ => s!"cannot assign a value of type {tyText σ} to '{l.src}' of type {tyText τ}"
  | .send s => match s.event with
    | some (.lit n) => s!"the data sent with '{n}' does not have its declared type, or cannot be typed"
    | _ => "the data sent does not conform to every event signature"
  | .log _ (some e) => s!"cannot type '{e.src}'"
  | _ => "this action is ill-typed"

/-- Run a pending check. -/
def runPending (T : Sig) : Pending → CommandElabM Unit
  | .act events a ref => do
    let ρ := transRho T events
    unless actOk T T.data ρ a do throwErrorAt ref s!"statechart: {actWhy T ρ a}"
  | .cond events e ref => do
    match exprTy T.data (transRho T events) e with
    | none => throwErrorAt ref s!"statechart: cannot type the condition '{e.src}': an undeclared or untyped name, or an operation its operands' types do not allow"
    | some τ =>
      unless τ.sub .bool do throwErrorAt ref s!"statechart: the condition has type {tyText τ}, not Bool"
  | .data d ref => do
    unless dataOk T d do
      throwErrorAt ref s!"statechart: the initial value of '{d.id}' does not have its declared type {tyText ((lookupTy d.id T.data).getD .any)}"

/-! ## The command -/

/-- Read, check and declare a `statechart`. -/
-- @tg: implements:: [[openspec:authoring#Statechart Syntax]]
-- @tg: implements:: [[openspec:authoring#Statechart Declarations]]
def elabStatechart (stx : Syntax) : CommandElabM Unit := do
  let doc? := stx[0].getOptional?
  let nameStx := stx[2]
  let items := stx[4].getArgs
  let (parts, acc) ← (toParts .chart depth items).run {}
  -- 1. targets
  for (t, ref) in acc.targets do
    unless acc.states.any (·.1 == t) do
      throwErrorAt ref s!"statechart: '{t}' is not a state of this chart"
  -- 2. data types, and the signature
  let T : Sig := { data := ← dataTypes acc.dataItems, events := acc.events.toList }
  -- 3. typing of each element
  for p in acc.pending do runPending T p
  let c : Chart Native :=
    { name := some (identText nameStx), initial := parts.initial.getD [], data := parts.data.toList,
      states := parts.children.toList }
  -- 4. well-formedness
  unless wellFormed c do
    let f := (wfFailures c).head?.getD ⟨none, "WellFormed fails"⟩
    let ref := ((f.state.bind fun s => acc.states.find? (·.1 == s)).map (·.2)).getD nameStx
    throwErrorAt ref s!"statechart: the chart is not well formed: {f.message}"
  let some h := (if h : wellFormed c = true then some ⟨h⟩ else none : Option (PLift (wellFormed c = true)))
    | throwErrorAt nameStx "statechart: the chart is not well formed"
  -- 5. the whole chart, and SCXML
  let wc : WFChart Native := ⟨c, (wellFormed_iff c).mp h.down⟩
  unless check T wc do
    throwErrorAt nameStx ("statechart: the chart does not type-check: the signatures declared for " ++
      "error.execution, error.communication or done.state.* must accept the data the platform sends")
  unless exportable c do
    throwErrorAt nameStx "statechart: a name or string holds a character XML does not allow, so the chart cannot be written as SCXML"
  -- declarations
  let declName := (← getCurrNamespace) ++ nameStx.getId
  let natE := mkConst ``Harel.Native.Native
  let chartE := Harel.Scxml.Reflect.chart (D := Native) c
  let wfProof ← liftTermElabM <| mkDecideProof (mkApp2 (mkConst ``WellFormed) natE chartE)
  let val := mkApp4 (mkConst ``Subtype.mk [Level.one]) (mkApp (mkConst ``Chart) natE)
    (mkApp (mkConst ``WellFormed) natE) chartE wfProof
  liftCoreM <| addAndCompile <| .defnDecl
    { name := declName, levelParams := [], type := mkApp (mkConst ``WFChart) natE, value := val,
      hints := .abbrev, safety := .safe }
  if let some doc := doc? then
    liftTermElabM <| addDocString declName (mkNullNode #[]) ⟨doc⟩
  addDeclarationRangesFromSyntax declName stx nameStx
  liftCoreM <| addAndCompile <| .defnDecl
    { name := declName ++ `sig, levelParams := [], type := mkConst ``Sig, value := sigE T,
      hints := .abbrev, safety := .safe }
  let nameId := mkCIdent declName
  let sigId := mkCIdent (declName ++ `sig)
  let typedId := mkIdentFrom nameStx (nameStx.getId ++ `typed)
  let rtId := mkIdentFrom nameStx (nameStx.getId ++ `roundTrip)
  elabCommand (← `(
    /-- The chart type-checks against its signature, checked by the kernel. -/
    theorem $typedId : Harel.Native.ChartOk $sigId $nameId :=
      (Harel.Native.Typing.check_iff _ _).mp (by decide +kernel)))
  elabCommand (← `(
    /-- The chart comes back from its SCXML text. -/
    theorem $rtId : Harel.Scxml.parse (D := Harel.Native.Native) (Harel.Scxml.print ($nameId).val) =
        .ok ($nameId).val :=
      Harel.Dsl.parse_print_of_exportable _ (by decide +kernel)))

/-- Elaborate `statechart`. -/
@[command_elab statechartCmd] def elabStatechartCmd : CommandElab := elabStatechart

end Harel.Dsl
