import Harel.Core.Snapshot

/-!
# Executable content

Atomic actions (`raise`, `log`, `assign`, `script`, `send`, `cancel`) are evaluated by one shared
function in the `EM` monad, which keeps datamodel store changes made before an error. Control
flow (`if`, `foreach`, sequencing, and abandoning a block on error) is defined twice: as the
executable function `execActs` and as the inductive relation `Spec.ExecL`, which W3C SCXML 4.9
and 5.10 describe. `Spec.execL_iff` proves they agree.
-/

namespace Harel.Core

variable {D : Datamodel}

/-- Evaluation of executable content: errors abort, store changes made before an error stay. -/
abbrev EM (D : Datamodel) := ExceptT DmError (StateM (ExState D))

namespace EM

def run {α} (m : EM D α) (st : ExState D) : Except DmError α × ExState D := ExceptT.run m st

/-- Lift a `Store`-threading datamodel operation. -/
def dm {α} (f : D.Store → Except DmError α × D.Store) : EM D α :=
  ExceptT.mk fun st => let r := f st.store; (r.1, { st with store := r.2 })

/-- A failure of the core itself (not of the datamodel); its `error.execution` carries the
platform message `execution error`. -/
def fail {α} : EM D α := throw { message := "execution error" }

def modifyEx (f : ExState D → ExState D) : EM D Unit := ExceptT.lift (modify f)

def getEx : EM D (ExState D) := ExceptT.lift get

/-- Run `m` and return its failure as a value; store changes made before it stay. -/
def attempt {α} (m : EM D α) : EM D (Except DmError α) :=
  tryCatch (Except.ok <$> m) fun e => pure (.error e)

end EM

/-- A string-valued attribute: a literal, or an expression whose value is a string. -/
def evalLitOrExpr (ctx : Ctx) : LitOrExpr D → EM D String
  | .lit s => pure s
  | .expr e => do
    let v ← EM.dm (D.evalExpr · ctx e)
    match D.toStr v with
    | some s => pure s
    | none => EM.fail

def evalOpt (ctx : Ctx) : Option (LitOrExpr D) → EM D (Option String)
  | none => pure none
  | some x => some <$> evalLitOrExpr ctx x

def evalParam (ctx : Ctx) (p : Param D) : EM D (String × D.Val) := do
  match p.value with
  | .inl e => return (p.name, ← EM.dm (D.evalExpr · ctx e))
  | .inr l => return (p.name, ← EM.dm (D.read · ctx l))

def evalContent (ctx : Ctx) : Content D → EM D D.Val
  | .expr e => EM.dm (D.evalExpr · ctx e)
  | .text t => EM.dm (D.evalContent · t)
  | .markup m => EM.dm (D.evalContent · (markupText m))

/-- The data of a `<send>`, `<invoke>` or `<donedata>`: its content, or its namelist and params. -/
def evalPayload (ctx : Ctx) (namelist : List D.Loc) (params : List (Param D))
    (content : Option (Content D)) : EM D (Option D.Val) := do
  match content with
  | some ct => return some (← evalContent ctx ct)
  | none =>
    if namelist.isEmpty && params.isEmpty then return none
    let nl ← namelist.mapM (fun l => do return (D.locName l, ← EM.dm (D.read · ctx l)))
    let ps ← params.mapM (evalParam ctx)
    return some (D.record (nl ++ ps))

/-- A fresh send id: `<sessionid>.send.<n>`, numbered from 1 (`send.<n>` without a session id). -/
def freshSendId : EM D String := do
  let st ← EM.getEx
  EM.modifyEx fun st => { st with sendCount := st.sendCount + 1 }
  let n := toString (st.sendCount + 1)
  return if st.sessionid.isEmpty then "send." ++ n else st.sessionid ++ ".send." ++ n

/-- A fresh invoke id for state `s`: `<s>.<n>`, numbered from 1. -/
def freshInvokeId (s : String) : EM D String := do
  let st ← EM.getEx
  EM.modifyEx fun st => { st with invokeCount := st.invokeCount + 1 }
  return s ++ "." ++ toString (st.invokeCount + 1)

/-- Resolve an `id` / `idlocation` pair, generating an id with `fresh` when needed. The Boolean
says whether the author named the id or where to store it, which makes it the events' `sendid`. -/
def evalIdSpec (ctx : Ctx) (fresh : EM D String) : IdSpec D → EM D (String × Bool)
  | .lit i => pure (i, true)
  | .none => do return (← fresh, false)
  | .loc l => do
    let i ← fresh
    EM.dm (D.assign · ctx l (D.ofString i))
    return (i, true)

/-- Whether a `<send>` type names the SCXML event I/O processor (the default). -/
def scxmlType : Option String → Bool
  | none => true
  | some t => t == "http://www.w3.org/TR/scxml/#SCXMLEventProcessor" || t == "scxml"

/-- Everything of a `<send>` after its id. -/
-- @tg: implements:: [[openspec:step-semantics#SCXML Event I/O Processor]]
-- @tg: implements:: [[openspec:step-semantics#Unreachable Targets In A System]]
def sendRest (ctx : Ctx) (s : Send D) (sid : String) (exposed : Bool) : EM D Unit := do
  let ev ← (·.getD "") <$> evalOpt ctx s.event
  let target ← evalOpt ctx s.target
  let type ← evalOpt ctx s.type
  let delay ← match s.delay with
    | none => pure 0
    | some x => do
      match parseDelay (← evalLitOrExpr ctx x) with
      | some d => pure d
      | none => EM.fail
  let data ← evalPayload ctx s.namelist s.params s.content
  -- The core supports the SCXML event I/O processor only, whose targets are `#_...` or a URI;
  -- another type or target is an error (W3C SCXML 6.2.4).
  if !scxmlType type || !(target.all fun t => t.startsWith "#_" || t.contains ':') then
    EM.fail
  if target == some "#_internal" && delay == 0 then
    let shown := if exposed then some sid else none
    EM.modifyEx (·.enqueue { name := ev, type := .internal, sendid := shown, data := data })
  else
    -- An undeliverable target raises `error.communication` at once, on the internal queue.
    EM.modifyEx fun st =>
      if st.reaches target then
        { (st.emit (.send ev target type sid delay data exposed)) with
          sendIds := st.sendIds ++ [sid] }
      else st.enqueue (commErrorEvent sid)

/-- `<send>`: an undelayed send to `#_internal` is queued internally; any other send is an
effect for the system layer. The id is generated (and stored at `idlocation`) first, so the
`error.execution` of any later failure carries it (W3C SCXML 5.10.1). The events' `sendid` is
the id only when the author named it or where to store it. -/
-- @tg: implements:: [[openspec:step-semantics#Generated Identifiers]]
def evalSend (ctx : Ctx) (s : Send D) : EM D Unit := do
  let (sid, exposed) ← match s.id with
    | .lit i => pure (i, true)
    | .none => do
      let i ← freshSendId
      pure (i, false)
    | .loc l => do
      let i ← freshSendId
      tryCatch (EM.dm (D.assign · ctx l (D.ofString i))) fun e => throw { e with sendid := some i }
      pure (i, true)
  tryCatch (sendRest ctx s sid exposed) fun e => throw { e with sendid := some sid }

/-- The actions that are not control flow. -/
def Action.isControl : Action D → Bool
  | .cond _ => true
  | .foreach .. => true
  | _ => false

/-- Evaluation of an atomic action (control flow is handled by `execAct`). -/
-- @tg: implements:: [[openspec:step-semantics#Assign From Children]]
def evalAtomic (ctx : Ctx) : Action D → EM D Unit
  | .raise e => EM.modifyEx (·.enqueue { name := e, type := .internal })
  | .log label expr => do
    let v ← match expr with
      | none => pure none
      | some e => some <$> EM.dm (D.evalExpr · ctx e)
    EM.modifyEx (·.emit (.log label v))
  | .assign l c => do
    let v ← evalContent ctx c
    EM.dm (D.assign · ctx l v)
  | .script e => do let _ ← EM.dm (D.evalExpr · ctx e)
  | .send s => evalSend ctx s
  | .cancel x => do
    let i ← evalLitOrExpr ctx x
    EM.modifyEx (·.emit (.cancel i))
  | .foreign _ => pure ()
  | .cond _ => pure ()
  | .foreach .. => pure ()

/-- Run an evaluation: on error queue `error.execution` and report failure. -/
def runEM (m : EM D Unit) (st : ExState D) : ExState D × Bool :=
  match EM.run m st with
  | (.ok (), st') => (st', true)
  | (.error e, st') => (st'.raiseError e, false)

/-- The items of a `<foreach>` array. -/
def foreachItems (ctx : Ctx) (arr : D.Expr) : EM D (List D.Val) := do
  let v ← EM.dm (D.evalExpr · ctx arr)
  match D.items v with
  | .ok vs => pure vs
  | .error e => throw e

/-- Bind a `<foreach>` item and index. -/
def bindItem (item : D.Loc) (index : Option D.Loc) (v : D.Val) (k : Nat) : EM D Unit := do
  EM.dm (D.bindLoc · item v)
  match index with
  | none => pure ()
  | some l => EM.dm (D.bindLoc · l (D.ofNat k))

/-- The `<foreach>` loop over its items, given how to run the body. -/
def foreachFold (g : ExState D → ExState D × Bool) (item : D.Loc) (index : Option D.Loc)
    (vs : List D.Val) (acc : ExState D × Bool × Nat) : ExState D × Bool × Nat :=
  vs.foldl (fun (acc : ExState D × Bool × Nat) v =>
    if acc.2.1 then
      match runEM (bindItem item index v acc.2.2) acc.1 with
      | (st1, false) => (st1, false, acc.2.2)
      | (st1, true) => let r := g st1; (r.1, r.2, acc.2.2 + 1)
    else acc) acc

mutual
/-- Execute one action. The Boolean is `false` when the action raised `error.execution`, which
abandons the rest of its block. -/
def execAct (ctx : Ctx) : Action D → ExState D → ExState D × Bool
  | .cond cl, st => execClauses ctx cl st
  | .foreach arr item index body, st =>
    match EM.run (foreachItems ctx arr) st with
    | (.error e, st') => (st'.raiseError e, false)
    | (.ok vs, st') =>
      let r := foreachFold (execActs ctx body) item index vs (st', true, 0)
      (r.1, r.2.1)
  | a@(.raise _), st => runEM (evalAtomic ctx a) st
  | a@(.log ..), st => runEM (evalAtomic ctx a) st
  | a@(.assign ..), st => runEM (evalAtomic ctx a) st
  | a@(.script _), st => runEM (evalAtomic ctx a) st
  | a@(.send _), st => runEM (evalAtomic ctx a) st
  | a@(.cancel _), st => runEM (evalAtomic ctx a) st
  | a@(.foreign _), st => runEM (evalAtomic ctx a) st
/-- Execute a block, stopping at the first action that fails. -/
def execActs (ctx : Ctx) : List (Action D) → ExState D → ExState D × Bool
  | [], st => (st, true)
  | a :: as, st =>
    match execAct ctx a st with
    | (st', true) => execActs ctx as st'
    | (st', false) => (st', false)
/-- Execute the first clause of an `<if>` whose condition holds. -/
def execClauses (ctx : Ctx) : List (Clause D) → ExState D → ExState D × Bool
  | [], st => (st, true)
  | .mk none body :: _, st => execActs ctx body st
  | .mk (some g) body :: cs, st =>
    match D.evalCond st.store ctx g with
    | (.error e, s') => ({ st with store := s' }.raiseError e, false)
    | (.ok true, s') => execActs ctx body { st with store := s' }
    | (.ok false, s') => execClauses ctx cs { st with store := s' }
end

/-- Execute one block (an `<onentry>`, `<onexit>`, transition or `<finalize>` body); an error
abandons the block and is queued, the next block runs regardless. -/
-- @tg: implements:: [[openspec:datamodel#Errors Become Events]]
def execBlock (ctx : Ctx) (b : List (Action D)) (st : ExState D) : ExState D :=
  (execActs ctx b st).1

namespace Spec

mutual
/-- One action, relationally (W3C SCXML 4.9 and 5.10). -/
inductive ExecA (ctx : Ctx) : Action D → ExState D → ExState D × Bool → Prop where
  | atomic {a st} : Action.isControl a = false → ExecA ctx a st (runEM (evalAtomic ctx a) st)
  | cond {cl st r} : ExecC ctx cl st r → ExecA ctx (.cond cl) st r
  | foreachError {arr item index body st e st'} :
      EM.run (foreachItems ctx arr) st = (.error e, st') →
      ExecA ctx (.foreach arr item index body) st (st'.raiseError e, false)
  | foreachOk {arr item index body st vs st' r} :
      EM.run (foreachItems ctx arr) st = (.ok vs, st') → ExecF ctx item index body vs 0 st' r →
      ExecA ctx (.foreach arr item index body) st r
/-- A block: actions in order, abandoned at the first failure. -/
inductive ExecL (ctx : Ctx) : List (Action D) → ExState D → ExState D × Bool → Prop where
  | nil {st} : ExecL ctx [] st (st, true)
  | consOk {a as st st' r} : ExecA ctx a st (st', true) → ExecL ctx as st' r → ExecL ctx (a :: as) st r
  | consFail {a as st st'} : ExecA ctx a st (st', false) → ExecL ctx (a :: as) st (st', false)
/-- `<if>`/`<elseif>`/`<else>`: conditions in order; an erroring condition fails the block. -/
inductive ExecC (ctx : Ctx) : List (Clause D) → ExState D → ExState D × Bool → Prop where
  | nil {st} : ExecC ctx [] st (st, true)
  | otherwise {body cs st r} : ExecL ctx body st r → ExecC ctx (.mk none body :: cs) st r
  | condError {g body cs st e s'} : D.evalCond st.store ctx g = (.error e, s') →
      ExecC ctx (.mk (some g) body :: cs) st ({ st with store := s' }.raiseError e, false)
  | condTrue {g body cs st s' r} : D.evalCond st.store ctx g = (.ok true, s') →
      ExecL ctx body { st with store := s' } r → ExecC ctx (.mk (some g) body :: cs) st r
  | condFalse {g body cs st s' r} : D.evalCond st.store ctx g = (.ok false, s') →
      ExecC ctx cs { st with store := s' } r → ExecC ctx (.mk (some g) body :: cs) st r
/-- `<foreach>` iterations over the remaining items. -/
inductive ExecF (ctx : Ctx) :
    D.Loc → Option D.Loc → List (Action D) → List D.Val → Nat → ExState D → ExState D × Bool → Prop where
  | nil {item index body k st} : ExecF ctx item index body [] k st (st, true)
  | bindFail {item index body v vs k st st'} : runEM (bindItem item index v k) st = (st', false) →
      ExecF ctx item index body (v :: vs) k st (st', false)
  | bodyFail {item index body v vs k st st' st''} : runEM (bindItem item index v k) st = (st', true) →
      ExecL ctx body st' (st'', false) → ExecF ctx item index body (v :: vs) k st (st'', false)
  | bodyOk {item index body v vs k st st' st'' r} : runEM (bindItem item index v k) st = (st', true) →
      ExecL ctx body st' (st'', true) → ExecF ctx item index body vs (k + 1) st'' r →
      ExecF ctx item index body (v :: vs) k st r
end


theorem foreachFold_stuck (g : ExState D → ExState D × Bool) (item : D.Loc) (index : Option D.Loc) :
    ∀ (vs : List D.Val) (st : ExState D) (k : Nat), foreachFold g item index vs (st, false, k) = (st, false, k)
  | [], _, _ => rfl
  | _ :: vs, st, k => by
    simp only [foreachFold, List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    exact foreachFold_stuck g item index vs st k

theorem foreachFold_cons (g : ExState D → ExState D × Bool) (item : D.Loc) (index : Option D.Loc)
    (v : D.Val) (vs : List D.Val) (st : ExState D) (k : Nat) :
    foreachFold g item index (v :: vs) (st, true, k) =
      match runEM (bindItem item index v k) st with
      | (st1, false) => foreachFold g item index vs (st1, false, k)
      | (st1, true) => let r := g st1; foreachFold g item index vs (r.1, r.2, k + 1) := by
  simp only [foreachFold, List.foldl_cons, ↓reduceIte]
  split <;> rfl

/-- The relational `<foreach>` agrees with the loop, given a body that agrees with `g`. -/
theorem foreachFold_rel (ctx : Ctx) (g : ExState D → ExState D × Bool) (item : D.Loc)
    (index : Option D.Loc) (body : List (Action D))
    (hg : ∀ st, ExecL ctx body st (g st)) :
    ∀ (vs : List D.Val) (k : Nat) (st : ExState D),
      ExecF ctx item index body vs k st
        ((foreachFold g item index vs (st, true, k)).1, (foreachFold g item index vs (st, true, k)).2.1)
  | [], k, st => .nil
  | v :: vs, k, st => by
    rw [foreachFold_cons]
    match hb : runEM (bindItem item index v k) st with
    | (st1, false) =>
      simp only [foreachFold_stuck]
      exact .bindFail hb
    | (st1, true) =>
      simp only
      match hr : g st1 with
      | (st2, false) =>
        simp only [foreachFold_stuck]
        exact .bodyFail hb (hr ▸ hg st1)
      | (st2, true) =>
        exact .bodyOk hb (hr ▸ hg st1) (foreachFold_rel ctx g item index body hg vs (k + 1) st2)

mutual
/-- The function is related by the relation. -/
theorem execAct_rel (ctx : Ctx) : ∀ (a : Action D) (st : ExState D), ExecA ctx a st (execAct ctx a st)
  | .cond cl, st => by rw [execAct]; exact .cond (execClauses_rel ctx cl st)
  | .foreach arr item index body, st => by
    rw [execAct]
    match h : EM.run (foreachItems ctx arr) st with
    | (.error e, st') => exact .foreachError h
    | (.ok vs, st') =>
      exact .foreachOk h (foreachFold_rel ctx (execActs ctx body) item index body
        (execActs_rel ctx body) vs 0 st')
  | .raise _, st => by rw [execAct]; exact .atomic rfl
  | .log .., st => by rw [execAct]; exact .atomic rfl
  | .assign .., st => by rw [execAct]; exact .atomic rfl
  | .script _, st => by rw [execAct]; exact .atomic rfl
  | .send _, st => by rw [execAct]; exact .atomic rfl
  | .cancel _, st => by rw [execAct]; exact .atomic rfl
  | .foreign _, st => by rw [execAct]; exact .atomic rfl
theorem execActs_rel (ctx : Ctx) : ∀ (as : List (Action D)) (st : ExState D),
    ExecL ctx as st (execActs ctx as st)
  | [], st => by rw [execActs]; exact .nil
  | a :: as, st => by
    rw [execActs]
    match h : execAct ctx a st with
    | (st', true) => exact .consOk (h ▸ execAct_rel ctx a st) (execActs_rel ctx as st')
    | (st', false) => exact .consFail (h ▸ execAct_rel ctx a st)
theorem execClauses_rel (ctx : Ctx) : ∀ (cl : List (Clause D)) (st : ExState D),
    ExecC ctx cl st (execClauses ctx cl st)
  | [], st => by rw [execClauses]; exact .nil
  | .mk none body :: _, st => by rw [execClauses]; exact .otherwise (execActs_rel ctx body st)
  | .mk (some g) body :: cs, st => by
    rw [execClauses]
    match h : D.evalCond st.store ctx g with
    | (.error e, s') => exact .condError h
    | (.ok true, s') => exact .condTrue h (execActs_rel ctx body _)
    | (.ok false, s') => exact .condFalse h (execClauses_rel ctx cs _)
end

mutual
/-- The relation determines the function's result. -/
theorem ExecA.eq {ctx : Ctx} {a : Action D} {st : ExState D} {r : ExState D × Bool} :
    ExecA ctx a st r → execAct ctx a st = r
  | .atomic h => by cases a <;> simp [Action.isControl] at h <;> rfl
  | .cond h => by rw [execAct]; exact ExecC.eq h
  | .foreachError h => by rw [execAct, h]
  | .foreachOk h hf => by
    rw [execAct, h]
    have := ExecF.eq hf
    simp only at this ⊢
    rw [this]
theorem ExecL.eq {ctx : Ctx} {as : List (Action D)} {st : ExState D} {r : ExState D × Bool} :
    ExecL ctx as st r → execActs ctx as st = r
  | .nil => by rw [execActs]
  | .consOk ha hl => by rw [execActs, ExecA.eq ha]; exact ExecL.eq hl
  | .consFail ha => by rw [execActs, ExecA.eq ha]
theorem ExecC.eq {ctx : Ctx} {cl : List (Clause D)} {st : ExState D} {r : ExState D × Bool} :
    ExecC ctx cl st r → execClauses ctx cl st = r
  | .nil => by rw [execClauses]
  | .otherwise h => by rw [execClauses]; exact ExecL.eq h
  | .condError h => by rw [execClauses, h]
  | .condTrue h hl => by rw [execClauses, h]; exact ExecL.eq hl
  | .condFalse h hc => by rw [execClauses, h]; exact ExecC.eq hc
theorem ExecF.eq {ctx : Ctx} {item : D.Loc} {index : Option D.Loc} {body : List (Action D)}
    {vs : List D.Val} {k : Nat} {st : ExState D} {r : ExState D × Bool} :
    ExecF ctx item index body vs k st r →
      ((foreachFold (execActs ctx body) item index vs (st, true, k)).1,
       (foreachFold (execActs ctx body) item index vs (st, true, k)).2.1) = r
  | .nil => rfl
  | .bindFail hb => by rw [foreachFold_cons, hb]; simp only [foreachFold_stuck]
  | .bodyFail hb hl => by
    rw [foreachFold_cons, hb]; simp only [ExecL.eq hl, foreachFold_stuck]
  | .bodyOk hb hl hf => by
    rw [foreachFold_cons, hb]; simp only [ExecL.eq hl]; exact ExecF.eq hf
end

/-- The relational and executable semantics of a block agree. -/
theorem execL_iff (ctx : Ctx) (as : List (Action D)) (st : ExState D) (r : ExState D × Bool) :
    ExecL ctx as st r ↔ execActs ctx as st = r :=
  ⟨ExecL.eq, fun h => h ▸ execActs_rel ctx as st⟩

end Spec

end Harel.Core
