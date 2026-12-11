import Harel.Core.Optimal

/-!
# The microstep plan

Once the optimal set is known, a microstep is determined by the configuration and the history
values: which states exit (in reverse document order), which history values are recorded, which
transition bodies run, and which states enter (in document order), with the `<onentry>`,
default-initial and default-history content, late `<data>` initialisation and `done.state`
events that W3C 3.13, 3.7.1, 3.10 and 5.3 attach to them. This module computes that plan as a
list of instructions; `Spec.RunI` (relational) and `runInstrs` (executable) run it against the
datamodel.

The entry set is computed per transition by one pass over the domain's subtree in document
order. A state enters when its parent enters (or is the domain) and the parent is parallel or
chose it; an entered compound state chooses its first child that leads to a target, or, when no
target lies below it, is entered by default: its initial targets become targets. History
targets stand for their stored value, or their default transition, whose content then runs after
the parent's `<onentry>`.
-/

namespace Harel.Core

variable {D : Datamodel}

namespace WFChart

variable (c : WFChart D)

/-- The first non-history child: the default initial state when no `initial` is given. -/
def defaultChild (p : Fin c.n) : Option (Fin c.n) :=
  (c.children p).find? (fun ch => !c.isHistory ch)

/-- Ancestors-or-self of `y` strictly below `d`. -/
def upTo (d y : Fin c.n) : SSet c.n :=
  SSet.ofPred fun a => c.isDescendant d a && (a == y || c.isDescendant a y)

/-- `x` is in a final state in configuration `cfg` (Appendix D `isInFinalState`), with fuel
bounding the descent. -/
def inFinal (cfg : SSet c.n) : Nat → Fin c.n → Bool
  | 0, _ => false
  | f + 1, x =>
    match c.kind x with
    | .state => (c.children x).any fun ch => c.kind ch == .final && cfg.mem ch
    | .parallel =>
      (c.children x).all fun ch => c.isHistory ch || inFinal cfg f ch
    | _ => false

def initialTargets (x : Fin c.n) : List (Fin c.n) :=
  match (c.state x).initial with
  | some ini => c.resolve ini.targets
  | none => []

def initialBody (x : Fin c.n) : List (Action D) :=
  match (c.state x).initial with
  | some ini => ini.body
  | none => []

/-- The content of a history state's default transition; nothing for any other state. -/
def historyBody (h : Fin c.n) : List (Action D) :=
  if c.isHistory h then ((c.state h).transitions.head?.map (·.body)).getD [] else []

end WFChart

/-- The state of the entry pass. -/
structure EntryAcc (n : Nat) where
  entered : SSet n
  targets : SSet n
  chosen : Vector (Option (Fin n)) n
  defaultEntry : SSet n
  /-- Default-history content to run after a parent's `<onentry>`: (parent, history state). -/
  histContent : List (Fin n × Fin n)

namespace WFChart

variable (c : WFChart D)

/-- Add resolved targets (history states replaced by their value or default) below `d`. -/
def addTargets (hist : Vector (SSet c.n) c.n) (d : Fin c.n) (ts : List (Fin c.n))
    (acc : EntryAcc c.n) : EntryAcc c.n :=
  ts.foldl (fun acc y =>
    if c.isHistory y then
      let stored := (hist[y]).toList
      let p := (c.parent y).getD c.root
      if stored.isEmpty then
        let acc := { acc with histContent := acc.histContent ++ [(p, y)] }
        (c.historyDefault y).foldl (fun acc z =>
          { acc with targets := acc.targets.union (c.upTo d z) }) acc
      else
        stored.foldl (fun acc z => { acc with targets := acc.targets.union (c.upTo d z) }) acc
    else { acc with targets := acc.targets.union (c.upTo d y) }) acc

/-- The child of `p` an entered compound state enters: its first child that leads to a target,
or its default child. -/
def choose (targets : SSet c.n) (p : Fin c.n) : Option (Fin c.n) :=
  match (c.children p).find? (fun ch => targets.mem ch && !c.isHistory ch) with
  | some ch => some ch
  | none => c.defaultChild p

/-- The entry pass enters `x` when it is not a history state and its parent is the domain or
entered, and is parallel or chose `x`. -/
def entersAt (d : Fin c.n) (acc : EntryAcc c.n) (x : Fin c.n) : Bool :=
  !c.isHistory x && match c.parent x with
    | some p => (p == d || acc.entered.mem p) &&
        (c.kind p == .parallel || acc.chosen[p] == some x)
    | none => false

/-- One step of the entry pass at state `x` below the domain `d`. -/
def entryStep (hist : Vector (SSet c.n) c.n) (d : Fin c.n) (acc : EntryAcc c.n) (x : Fin c.n) :
    EntryAcc c.n :=
  if !c.entersAt d acc x then acc
  else
    let acc := { acc with entered := acc.entered.insert x }
    if c.kind x == .state && !c.isAtomic x then
      let below := (c.children x).any (acc.targets.mem ·)
      let acc := if below then acc else
        c.addTargets hist d (c.initialTargets x)
          { acc with defaultEntry := acc.defaultEntry.insert x }
      { acc with chosen := acc.chosen.set x (c.choose acc.targets x) }
    else acc

/-- The entry pass of one transition with domain `d` and targets `ts`. -/
def entryPass (hist : Vector (SSet c.n) c.n) (d : Fin c.n) (ts : List (Fin c.n)) : EntryAcc c.n :=
  let acc0 : EntryAcc c.n :=
    ⟨SSet.empty c.n, SSet.empty c.n, Vector.replicate c.n none, SSet.empty c.n, []⟩
  let acc1 := c.addTargets hist d ts acc0
  let acc2 := { acc1 with chosen := acc1.chosen.set d (c.choose acc1.targets d) }
  ((List.finRange c.n).filter (c.isDescendant d)).foldl (c.entryStep hist d) acc2

end WFChart

/-- Instructions of a plan. -/
inductive Instr (D : Datamodel) (n : Nat) where
  /-- Run a block of executable content with `In()` answered against `cfg`. -/
  | block (cfg : SSet n) (b : List (Action D))
  /-- Initialise a `<data>` item (late binding). -/
  | declare (cfg : SSet n) (d : DataDecl D)
  /-- Raise `done.state.id` with the `<donedata>` of the entered final state. -/
  | done (cfg : SSet n) (id : String) (dd : Option (DoneData D))
  /-- Raise a `done.state.id` without data (parallel completion). -/
  | raise (e : Event D.Val)
  /-- Produce an effect. -/
  | emit (f : Effect D.Val)
  /-- Cancel the invocations of an exited state. -/
  | uninvoke (s : Fin n)
  /-- Start the `k`-th invocation of a state. -/
  | invoke (cfg : SSet n) (s : Fin n) (k : Nat) (inv : Invoke D)

/-- A session with the effects produced so far. -/
structure Mach (D : Datamodel) (n : Nat) where
  snap : Snapshot D n
  effs : List (Effect D.Val)

namespace Mach

variable {n : Nat}

def ex (m : Mach D n) : ExState D := m.snap.exState m.effs
def withEx (m : Mach D n) (st : ExState D) : Mach D n := ⟨m.snap.withEx st, st.effects⟩

end Mach

/-- Evaluate a `<data>` initial value. -/
def evalData (ctx : Ctx) (d : DataDecl D) : EM D (Option D.Val) :=
  match d.expr, d.content with
  | some e, _ => some <$> EM.dm (D.evalExpr · ctx e)
  | none, some ct => some <$> evalContent ctx ct
  | none, none => pure none

/-- Declare a `<data>` item without a value, or set the initial value of one: an error queues
`error.execution` and leaves the item as it was (declared, unbound). -/
def runDeclare (ctx : Ctx) (d : DataDecl D) (st : ExState D) : ExState D :=
  match d.expr, d.content with
  | none, none => (runEM (EM.dm (D.declare · d.id none)) st).1
  | _, _ =>
    match EM.run (evalData ctx d) st with
    | (.ok v, st') => (runEM (EM.dm (D.declare · d.id v)) st').1
    | (.error e, st') => st'.raiseError e

/-- Evaluate `<donedata>`. -/
def evalDone (ctx : Ctx) : Option (DoneData D) → EM D (Option D.Val)
  | none => pure none
  | some dd => evalPayload ctx [] dd.params dd.content

/-- Raise `done.state.id` with evaluated donedata; on error queue `error.execution` first. -/
def runDone (ctx : Ctx) (id : String) (dd : Option (DoneData D)) (st : ExState D) : ExState D :=
  let ev (data : Option D.Val) : Event D.Val := { name := "done.state." ++ id, type := .platform, data := data }
  match EM.run (evalDone ctx dd) st with
  | (.ok v, st') => st'.enqueue (ev v)
  | (.error e, st') => (st'.raiseError e).enqueue (ev none)

/-- Whether an attempt failed. -/
def isFail {α : Type} : Except DmError α → Bool
  | .error _ => true
  | .ok _ => false

/-- Evaluate and start an invocation. The id comes first, and a failure to store it stops
there; `type`, `src`, the content and the payload are then each evaluated, even after one has
failed. The error raised is the one of the most recent call when it failed, else the generic
one (vertep's order and messages, so its journals replay). -/
-- @tg: implements:: [[openspec:step-semantics#Inline Child Documents]]
-- @tg: implements:: [[openspec:step-semantics#Invoke Evaluation Order]]
-- @tg: implements:: [[openspec:step-semantics#Invoke Error Message]]
def evalInvoke (ctx : Ctx) (inv : Invoke D) (s : String) :
    EM D (String × Option String × Option String × Option D.Val × Option D.Val) := do
  let (id, _) ← evalIdSpec ctx (freshInvokeId s) inv.id
  let type ← EM.attempt (evalOpt ctx inv.type)
  let src ← EM.attempt (evalOpt ctx inv.src)
  let content ← EM.attempt (match inv.content with
    | none => pure none
    | some (.markup m) => pure (some (D.ofString (markupText m)))
    | some ct => some <$> evalContent ctx ct)
  let data ← EM.attempt (evalPayload ctx inv.namelist inv.params none)
  -- A failure raises the error of the most recent datamodel call when that call failed. When a
  -- later part's call succeeded after an earlier part failed, it raises the generic error
  -- (vertep's `last_error`, which every call replaces).
  if isFail type || isFail src || isFail content || isFail data then
    if !(inv.namelist.isEmpty && inv.params.isEmpty) then
      match data with | .error e => throw e | .ok _ => EM.fail
    else if (match inv.content with | some (.expr _) | some (.text _) => true | _ => false) then
      match content with | .error e => throw e | .ok _ => EM.fail
    else if (match inv.src with | some (.expr _) => true | _ => false) then
      match src with | .error e => throw e | .ok _ => EM.fail
    else
      match type with | .error e => throw e | .ok _ => EM.fail
  else
    match data, content, src, type with
    | .ok data, .ok content, .ok src, .ok type => return (id, type, src, data, content)
    | _, _, _, _ => EM.fail

/-- Run one instruction. -/
def runInstr (c : WFChart D) (m : Mach D c.n) : Instr D c.n → Mach D c.n
  | .block cfg b => m.withEx (execBlock (ctxOf c cfg) b m.ex)
  | .declare cfg d => m.withEx (runDeclare (ctxOf c cfg) d m.ex)
  | .done cfg id dd => m.withEx (runDone (ctxOf c cfg) id dd m.ex)
  | .raise e => m.withEx (m.ex.enqueue e)
  | .emit f => m.withEx (m.ex.emit f)
  | .uninvoke s =>
    let (gone, keep) := m.snap.invocations.partition (·.state == s)
    ⟨{ m.snap with invocations := keep }, m.effs ++ gone.map (fun i => .uninvoke i.invokeid)⟩
  | .invoke cfg s k inv =>
    match EM.run (evalInvoke (ctxOf c cfg) inv (c.state s).id) m.ex with
    | (.ok (id, type, src, data, content), st') =>
      let m' := m.withEx (st'.emit (.invoke id type src data content inv.autoforward))
      { m' with snap := { m'.snap with invocations := m'.snap.invocations ++ [⟨id, s, k, inv.autoforward⟩] } }
    | (.error e, st') => m.withEx (st'.raiseError e)

def runInstrs (c : WFChart D) (m : Mach D c.n) (is : List (Instr D c.n)) : Mach D c.n :=
  is.foldl (runInstr c) m

namespace Spec

/-- Running a plan, relationally: blocks by `ExecL`, the rest by their evaluation. -/
inductive RunI (c : WFChart D) : Mach D c.n → List (Instr D c.n) → Mach D c.n → Prop where
  | nil {m} : RunI c m [] m
  | block {m cfg b is r m'} : ExecL (ctxOf c cfg) b m.ex r →
      RunI c (m.withEx r.1) is m' → RunI c m (.block cfg b :: is) m'
  | other {m i is m'} : (∀ cfg b, i ≠ .block cfg b) → RunI c (runInstr c m i) is m' →
      RunI c m (i :: is) m'

theorem runI_iff (c : WFChart D) : ∀ (is : List (Instr D c.n)) (m m' : Mach D c.n),
    RunI c m is m' ↔ runInstrs c m is = m'
  | [], m, m' => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .nil⟩
  | i :: is, m, m' => by
    constructor
    · intro h
      cases h with
      | block he hr =>
        simp only [runInstrs, List.foldl_cons, runInstr, execBlock]
        rw [(execL_iff _ _ _ _).mp he]
        exact (runI_iff c is _ m').mp hr
      | other _ hr => exact (runI_iff c is _ m').mp hr
    · intro h
      cases i with
      | block cfg b =>
        refine .block (execActs_rel _ b m.ex) ((runI_iff c is _ m').mpr ?_)
        simpa [runInstrs, runInstr, execBlock] using h
      | _ => exact .other (by intros; simp) ((runI_iff c is _ m').mpr h)

end Spec

end Harel.Core
