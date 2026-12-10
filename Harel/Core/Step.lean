import Harel.Core.Plan

/-!
# Microsteps, macrosteps and start

`Harel.Core.Spec` states the semantics of one session as inductive relations: `Select` (guard
evaluation and the declarative optimal set), `Microstep`, `Settle` (eventless transitions and
the internal queue, then invocations, until stable), `Start` and `Macrostep`, each indexed by
the number of steps it takes. `Harel.Core.Interp` defines the executable `select`, `microstep`,
`start` and `macrostep`, the last two taking fuel.
-/

namespace Harel.Core

variable {D : Datamodel}

namespace WFChart

variable (c : WFChart D)

/-- The states the selected transitions exit. -/
def exitUnion (cfg : SSet c.n) (hist : Vector (SSet c.n) c.n) (T : List (TId c.n)) : SSet c.n :=
  SSet.ofPred fun s => T.any fun t => (c.exitSet cfg hist t).mem s

/-- Record history for the history states whose parent exits (W3C 3.10). -/
def recordHistory (cfg X : SSet c.n) (hist : Vector (SSet c.n) c.n) : Vector (SSet c.n) c.n :=
  Vector.ofFn fun h =>
    match c.kind h, c.parent h with
    | .history deep, some p =>
      if X.mem p then
        if deep then SSet.ofPred fun d => cfg.mem d && c.isAtomic d && c.isDescendant p d
        else SSet.ofPred fun ch => cfg.mem ch && c.parent ch == some p
      else hist[h]
    | _, _ => hist[h]

/-- The selected transitions in execution order: document order under the prose, selection
order under `Erratum.transitionOrder`. -/
def order (v : Variant) (cands : List (TId c.n)) (S : TId c.n → Bool) : List (TId c.n) :=
  if v.transitionOrder then cands.filter S else c.allTIds.filter S

def bodyOf (t : TId c.n) : List (Action D) := ((c.transAt t).map (·.body)).getD []

def targetsOf (t : TId c.n) : List (Fin c.n) := ((c.transAt t).map (c.resolve ·.targets)).getD []

/-- Add one transition's entry pass. Its domain is the one its exit used (computed from the
history before this microstep records any); history targets are resolved with the recorded
history `hist`. -/
def entryAdd (domHist hist : Vector (SSet c.n) c.n) (acc : EntryAcc c.n) (t : TId c.n) :
    EntryAcc c.n :=
  match c.domain domHist t with
  | none => acc
  | some d =>
    let e := c.entryPass hist d (c.targetsOf t)
    ⟨acc.entered.union e.entered, acc.targets.union e.targets, acc.chosen,
      acc.defaultEntry.union e.defaultEntry, acc.histContent ++ e.histContent⟩

/-- The combined entry of the selected transitions. -/
def entryOf (domHist hist : Vector (SSet c.n) c.n) (T : List (TId c.n)) : EntryAcc c.n :=
  T.foldl (c.entryAdd domHist hist)
    ⟨SSet.empty c.n, SSet.empty c.n, Vector.replicate c.n none, SSet.empty c.n, []⟩

/-- `done.state` events after entering the final state `s` in configuration `cfg`. -/
def doneInstrs (v : Variant) (cfg : SSet c.n) (s : Fin c.n) : List (Instr D c.n) :=
  match c.parent s with
  | none => []
  | some p =>
    if p == c.root then []
    else
      let raiseFor (a : Fin c.n) : Instr D c.n :=
        .raise { name := "done.state." ++ (c.state a).id, type := .platform }
      let parallels :=
        if v.nestedParallelDone then
          match c.parent p with
          | some g => if c.kind g == .parallel && c.inFinal cfg c.n g then [g] else []
          | none => []
        else
          (c.properAncestors p).takeWhile fun a => c.kind a == .parallel && c.inFinal cfg c.n a
      .done cfg (c.state p).id (c.state s).donedata :: parallels.map raiseFor

/-- The instructions that enter the states of `E` (in document order) from configuration `C1`. -/
def entryInstrs (v : Variant) (C1 : SSet c.n) (entered : SSet c.n) (acc : EntryAcc c.n) :
    List (Instr D c.n) :=
  acc.entered.toList.flatMap fun s =>
    let cfg := SSet.ofPred fun i => C1.mem i || (acc.entered.mem i && i.1 ≤ s.1)
    (if c.1.binding == .late && !entered.mem s then
      ((c.state s).data.filter fun d => d.expr.isSome || d.content.isSome).map (.declare cfg)
     else []) ++
    (c.state s).onentry.map (.block cfg) ++
    (if acc.defaultEntry.mem s then [.block cfg (c.initialBody s)] else []) ++
    ((acc.histContent.filter (·.1 == s)).map fun p => .block cfg (c.historyBody p.2)) ++
    (if c.kind s == .final then c.doneInstrs v cfg s else [])

/-- The instructions that exit the states of `X` (in reverse document order) from `C`. -/
def exitInstrs (C X : SSet c.n) : List (Instr D c.n) :=
  X.toList.reverse.flatMap fun s =>
    let cfg := SSet.ofPred fun i => C.mem i && !(X.mem i && s.1 < i.1)
    (c.state s).onexit.map (.block cfg) ++ [.uninvoke s]

/-- Whether entering `E` enters a top-level final state. -/
def haltsOn (E : SSet c.n) : Bool :=
  E.toList.any fun s => c.kind s == .final && c.parent s == some c.root

end WFChart

/-- Everything a microstep does once its transitions are chosen: the plan, and how the
snapshot's configuration, history, entered and invoke sets change around running it. -/
structure Plan (D : Datamodel) (n : Nat) where
  history : Vector (SSet n) n
  instrs : List (Instr D n)
  config : SSet n
  entered : SSet n
  exited : SSet n
  halts : Bool

/-- The plan of a microstep taking the optimal set `S` among `cands`. -/
def mkPlan (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (cands : List (TId c.n))
    (S : TId c.n → Bool) : Plan D c.n :=
  let C := s.config
  let T := c.order v cands S
  let X := c.exitUnion C s.history T
  let H := c.recordHistory C X s.history
  let C1 := C.diff X
  let acc := c.entryOf s.history H T
  ⟨H, c.exitInstrs C X ++ T.map (fun t => .block C1 (c.bodyOf t)) ++
      c.entryInstrs v C1 s.entered acc,
    C1.union acc.entered, acc.entered, X, c.haltsOn acc.entered⟩

/-- The snapshot a plan starts from (history recorded). -/
def Plan.pre {n : Nat} (p : Plan D n) (m : Mach D n) : Mach D n :=
  ⟨{ m.snap with history := p.history }, m.effs⟩

/-- The snapshot after a plan's instructions ran. -/
def Plan.post {n : Nat} (p : Plan D n) (s : Snapshot D n) (m : Mach D n) : Mach D n :=
  ⟨{ m.snap with
      config := p.config, entered := s.entered.union p.entered,
      toInvoke := (s.toInvoke.diff p.exited).union p.entered,
      status := if p.halts then .halted else m.snap.status }, m.effs⟩

/-- Whether `e` is `done.invoke.id` from invocation `i`: the invoked session has ended (W3C SCXML
6.4), so leaving its state later does not cancel it. -/
-- @tg: implements:: [[openspec:step-semantics#Finished Invocations]]
def finishes {n : Nat} (e : Event D.Val) (i : Invocation n) : Bool :=
  e.invokeid == some i.invokeid && e.name == "done.invoke." ++ i.invokeid

/-- Bind `_event`. -/
def Mach.bind {n : Nat} (m : Mach D n) (e : Event D.Val) : Mach D n :=
  ⟨{ m.snap with
    store := D.bindEvent m.snap.store e
    invocations := m.snap.invocations.filter fun i => !(finishes e i) }, m.effs⟩

/-- Pop the next internal event. -/
def Mach.pop {n : Nat} (m : Mach D n) : Mach D n :=
  ⟨{ m.snap with internal := m.snap.internal.tail }, m.effs⟩

/-- The instructions run when an external event arrives: `<finalize>` of the invocation it
comes from, and forwarding to `autoforward` invocations (Appendix D `mainEventLoop`), except to
an invocation the event reports finished. -/
def externalInstrs (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) : List (Instr D c.n) :=
  s.invocations.flatMap fun inv =>
    (if e.invokeid == some inv.invokeid then
      [.block s.config ((((c.state inv.state).invokes[inv.index]?).map (·.finalize)).getD [])]
     else []) ++
    (if inv.autoforward && !finishes e inv then [.emit (.forward inv.invokeid e)] else [])

/-- The invocations started at the end of a macrostep, for states entered during it. -/
def invokeInstrs (c : WFChart D) (s : Snapshot D c.n) : List (Instr D c.n) :=
  (s.toInvoke.toList.filter s.config.mem).flatMap fun st =>
    (c.state st).invokes.zipIdx.map fun p => .invoke s.config st p.2 p.1

/-- Clear the macrostep's invoke set. -/
def Mach.clearInvoke {n : Nat} (m : Mach D n) : Mach D n :=
  ⟨{ m.snap with toInvoke := SSet.empty n }, m.effs⟩

/-- The donedata of the top-level final state the session halts in. -/
def finalDone (c : WFChart D) (cfg : SSet c.n) : Option (DoneData D) :=
  ((cfg.toList.find? fun s => c.kind s == .final && c.parent s == some c.root).map
    (c.state · |>.donedata)).getD none

/-- The instructions that exit every state when the session halts (Appendix D
`exitInterpreter`). -/
def haltInstrs (c : WFChart D) (s : Snapshot D c.n) : List (Instr D c.n) :=
  c.exitInstrs s.config s.config

/-- Mark the session done with its evaluated donedata. -/
def finish (c : WFChart D) (m : Mach D c.n) (cfg : SSet c.n) : Mach D c.n :=
  match EM.run (evalDone (ctxOf c cfg) (finalDone c cfg)) m.ex with
  | (.ok v, st) => let m' := m.withEx st; ⟨{ m'.snap with status := .done v }, m'.effs⟩
  | (.error e, st) => let m' := m.withEx (st.raiseError e); ⟨{ m'.snap with status := .done none }, m'.effs⟩

/-- The snapshot of a session before it starts, with datamodel store `init`, session id `sid`
and the `<send>` targets `peers` the system layer reaches. -/
def Snapshot.fresh (c : WFChart D) (init : D.Store) (sid : String)
    (peers : Option (List String) := none) : Snapshot D c.n :=
  ⟨(SSet.empty c.n).insert c.root, Vector.replicate c.n (SSet.empty c.n),
    (SSet.empty c.n).insert c.root, init, [], [], [], 0, 0, sid, .running, SSet.empty c.n, peers⟩

/-- The snapshot of a session before it starts, outside a system. -/
def Snapshot.initial (c : WFChart D) : Snapshot D c.n := Snapshot.fresh c D.init ""

/-- The startup instructions before the initial transition: every `<data>` item is declared
unbound, then the initial values are evaluated and set in document order (all of them under early
binding, the root's under late binding), then the global `<script>`. -/
def startInstrs (c : WFChart D) : List (Instr D c.n) :=
  let cfg := (SSet.empty c.n).insert c.root
  ((List.finRange c.n).flatMap fun s =>
    (c.state s).data.map fun d => .declare cfg { d with expr := none, content := none }) ++
  ((List.finRange c.n).flatMap fun s =>
    ((c.state s).data.filter fun d =>
      (c.1.binding == .early || s == c.root) && (d.expr.isSome || d.content.isSome)).map fun d =>
        .declare cfg d) ++
  (match c.1.script with | some e => [.block cfg [.script e]] | none => [])

/-- The initial transition's targets: the root's `initial`, or its first child. -/
def rootTargets (c : WFChart D) : List (Fin c.n) :=
  match c.initialTargets c.root with
  | [] => (c.defaultChild c.root).toList
  | ts => ts

/-- The initial transition's entry. -/
def startAcc (c : WFChart D) (m₁ : Mach D c.n) : EntryAcc c.n :=
  c.entryPass m₁.snap.history c.root (rootTargets c)

/-- The configuration the initial transition starts from: the root alone. -/
def rootConfig (c : WFChart D) : SSet c.n := (SSet.empty c.n).insert c.root

/-- The initial transition's instructions. -/
def startEntryInstrs (v : Variant) (c : WFChart D) (m₁ : Mach D c.n) : List (Instr D c.n) :=
  c.entryInstrs v (rootConfig c) m₁.snap.entered (startAcc c m₁)

/-- The session after the initial transition's instructions ran. -/
def startPost (c : WFChart D) (m₁ m₂ : Mach D c.n) : Mach D c.n :=
  let acc := startAcc c m₁
  let snap : Snapshot D c.n :=
    { m₂.snap with
      config := (rootConfig c).union acc.entered
      entered := m₁.snap.entered.union acc.entered
      toInvoke := acc.entered
      status := if c.haltsOn acc.entered then .halted else .running }
  ⟨snap, m₂.effs⟩

/-- The result of `start` or `macrostep`. -/
inductive Result (D : Datamodel) (n : Nat) where
  | ok (s : Snapshot D n) (effs : List (Effect D.Val))
  | outOfFuel

/-! ## The relational specification -/

namespace Spec

/-- Selection: guard evaluation, then an optimal set among the candidates. -/
def Select (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String)
    (cands : List (TId c.n)) (S : TId c.n → Bool) (m' : Mach D c.n) : Prop :=
  ∃ st, Gather c (ctxOf c m.snap.config) ev (c.atomics m.snap.config) [] m.ex (cands, st) ∧
    m' = m.withEx st ∧ Optimal v c m.snap.config m.snap.history cands S

/-- Taking the transitions of an optimal set: exit, transition content, entry. -/
def Apply (v : Variant) (c : WFChart D) (m : Mach D c.n) (cands : List (TId c.n))
    (S : TId c.n → Bool) (m' : Mach D c.n) : Prop :=
  let p := mkPlan v c m.snap cands S
  ∃ m₁, RunI c (p.pre m) p.instrs m₁ ∧ m' = p.post m.snap m₁

/-- A microstep on an event (`some name`) or eventless (`none`): some transition is selected
and taken. -/
-- @tg: implements:: [[openspec:step-semantics#Relational Specification]]
def Microstep (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String)
    (m' : Mach D c.n) : Prop :=
  ∃ cands S m₁, Select v c m ev cands S m₁ ∧ (∃ t, S t = true) ∧ Apply v c m₁ cands S m'

/-- No transition is selected (the guards may still have changed the store and queue). -/
def NoMicrostep (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String)
    (m' : Mach D c.n) : Prop :=
  ∃ cands S, Select v c m ev cands S m' ∧ ∀ t, S t = false

/-- Stabilisation after a microstep, counting its steps: eventless transitions first, then
internal events in order, then the invocations of the states entered, until no transition and
no internal event remain (W3C 3.13, Appendix D `mainEventLoop`). A session that entered a
top-level final state exits every state and is done. -/
inductive Settle (v : Variant) (c : WFChart D) : Mach D c.n → Nat → Mach D c.n → Prop where
  | halt {m m₁} : m.snap.status = .halted → RunI c m (haltInstrs c m.snap) m₁ →
      Settle v c m 0 (finish c m₁ m.snap.config)
  | isDone {m d} : m.snap.status = .done d → Settle v c m 0 m
  | eventless {m m₁ k m'} : m.snap.status = .running → Microstep v c m none m₁ →
      Settle v c m₁ k m' → Settle v c m (k + 1) m'
  | internal {m m₁ e q m₂ k m'} : m.snap.status = .running → NoMicrostep v c m none m₁ →
      m₁.snap.internal = e :: q → Microstep v c (m₁.pop.bind e) (some e.name) m₂ →
      Settle v c m₂ k m' → Settle v c m (k + 1) m'
  | internalIgnored {m m₁ e q m₂ k m'} : m.snap.status = .running → NoMicrostep v c m none m₁ →
      m₁.snap.internal = e :: q → NoMicrostep v c (m₁.pop.bind e) (some e.name) m₂ →
      Settle v c m₂ k m' → Settle v c m (k + 1) m'
  | invokeMore {m m₁ m₂ k m'} : m.snap.status = .running → NoMicrostep v c m none m₁ →
      m₁.snap.internal = [] → RunI c m₁ (invokeInstrs c m₁.snap) m₂ →
      m₂.snap.internal ≠ [] → Settle v c m₂.clearInvoke k m' → Settle v c m (k + 1) m'
  | stable {m m₁ m₂} : m.snap.status = .running → NoMicrostep v c m none m₁ →
      m₁.snap.internal = [] → RunI c m₁ (invokeInstrs c m₁.snap) m₂ →
      m₂.snap.internal = [] → Settle v c m 0 m₂.clearInvoke

/-- The start of a session in `k` steps: data, script, the initial transition, then
stabilisation. -/
-- @tg: implements:: [[openspec:step-semantics#Relational Specification]]
inductive StartFromN (v : Variant) (c : WFChart D) (s₀ : Snapshot D c.n) :
    Nat → Snapshot D c.n → List (Effect D.Val) → Prop where
  | mk {m₁ m₂ k m'} :
      RunI c ⟨s₀, []⟩ (startInstrs c) m₁ →
      RunI c m₁ (startEntryInstrs v c m₁) m₂ →
      Settle v c (startPost c m₁ m₂) k m' →
      StartFromN v c s₀ k m'.snap m'.effs

/-- The start of a session outside a system, from `Snapshot.initial`. -/
abbrev StartN (v : Variant) (c : WFChart D) : Nat → Snapshot D c.n → List (Effect D.Val) → Prop :=
  StartFromN v c (Snapshot.initial c)

/-- A macrostep in `k` steps: the external event is bound, `<finalize>` and forwarding run,
the event's transitions are taken (if any), then the session stabilises. A session that is
not running ignores events. -/
inductive MacrostepN (v : Variant) (c : WFChart D) :
    Snapshot D c.n → Event D.Val → Nat → Snapshot D c.n → List (Effect D.Val) → Prop where
  | notRunning {s e} : s.status ≠ .running → MacrostepN v c s e 0 s []
  | taken {s e m₁ m₂ k m'} : s.status = .running →
      RunI c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e) m₁ →
      Microstep v c m₁ (some e.name) m₂ → Settle v c m₂ k m' → MacrostepN v c s e (k + 1) m'.snap m'.effs
  | ignored {s e m₁ m₂ k m'} : s.status = .running →
      RunI c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e) m₁ →
      NoMicrostep v c m₁ (some e.name) m₂ → Settle v c m₂ k m' → MacrostepN v c s e (k + 1) m'.snap m'.effs

/-- Startup from the fresh snapshot `s₀` reaches `s` with effects `effs`. -/
def StartFrom (v : Variant) (c : WFChart D) (s₀ s : Snapshot D c.n) (effs : List (Effect D.Val)) :
    Prop :=
  ∃ k, StartFromN v c s₀ k s effs

/-- Startup reaches `s` with effects `effs`. -/
def Start (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (effs : List (Effect D.Val)) : Prop :=
  ∃ k, StartN v c k s effs

/-- A macrostep from `s` on external event `e` reaches `s'` with effects `effs`. -/
def Macrostep (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val)
    (s' : Snapshot D c.n) (effs : List (Effect D.Val)) : Prop :=
  ∃ k, MacrostepN v c s e k s' effs

/-- Cancelling a session: a running one exits its configuration as when it halts (`onexit`,
`uninvoke` per state, in exit order), evaluates its `donedata`, drops its internal queue and is
done; any other is left as it is. -/
-- @tg: implements:: [[openspec:step-semantics#Cancellation Specified]]
inductive Cancel (c : WFChart D) : Snapshot D c.n → Snapshot D c.n → List (Effect D.Val) → Prop where
  | running {s m₁} : s.status = .running → RunI c ⟨s, []⟩ (haltInstrs c s) m₁ →
      Cancel c s { (finish c m₁ s.config).snap with internal := [] } (finish c m₁ s.config).effs
  | notRunning {s} : s.status ≠ .running → Cancel c s s []

end Spec

/-! ## The interpreter -/

namespace Interp

/-- Guard evaluation and the greedy optimal set. -/
def select (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String) :
    List (TId c.n) × (TId c.n → Bool) × Mach D c.n :=
  let (cands, st) := candidates c m.snap.config ev m.ex
  (cands, (fun t => decide (t ∈ greedy v c m.snap.config m.snap.history cands)), m.withEx st)

/-- Take the transitions of a selection. -/
def apply (v : Variant) (c : WFChart D) (m : Mach D c.n) (cands : List (TId c.n))
    (S : TId c.n → Bool) : Mach D c.n :=
  let p := mkPlan v c m.snap cands S
  p.post m.snap (runInstrs c (p.pre m) p.instrs)

/-- One microstep, when a transition is selected; otherwise the state after guard
evaluation. -/
def microstep (v : Variant) (c : WFChart D) (m : Mach D c.n) (ev : Option String) :
    Bool × Mach D c.n :=
  let (cands, S, m₁) := select v c m ev
  if cands.any S then (true, apply v c m₁ cands S) else (false, m₁)

/-- Stabilisation with fuel: each eventless microstep, internal event and extra invoke round
costs one unit; `none` when the fuel runs out. -/
def settle (v : Variant) (c : WFChart D) : Nat → Mach D c.n → Option (Mach D c.n)
  | fuel, m =>
    match m.snap.status with
    | .halted => some (finish c (runInstrs c m (haltInstrs c m.snap)) m.snap.config)
    | .done _ => some m
    | .running =>
      match microstep v c m none with
      | (true, m₁) => match fuel with
        | 0 => none
        | f + 1 => settle v c f m₁
      | (false, m₁) =>
        match m₁.snap.internal with
        | e :: _ => match fuel with
          | 0 => none
          | f + 1 => settle v c f (microstep v c (m₁.pop.bind e) (some e.name)).2
        | [] =>
          let m₂ := runInstrs c m₁ (invokeInstrs c m₁.snap)
          match m₂.snap.internal with
          | [] => some m₂.clearInvoke
          | _ :: _ => match fuel with
            | 0 => none
            | f + 1 => settle v c f m₂.clearInvoke

/-- Start a session from the fresh snapshot `s₀`; `outOfFuel` when stabilisation needs more than
`fuel` steps. -/
-- @tg: implements:: [[openspec:step-semantics#Executable Interpreter]]
def startFrom (fuel : Nat) (v : Variant) (c : WFChart D) (s₀ : Snapshot D c.n) : Result D c.n :=
  let m₁ := runInstrs c ⟨s₀, []⟩ (startInstrs c)
  let m₂ := runInstrs c m₁ (startEntryInstrs v c m₁)
  let m₃ := startPost c m₁ m₂
  match settle v c fuel m₃ with
  | some m => .ok m.snap m.effs
  | none => .outOfFuel

/-- Start a session outside a system; `outOfFuel` when stabilisation needs more than `fuel`
steps. -/
def start (fuel : Nat) (v : Variant) (c : WFChart D) : Result D c.n :=
  startFrom fuel v c (Snapshot.initial c)

/-- Process one external event; `outOfFuel` when stabilisation needs more than `fuel` steps.
A session that is not running ignores events. -/
def macrostep (fuel : Nat) (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) :
    Result D c.n :=
  match s.status with
  | .running =>
    match fuel with
    | 0 => .outOfFuel
    | f + 1 =>
      let m₁ := runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e)
      match settle v c f (microstep v c m₁ (some e.name)).2 with
      | some m => .ok m.snap m.effs
      | none => .outOfFuel
  | _ => .ok s []

/-- Cancel a session (vertep's `Cancel` input, W3C Appendix D `exitInterpreter`): a running
session exits every active state in exit order, evaluates its `donedata`, drops its internal
queue and is done; a session that is not running is returned unchanged. No fuel is needed. -/
-- @tg: implements:: [[openspec:step-semantics#Session Cancellation]]
def cancel (c : WFChart D) (s : Snapshot D c.n) : Snapshot D c.n × List (Effect D.Val) :=
  match s.status with
  | .running =>
    let m := finish c (runInstrs c ⟨s, []⟩ (haltInstrs c s)) s.config
    ({ m.snap with internal := [] }, m.effs)
  | _ => (s, [])

end Interp

end Harel.Core
