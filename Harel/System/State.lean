import Harel.Core

/-!
# System state and its primitive changes

A system is a tree of core sessions: each `Session` holds one chart's snapshot and external
queue. Around it are the children waiting to start (`Pending`), the delayed sends (`Timer`), a
logical millisecond clock and a trace of `Note`s, newest first.

Every change of a system goes through the primitives of this file (`push`, `mapQueue`,
`addTimer`, `cancelOne`, `fireOne`, `addPending`, `endOne`, `admit`, `setSession`), each guarded
so that it keeps the invariants `Harel.System.Good` states. The theorems of
`Harel.System.Theorems` are proved one primitive at a time.
-/

namespace Harel.System

open Harel.Core

variable {D : Datamodel}

/-- The SCXML Event I/O Processor's type URI, which `origintype` carries. -/
def scxmlProcessor : String := "http://www.w3.org/TR/scxml/#SCXMLEventProcessor"

/-- The session id of the session numbered `num`. -/
def sidOf (num : Nat) : String := "session" ++ toString num

/-- The `#_scxml_` address of the session numbered `num`. -/
def addrOf (num : Nat) : String := "#_scxml_" ++ sidOf num

/-- A running session of the tree. -/
structure Session (D : Datamodel) where
  num : Nat
  /-- The number of the session that invoked it; `none` for the root. -/
  parent : Option Nat
  invokeid : Option String
  chart : WFChart D
  snap : Snapshot D chart.n
  /-- The external queue. -/
  queue : List (Event D.Val)

/-- A session to start: the root, or a child of an `<invoke>` whose chart was resolved. -/
structure Pending (D : Datamodel) where
  num : Nat
  parent : Option Nat
  invokeid : Option String
  chart : WFChart D
  /-- The invoke's `namelist` and `<param>` values, which override the child's `<data>`. -/
  params : Option D.Val

/-- A delayed `<send>`: the `seq`-th of the system, due at logical time `due`. -/
structure Timer (D : Datamodel) where
  seq : Nat
  due : Nat
  /-- The number of the sending session; `<cancel>` reaches its own sends only. -/
  owner : Nat
  sendid : String
  /-- The number of the session it is delivered to. -/
  dest : Nat
  event : Event D.Val

/-- What the system records, newest first. -/
inductive Note (V : Type) where
  /-- The delayed send `seq` was delivered. -/
  | deliver (seq : Nat)
  /-- The delayed send `seq` was cancelled before its due time. -/
  | cancel (seq : Nat)
  /-- Session `num` reached a top-level final state and left the tree. -/
  | done (num : Nat)
  /-- Session `num` left the tree without finishing: its invoking state was exited, its
  parent left, or its chart could not start. -/
  | cancelled (num : Nat)
  /-- Session `num` processed the external event `name`. -/
  | step (num : Nat) (name : String)
  /-- Session `num` ran `<log>`. -/
  | log (num : Nat) (label : Option String) (value : Option V)

/-- Whether a note ends session `n`. -/
def Note.ends {V : Type} (n : Nat) : Note V → Bool
  | .done m => m == n
  | .cancelled m => m == n
  | _ => false

/-- Whether a note is `done n`. -/
def Note.isDone {V : Type} (n : Nat) : Note V → Bool
  | .done m => m == n
  | _ => false

/-- Whether a note neither delivers nor cancels a send. -/
def Note.plain {V : Type} : Note V → Bool
  | .deliver _ => false
  | .cancel _ => false
  | _ => true

/-- The state of a system. -/
structure Sys (D : Datamodel) where
  sessions : List (Session D) := []
  pending : List (Pending D) := []
  timers : List (Timer D) := []
  /-- The logical clock, in milliseconds. -/
  now : Nat := 0
  /-- The number the next session gets; numbers are never reused. -/
  nextNum : Nat := 0
  /-- The number the next delayed send gets. -/
  nextSeq : Nat := 0
  trace : List (Note D.Val) := []

/-- What the system needs from its caller. -/
structure Host (D : Datamodel) where
  /-- The chart of an SCXML `<invoke>`, from its `src` or its evaluated `<content>`. -/
  resolve : Option String → Option D.Val → Option (WFChart D)
  /-- The store a session starts from: its session id, its chart, and its invoke's params. -/
  initStore : String → (c : WFChart D) → Option D.Val → D.Store
  /-- An `<invoke>` of another type, its `src` and params: the events it answers with, or
  `none` when the type is not supported. -/
  other : String → Option String → Option D.Val → Option (List (Event D.Val)) :=
    fun _ _ _ => none

/-- The system before its root session (numbered 0) starts. -/
def Sys.init (c : WFChart D) : Sys D :=
  { pending := [⟨0, none, none, c, none⟩], nextNum := 1 }

namespace Sys

/-- Whether session `n` is in the tree or waiting to start. -/
def isLive (σ : Sys D) (n : Nat) : Bool :=
  σ.sessions.any (·.num == n) || σ.pending.any (·.num == n)

/-! ## Primitives -/

/-- Record a note. -/
def push (σ : Sys D) (x : Note D.Val) : Sys D := { σ with trace := x :: σ.trace }

/-- Change the external queue of session `n`. -/
def mapQueue (σ : Sys D) (n : Nat) (f : List (Event D.Val) → List (Event D.Val)) : Sys D :=
  { σ with sessions := σ.sessions.map fun x => if x.num == n then { x with queue := f x.queue } else x }

/-- Queue `e` at the back of session `n`'s external queue. -/
def enqueue (σ : Sys D) (n : Nat) (e : Event D.Val) : Sys D := σ.mapQueue n (· ++ [e])

/-- Queue `e` at the front of session `n`'s external queue. -/
def enqueueFront (σ : Sys D) (n : Nat) (e : Event D.Val) : Sys D := σ.mapQueue n (e :: ·)

/-- Schedule a delayed send. -/
def addTimer (σ : Sys D) (due owner : Nat) (sendid : String) (dest : Nat) (e : Event D.Val) :
    Sys D :=
  { σ with timers := σ.timers ++ [⟨σ.nextSeq, due, owner, sendid, dest, e⟩],
           nextSeq := σ.nextSeq + 1 }

/-- Forget the delayed send `q`. -/
def dropTimer (σ : Sys D) (q : Nat) : Sys D := { σ with timers := σ.timers.filter (·.seq != q) }

/-- Cancel the pending delayed send `q`. -/
def cancelOne (σ : Sys D) (q : Nat) : Sys D :=
  if σ.timers.any (·.seq == q) then (σ.dropTimer q).push (.cancel q) else σ

/-- Deliver the pending delayed send `t`. -/
def fireOne (σ : Sys D) (t : Timer D) : Sys D :=
  if σ.timers.any (·.seq == t.seq) then ((σ.dropTimer t.seq).push (.deliver t.seq)).enqueue t.dest t.event
  else σ

/-- A child to start, numbered `nextNum`. -/
def addPending (σ : Sys D) (parent : Option Nat) (invokeid : Option String) (c : WFChart D)
    (params : Option D.Val) : Sys D :=
  { σ with pending := σ.pending ++ [⟨σ.nextNum, parent, invokeid, c, params⟩],
           nextNum := σ.nextNum + 1 }

/-- Session `n` leaves the tree, finished (`done`) or not; its delayed sends are dropped
(W3C SCXML 6.2.4: an ended session sends nothing). -/
-- @tg: implements:: [[openspec:system-layer#Ended Sessions Send Nothing]]
def endOne (σ : Sys D) (n : Nat) (done : Bool) : Sys D :=
  if σ.isLive n then
    ({ σ with sessions := σ.sessions.filter (·.num != n), pending := σ.pending.filter (·.num != n),
               timers := σ.timers.filter (·.owner != n) }).push
      (if done then .done n else .cancelled n)
  else σ

/-- The pending child `p` has started with snapshot `s`. -/
def admit (σ : Sys D) (p : Pending D) (s : Snapshot D p.chart.n) : Sys D :=
  if σ.pending.any (·.num == p.num) then
    { σ with pending := σ.pending.filter (·.num != p.num),
             sessions := σ.sessions ++ [⟨p.num, p.parent, p.invokeid, p.chart, s, []⟩] }
  else σ

/-- Replace the session numbered `x.num` by `x`. -/
def setSession (σ : Sys D) (x : Session D) : Sys D :=
  { σ with sessions := σ.sessions.map fun y => if y.num == x.num then x else y }

/-! ## Composite changes -/

/-- Cancel the delayed sends `owner` made with id `sendid`. -/
def cancelSends (σ : Sys D) (owner : Nat) (sendid : String) : Sys D :=
  ((σ.timers.filter fun t => t.owner == owner && t.sendid == sendid).map (·.seq)).foldl
    cancelOne σ

/-- A session or child whose parent has left the tree. -/
def orphan (σ : Sys D) : Option Nat :=
  match σ.sessions.find? (fun x => x.parent.any (!σ.isLive ·)) with
  | some x => some x.num
  | none => (σ.pending.find? (fun p => p.parent.any (!σ.isLive ·))).map (·.num)

/-- Cancel orphans, up to `fuel` of them. -/
def prune (σ : Sys D) : Nat → Sys D
  | 0 => σ
  | f + 1 => match σ.orphan with
    | some n => (σ.endOne n false).prune f
    | none => σ

/-- Session `n` and every session below it leave the tree. -/
def endTree (σ : Sys D) (n : Nat) (done : Bool) : Sys D :=
  let σ' := σ.endOne n done
  σ'.prune (σ'.sessions.length + σ'.pending.length)

/-- The session or pending child that session `n` invoked as `id`. -/
def childOf (σ : Sys D) (n : Nat) (id : String) : Option Nat :=
  match σ.sessions.find? (fun x => x.parent == some n && x.invokeid == some id) with
  | some x => some x.num
  | none => (σ.pending.find? (fun p => p.parent == some n && p.invokeid == some id)).map (·.num)

/-- The `<send>` targets session `num` (with parent `parent`) can reach, besides `#_internal`,
its own address and its invocations (which the core knows): its parent and every session's
address. -/
def peersOf (σ : Sys D) (num : Nat) (parent : Option Nat) : List String :=
  (if parent.any (fun p => σ.sessions.any (·.num == p)) then ["#_parent"] else []) ++
  (σ.sessions.filter (·.num != num)).map (fun x => addrOf x.num)

/-- The session a send of session `me` to `target` goes to. -/
def route (σ : Sys D) (me : Session D) : Option String → Option Nat
  | none => some me.num
  | some t =>
    if t == "#_internal" || t == addrOf me.num then some me.num
    else if t == "#_parent" then me.parent
    else match σ.sessions.find? (fun x => addrOf x.num == t) with
      | some x => some x.num
      | none =>
        (σ.sessions.find? (fun x => x.parent == some me.num && x.invokeid.map ("#_" ++ ·) == some t)).map
          (·.num)

end Sys

/-- The event a send of session `me` delivers to session `dest`. -/
def outgoing (me : Session D) (dest : Nat) (name : String) (sendid : String) (exposed : Bool)
    (data : Option D.Val) : Event D.Val :=
  { name, type := .external, sendid := if exposed then some sendid else none,
    origin := some (addrOf me.num), origintype := some scxmlProcessor,
    invokeid := if me.parent == some dest then me.invokeid else none, data }

/-- `error.execution` for an `<invoke>` that could not start. -/
def invokeError (id : String) : Event D.Val :=
  { (errorEvent : Event D.Val) with invokeid := some id }

/-- `done.invoke.<id>` with the child's `<donedata>`. -/
def doneInvoke (id : String) (data : Option D.Val) : Event D.Val :=
  { name := "done.invoke." ++ id, type := .external, invokeid := some id, data }

/-- Whether an `<invoke>` type names SCXML (W3C SCXML 6.4.1). -/
def scxmlInvoke : Option String → Bool
  | none => true
  | some t => t == scxmlProcessor || t == "http://www.w3.org/TR/scxml/" ||
      t == "http://www.w3.org/TR/scxml" || t == "scxml"

namespace Sys

/-- Perform one effect of session `me`. A send the core accepted always routes, since the core
checked its target against `peersOf`; one that does not is dropped. -/
-- @tg: implements:: [[openspec:system-layer#Event Routing]]
-- @tg: implements:: [[openspec:system-layer#Other Invoke Types]]
def perform (host : Host D) (me : Session D) (σ : Sys D) : Effect D.Val → Sys D
  | .send ev target _ sendid delay data exposed =>
    match σ.route me target with
    | none => σ
    | some d =>
      let e := outgoing me d ev sendid exposed data
      if delay == 0 then σ.enqueue d e else σ.addTimer (σ.now + delay) me.num sendid d e
  | .cancel sid => σ.cancelSends me.num sid
  | .invoke id type src data content _ =>
    if scxmlInvoke type then
      match host.resolve src content with
      | some c => σ.addPending (some me.num) (some id) c data
      | none => σ.enqueueFront me.num (invokeError id)
    else
      match host.other (type.getD "") src data with
      | some evs => evs.foldl (fun σ e => σ.enqueue me.num { e with invokeid := some id }) σ
      | none => σ.enqueueFront me.num (invokeError id)
  | .uninvoke id =>
    match σ.childOf me.num id with
    | some n => σ.endTree n false
    | none => σ
  | .forward id ev =>
    match σ.childOf me.num id with
    | some n => σ.enqueue n ev
    | none => σ
  | .log label value => σ.push (.log me.num label value)

/-- After its effects: a session that finished leaves the tree with its subtree, and its parent
gets `done.invoke.<id>`. -/
-- @tg: implements:: [[openspec:system-layer#SCXML Invoke]]
def conclude (σ : Sys D) (me : Session D) (status : Status D.Val) : Sys D :=
  match status with
  | .done data =>
    let σ' := σ.endTree me.num true
    match me.parent, me.invokeid with
    | some p, some id => σ'.enqueue p (doneInvoke id data)
    | _, _ => σ'
  | _ => σ

/-- The snapshot a pending child starts from. -/
def freshFor (σ : Sys D) (host : Host D) (p : Pending D) : Snapshot D p.chart.n :=
  Snapshot.fresh p.chart (host.initStore (sidOf p.num) p.chart p.params) (sidOf p.num)
    (some (σ.peersOf p.num p.parent))

/-- The system after pending child `p` started with snapshot `s` and effects `effs`. -/
def afterStart (σ : Sys D) (host : Host D) (p : Pending D) (s : Snapshot D p.chart.n)
    (effs : List (Effect D.Val)) : Sys D :=
  let x : Session D := ⟨p.num, p.parent, p.invokeid, p.chart, s, []⟩
  (effs.foldl (perform host x) (σ.admit p s)).conclude x s.status

/-- The snapshot session `x` takes its next macrostep from, knowing its current peers. -/
def prep (σ : Sys D) (x : Session D) : Snapshot D x.chart.n :=
  { x.snap with peers := some (σ.peersOf x.num x.parent) }

/-- The system after session `x`, its queue now `rest`, took a macrostep on `e` to `s'` with
effects `effs`. -/
def afterMacro (σ : Sys D) (host : Host D) (x : Session D) (e : Event D.Val)
    (rest : List (Event D.Val)) (s' : Snapshot D x.chart.n) (effs : List (Effect D.Val)) : Sys D :=
  let x' : Session D := { x with snap := s', queue := rest }
  (effs.foldl (perform host x') ((σ.setSession x').push (.step x.num e.name))).conclude x' s'.status

/-- The earliest delayed send: least due time, then least sequence number. -/
def nextTimer (σ : Sys D) : Option (Timer D) :=
  σ.timers.foldl (fun b t => match b with
    | none => some t
    | some b => if t.due < b.due || (t.due == b.due && t.seq < b.seq) then some t else some b) none

/-- The earliest delayed send, if it is due. -/
def dueTimer (σ : Sys D) : Option (Timer D) :=
  σ.nextTimer.filter (·.due ≤ σ.now)

/-- The first session with an external event to process. -/
def ready (σ : Sys D) : Option (Session D) :=
  σ.sessions.find? (!·.queue.isEmpty)

/-- The system after delivering the due send `t`. -/
def fire (σ : Sys D) (t : Timer D) : Sys D := σ.fireOne t

/-- The system with its clock at `t`. -/
def tick (σ : Sys D) (t : Nat) : Sys D := { σ with now := t }

end Sys

/-! ## The relational system step -/

/-- One step of the system, over the core's relational specification. Pending children start
first, then due delayed sends are delivered in order of due time and send order, then the first
session with an external event takes a macrostep; only when none of these applies does the clock
advance to the next due time. -/
-- @tg: implements:: [[openspec:system-layer#System State]]
inductive SystemStep (host : Host D) (v : Variant) : Sys D → Sys D → Prop where
  | boot {σ : Sys D} {p rest s effs} : σ.pending = p :: rest →
      Spec.StartFrom v p.chart (σ.freshFor host p) s effs →
      SystemStep host v σ (σ.afterStart host p s effs)
  | fire {σ : Sys D} {t} : σ.pending = [] → σ.dueTimer = some t → SystemStep host v σ (σ.fire t)
  | macrostep {σ : Sys D} {x e rest s' effs} : σ.pending = [] → σ.dueTimer = none →
      σ.ready = some x → x.queue = e :: rest →
      Spec.Macrostep v x.chart (σ.prep x) e s' effs →
      SystemStep host v σ (σ.afterMacro host x e rest s' effs)
  | tick {σ : Sys D} {t} : σ.pending = [] → σ.dueTimer = none → σ.ready = none →
      σ.nextTimer = some t → SystemStep host v σ (σ.tick t.due)

/-- The systems reachable from the start of chart `c`. -/
inductive Reachable (host : Host D) (v : Variant) (c : WFChart D) : Sys D → Prop where
  | init : Reachable host v c (Sys.init c)
  | step {σ σ'} : Reachable host v c σ → SystemStep host v σ σ' → Reachable host v c σ'

/-! ## The executable system -/

/-- The result of one executable system step. -/
inductive Outcome (D : Datamodel) where
  | step (σ : Sys D)
  /-- Nothing is left to do: no pending child, queued event or delayed send. -/
  | idle
  /-- A session needed more than the fuel to stabilise. -/
  | outOfFuel

/-- One system step, computed with the core interpreter. -/
-- @tg: implements:: [[openspec:system-layer#System State]]
def step (host : Host D) (fuel : Nat) (v : Variant) (σ : Sys D) : Outcome D :=
  match σ.pending with
  | p :: _ =>
    match Interp.startFrom fuel v p.chart (σ.freshFor host p) with
    | .ok s effs => .step (σ.afterStart host p s effs)
    | .outOfFuel => .outOfFuel
  | [] =>
    match σ.dueTimer with
    | some t => .step (σ.fire t)
    | none =>
      match σ.ready with
      | some x =>
        match x.queue with
        | e :: rest =>
          match Interp.macrostep fuel v x.chart (σ.prep x) e with
          | .ok s' effs => .step (σ.afterMacro host x e rest s' effs)
          | .outOfFuel => .outOfFuel
        | [] => .idle
      | none =>
        match σ.nextTimer with
        | some t => .step (σ.tick t.due)
        | none => .idle

/-- Why a run stopped. -/
inductive Stop where
  | idle
  | outOfFuel
  /-- The step budget ran out. -/
  | budget
deriving DecidableEq, Repr

/-- Run at most `steps` system steps. -/
def run (host : Host D) (fuel : Nat) (v : Variant) : Nat → Sys D → Sys D × Stop
  | 0, σ => (σ, .budget)
  | k + 1, σ =>
    match step host fuel v σ with
    | .step σ' => run host fuel v k σ'
    | .idle => (σ, .idle)
    | .outOfFuel => (σ, .outOfFuel)

/-- Start chart `c` as the root of a system and run it. -/
def runChart (host : Host D) (fuel : Nat) (v : Variant) (steps : Nat) (c : WFChart D) :
    Sys D × Stop :=
  run host fuel v steps (Sys.init c)

end Harel.System
