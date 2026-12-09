import Harel.Core.Compiled
import Harel.Core.StateSet

/-!
# Snapshots, effects and the content executor's state

A `Snapshot` is everything one chart session carries between steps: configuration, history
values, which states were ever entered (late binding), the datamodel store, the internal queue,
active invocations, known send ids, the id counter and the termination status. A step returns
the next snapshot and the `Effect`s for the system layer, in order.
-/

namespace Harel.Core

variable {D : Datamodel}

/-- Whether a session runs, has entered a top-level final state in the current macrostep
(`halted`), or has terminated with its `<donedata>`. -/
inductive Status (V : Type) where
  | running
  | halted
  | done (data : Option V)

/-- An active invocation: its id, the state that owns it and its `<invoke>`'s position. -/
structure Invocation (n : Nat) where
  invokeid : String
  state : Fin n
  index : Nat
  autoforward : Bool
deriving DecidableEq, Repr

/-- What a step asks the outside world to do. -/
inductive Effect (V : Type) where
  | send (event : String) (target : Option String) (type : Option String) (sendid : String)
      (delay : Nat) (data : Option V) (exposed : Bool)
  | cancel (sendid : String)
  | invoke (invokeid : String) (type : Option String) (src : Option String) (data : Option V)
      (content : Option V) (autoforward : Bool)
  | uninvoke (invokeid : String)
  | forward (invokeid : String) (event : Event V)
  | log (label : Option String) (value : Option V)

/-- The state of one chart session between steps. -/
-- @tg: implements:: [[openspec:step-semantics#Effect-Pure Session]]
structure Snapshot (D : Datamodel) (n : Nat) where
  config : SSet n
  history : Vector (SSet n) n
  entered : SSet n
  store : D.Store
  internal : List (Event D.Val)
  invocations : List (Invocation n)
  sendIds : List String
  /-- Ids generated so far for `<send>` and for `<invoke>`: the next ones are numbered from these
  plus one. -/
  sendCount : Nat
  invokeCount : Nat
  /-- The session's `_sessionid`, which prefixes generated send ids; the system layer sets it. -/
  sessionid : String
  status : Status D.Val
  /-- States entered in the current macrostep, whose invocations start at its end. -/
  toInvoke : SSet n
  /-- The `<send>` targets the system layer can deliver to, other than `#_internal`, the
  session's own `#_scxml_` address and its active invocations' `#_<invokeid>`; `none` outside a
  system, where every target is accepted. -/
  peers : Option (List String) := none

/-- The part of a snapshot executable content reads and writes. -/
structure ExState (D : Datamodel) where
  store : D.Store
  internal : List (Event D.Val)
  effects : List (Effect D.Val)
  sendIds : List String
  sendCount : Nat
  invokeCount : Nat
  sessionid : String
  peers : Option (List String) := none

/-- The platform event `error.execution`. -/
def errorEvent : Event D.Val := { name := "error.execution", type := .platform }

/-- `error.execution` for a failed operation: it carries the id of a failed `<send>`, and the
data `{kind: "execution", message}` (platform data, which W3C SCXML 5.10.1 allows). -/
-- @tg: implements:: [[openspec:step-semantics#Platform Events]]
def errorEventOf (e : DmError) : Event D.Val :=
  { (errorEvent : Event D.Val) with
    sendid := e.sendid
    data := some (D.record [("kind", D.ofString "execution"), ("message", D.ofString e.message)]) }

/-- The platform event `error.communication` for the `<send>` with id `sid`, which the session
could not dispatch (W3C SCXML 6.2.4). -/
def commErrorEvent (sid : String) : Event D.Val :=
  { name := "error.communication", type := .platform, sendid := some sid,
    data := some (D.record [("kind", D.ofString "communication")]) }

/-- Whether a session in a system can dispatch to `target`: no target (its own external queue),
`#_internal`, its own `#_scxml_` address, or one of the system's `peers`. Outside a system every
target is dispatched. -/
-- @tg: implements:: [[openspec:step-semantics#Unreachable Targets In A System]]
def ExState.reaches (st : ExState D) : Option String → Bool
  | none => true
  | some t => match st.peers with
    | none => true
    | some ps => t == "#_internal" || t == "#_scxml_" ++ st.sessionid || ps.contains t

/-- Queue `error.execution` for the failed operation `e`. -/
def ExState.raiseError (st : ExState D) (e : DmError) : ExState D :=
  { st with internal := st.internal ++ [errorEventOf (D := D) e] }

def ExState.enqueue (st : ExState D) (e : Event D.Val) : ExState D :=
  { st with internal := st.internal ++ [e] }

def ExState.emit (st : ExState D) (f : Effect D.Val) : ExState D :=
  { st with effects := st.effects ++ [f] }

namespace Snapshot

variable {n : Nat}

def exState (s : Snapshot D n) (effs : List (Effect D.Val)) : ExState D :=
  ⟨s.store, s.internal, effs, s.sendIds, s.sendCount, s.invokeCount, s.sessionid,
    s.peers.map (· ++ s.invocations.map fun i => "#_" ++ i.invokeid)⟩

def withEx (s : Snapshot D n) (st : ExState D) : Snapshot D n :=
  { s with
    store := st.store, internal := st.internal, sendIds := st.sendIds,
    sendCount := st.sendCount, invokeCount := st.invokeCount }

end Snapshot

/-- The id of a state, by which `In()` and targets name it. -/
def WFChart.find (c : WFChart D) (id : String) : Option (Fin c.n) :=
  (List.finRange c.n).find? (fun i => (c.state i).id == id)

/-- The context the datamodel evaluates in: `In(id)` against a configuration. -/
-- @tg: implements:: [[openspec:datamodel#In Predicate Is Native]]
def ctxOf (c : WFChart D) (cfg : SSet c.n) : Ctx :=
  ⟨fun id => match c.find id with | some i => cfg.mem i | none => false⟩

/-- CSS2 durations (`5s`, `0.5s`, `200ms`), in milliseconds. -/
def parseDelay (s : String) : Option Nat :=
  let cs : List Char := (s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace |>.reverse
  let digits (l : List Char) := l.all Char.isDigit && !l.isEmpty
  let num (l : List Char) : Nat := l.foldl (fun a ch => 10 * a + (ch.toNat - '0'.toNat)) 0
  let parse (body : List Char) (scale : Nat) : Option Nat :=
    match body.splitOn '.' with
    | [w] => if digits w then some (num w * scale) else none
    | [w, f] =>
      if (w.isEmpty || digits w) && digits f then
        let f3 := (f ++ ['0', '0', '0']).take 3
        some (num w * scale + num f3 * scale / 1000)
      else none
    | _ => none
  if cs.reverse.take 2 == ['s', 'm'] then parse (cs.take (cs.length - 2)) 1
  else if cs.reverse.take 1 == ['s'] then parse (cs.take (cs.length - 1)) 1000
  else none

end Harel.Core
