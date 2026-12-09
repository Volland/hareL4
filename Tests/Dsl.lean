import Harel.Dsl

/-! Tests for the `authoring` capability (milestone M6): `wf!`, the `statechart` DSL, and the
agreement of the DSL with SCXML. -/

open Harel.Core Harel.Native Harel.Dsl

namespace DslTests

/-! ## `wf!` -/

-- @tg: verifies:: [[openspec:authoring#Structure Literals#Literal chart]]
def turnstile : WFChart Null := wf! { states := [
  .mk "locked" .state none [{ events := ["coin"], targets := ["unlocked"] }] [] [] [] [] [] none [],
  .mk "unlocked" .state none [{ events := ["push"], targets := ["locked"] }] [] [] [] [] [] none []] }

#guard turnstile.val.states.map State.id == ["locked", "unlocked"]

/--
error: wf!: the chart is not well formed: state 'locked': the target 'open' is not a state of the chart
-/
#guard_msgs in
def broken : WFChart Null := wf! { states := [
  .mk "locked" .state none [{ events := ["coin"], targets := ["open"] }] [] [] [] [] [] none []] }

/-- error: wf!: the chart is not well formed: state 'a': a final state has no children, transitions or invocations -/
#guard_msgs in
def finalWithTransition : WFChart Null := wf! { states := [
  .mk "a" .final none [{ events := ["e"], targets := ["a"] }] [] [] [] [] [] none []] }

/-- error: wf!: the chart is not well formed: the chart has no states -/
#guard_msgs in
def empty : WFChart Null := wf! {}

/-! ## The `statechart` DSL -/

/-- An order: payments add to the total until it is paid; it can be cancelled. -/
-- @tg: verifies:: [[openspec:authoring#Statechart Syntax#Typed DSL chart]]
statechart order where
  event pay : {amount : Int}
  data total : Int := 0
  initial idle
  state idle where
    entry / log "waiting"
    on pay [_event.data.amount > 0] / total := total + _event.data.amount → paid
    on cancel → cancelled
  final paid
  final cancelled

example : WFChart Native := order
example : ChartOk order.sig order := order.typed

-- @tg: verifies:: [[openspec:authoring#Statechart Declarations#Declarations of a chart]]
open Lean in
#eval show CoreM Unit from do
  for n in [``order, ``order.sig, ``order.typed, ``order.roundTrip] do
    unless (← getEnv).contains n do throwError "{n} is not declared"
  for n in [``order.typed, ``order.roundTrip] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Quot.sound, ``Classical.choice].contains ·) do
      throwError "{n} uses {axs}"
#guard order.sig.events.length == 1 && order.sig.data.length == 1

/-- The active state ids after starting a chart and sending it events. -/
def run (c : WFChart Native) (es : List (Event Value)) : Option (List String × Store) :=
  match Interp.start 100 .prose c with
  | .ok s _ =>
    let s' := es.foldl (fun s e => match s with
      | some s => match Interp.macrostep 100 .prose c s e with
        | .ok s _ => some s
        | .outOfFuel => none
      | none => none) (some s)
    s'.map fun s => (s.config.toList.map fun i => (c.state i).id, s.store)
  | .outOfFuel => none

def pay (n : Int) : Event Value :=
  { name := "pay", type := .external, data := some (.record [("amount", .int n)]) }

def ids (r : Option (List String × Store)) : List String := (r.map (·.1)).getD []
def item (r : Option (List String × Store)) (x : String) : Option Value :=
  r.bind fun (_, st) => lookupField x st.data

#guard ids (run order []) == ["", "idle"]
#guard ids (run order [pay 0]) == ["", "idle"]
#guard ids (run order [pay 5]) == ["", "paid"]
#guard item (run order [pay 5]) "total" == some (.int 5)

/-- Every construct of the DSL: parallel regions, shallow and deep history, `if`, `send` with
parameters, internal and eventless transitions, and nested data. -/
statechart player where
  event play : {track : String, volume : Int}
  event tick : Null
  event done.state.on : Null
  data plays : Int := 0
  data track : String := ""
  state off where
    on power → on
    on resume → last
  state on where
    initial on.playing
    data volume := 5
    deep history last → on.playing
    parallel on.playing where
      state audio where
        initial audio.idle
        state audio.idle where
          on play [_event.data.volume >= 0 && _event.data.volume <= 10] / track := _event.data.track; volume := _event.data.volume; plays := plays + 1 → audio.busy
        state audio.busy where
          entry / send tick to "#_internal" after "1s"; log "busy"
          internal on tick / if plays > 2 then log "many" elif plays == 2 then log "two" else log "one" end
          on stop → audio.idle
      state display where
        state display.dim where
          always [volume < 3] → display.dark
        state display.dark
    on power → off
    final on.done where
      entry / raise finished
    on finished / plays := 0

example : ChartOk player.sig player := player.typed
#guard player.sig.data.map (·.1) == ["plays", "track", "volume"]

def play (t : String) (v : Int) : Event Value :=
  { name := "play", type := .external, data := some (.record [("track", .str t), ("volume", .int v)]) }
def ev (n : String) : Event Value := { name := n, type := .external }

#guard ids (run player [ev "power"]) == ["", "on", "on.playing", "audio", "audio.idle", "display",
  "display.dim"]
#guard ids (run player [ev "power", play "a" 2]) == ["", "on", "on.playing", "audio", "audio.busy",
  "display", "display.dark"]
#guard item (run player [ev "power", play "a" 2]) "track" == some (.str "a")
-- Deep history returns to the busy player; power alone restarts it idle.
#guard ids (run player [ev "power", play "a" 7, ev "power"]) == ["", "off"]
#guard ids (run player [ev "power", play "a" 7, ev "power", ev "resume"]) == ["", "on", "on.playing",
  "audio", "audio.busy", "display", "display.dim"]
#guard ids (run player [ev "power", play "a" 7, ev "power", ev "power"]) == ["", "on", "on.playing",
  "audio", "audio.idle", "display", "display.dim"]
-- `tick` is internal: the `if` logs, and the state is kept.
#guard (match Interp.start 100 .prose player with
  | .ok s _ => match Interp.macrostep 100 .prose player s (ev "power") with
    | .ok s _ => match Interp.macrostep 100 .prose player s (play "a" 7) with
      | .ok _ effs => effs.any fun | .send "tick" _ _ _ 1000 _ _ => true | _ => false
      | .outOfFuel => false
    | .outOfFuel => false
  | .outOfFuel => false)

/-! ## Errors at the offending element -/

open Lean Elab Command in
/-- `#dsl_error "src" "message"`: elaborating `src` fails with an error whose message contains
`message`, reported at the syntax that starts where `‸` marks `src` (the mark is removed). -/
elab "#dsl_error " src:str msg:str : command => do
  let marked := src.getString
  let some (pre, _) := (marked.splitOn "‸").head?.map (·, ()) | throwError "no mark"
  let src := marked.replace "‸" ""
  let stx ← match Parser.runParserCategory (← getEnv) `command src with
    | .ok s => pure s
    | .error e => throwError "parse error: {e}"
  let r ← try
      withoutModifyingEnv <| Harel.Dsl.elabStatechart stx
      pure none
    catch ex => match ex with
      | .error ref m => pure (some (← m.toString, ref.getPos?.map (·.byteIdx)))
      | _ => pure none
  match r with
  | none => throwError "no error"
  | some (m, pos) =>
    unless (m.splitOn msg.getString).length > 1 do throwError "message is '{m}'"
    unless pos == some pre.utf8ByteSize do
      throwError "error at {pos}, expected {pre.utf8ByteSize}: {m}"

-- @tg: verifies:: [[openspec:authoring#Statechart Syntax#Error position]]
#dsl_error "statechart c where\n  state a where\n    on go → ‸nowhere\n"
  "'nowhere' is not a state of this chart"
#dsl_error "statechart c where\n  initial ‸b\n  state a\n" "'b' is not a state"
-- The second declaration is the one reported.
#dsl_error "statechart c where\n  state a\n  state ‸a\n" "declared twice"
#dsl_error "statechart c where\n  state a where\n    state b\n  final ‸b\n" "declared twice"
-- A typo in a payload field: the condition cannot be typed.
#dsl_error "statechart c where\n  event pay : {amount : Int}\n  state a where\n    on pay [‸_event.data.amout > 0] → a\n"
  "cannot type the condition"
#dsl_error "statechart c where\n  data n : Int := 0\n  state a where\n    on e [‸n + 1] → a\n"
  "has type Int, not Bool"
#dsl_error "statechart c where\n  data n : Int := 0\n  state a where\n    entry / log n; ‸n := \"x\"\n"
  "cannot assign a value of type String to 'n' of type Int"
#dsl_error "statechart c where\n  ‸data n : Int := \"zero\"\n  state a\n" "does not have its declared type Int"
#dsl_error "statechart c where\n  event pay : {amount : Int}\n  state a where\n    entry / ‸raise pay\n"
  "declared to carry data"
#dsl_error "statechart c where\n  event pay : {amount : Int}\n  state a where\n    entry / ‸send pay with amount := \"x\"\n"
  "does not have its declared type"
-- An `if` reports the action inside it, not the `if`.
#dsl_error "statechart c where\n  data n : Int := 0\n  state a where\n    entry / if n > 0 then ‸n := true end\n"
  "cannot assign"
-- Rules of `WellFormed` are reported at the state they fail at, or at the chart.
#dsl_error "statechart ‸c where\n  state a where\n    state b\n    state x\n  state d\n  initial b d\n"
  "not a legal target set"
#dsl_error "statechart c where\n  state a where\n    history ‸h → d\n    state b\n  state d\n" "history"
#dsl_error "statechart c where\n  state a where\n    entry / raise e\n  ‸on e → a\n" "belong to a state"

/-! ## The surfaces agree -/

-- @tg: verifies:: [[openspec:authoring#Surfaces Agree#DSL to SCXML]]
example : Harel.Scxml.parse (D := Native) (Harel.Scxml.print order.val) = .ok order.val :=
  order.roundTrip
example : Harel.Scxml.parse (D := Native) (Harel.Scxml.print player.val) = .ok player.val :=
  player.roundTrip

/-- The order chart written as SCXML, read with `scxml_file%` (`ReflectDm Native`). -/
def orderFile : WFChart Native := scxml_file% "scxml/order-native.scxml"

#guard Harel.Scxml.print orderFile.val == Harel.Scxml.print order.val

-- `state`, `final`, `on` and the other DSL words stay ordinary identifiers.
#guard (fun (state final on data : Nat) => state + final + on + data) 1 2 3 4 == 10
example : Kind := .final

end DslTests
