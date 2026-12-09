# system-layer Specification

## Purpose
Composes core sessions into a closed system with a logical clock, an external event queue, SCXML event routing and child sessions for `<invoke type="scxml">`, so that charts that send, delay, cancel and invoke can run and be reasoned about entirely in Lean.

## Requirements

### Requirement: System State
`Harel.System` SHALL define a system state of session trees (each a core snapshot with unique session id and optional invoke id), a logical millisecond clock, a pending timer queue, and per-session external queues. It SHALL define both a relational `SystemStep` over `Harel.Core.Spec` (for system theorems) and a fuel-parameterised executable runner over `Harel.Core.Interp`, and SHALL prove that every step the runner takes is a `SystemStep`.

Theorem: `Harel.System.step_sound`

#### Scenario: Effects performed by the system
- **WHEN** a core macrostep returns a `send` effect with no delay targeting `#_scxml_<sessionid>` of another session
- **THEN** the system layer places the event on that session's external queue before the next system step

#### Scenario: Internal sends stay in the core
- **WHEN** a chart executes `<send target="#_internal">`
- **THEN** the core places the event on the session's internal queue and returns no `send` effect for it

### Requirement: Event Routing
The system layer SHALL route `<send>` targets of the SCXML Event I/O Processor: `#_internal`, `#_parent`, `#_<invokeid>` and `#_scxml_<sessionid>`. It SHALL give each session the targets it can reach, so that a send to an unreachable target places `error.communication` on the sender's internal queue during the macrostep that sends it. An unsupported `type` SHALL place `error.execution`.

#### Scenario: Send to parent
- **WHEN** an invoked child session sends to `#_parent`
- **THEN** the event is placed on the parent session's external queue with `origin` and `invokeid` set

#### Scenario: Unreachable target
- **WHEN** a session sends to `#_scxml_foo`, which names no session, and then raises `foo`
- **THEN** `error.communication` is processed before `foo`

### Requirement: Delays And Cancel
Delays SHALL be converted to logical milliseconds. A delayed send SHALL be delivered when the clock reaches its due time, in order of due time and then send order. `<cancel>` SHALL remove a pending send of the same session with that identifier. The package SHALL prove that a cancelled send is never delivered.

Theorem: `Harel.System.cancelled_never_delivered`

#### Scenario: Cancel before due
- **WHEN** a session sends `t` with delay 5s and id `x`, then cancels `x` at 2s
- **THEN** `t` is never delivered

#### Scenario: Equal due times
- **WHEN** two sends are due at the same tick
- **THEN** they are delivered in the order they were sent

### Requirement: SCXML Invoke
`<invoke type="scxml">` SHALL start a child session instance (when active at macrostep end) from inline content or a resolver, support `autoforward` and `<finalize>`, cancel it on state exit, and deliver `done.invoke.<id>` on completion. The package SHALL prove each child session instance delivers `done.invoke.<id>` at most once and never after cancellation.

Theorem: `Harel.System.doneInvoke_at_most_once`
Theorem: `Harel.System.no_done_after_cancel`

#### Scenario: Child finishes
- **WHEN** an invoked child session reaches its top-level final state
- **THEN** the parent receives `done.invoke.<id>` at most once for that child session, carrying its `donedata`

#### Scenario: Invoking state exited
- **WHEN** the parent exits the state that holds the invoke before that child session finishes
- **THEN** that child session is cancelled and never delivers `done.invoke.<id>`

### Requirement: Other Invoke Types
An `<invoke>` of any type other than SCXML SHALL be passed to a caller-supplied external handler. With no handler, or when an SCXML invoke's chart cannot be resolved, `error.execution` SHALL be placed at the front of the invoking session's external queue, since the invocation starts after the macrostep.

#### Scenario: HTTP invoke without handler
- **WHEN** a chart invokes `type="http://www.w3.org/TR/scxml/#BasicHTTPEventProcessor"` and no handler is supplied
- **THEN** `error.execution` is the next event the invoking session processes

### Requirement: Session Legality
The package SHALL prove that every system step keeps every session of the tree in a legal configuration.

Theorem: `Harel.System.step_legal`

#### Scenario: Child sessions legal
- **WHEN** a system step starts, steps or cancels a child session
- **THEN** every session in the tree afterwards has a legal configuration

### Requirement: Ended Sessions Send Nothing
When a session leaves the tree (finished or cancelled), the system layer SHALL drop the delayed sends it made that are still pending.

#### Scenario: Child ends before its delayed send
- **WHEN** an invoked child sends `childToParent` to its parent with a delay and finishes before the delay
- **THEN** the parent never receives `childToParent`
