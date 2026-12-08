# system-layer Specification

## Purpose
Composes core sessions into a closed system with a logical clock, an external event queue, SCXML event routing and child sessions for `<invoke type="scxml">`, so that charts that send, delay, cancel and invoke can run and be reasoned about entirely in Lean.

## Requirements

### Requirement: System State
`Harel.System` SHALL define a system state made of a tree of sessions (each a core snapshot with its session id and invoke id), a logical clock in milliseconds, a timer queue of pending delayed sends, and one external queue per session. A system step SHALL take the next external input or the next due timer, run one core macrostep, and perform the effects it returns.

#### Scenario: Effects performed by the system
- **WHEN** a core macrostep returns a `send` effect with no delay targeting `#_scxml_<sessionid>` of another session
- **THEN** the system layer places the event on that session's external queue before the next system step

#### Scenario: Internal sends stay in the core
- **WHEN** a chart executes `<send target="#_internal">`
- **THEN** the core places the event on the session's internal queue and returns no `send` effect for it

### Requirement: Event Routing
The system layer SHALL route `<send>` targets of the SCXML Event I/O Processor: `#_internal`, `#_parent`, `#_<invokeid>` and `#_scxml_<sessionid>`. A send to an unreachable target SHALL place `error.communication` on the sender's internal queue, and an unsupported `type` SHALL place `error.execution`.

#### Scenario: Send to parent
- **WHEN** an invoked child session sends to `#_parent`
- **THEN** the event is placed on the parent session's external queue with `origin` and `invokeid` set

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
`<invoke type="scxml">` SHALL start a child session from inline content or a chart resolved by a caller-supplied resolver, support `autoforward` and `<finalize>`, cancel the child when the invoking state exits, and deliver `done.invoke.<id>` when the child finishes. The package SHALL prove that the parent receives `done.invoke.<id>` at most once, and never after cancellation.

Theorem: `Harel.System.doneInvoke_at_most_once`
Theorem: `Harel.System.no_done_after_cancel`

#### Scenario: Child finishes
- **WHEN** an invoked child reaches its top-level final state
- **THEN** the parent receives exactly one `done.invoke.<id>`, carrying the child's `donedata`

#### Scenario: Invoking state exited
- **WHEN** the parent exits the state that holds the invoke before the child finishes
- **THEN** the child is cancelled and the parent never receives `done.invoke.<id>`

### Requirement: Other Invoke Types
An `<invoke>` of any type other than SCXML SHALL be passed to a caller-supplied external handler. With no handler, it SHALL place `error.execution` on the invoking session's internal queue.

#### Scenario: HTTP invoke without handler
- **WHEN** a chart invokes `type="http://www.w3.org/TR/scxml/#BasicHTTPEventProcessor"` and no handler is supplied
- **THEN** `error.execution` is placed on the invoking session's internal queue

### Requirement: Session Legality
The package SHALL prove that every system step keeps every session of the tree in a legal configuration.

Theorem: `Harel.System.step_legal`

#### Scenario: Child sessions legal
- **WHEN** a system step starts, steps or cancels a child session
- **THEN** every session in the tree afterwards has a legal configuration
