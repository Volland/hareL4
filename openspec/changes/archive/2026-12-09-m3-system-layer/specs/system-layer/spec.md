## MODIFIED Requirements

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

### Requirement: Other Invoke Types
An `<invoke>` of any type other than SCXML SHALL be passed to a caller-supplied external handler. With no handler, or when an SCXML invoke's chart cannot be resolved, `error.execution` SHALL be placed at the front of the invoking session's external queue, since the invocation starts after the macrostep.

#### Scenario: HTTP invoke without handler
- **WHEN** a chart invokes `type="http://www.w3.org/TR/scxml/#BasicHTTPEventProcessor"` and no handler is supplied
- **THEN** `error.execution` is the next event the invoking session processes
