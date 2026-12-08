# Spec Delta

## MODIFIED Requirements

### Requirement: System State
`Harel.System` SHALL define a system state of session trees (each a core snapshot with unique session id and optional invoke id), a logical millisecond clock, a pending timer queue, and per-session external queues. It SHALL define both a relational `SystemStep` over `Harel.Core.Spec` (for system theorems) and a fuel-parameterised executable runner over `Harel.Core.Interp`.

#### Scenario: Effects performed by the system
- **WHEN** a core macrostep returns a `send` effect with no delay targeting `#_scxml_<sessionid>` of another session
- **THEN** the system layer places the event on that session's external queue before the next system step

#### Scenario: Internal sends stay in the core
- **WHEN** a chart executes `<send target="#_internal">`
- **THEN** the core places the event on the session's internal queue and returns no `send` effect for it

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
