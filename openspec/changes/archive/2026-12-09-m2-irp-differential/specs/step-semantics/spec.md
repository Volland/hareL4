## MODIFIED Requirements

### Requirement: Effect-Pure Session
The core semantics SHALL describe one chart session and perform no effects. A step SHALL take a snapshot (`Fin n` configuration and history, datamodel store, internal queue, active invocations, known send ids, send and invoke id counters, session id, and top-level termination status with optional `donedata`) plus one external event, and return the next snapshot and ordered effects (`send`, `cancel`, `invoke` at macrostep end, `uninvoke`, `log`).

#### Scenario: Delayed send is an effect
- **WHEN** a transition executes `<send event="t" delay="5s" id="x"/>`
- **THEN** the step returns a `send` effect with delay 5 seconds and identifier `x`, and the snapshot holds no timer

#### Scenario: Delay with no whole part
- **WHEN** a `<send>` has `delay=".5s"`
- **THEN** its delay is 500 milliseconds

## ADDED Requirements

### Requirement: Generated Identifiers
A `<send>` without `id` SHALL get the id `<sessionid>.send.<n>` (`send.<n>` for an empty session id), and an `<invoke>` without `id` the id `<state>.<n>`, from separate counters numbered from 1. The id SHALL be generated, and stored at `idlocation`, before anything else of the element is evaluated. A send's events SHALL carry the id as `sendid` only when the author gave `id` or `idlocation`.

#### Scenario: Generated send ids
- **WHEN** a session with an empty session id runs `<send event="t" idlocation="v"/>`
- **THEN** `send.1` is assigned to `v` before any other request of the send

#### Scenario: Author-named id is the sendid
- **WHEN** one transition sends `t` with no id, `u` with `id="x"`, then `v` with no id
- **THEN** the send effects have ids `send.1`, `x` and `send.2`, and only `x` is exposed as `sendid`

### Requirement: SCXML Event I/O Processor
The core SHALL support only the SCXML event I/O processor: a `<send>` whose type is neither absent, `http://www.w3.org/TR/scxml/#SCXMLEventProcessor` nor `scxml`, or whose target neither starts with `#_` nor is a URI, SHALL emit no effect and raise `error.execution` (W3C SCXML 6.2.4).

#### Scenario: Unsupported send type
- **WHEN** a transition sends with `type="http://example.org/other"`
- **THEN** no send effect is returned and `error.execution` is raised

#### Scenario: Unsupported target
- **WHEN** a transition sends to the target `nowhere`
- **THEN** no send effect is returned and `error.execution` is raised

### Requirement: Platform Events
`done.state.<id>` and `error.execution` events SHALL have type `platform`. `error.execution` SHALL carry the data `{kind: "execution", message}`, where a failure of the core itself has the message `execution error`, and an error inside a `<send>` SHALL carry the send's id as `sendid`.

#### Scenario: done.state is a platform event
- **WHEN** a compound state's final child is entered
- **THEN** `done.state.<id>` is bound with type `platform`

#### Scenario: Failing send names its id
- **WHEN** a `<send>` with `idlocation` fails after its id is generated
- **THEN** `error.execution` carries that id as `sendid` and the data `{kind: "execution", message: "execution error"}`

### Requirement: Finished Invocations
When the core binds `done.invoke.<id>` from an active invocation, it SHALL remove that invocation, so leaving its state later cancels nothing.

#### Scenario: Done invocation is not cancelled
- **WHEN** an invocation's `done.invoke.<id>` is processed and its state is then exited
- **THEN** no `uninvoke` effect is returned for it
