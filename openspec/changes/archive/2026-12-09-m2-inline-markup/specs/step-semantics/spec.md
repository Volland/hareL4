## MODIFIED Requirements

### Requirement: Finished Invocations
When the core binds `done.invoke.<id>` from an active invocation, it SHALL remove that invocation, so leaving its state later cancels nothing, and SHALL not forward that event to it under `autoforward`.

#### Scenario: Done invocation is not cancelled
- **WHEN** an invocation's `done.invoke.<id>` is processed and its state is then exited
- **THEN** no `uninvoke` effect is returned for it

#### Scenario: Finished invocation is not forwarded to
- **WHEN** an `autoforward` invocation receives `ping`, then its own `done.invoke.<id>`
- **THEN** only `ping` is forwarded to it

## ADDED Requirements

### Requirement: Assign From Children
`<assign>` SHALL take its value from `expr`, or else from its children: their text, or their markup when one is an element, evaluated through the datamodel's text content operation.

#### Scenario: Assign text and markup
- **WHEN** `<assign location="v">123</assign>` and an `<assign>` holding an inline `<scxml>` run
- **THEN** the datamodel evaluates `123` and the markup's text, and assigns each result

### Requirement: Inline Child Documents
An `invoke` effect SHALL carry its content separately from its params. Inline markup SHALL be passed on as its text, unevaluated, so the system layer can start the child document; other content SHALL be evaluated.

#### Scenario: Inline child document is invoke content
- **WHEN** a state with `<invoke><content><scxml version="1.0"><final id="f"/></scxml></content></invoke>` is entered
- **THEN** the `invoke` effect's content is that document's text and no datamodel request is made
