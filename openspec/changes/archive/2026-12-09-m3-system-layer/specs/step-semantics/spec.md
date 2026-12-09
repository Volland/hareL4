## ADDED Requirements

### Requirement: Unreachable Targets In A System
A session SHALL carry the `<send>` targets its system reaches (`none` outside a system). In a system, a `<send>` to a target other than those, `#_internal`, the session's own `#_scxml_` address or an active invocation's `#_<invokeid>` SHALL emit no effect and raise `error.communication` on the internal queue (W3C SCXML 6.2.4).

#### Scenario: Unreachable target in a system
- **WHEN** a session of a system sends to `#_scxml_foo`, which its system does not reach
- **THEN** no send effect is returned and `error.communication` is raised

#### Scenario: Outside a system
- **WHEN** a session started without a system sends to `#_scxml_foo`
- **THEN** a send effect is returned

### Requirement: Legal Sessions In A System
The package SHALL prove that a start from any fresh snapshot reaches a legal configuration, and that a macrostep from a legal configuration reaches a legal configuration.

Theorem: `Harel.Core.Spec.startFrom_legal`
Theorem: `Harel.Core.Spec.macrostep_legal`

#### Scenario: Child session start
- **WHEN** a session starts with a store and session id the system chose
- **THEN** its configuration is legal
