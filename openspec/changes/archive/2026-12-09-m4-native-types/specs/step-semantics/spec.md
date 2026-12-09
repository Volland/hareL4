## ADDED Requirements

### Requirement: Macrostep Invariants
`Harel.Core` SHALL define the obligations under which a chart keeps an invariant of the store, internal queue and effects, one for each piece of executable content a macrostep can run. The package SHALL prove that a chart meeting them keeps the invariant across every macrostep on an admitted event, specified or computed.

Theorem: `Harel.Core.Spec.macrostep_preserves`
Theorem: `Harel.Core.Spec.macrostep_preserves_interp`

#### Scenario: Transition bodies
- **WHEN** a transition body is the piece being checked
- **THEN** its obligation assumes only events the transition matches

#### Scenario: Datamodel invariant
- **WHEN** a datamodel proves the obligations for its own invariant
- **THEN** that invariant holds after every macrostep, without a new induction over the step relation
