## ADDED Requirements

### Requirement: History Default Targets
`WellFormed` SHALL require that a history state, placed below a non-root state, has exactly one transition, with no event and no condition, whose targets are non-history states: children of its parent for shallow history and descendants of its parent for deep history. History defaults are therefore acyclic.

#### Scenario: History default to a history state
- **WHEN** a history state's default transition targets another history state
- **THEN** `wellFormed` returns `false`

#### Scenario: Shallow default below the parent
- **WHEN** a shallow history state's default targets a grandchild of its parent
- **THEN** `wellFormed` returns `false`, while the same default on a deep history state is accepted
