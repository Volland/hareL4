## ADDED Requirements

### Requirement: Oracle Budget And Cancel
`harel-oracle` SHALL replay each macrostep under the microstep budget of the record's start options (`microstep_budget`), or `--budget` when the record gives none. A macrostep that exhausts it SHALL be written as `{"budgetExceeded": B, "trace": PARTIAL}`, with the partial trace in the usual form. A `Cancel` input SHALL be replayed by cancelling the session, and its trace's effects SHALL end with `SessionDone {data, cancelled: true}`.

#### Scenario: Budget exhausted
- **WHEN** a record's start options set `microstep_budget` to 5 and an event starts an eventless cycle
- **THEN** that record's line is `{"budgetExceeded": 5, "trace": …}` with the microsteps taken before the budget ran out

#### Scenario: Cancelled session
- **WHEN** a run's record has input `{"Step": {"kind": "Cancel"}}` while the session is in a state with `onexit`
- **THEN** the trace has the `onexit` effects, `terminated: true` and ends with `SessionDone {data, cancelled: true}`
