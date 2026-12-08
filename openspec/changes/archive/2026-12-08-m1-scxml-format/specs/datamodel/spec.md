## MODIFIED Requirements

### Requirement: Null Datamodel
`Harel.Core` SHALL provide the SCXML `null` datamodel, whose only condition is `In()` and which has no store, so a chart over it runs with no oracle. Its codec writes conditions as `In('id')` and is lawful (`LawfulDmCodec Null`).

#### Scenario: Null chart runs natively
- **WHEN** a chart with `datamodel="null"` is stepped
- **THEN** it runs with no external input other than events
