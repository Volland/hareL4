## ADDED Requirements

### Requirement: Tape Event Data
The Tape datamodel SHALL request an event whose data is `undefined` as an event without data, the way vertep writes no data.

#### Scenario: Undefined event data is no data
- **WHEN** a `done.state` event carries data that evaluated to `undefined`
- **THEN** the tape entry for it is the event without data
