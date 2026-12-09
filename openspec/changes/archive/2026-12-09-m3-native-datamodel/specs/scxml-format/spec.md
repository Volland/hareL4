## MODIFIED Requirements

### Requirement: Datamodel Selection On Import
The importer SHALL map `datamodel="null"` to the Null datamodel, SHALL map `datamodel="native"` to the Native datamodel through its codec, and SHALL import any other `datamodel` value into the Tape datamodel (expressions kept as strings) when the caller chooses it.

#### Scenario: ECMAScript chart into Tape
- **WHEN** an SCXML chart with `datamodel="ecmascript"` is imported for the Tape datamodel
- **THEN** each condition, expression and location is kept as its source string
