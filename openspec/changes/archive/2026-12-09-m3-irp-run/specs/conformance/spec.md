## MODIFIED Requirements

### Requirement: Native IRP Run
`Harel.Conformance` SHALL load each W3C IRP `.txml` test, translate its `conf:` vocabulary to the Native datamodel (a document written for `datamodel="null"` runs with the Null datamodel), run it through the system layer, and report pass when the chart reaches the `pass` final state, which logs its outcome, and fail otherwise. `lake test` SHALL run every test the manifest marks applicable and fail if any fails.

#### Scenario: Mandatory test passes
- **WHEN** `lake test` runs the IRP suite
- **THEN** every applicable mandatory test reaches `pass`

### Requirement: IRP Manifest
The repository SHALL hold a manifest (`Tests/irp/applicability.tsv`) listing every IRP test with its status (mandatory or optional), whether it applies to hareL4, and for each test that does not apply the reason (for example: ECMAScript-specific, requires the Basic HTTP Event I/O Processor). A test SHALL NOT be excluded without a reason, and a check SHALL compare the manifest with the W3C's.

#### Scenario: Unexplained exclusion
- **WHEN** a mandatory test is marked not applicable with no reason
- **THEN** the manifest check fails
