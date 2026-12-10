# conformance Specification

## Purpose
Establishes that hareL4's semantics is W3C SCXML in two independent ways: by running the W3C IRP suite natively in Lean, and by agreeing trace for trace with vertep's Rust core.

## Requirements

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

### Requirement: Differential Oracle
The package SHALL provide `lake exe harel-oracle --chart CHART.scxml --records RECORDS.jsonl [--out TRACES.jsonl] [--compare] [--variant V]`. It imports the chart into the Tape datamodel of its `datamodel` language and translates each record's datamodel requests into Tape requests. It then replays the recorded inputs, by default under `appendixD`, and writes or compares each macrostep's microsteps, configuration and effects. `docs/harel-oracle.md` documents the format.

#### Scenario: Agreement
- **WHEN** vertep records a run of its Rust core on a chart and the oracle replays it with `--compare`
- **THEN** the oracle exits 0 when every macrostep agrees, and otherwise reports the first differing macrostep

### Requirement: vertep Migration Gate
Before the native IRP run is implemented, hareL4 SHALL agree with vertep's Rust core on vertep's recorded IRP corpus (`Tests/oracle/irp/`) under `Variant.appendixD`. Every document that does not agree SHALL be listed in `Tests/oracle/irp/baseline.tsv` with a category and reason (a feature of a later milestone, a document vertep rejects, or an erratum), and CI SHALL fail when the outcome of any document departs from the baseline.

#### Scenario: Corpus agreement
- **WHEN** `scripts/differential.py Tests/oracle/irp --baseline Tests/oracle/irp/baseline.tsv` replays the corpus
- **THEN** every document outside the baseline agrees and every listed document keeps its listed outcome

### Requirement: Oracle Budget And Cancel
`harel-oracle` SHALL replay each macrostep under the microstep budget of the record's start options (`microstep_budget`), or `--budget` when the record gives none. A macrostep that exhausts it SHALL be written as `{"budgetExceeded": B, "trace": PARTIAL}`, with the partial trace in the usual form. A `Cancel` input SHALL be replayed by cancelling the session, and its trace's effects SHALL end with `SessionDone {data, cancelled: true}`.

#### Scenario: Budget exhausted
- **WHEN** a record's start options set `microstep_budget` to 5 and an event starts an eventless cycle
- **THEN** that record's line is `{"budgetExceeded": 5, "trace": …}` with the microsteps taken before the budget ran out

#### Scenario: Cancelled session
- **WHEN** a run's record has input `{"Step": {"kind": "Cancel"}}` while the session is in a state with `onexit`
- **THEN** the trace has the `onexit` effects, `terminated: true` and ends with `SessionDone {data, cancelled: true}`
