## MODIFIED Requirements

### Requirement: Differential Oracle
The package SHALL provide `lake exe harel-oracle --chart CHART.scxml --records RECORDS.jsonl [--out TRACES.jsonl] [--compare] [--variant V]`. It imports the chart into the Tape datamodel of its `datamodel` language and translates each record's datamodel requests into Tape requests. It then replays the recorded inputs, by default under `appendixD`, and writes or compares each macrostep's microsteps, configuration and effects. `docs/harel-oracle.md` documents the format.

#### Scenario: Agreement
- **WHEN** vertep records a run of its Rust core on a chart and the oracle replays it with `--compare`
- **THEN** the oracle exits 0 when every macrostep agrees, and otherwise reports the first differing macrostep
