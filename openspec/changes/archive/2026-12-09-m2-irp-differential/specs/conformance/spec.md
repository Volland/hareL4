## MODIFIED Requirements

### Requirement: vertep Migration Gate
Before the native IRP run is implemented, hareL4 SHALL agree with vertep's Rust core on vertep's recorded IRP corpus (`Tests/oracle/irp/`) under `Variant.appendixD`. Every document that does not agree SHALL be listed in `Tests/oracle/irp/baseline.tsv` with a category and reason (a feature of a later milestone, a document vertep rejects, or an erratum), and CI SHALL fail when the outcome of any document departs from the baseline.

#### Scenario: Corpus agreement
- **WHEN** `scripts/differential.py Tests/oracle/irp --baseline Tests/oracle/irp/baseline.tsv` replays the corpus
- **THEN** every document outside the baseline agrees and every listed document keeps its listed outcome
