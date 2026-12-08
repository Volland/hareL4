# Tasks

## 1. Harden and Simplify OpenSpec Capability Specifications

- [x] 1.1 Sync `chart-model` delta (`NCName` identifiers, foreign-only `WFXml` extensions, passive `src` metadata, canonical `Fin n` state sets) into `openspec/specs/chart-model/spec.md`
- [x] 1.2 Sync `step-semantics` delta (DAG-kernel `OptimalSet` over evaluated guards, per-erratum flag toggling in `Harel.Core.Errata.variants_differ`, `fuel` on `Interp.start` and `start_complete`, deterministic pure functions, computable `candidateEvents` + `enabledEvents` + `enabledEventsExact`, and IRP-sound `requests_declared`) into `openspec/specs/step-semantics/spec.md`
- [x] 1.3 Sync `datamodel` and `native-datamodel` deltas (`Store`-threading + `ReadOnlyCond` + `DmCodec`, `TapeMismatch` fault latching in `Tape.Store`, unified runtime `null` with static `nullable τ`) into `openspec/specs/datamodel/spec.md` and `openspec/specs/native-datamodel/spec.md`
- [x] 1.4 Sync `xml` and `scxml-format` deltas (`WFXml`, `Harel.Xml.wfXml_iff`, `Harel.Xml.parse_wf`, `Harel.Scxml.print_wfXml`, `[DmCodec D] [LawfulDmCodec D]` round-trip and `scxml_file%`) into `openspec/specs/xml/spec.md` and `openspec/specs/scxml-format/spec.md`
- [x] 1.5 Sync `termination`, `system-layer`, `property-checking`, and `verification-hygiene` deltas (full internal causal graph + `startTotal_eq`, per-child-session invoke theorems, fuel-carrying bucketed certificates decoupled from `Harel.Termination`, self-reference-safe theorem-bound rule) into their main `openspec/specs/*/spec.md` files

## 2. Update Typed Intent Graph (`tg.md/`) and Project Documentation

- [x] 2.1 Amend and add typed `Decision` sections in `tg.md/decisions.md` (with `<option>`, `<consequence>`, `motivated_by::`, `amends::`, and `part_of::` edges)
- [x] 2.2 Add new constraints (`Existential guard satisfiability is undecidable` and XML `NCName`/Char rules) and typed `constrains::` edges in `tg.md/constraints.md`
- [x] 2.3 Update `tg.md/glossary.md`, `tg.md/capabilities.md`, `tg.md/overview.md`, `openspec/config.yaml`, `README.md`, and `site/index.html` so counts, rules, and terms match the hardened baseline

## 3. Validate and Archive the Improvement Cycle

- [x] 3.1 Run `openspec validate --all --strict`, `tg check`, `tg ontology check`, and `tg validate --vault tg.md --schema-folder Types`, and close every finding
- [x] 3.2 Archive `harden-and-simplify-specs` into `openspec/changes/archive/` and re-verify all checks on the clean main tree
