# Tasks

## 1. Structure literals

- [x] 1.1 `wfFailures` and `wf!` with the failed rule in its error (`Harel.Dsl.Wf`), annotated `implements:: [[openspec:authoring#Structure Literals]]`

## 2. The `statechart` DSL

- [x] 2.1 Grammar with non-reserved keywords (`Harel.Dsl.Syntax`)
- [x] 2.2 `ReflectDm Native`, `tyE` and `sigE` (`Harel.Dsl.Reflect`)
- [x] 2.3 Elaborator: errors at the offending element, then `name`, `name.sig`, `name.typed`, `name.roundTrip` (`Harel.Dsl.Elab`), annotated `implements:: [[openspec:authoring#Statechart Syntax]]` and `[[openspec:authoring#Statechart Declarations]]`

## 3. Surfaces agree

- [x] 3.1 `exportable`, `exportable_sound` and `parse_print_of_exportable` (`Harel.Dsl.Export`), with the theorems in the axiom check
- [x] 3.2 Allow `Harel.Dsl` to import `Harel.Xml` and `Harel.Scxml` (`scripts/check_layering.py`)

## 4. Tests, docs and validation

- [x] 4.1 `Tests/Dsl.lean`, with `verifies::` annotations for every scenario
- [x] 4.2 Add `authoring` to `scripts/delivered-capabilities.txt`
- [x] 4.3 Record the decisions in `tg.md`, and update `capabilities.md`, `roadmap.md` and `overview.md`
- [x] 4.4 Run `lake build`, `lake test`, the theorem and axiom check, `openspec validate --all --strict`, `tg check`, `lat check`, `tg ontology check` and `tg trace authoring --gaps`
