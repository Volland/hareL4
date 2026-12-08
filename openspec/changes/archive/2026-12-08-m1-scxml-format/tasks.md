# Tasks

## 1. Shared pieces and export

- [x] 1.1 `XNode`/`XmlTree` conversions, tokens, `weave` and `splitKids` in `Harel.Scxml.Basic`
- [x] 1.2 `exportChart` and `print` in `Harel.Scxml.Export` (`@tg: implements::` *SCXML Export*, *Variant Attribute*)

## 2. Import

- [x] 2.1 `elab` in `Harel.Scxml.Import`, with W3C defaults, extensions and fresh identifiers (`@tg: implements::` *SCXML Import*)
- [x] 2.2 `parse` in `Harel.Scxml.Parse`, with import errors at byte offsets

## 3. Proofs

- [x] 3.1 `Exportable` and the per-element round-trip lemmas in `Harel.Scxml.RoundTrip`
- [x] 3.2 `elab_print`, `print_wfXml` and `parse_print` (`@tg: implements::` *SCXML Round Trip*)
- [x] 3.3 `LawfulDmCodec Null`

## 4. `scxml_file%`

- [x] 4.1 `ReflectDm`, the reflection of charts as terms and the `scxml_file%` elaborator in `Harel.Scxml.File` (`@tg: implements::` *SCXML Files As Lean Definitions*)

## 5. Tests, docs and validation

- [x] 5.1 `Tests/Scxml.lean` with `@tg: verifies::` for the delivered `scxml-format` scenarios
- [x] 5.2 Add `scxml-format` to `scripts/delivered-capabilities.txt`
- [x] 5.3 Update `tg.md/capabilities.md`, `tg.md/decisions.md` and `tg.md/roadmap.md`
- [x] 5.4 Run `lake build`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace scxml-format --gaps`
