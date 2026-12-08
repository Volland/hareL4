# Tasks

## 1. Trees and well-formedness

- [x] 1.1 `XmlTree`, `Attr`, `WFXml`, `wfXml` and `wfXml_iff` in `Harel.Xml.Basic`
- [x] 1.2 A structural `Repr XmlTree` instead of the derived, `partial` one

## 2. Printer and parser

- [x] 2.1 Normal-form `print` in `Harel.Xml.Print`
- [x] 2.2 `parse` in `Harel.Xml.Parse`: declaration, comments, processing instructions, CDATA, references, namespace resolution, hostile input rejected at byte offsets (`@tg: implements::` *XML Subset*, *Hostile Input Rejected*)

## 3. Proofs

- [x] 3.1 `parse_wf` and `parse_print` in `Harel.Xml.RoundTrip` (`@tg: implements::` *XML Round Trip*)
- [x] 3.2 `@tg: implements::` *Normal-Form Print* on `print`

## 4. Tests, docs and validation

- [x] 4.1 `Tests/Xml.lean` with `@tg: verifies::` for every `xml` scenario, including an environment scan for `partial` and `unsafe` declarations
- [x] 4.2 Add `xml` to `scripts/delivered-capabilities.txt`
- [x] 4.3 Update `tg.md/capabilities.md`, `tg.md/decisions.md` and `tg.md/roadmap.md`
- [x] 4.4 Run `lake build`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace xml --gaps`
