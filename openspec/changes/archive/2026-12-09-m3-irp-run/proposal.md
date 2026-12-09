# Proposal

## Why

M3's exit criterion is that every applicable mandatory W3C IRP test passes in Lean ([[roadmap#M3 Native, system and IRP]]). The Native datamodel and the system layer are in place. This change translates the IRP's `conf:` vocabulary to Native, runs the suite through the system layer, and records which tests apply and why the others do not.

Design rules touched (from `openspec/config.yaml`): core and Std only; total functions; every exclusion explained.

## What Changes

- **Corpus.** The untransformed IRP tests are copied into `Tests/irp/`, under the W3C Software and Document License (see `Tests/irp/SOURCE`):
  - `raw/<id>/`: the 231 `.txml` tests and the files beside them;
  - `manifest.xml`: the W3C manifest.
- **`Harel.Conformance.Irp`.**
  - **Translation:** `translate` maps every `conf:` attribute and element on the XML tree, following the meaning each has in `confEcma.xsl`. A `<data src>` naming a file of the test takes that file's text.
  - **Hosts:**
    - Children come from inline `<content>`, from the test's files, or from `srcexpr`.
    - A child starts with its params.
    - A document with `datamodel="null"` runs with the Null datamodel.
  - **Running:** a test passes when the root session logs its `pass` outcome.
- **`harel-irp`.** The executable runs every applicable test, runs every test (`--all`), or checks the vocabulary (`--vocab`).
- **`lake test`.** Runs the Lean test files, the vocabulary check and every applicable IRP test.
- **CI.** The same steps, plus the manifest check.
- **Manifest.**
  - `Tests/irp/applicability.tsv` gives, for every test, its status, whether it applies, and the reason when it does not.
  - `scripts/check_irp_manifest.py` checks the file against `manifest.xml`.
  - `scripts/test_checks.sh` tests that check.
- **Native.**
  - Invoke params override the child's `<data>` (W3C SCXML 6.4.4).
  - New call `startsWith(s, p)`, for test 224.
- **System.**
  - A session that ends drops its own pending delayed sends (test 187).
  - `http://www.w3.org/TR/scxml` names SCXML for `<invoke>` (test 216).
- **Tests.** `Tests/Irp.lean` covers the translation, the vocabulary check and test runs.

Result: 161 of the 231 tests apply, and all 161 pass. They are 159 mandatory and 2 optional. The 70 that do not apply:

| Reason | Mandatory | Optional |
|---|---|---|
| Manual | 8 | 1 |
| ECMAScript datamodel | | 19 |
| XPath datamodel | | 30 |
| Basic HTTP Event I/O Processor | | 12 |

`conformance` joins the delivered capabilities.

## Capabilities

### New Capabilities

### Modified Capabilities
- `conformance`:
  - *Native IRP Run* names the Null-datamodel documents and the outcome log.
  - *IRP Manifest* names the file and its check.
- `native-datamodel`: adds *Invoke Params Override Data*.
- `system-layer`: adds *Ended Sessions Send Nothing*.
