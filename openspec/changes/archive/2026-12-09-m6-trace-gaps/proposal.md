# Proposal

## Why

`tg trace --gaps` listed eleven requirements that no code was annotated as implementing, or that no test verified. Most were delivered without their annotations: the IRP manifest check, fault classification, untyped charts, certificates, the `native_decide` tier, unreachable targets, legal sessions and other invoke types. Two scenario groups had no test: macrostep invariants, and session legality.

One gap was real. *Document Normalisation Tested* was tested only on three hand-written documents, not on the IRP suite or the example corpus. Its wording also asked for every IRP file, but the documents of tests the manifest excludes (the XPath datamodel, the HTTP event processor) cannot be imported by any datamodel hareL4 ships.

Milestone: m6 (closing the trace before the vertep rebase). Design rules touched: none.

## What Changes

- **`harel-irp --normalise`.** For every document of the IRP suite and every `.scxml` file in `Tests/scxml`, it imports, exports and imports again, and fails when the two imports differ. It also fails when a document of an applicable test or of the corpus does not import. It runs in `lake test` and in CI. Today 179 of 240 documents agree. The other 61 belong to excluded tests and do not import.
- The *Document Normalisation Tested* requirement now names the documents it covers.
- **Annotations.** `implements::` annotations are added to the code that delivers the eight requirements above. `verifies::` annotations go on new tests:
  - the transition-body obligation;
  - a datamodel invariant (Native typing) lifted by the core;
  - `step_legal` on executable system steps;
  - an `<invoke>` answered by a caller-supplied handler.
- **README.** The status now matches the code, and the examples are real ones that compile (`Tests/Readme.lean`). The roadmap has a status column.

## Impact

- Requirements: [[openspec:scxml-format#Document Normalisation Tested]] (modified).
- tg.md: [[capabilities#SCXML format]], [[capabilities#Conformance]].
- Still open: [[openspec:native-datamodel#vertep Typed Step Hook]] is verified only when vertep-lean is rebased (vertep change `hareL4-rebase`, task 3.3).
