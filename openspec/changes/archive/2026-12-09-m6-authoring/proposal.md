# Proposal

## Why

M6 has two halves: the `statechart` DSL, and the rebase of vertep-lean onto hareL4 ([[roadmap#M6 DSL and vertep rebase]]). This change delivers the first half, the `authoring` capability. The rebase lives in the vertep repository. It is staged there as its own change, because roughly 15k lines of vertep-lean proofs (RDF projection and round trip, Config, TypedStep, Certify) are written against vertep's own IR. They have to move to hareL4's `Chart` before vertep-lean's IR, WellFormed, Step and Select modules can be deleted.

Milestone: m6. Design rules touched (from `openspec/config.yaml`):

- **Rule 14, layering.** `Harel.Dsl` now also imports `Harel.Xml` and `Harel.Scxml`, so a DSL chart can carry its SCXML round trip as a theorem. This is a superseding decision ([[decisions#Dsl sits on Scxml]]).
- **Rules 9, 11 and 12 hold.** The DSL's proofs are `decide +kernel` evaluations with only the three allowed axioms. There is no `partial`, no `native_decide`, and no dependency beyond Lean core and Std.

## What Changes

- **`Harel.Dsl.Wf`.** `wf! c` turns a `Chart D` literal into a `WFChart D` whose `WellFormed` proof is `decide`. When the chart is not well formed, `wfFailures` walks the rules of `WellFormed`, and the error names the first rule that fails and the state it fails at.
- **`Harel.Dsl.Syntax`.** The `statechart` grammar follows SCXML's structure:
  - chart items: `event` signatures, typed `data`, `initial`, `state`, `parallel`, `final`, shallow and `deep history`;
  - state items: `entry` and `exit` blocks, and transitions `[internal] on e… [cond] / actions → targets`, or `always` for an eventless one;
  - actions: `raise`, `log`, `:=`, `send … to … after … with …`, `cancel`, and `if … elif … else … end`;
  - Native expressions and Native types.

  Every keyword except `statechart` is non-reserved, so `state`, `final`, `on` and the rest stay ordinary identifiers.
- **`Harel.Dsl.Elab`.** The elaborator reads the syntax into a `Chart Native` and a `Sig`. It reports each error at the element it is about: a duplicate state id, an undeclared target, a data item without a type, an ill-typed condition, action or data item, a failed `WellFormed` rule, the whole-chart type check, or a string XML cannot hold. It then declares four things:
  - `name : WFChart Native`;
  - `name.sig : Sig`;
  - `name.typed : ChartOk name.sig name`;
  - `name.roundTrip : parse (print name.val) = .ok name.val`.

  The kernel checks every proof by evaluation.
- **`Harel.Dsl.Export`.** `exportable` decides a sufficient condition for `Harel.Scxml.Exportable` on charts without extensions or inline markup. `exportable_sound` and `parse_print_of_exportable` prove it.
- **`Harel.Dsl.Reflect`.** `ReflectDm Native` writes a Native chart as a term. With it, `scxml_file%` also reads Native documents.
- **Layering.** `scripts/check_layering.py` and the *Layering Enforced* requirement allow Dsl to import Xml and Scxml.
- **Tests.** `Tests/Dsl.lean` covers:
  - `wf!` and its messages;
  - typed DSL charts run through the interpreter (parallel regions, deep history, internal and eventless transitions, a delayed send);
  - fourteen error-position checks;
  - the round trips, and the same chart read with `scxml_file%`.

## Impact

- tg.md: [[capabilities#Authoring]], [[roadmap#M6 DSL and vertep rebase]], [[overview#Layers]], new decisions [[decisions#Dsl sits on Scxml]] and [[decisions#statechart elaborates to checked declarations]]. Decisions binding the area: [[decisions#WFChart subtype and three authoring surfaces]] and [[decisions#One package with layered libraries]].
- Requirements: [[openspec:authoring#Statechart Syntax]] and [[openspec:authoring#Surfaces Agree]] are modified, [[openspec:authoring#Statechart Declarations]] is added, and [[openspec:verification-hygiene#Layering Enforced]] is modified. [[openspec:authoring#Structure Literals]] is delivered as written.
