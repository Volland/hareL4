import Harel.Dsl.Wf
import Harel.Dsl.Export
import Harel.Dsl.Elab

/-!
# Harel.Dsl

Ways to write a chart in Lean (milestone M6, OpenSpec `authoring`):

- `wf! c` (`Harel.Dsl.Wf`): a structure literal as a `WFChart`, with an error naming the failed
  rule when it is not well formed;
- `statechart` (`Harel.Dsl.Elab`): SCXML's structure as Lean syntax over the Native datamodel,
  typed, with errors at the offending element;
- `exportable` (`Harel.Dsl.Export`): a decided sufficient condition for SCXML export, so a DSL
  chart's round trip through SCXML is a kernel-checked theorem.
-/
