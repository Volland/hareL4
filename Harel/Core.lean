import Harel.Core.Basic
import Harel.Core.Datamodel
import Harel.Core.Variant
import Harel.Core.Chart
import Harel.Core.Tree
import Harel.Core.WellFormed
import Harel.Core.Compiled
import Harel.Core.Null
import Harel.Core.StateSet
import Harel.Core.Snapshot
import Harel.Core.Exec
import Harel.Core.Select
import Harel.Core.Optimal
import Harel.Core.Plan
import Harel.Core.Step
import Harel.Core.Sound
import Harel.Core.Enabled
import Harel.Core.Declared
import Harel.Core.Errata
import Harel.Core.Legal
import Harel.Core.Trace
import Harel.Core.Invariant
import Harel.Core.Run

/-!
# Harel.Core

The chart IR, `WellFormed` and its decider, `WFChart` with compiled tables, the datamodel
interface, the relational specification and the interpreter, and the framework that lifts
per-construct obligations to macrostep invariants (`Preserves`).
-/
