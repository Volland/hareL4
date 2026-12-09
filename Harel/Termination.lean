import Harel.Termination.Producers
import Harel.Termination.Cert
import Harel.Termination.Sound
import Harel.Termination.Total

/-!
# Harel.Termination

Termination certificates for charts. `certify` ranks the internal events a transition body can
queue so that each handled event only queues events of lower rank, with no eventless
transitions and no handled `error.*` or `done.state.*` events; `certify_sound` proves that a
certified chart's start and every macrostep, from any snapshot, finish within some fuel, and
`startTotal` and `macrostepTotal` run such a chart without fuel.
-/
