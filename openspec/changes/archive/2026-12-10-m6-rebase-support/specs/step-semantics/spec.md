## ADDED Requirements

### Requirement: Invoke Evaluation Order
Starting an `<invoke>` SHALL first take its id; if storing it at `idlocation` fails, it SHALL raise `error.execution` and stop. It SHALL then evaluate `type`, `src`, the content and the payload in that order, each even when an earlier one failed, the payload stopping at its first failing item. If any failed, it SHALL raise one `error.execution` with the last error and start no invocation.

#### Scenario: Failing type still evaluates the rest
- **WHEN** a state with `<invoke typeexpr="bad" srcexpr="s" namelist="x"/>` is entered and `bad` errors
- **THEN** `s` and `x` are still requested, one `error.execution` is queued and no `invoke` effect is returned

#### Scenario: Failing idlocation stops the invoke
- **WHEN** an `<invoke idlocation="l" typeexpr="t"/>` is started and the assignment to `l` errors
- **THEN** `error.execution` is queued and `t` is not requested

### Requirement: Budgeted Macrostep
`Harel.Core.Interp` SHALL define `startB` and `macrostepB`, which run like `startT` and `macrostepT` under a microstep budget `B`. Each microstep that takes transitions and each internal event SHALL be charged. When a charge would exceed `B`, the run SHALL stop and report the budget exhausted, with the microsteps taken, the snapshot and the effects so far.

#### Scenario: Partial macrostep
- **WHEN** an event enters a cycle of eventless transitions and `macrostepB` runs with budget 3
- **THEN** it reports the budget exhausted, with the event's microstep and the two eventless microsteps after it recorded, and the snapshot after them

### Requirement: Budget Agreement
The package SHALL prove that a budgeted run that does not exhaust its budget gives the traced run's result, and that a traced run whose charges fit in the budget is not exhausted by it.

Theorem: `Harel.Core.Interp.macrostepB_within`
Theorem: `Harel.Core.Interp.macrostepB_enough`
Theorem: `Harel.Core.Interp.startB_within`
Theorem: `Harel.Core.Interp.startB_enough`

#### Scenario: Within the budget
- **WHEN** `macrostepT` finishes a macrostep with charges at most `B`
- **THEN** `macrostepB` with budget `B` returns the same snapshot, effects and microsteps, not exhausted

### Requirement: Session Cancellation
`Harel.Core.Interp.cancel` SHALL exit a running session's configuration in exit order, running `onexit` and returning `uninvoke` for active invocations. It SHALL then evaluate the `donedata` of an active top-level final state, clear the internal queue and mark the session done. A session that is not running SHALL be returned unchanged.

#### Scenario: Cancel exits every state
- **WHEN** a session in `p` with an active invocation in child `c` is cancelled
- **THEN** `c`'s and then `p`'s `onexit` run, the invocation's `uninvoke` effect is returned and the session is done

#### Scenario: Cancel of a finished session
- **WHEN** a session that is already done is cancelled
- **THEN** its snapshot is unchanged and no effect is returned

### Requirement: Cancellation Specified
`Harel.Core.Spec.Cancel` SHALL relate a snapshot to the snapshot and effects of cancelling it, and the package SHALL prove `Harel.Core.Interp.cancel` sound and complete for it and the relation deterministic.

Theorem: `Harel.Core.Interp.cancel_sound`
Theorem: `Harel.Core.Interp.cancel_complete`
Theorem: `Harel.Core.Spec.cancel_deterministic`

#### Scenario: Interpreter and rule agree
- **WHEN** `cancel` returns a snapshot and effects for a snapshot
- **THEN** `Spec.Cancel` relates them, and no other result is related
