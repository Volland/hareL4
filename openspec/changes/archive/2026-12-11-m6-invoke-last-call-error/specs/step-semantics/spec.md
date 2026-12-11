## ADDED Requirements

### Requirement: Invoke Error Message
The `error.execution` of a failed `<invoke>` SHALL carry the error of the most recent datamodel call when that call failed, and the generic `execution error` when a later call succeeded.

#### Scenario: Later call succeeds
- **WHEN** an `<invoke typeexpr="bad" srcexpr="s" namelist="x"/>` is entered, `bad` errors and `s` and `x` succeed
- **THEN** the queued `error.execution` carries the generic message

#### Scenario: Last failing call gives the message
- **WHEN** an `<invoke typeexpr="bad" namelist="x"/>` is entered, `bad` errors and then reading `x` errors
- **THEN** the queued `error.execution` carries the error of `x`
