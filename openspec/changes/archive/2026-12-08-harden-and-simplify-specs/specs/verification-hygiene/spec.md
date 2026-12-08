# Spec Delta

## MODIFIED Requirements

### Requirement: Theorem-Bound Requirements
Every requirement in `openspec/specs` that obligates a formal proof (written with the proof-obligation modal phrase in `openspec/config.yaml`) SHALL list each discharging Lean theorem on its own `Theorem: ` line with the fully qualified name in backticks. CI SHALL extract these requirement blocks and fail when a proof-obligating requirement lacks a `Theorem:` line or names a missing or non-theorem declaration.

#### Scenario: Missing theorem
- **WHEN** a requirement names `Theorem: ` `Harel.Spec.macrostep_deterministic` and no such declaration exists
- **THEN** the CI theorem check fails and reports the requirement and the missing name

#### Scenario: Requirement without a named theorem
- **WHEN** a proof-obligating requirement has no `Theorem:` line
- **THEN** the CI theorem check fails and reports the requirement
