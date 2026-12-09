## MODIFIED Requirements

### Requirement: Layering Enforced
CI SHALL fail when a module imports a library its layer may not use. `Harel.Core` and `Harel.Xml` import no other `Harel` library. `Harel.Termination`, `Harel.Native`, `Harel.Tape` and `Harel.System` import only `Harel.Core`. `Harel.Scxml` imports only `Harel.Core` and `Harel.Xml`. `Harel.Check` imports only `Harel.Core` and `Harel.Native`. `Harel.Dsl` imports only `Harel.Core`, `Harel.Native`, `Harel.Xml` and `Harel.Scxml`.

#### Scenario: Core stays independent
- **WHEN** a module under `Harel.Core` imports `Harel.Xml`
- **THEN** the CI layering check fails
