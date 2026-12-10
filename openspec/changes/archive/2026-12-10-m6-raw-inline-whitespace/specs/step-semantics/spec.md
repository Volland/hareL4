## MODIFIED Requirements

### Requirement: Inline Child Documents
An `invoke` effect SHALL carry its content separately from its params. Inline markup SHALL be passed on as its text, unevaluated, so the system layer can start the child document; inline content that is a lone text node SHALL be passed on as that text, unescaped and with its whitespace; other content SHALL be evaluated.

#### Scenario: Inline child document is invoke content
- **WHEN** a state with `<invoke><content><scxml version="1.0"><final id="f"/></scxml></content></invoke>` is entered
- **THEN** the `invoke` effect's content is that document's text and no datamodel request is made

#### Scenario: Inline text is passed on raw
- **WHEN** an `<invoke>` has inline content that is the single text node ` a < b `
- **THEN** the `invoke` effect's content is ` a < b `, with its whitespace and without escaping, and no datamodel request is made
