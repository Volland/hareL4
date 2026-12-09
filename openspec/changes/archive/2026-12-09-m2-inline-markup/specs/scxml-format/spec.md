## ADDED Requirements

### Requirement: Inline Markup Content
Import SHALL read the children of `<content>` and `<assign>` that include an element, and the children of `<data>` that include an element in no namespace, as a markup value (`Content.markup`) holding them as XML fragments. Export SHALL write markup back as XML children, and the round trip SHALL hold for it.

#### Scenario: Inline child document
- **WHEN** an `<invoke>` holds `<content><scxml version="1.0"><final id="f"/></scxml></content>`
- **THEN** its content is markup whose text is `<scxml version="1.0"><final id="f"/></scxml>`

#### Scenario: Markup round trip
- **WHEN** a chart with markup in `<send>` and `<invoke>` content is printed and parsed again
- **THEN** printing the result gives the same document
