# Proposal

## Why

Milestone M1 makes the path from SCXML text to a chart proven end to end. `m1-xml` delivered the XML subset parser and printer with a proven round trip. This change builds SCXML import and export on it, with:

- the `harel:variant` attribute;
- the proven chart round trip;
- `scxml_file%`, which turns an SCXML file into a `WFChart` constant at compile time.

As written, the round trip cannot hold for every chart. A chart's strings must be XML text, its event and target lists must be white-space-free tokens, and its extensions must be in the canonical order and at the positions export writes them. This change therefore states the theorems for *exportable* charts, which `Harel.Scxml.Exportable` defines.

Design rules touched (from `openspec/config.yaml`): rule 9 (the proven path from text to chart), totality (no `partial`), core and Std only.

## What Changes

- **`Harel.Scxml.Basic`**
  - Conversions between `XNode` and `XmlTree`.
  - Token lists.
  - Placement of foreign elements among SCXML children by position (`weave`) and its inverse (`splitKids`).
- **`Harel.Scxml.Export`**: `exportChart` and `print`. Every IR field is written explicitly, in a fixed child order, and `harel:variant` is always written.
- **`Harel.Scxml.Import`**: `elab` (`«elab»`). It reads attributes by name and groups children by element name, and applies the W3C defaults:
  - external transitions;
  - early binding;
  - `prose` as the variant;
  - fresh `s<i>` identifiers for anonymous states.

  Foreign markup becomes extensions. Errors name the element's preorder index.
- **`Harel.Scxml.Parse`**: `parse`, which runs the XML parser and then `elab`. Import errors are reported at the byte offset of the offending start tag.
- **`Harel.Scxml.RoundTrip`**
  - `Exportable`, with the theorems `print_wfXml`, `elab_print` and `parse_print`.
  - Import recursion is bounded by fuel equal to the tree's element count. The proofs induct on that fuel.
- **`Harel.Scxml.File`**: the `scxml_file%` elaborator and the `ReflectDm` class, which writes a datamodel's expressions and locations as terms. Null has an instance now; Tape and Native get theirs with their milestones.
- **`Harel.Core.Null`**: the `In('id')` codec is read over characters, and the change adds `LawfulDmCodec Null`.
- **Tests**
  - `Tests/Scxml.lean` and `Tests/scxml/*.scxml` cover every delivered `scxml-format` scenario. They include a small import, export and import corpus, and an environment scan for `unsafe` and `opaque` declarations outside the `scxml_file%` evaluator.
  - `scxml-format` joins `scripts/delivered-capabilities.txt`.

Not in this change:

- **Datamodel Selection On Import** (Tape and Native) is delivered with `m2-tape-differential` and `m3-native-system-irp`.
- **Document Normalisation Tested** is covered here for the project corpus; the W3C IRP files arrive with `m3-native-system-irp`.

## Capabilities

### New Capabilities

### Modified Capabilities
- `scxml-format`:
  - *SCXML Round Trip* is stated for exportable charts.
  - *SCXML Files As Lean Definitions* names the `ReflectDm` instance it also synthesizes, and how the decision is checked.
- `datamodel`: *Null Datamodel* includes its lawful codec.

## Impact

- tg.md sections:
  - [[capabilities#SCXML Format]];
  - [[decisions#Proven XML subset parser]];
  - new [[decisions#Round trip holds for exportable charts]];
  - new [[decisions#Import fuel is the element count]];
  - new [[decisions#scxml_file% reflects the imported chart]];
  - [[roadmap#M1 XML and SCXML]].
