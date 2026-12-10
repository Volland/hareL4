# Proposal

## Why

The generated differential of the vertep rebase found that an inline `<invoke>` body that does not parse as markup, such as `<`, reaches vertep's `Invoke` effect as the raw string, while hareL4 writes it as markup and escapes it (`&lt;`). The bridge can give such a body only as a lone text node, and no other `Content` constructor passes a plain string without a datamodel request.

Milestone: m6 (vertep rebase, stage 2). Design rules touched: none.

## What Changes

- `markupText` returns a lone text node as the text itself, without escaping. A fragment with an element is written as before.
- *Inline Child Documents* gains the scenario *Inline text is passed on raw*.

## Impact

- Requirements: [[openspec:step-semantics#Inline Child Documents]] (modified).
- tg.md: [[decisions#Markup values kept as XML fragments]].
- vertep `hareL4-rebase` task 2.6 requires the release, hareL4 0.1.3.
