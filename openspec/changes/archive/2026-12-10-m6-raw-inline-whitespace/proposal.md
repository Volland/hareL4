# Proposal

## Why

The decide differential of the vertep rebase, run through hareL4 0.1.3, found that an inline `<invoke>` body that is not markup, such as `0 `, reaches vertep's `Invoke` effect with its surrounding whitespace, while `markupText` trims it. The bridge can give such a body only as a lone text node, so hareL4 is the only place the difference can be fixed.

Milestone: m6 (vertep rebase, stage 2). Design rules touched: none.

## What Changes

- `markupText` returns a lone text node exactly as written, without trimming. A fragment with an element is written and trimmed as before.
- *Inline text is passed on raw* states that the text keeps its whitespace.

## Impact

- Requirements: [[openspec:step-semantics#Inline Child Documents]] (modified).
- tg.md: [[decisions#Markup values kept as XML fragments]].
- vertep `hareL4-rebase` task 2.6 requires the release, hareL4 0.1.4.
