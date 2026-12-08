# Design

## Preorder intervals for the state tree

The `<scxml>` element becomes the root state (index 0) and the tree is flattened in preorder with subtree sizes. The descendants of `i` are then exactly the indices `j` with `i < j < i + size i`, so ancestry, least common compound ancestors and, later, configuration legality reduce to arithmetic on `Nat`. The invariant `Good` (bounds, laminar intervals, parent = closest enclosing interval) is proven once for every tree by induction on the flattening.

- motivated_by: [[constraints#vertep-lean builds without Mathlib]] (no `Finset` or tree library) and [[decisions#Reference model before runtime]].
- Rejected: parent-pointer tables with ancestry by recursion on depth (every proof needs well-founded recursion on the parent chain); an explicit rose-tree zipper (no arithmetic, heavy proofs).
- Holds for every variant; no erratum.

## Decidable `WellFormed` from bounded quantifiers

`WellFormed` is a conjunction whose quantifiers all range over finite lists (the flattened nodes, a state's transitions, targets), so it has a `Decidable` instance built compositionally and `wellFormed := decide ∘ WellFormed`; `wellFormed_iff` is then immediate and the decider is correct by construction. Executable content and extensions are checked by structural Boolean functions (`Action.ok`, `Extension.wf`) used inside the predicate.

- Rejected: a separately written Boolean checker with a hand proof of equivalence (twice the code, same guarantee).

## History defaults target non-history states

A history state's default transition must target non-history states (children of the parent for shallow history, proper descendants for deep). Chains of history defaults are therefore impossible and entry computation needs no cycle check. W3C SCXML does not forbid a history default that targets another history state, but no IRP test uses one; the restriction is recorded in the `chart-model` spec.

## Root, ids and extensions

Every state has an id (the importer generates collision-free `NCName`s for anonymous states, milestone M1). The root's id is `""`, which is not an `NCName`, so no transition can target it and ids identify states uniquely (`WFChart.id_inj`). `Harel.Core` keeps its own small XML tree `XNode` for extension elements because it may not import `Harel.Xml`; `Harel.Scxml` converts.

The design keeps the core effect-pure and total: everything here is structural recursion over the IR, with no `partial`, no `native_decide`, and only Lean core.
