# Design

## One plan language, run by a function and by a relation

A microstep is compiled to a list of instructions (`block`, `declare`, `done`, `raise`, `emit`, `uninvoke`, `invoke`) that `runInstrs` runs and `Spec.RunI` relates; `Spec.runI_iff` proves them equal. Executable content is shared the same way (`Spec.execL_iff`). Selection is split the same way: guard evaluation is a fold (`gather`) with a relational twin, and the optimal set is declarative (`Spec.Optimal`), computed greedily and proven unique.

- Rejected: a second, independent operational semantics for the specification. It would duplicate every datamodel interaction and the equivalence proof would be the whole project.

## Fuel counts steps

`start` and `macrostep` take fuel, and each eventless microstep, internal event and extra invocation round costs one unit. `StartN` and `MacrostepN` count the same steps, so completeness reads "a derivation of `n` steps is computed with fuel `n`". An internal event that selects nothing still costs a step, so a chart that raises internal events forever runs out of fuel.

## Transition domains computed once per microstep

The exit set and the entry pass of a transition use the same domain, computed from the history before the microstep records any. Appendix D recomputes the domain after recording history. That can only matter for a history target whose parent the microstep exits. We know of no chart where it moves the domain, and the vertep differential (M2) will check it. Computing the domain once makes the disjointness of the selected transitions' domains, and therefore legality, a direct consequence of conflict-freedom.

## Legality from three facts

`Legal` asks for the root, closed parents, no history state, all non-history children of an active parallel state, and exactly one child of an active non-atomic `<state>`. The proof uses three facts:

- Subtree intervals are laminar and a parent is the closest enclosing interval (`Good`).
- The entry pass visits states in document order, so it decides each state once, after its parent, and its result is characterised state by state (`EntryInv`).
- The domains of distinct selected transitions are distinct and not nested, because their exit sets are disjoint and non-empty.

## Errata checked in the kernel

Each erratum's counterexample is checked by evaluating the interpreter in the kernel (`decide +kernel`, which adds no axiom), and the result is carried to the specification by soundness. The greedy optimal set sorts with a structural insertion sort, because `List.mergeSort` uses well-founded recursion that the kernel does not unfold. The new erratum `transitionOrder` is the order of transition content: the prose (3.13) runs it in document order, Appendix D in the order of the atomic states that selected the transitions.
