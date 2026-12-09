import Harel.Native.Value
import Harel.Native.Syntax
import Harel.Native.Eval
import Harel.Native.Types
import Harel.Native.Typing
import Harel.Native.Check
import Harel.Native.Soundness

/-!
# Harel.Native

hareL4's own datamodel: a small dynamically typed expression language with a total evaluator,
and an optional static type system over it: types (`Types`), typing of expressions and locations
with their soundness (`Typing`), the typing judgement of a chart and its checker (`Check`), and
type soundness of macrosteps (`Soundness`). Charts without type declarations run as before.
-/
