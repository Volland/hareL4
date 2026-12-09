import Harel.System.State
import Harel.System.Theorems

/-!
# Harel.System

The system layer: a tree of core sessions with a logical clock, delayed sends, `<cancel>`, SCXML
event routing and `<invoke type="scxml">` child sessions (`Harel.System.State`), with its
theorems (`Harel.System.Theorems`).
-/
