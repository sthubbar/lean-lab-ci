/-
P0069 page 43, display 5.1. The checked support proofs now live in EM0CutProof860.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Cut
import LeanLab.BHP1997.HybridWindow605

namespace LeanLab.BHP1997.Fable1129EM0FullTail
open LeanLab.BHP1997.Fable1129EM0Cut

example : type_of% @leaf_full_tail_closed = type_of% @leaf_full_tail := rfl

end LeanLab.BHP1997.Fable1129EM0FullTail
