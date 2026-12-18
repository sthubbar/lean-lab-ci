/-
P0069 page 43, display 5.1. The checked support proofs now live in EM0CutProof860.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Cut

namespace LeanLab.BHP1997.Fable1129EM0KernelCut

example : type_of% @leaf_kernel_cut_closed =
    type_of% @LeanLab.BHP1997.Fable1129EM0Cut.leaf_kernel_cut := rfl

end LeanLab.BHP1997.Fable1129EM0KernelCut
