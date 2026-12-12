/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputs

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Teräväinen, Theorem 1.1 on page 1. The binary conclusion requires
the lower prime estimate on the dyadic and half intervals. -/
theorem theorem11_from_weighted_intervals (H : Prop32) (Hhalf : Prop32Half) : Theorem11 :=
  theorem11_after_prop21 paper_smooth_cutoff_input H Hhalf
    (prop33_of_cross paper_cross_scale_restriction_input)

/-- Teräväinen, Theorem 1.2 on page 1 and Remark 3.6 on page 12.
The weighted prime lower bound suffices for the ternary conclusion. -/
theorem theorem12_from_weighted (H : Prop32) : Theorem12 :=
  theorem12_conditional paper_ternary_transference_input H paper_cross_scale_restriction_input

end LeanLab.Teravainen2016
