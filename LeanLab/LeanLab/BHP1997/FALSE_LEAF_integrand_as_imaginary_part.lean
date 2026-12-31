import LeanLab.BHP1997.DecompF7577

namespace LeanLab.BHP1997.DecompF7577
open Complex
open scoped BigOperators
open Real
open Finset
open MeasureTheory
open Set

theorem not_LEAF_integrand_as_imaginary_part : ¬ (type_of% @LEAF_integrand_as_imaginary_part) := by
  intro h
  have h0 := h {0} (fun _ => 0) (fun _ => 1) 1
  simp at h0
end LeanLab.BHP1997.DecompF7577
