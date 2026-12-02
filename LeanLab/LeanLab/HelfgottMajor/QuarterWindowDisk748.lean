import Mathlib

/-!
Disk test for a zero contributing to a quarter window. Apply the maximum modulus
principle to the reciprocal. The test needs only values of the ordinary L function.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Set Metric Complex

/-- A holomorphic function has a zero in the open disk if its norm at the center is
strictly smaller than its norm at every point of the circle. -/
theorem exists_zero_in_ball_of_norm_lt_on_sphere {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r))
    (hcircle : ∀ z ∈ sphere c r, ‖f c‖ < ‖f z‖) :
    ∃ z ∈ ball c r, f z = 0 := by
  by_contra! hnone
  have hclosed : ∀ z ∈ closure (ball c r), f z ≠ 0 := by
    intro z hz
    rw [closure_eq_self_union_frontier, frontier_ball c hr.ne'] at hz
    rcases hz with hin | hbd
    · exact hnone z hin
    · exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (hcircle z hbd))
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨c, mem_ball_self hr⟩ (hf.inv hclosed)
  rw [frontier_ball c hr.ne'] at hz
  have h := hmax (subset_closure (mem_ball_self hr))
  change ‖(f c)⁻¹‖ ≤ ‖(f z)⁻¹‖ at h
  simp only [norm_inv] at h
  exact (not_lt_of_ge h) ((inv_lt_inv₀ ((norm_nonneg _).trans_lt (hcircle z hz))
    (norm_pos_iff.mpr (hnone c (mem_ball_self hr)))).mpr (hcircle z hz))

end LeanLab.HelfgottMajor
