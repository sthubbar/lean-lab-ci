import LeanLab.HelfgottMajor.TailIntegral123

/-!
Audit of the unshifted shell series in DecompF1605.
Source context: P0014 page 41 displays 4.35 and 4.36 are tail integrals starting at T.
The proposed shell comparison instead has a positive left side independent of T.
This is a defect of that generated proof step, not a claim that the paper is wrong.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.TailIntegral123
open Real MeasureTheory Filter Topology

/-- The unshifted shell series cannot be bounded by every tail integral, even at q equal
to one. This is the modulus one instance of the proposed DecompF1605 comparison. -/
theorem unshifted_shell_series_tail_comparison_false :
    ¬ ∀ T : ℝ, 100 ≤ T →
      6400 * ((1 : ℝ) + 1) *
        (∑' n : ℕ, (((n : ℝ) ^ 2 + 1) * Real.exp (-0.1598 * (n : ℝ)))) ≤
          expTailIntegral 1 T := by
  intro h
  have hs2 := Real.summable_pow_mul_exp_neg_nat_mul 2 (by norm_num : (0 : ℝ) < 0.1598)
  have hs0 := Real.summable_pow_mul_exp_neg_nat_mul 0 (by norm_num : (0 : ℝ) < 0.1598)
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2 + 1) * exp (-0.1598 * (n : ℝ))) := by
    simpa only [pow_zero, one_mul, add_mul] using hs2.add hs0
  have hlow : (1 : ℝ) ≤ ∑' n : ℕ, ((n : ℝ) ^ 2 + 1) * exp (-0.1598 * (n : ℝ)) := by
    have hb := hs.le_tsum 0 (fun n _ => by positivity)
    simpa using hb
  have hlim : Tendsto (fun T : ℝ => expTailIntegral 1 T) atTop (𝓝 0) := by
    exact tendsto_integral_Ioi_zero tendsto_id
  have hevent : ∀ᶠ T : ℝ in atTop, expTailIntegral 1 T < 6400 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 6400))
  obtain ⟨T, hT, hsmall⟩ := ((eventually_ge_atTop (100 : ℝ)).and hevent).exists
  have hbound := h T hT
  nlinarith

#print axioms unshifted_shell_series_tail_comparison_false

end LeanLab.HelfgottMajor.TailIntegral123
