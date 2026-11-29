import LeanLab.HelfgottMajor.TailIntegral123

/-!
P0014 page 41 display 4.36 source audit of DecompF1605.
The full shell series starts at zero and is independent of the tail height.
It cannot be bounded by the proposed tail integral for every height at least one hundred.
The witness below uses modulus one and height one hundred.
This refutes a lab split leaf and asserts no paper error.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ShellObstruction726
open Real

/-- P0014 page 41 display 4.36 source audit. The shell comparison of DecompF1605
fails for modulus one and height one hundred. The left side retains the term at zero. -/
theorem full_shell_series_exceeds_tail :
    TailIntegral123.expTailIntegral 1 100 <
      6400 * ((1 : ℝ) + 1) *
        (∑' n : ℕ, (((n : ℝ) ^ 2 + 1) * Real.exp (-0.1598 * (n : ℝ)))) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2 + 1) *
      Real.exp (-0.1598 * (n : ℝ))) := by
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2
      (by norm_num : (0 : ℝ) < 0.1598)
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0
      (by norm_num : (0 : ℝ) < 0.1598)
    simpa [add_mul, Nat.cast_pow] using h2.add h0
  have hfirst : 1 ≤ ∑' n : ℕ, (((n : ℝ) ^ 2 + 1) *
      Real.exp (-0.1598 * (n : ℝ))) := by
    have h := hs.le_tsum 0 (fun n _ => by positivity)
    simpa using h
  have htail := TailIntegral123.exp_integral_bound 1 100 (by norm_num)
  have harg : (0 : ℝ) < 100 / (2 * π) := by positivity
  have hargle : (100 : ℝ) / (2 * π) ≤ 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_three]
  have hlog : Real.log ((100 : ℝ) / (2 * π)) ≤ 100 :=
    (Real.log_le_sub_one_of_pos harg).trans (by linarith)
  have he : Real.exp (-0.1598 * (100 : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  have hup : TailIntegral123.expTailIntegral 1 100 ≤ (1.0242 : ℝ) * 100 := by
    simp only [Nat.cast_one, one_mul] at htail
    have hm : (1.0242 : ℝ) * log (100 / (2 * π)) ≤ 1.0242 * 100 :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    have hmexp := mul_le_mul_of_nonneg_right hm
      (Real.exp_pos (-0.1598 * (100 : ℝ))).le
    calc
      _ ≤ 1.0242 * 100 * Real.exp (-0.1598 * (100 : ℝ)) := htail.trans hmexp
      _ ≤ (1.0242 * 100) * 1 := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by ring
  nlinarith

end LeanLab.HelfgottMajor.ShellObstruction726
