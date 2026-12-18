import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Pintz 2018 page 12, Lemma 4.9 and display 4.8.
The error constant in that display cannot be uniform down to real part zero.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset

/-- At Y = 1 and m = 2 the truncated sum is empty. The Gamma main term
with w = 1 is unbounded as the positive real parameter σ tends to zero. -/
theorem pintz_beta_uniform_real_parts_failure869 (C : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧
      C < ‖(∑ k ∈ Ioc (1 : ℕ) (2 - 1), (k : ℂ) ^ ((σ : ℂ) - 1) *
          ((2 : ℂ) - k) ^ ((1 : ℂ) - 1)) -
        (Complex.Gamma (σ : ℂ) * Complex.Gamma 1 / Complex.Gamma ((σ : ℂ) + 1)) *
          (2 : ℂ) ^ ((σ : ℂ) + 1 - 1)‖ := by
  let σ : ℝ := (|C| + 2)⁻¹
  have hd : 0 < |C| + 2 := by positivity
  have hσ : 0 < σ := inv_pos.mpr hd
  have hσ1 : σ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])
  refine ⟨σ, hσ, hσ1, ?_⟩
  have hβ : Complex.Gamma (σ : ℂ) * Complex.Gamma 1 / Complex.Gamma ((σ : ℂ) + 1) =
      1 / (σ : ℂ) := by
    rw [← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hσ) (by simp)]
    exact Complex.betaIntegral_eval_one_right (by simpa using hσ)
  have hpow : 1 ≤ (2 : ℝ) ^ σ := Real.one_le_rpow (by norm_num) hσ.le
  simp only [show 2 - 1 = (1 : ℕ) by decide, Ioc_eq_empty_of_le le_rfl, sum_empty,
    zero_sub, norm_neg, hβ, add_sub_cancel_right, norm_mul, norm_div, norm_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.ofReal_re]
  calc
    C ≤ |C| := le_abs_self _
    _ < |C| + 2 := by linarith
    _ = 1 / σ := by simp [σ]
    _ ≤ 1 / σ * (2 : ℝ) ^ σ := le_mul_of_one_le_right (by positivity) hpow

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_beta_uniform_real_parts_failure869
