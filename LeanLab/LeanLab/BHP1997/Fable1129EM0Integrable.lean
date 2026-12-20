/-
P0069 page 43, display 5.1. Shared whole line integrability.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Count

namespace LeanLab.BHP1997.Fable1129EM0Integrable
open Classical Complex MeasureTheory
open LeanLab.BHP1997.Fable1129EM0Count
open scoped BigOperators

/-- The integrand of display 5.1 of page 43 over any finite set of positive integers is
integrable on the whole line: it is continuous and at most `(Σ |c m|)^2 / (k^2 + t^2)`.
PROVED. -/
theorem prefix_integrable (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) {k : ℝ} (hk : 0 < k) :
    Integrable (fun t : ℝ => ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2)) := by
  have hcont := prefix_cont s hs q χ c hk
  have hmin : 0 < min 1 (k ^ 2) := lt_min one_pos (pow_pos hk 2)
  refine Integrable.mono' (g := fun t : ℝ => (∑ m ∈ s, |c m|) ^ 2 / min 1 (k ^ 2) *
    (1 + t ^ 2)⁻¹) (integrable_inv_one_add_sq.const_mul _) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hM0 : 0 ≤ ∑ m ∈ s, |c m| := Finset.sum_nonneg (fun m _ => abs_nonneg _)
  have hP : ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ ∑ m ∈ s, |c m| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
    have hm0 : 0 < m := Nat.pos_of_ne_zero (hs m hm)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have hpow : ‖(m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos hm0]
      congr 1
      simp
    have hge : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    rw [norm_div, norm_mul, hpow, Complex.norm_real, Real.norm_eq_abs]
    have hχ : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    rw [div_le_iff₀ (by linarith)]
    calc |c m| * ‖χ (m : ZMod q)‖ ≤ |c m| * 1 :=
          mul_le_mul_of_nonneg_left hχ (abs_nonneg _)
      _ ≤ |c m| * (m : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hge (abs_nonneg _)
  have hP2 : ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ (∑ m ∈ s, |c m|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hP 2
  have hd : 0 < k ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)
  have h1t : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)
  have hden : min 1 (k ^ 2) * (1 + t ^ 2) ≤ k ^ 2 + t ^ 2 := by
    have ha : min 1 (k ^ 2) ≤ 1 := min_le_left _ _
    have hb : min 1 (k ^ 2) ≤ k ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg t]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le),
    div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm (1 + t ^ 2) (min 1 (k ^ 2)),
    div_le_div_iff₀ hd (mul_pos hmin h1t)]
  calc ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 * (min 1 (k ^ 2) * (1 + t ^ 2))
      ≤ (∑ m ∈ s, |c m|) ^ 2 * (min 1 (k ^ 2) * (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_right hP2 (mul_pos hmin h1t).le
    _ ≤ (∑ m ∈ s, |c m|) ^ 2 * (k ^ 2 + t ^ 2) :=
        mul_le_mul_of_nonneg_left hden (sq_nonneg _)

end LeanLab.BHP1997.Fable1129EM0Integrable
