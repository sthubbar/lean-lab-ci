import LeanLab.HelfgottMajor.SPLIT_tail_mellin_mass_summable
import LeanLab.HelfgottMajor.SPLIT_zero_shift_mellin_le_small_exp
import LeanLab.HelfgottMajor.Decomp511a

/-!
Two estimates used in the treatment of the high zero Mellin mass.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Task733
open Real SplitGaussian123

/-- The same sign case of P0014 page 9 display 3.3 at the cutoff of Corollary 3.2.
This supplies the exact statement of GaussMellinSplitS1.leaf_same_sign_le. -/
theorem leaf_same_sign_le (δ : ℝ) (s : ℂ) (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) (hsign : 0 ≤ δ * s.im) :
    ‖gaussianMellin δ s‖ ≤ Real.exp (-0.1598 * |s.im|) := by
  have ht : 100 ≤ |s.im| := (le_max_left _ _).trans hτ
  have hdt : 4 * π ^ 2 * |δ| ≤ |s.im| := (le_max_right _ _).trans hτ
  rcases eq_or_lt_of_le hsign with heq | hpos
  · have hδ : δ = 0 := by
      refine (mul_eq_zero.mp heq.symm).resolve_right ?_
      intro him
      norm_num [him] at ht
    subst δ
    refine (Decomp269c.zero_shift_mellin_le_small_exp s hσ0.le hσ1 ht).trans ?_
    exact mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num)
  have h := Decomp511a.same_sign_contour δ s hσ0.le hσ1 ht hpos
  have hc := Decomp511a.sameCoefficient_le s.re |s.im| δ hσ1 ht hdt
  have hs : sqrt |s.im| ≤ |s.im| := sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hpoly : 9 * |s.im| * sqrt |s.im| ≤ exp (0.6 * |s.im|) := by
    have ha := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 9 * |s.im|)
    have hb := Real.pow_div_factorial_le_exp (0.6 * |s.im|) (by positivity) 4
    have hsq : (100 : ℝ) ^ 2 ≤ |s.im| ^ 2 :=
      pow_le_pow_left₀ (by norm_num) ht 2
    have hprod := mul_le_mul_of_nonneg_right hsq (sq_nonneg |s.im|)
    norm_num [Nat.factorial] at hb
    nlinarith only [ha, hb, hprod, sq_nonneg |s.im|]
  calc
    _ ≤ Decomp511a.sameCoefficient s.re |s.im| δ * exp (-(π / 4) * |s.im|) := h
    _ ≤ (9 * |s.im| * sqrt |s.im|) * exp (-(π / 4) * |s.im|) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _ ≤ exp (0.6 * |s.im|) * exp (-(π / 4) * |s.im|) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [pi_gt_d2]) (abs_nonneg s.im)

/-- The sum over both signs converges with the multiplicity at each zero.
This supplies the exact statement of Feed1122Pairing1604.leaf_two_sided_envelope_summable.
P0014 page 41 displays 4.33 to 4.35. -/
theorem leaf_two_sided_envelope_summable (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          (Real.exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  have hT0 : 0 ≤ T := (by norm_num : (0 : ℝ) ≤ 100).trans ((le_max_right _ _).trans hT)
  have h := (Decomp269c.exp_tail_weighted_summable q χ T hT0).add
    (Decomp269c.gaussian_tail_weighted_summable q χ δ T hT0)
  simpa only [← mul_add, div_pow, sq_abs] using h

end LeanLab.HelfgottMajor.Task733
