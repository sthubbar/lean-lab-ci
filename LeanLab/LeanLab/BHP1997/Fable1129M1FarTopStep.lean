import LeanLab.BHP1997.Fable1129M1CauchyStep

/-!
# BHP1997 M1, the trivial height bound for the far top block

Baker, Harman, Pintz 1997 (P0069), page 43 display 5.2, the far range of the Perron cut.
After `Fable1129M1CauchyStep.cut_block_norm_sq_le` the block `[U1, U2]` of shifts is
bounded by an integral of `|G(t+u)|^2 + |G(t-u)|^2` against `du/u`. Here the polynomial
`G` is bounded trivially, uniformly in the height, which needs no mean value theorem.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Fable1129M1FarTopStep

open MeasureTheory Complex
open LeanLab.BHP1997.Fable1129M1CutSteps LeanLab.BHP1997.Fable1129M1CauchyStep

/-- The trivial height bound: for `|c m| ≤ M` and `|χ m| ≤ 1` on a finite set `S` of
positive integers, `‖∑ c(m) χ(m) m^(-1/2 - iv)‖ ≤ M ∑ m^(-1/2)` for every real `v`. -/
theorem poly_height_bound (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ) (χ : ℕ → ℂ)
    {M : ℝ} (hc : ∀ m ∈ S, |c m| ≤ M) (hχ : ∀ m ∈ S, ‖χ m‖ ≤ 1) (v : ℝ) :
    ‖∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (v : ℂ) * I)‖
      ≤ M * ∑ m ∈ S, (m : ℝ) ^ (-(1 / 2) : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [norm_div, Complex.norm_natCast_cpow_of_pos (hS m hm)]
  have hre : ((1 / 2 : ℂ) + (v : ℂ) * I).re = 1 / 2 := by simp
  rw [hre, Real.rpow_neg (Nat.cast_nonneg m), ← div_eq_mul_inv]
  have hp : (0 : ℝ) < (m : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hS m hm) _
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |c m| * ‖χ m‖ ≤ |c m| * 1 := mul_le_mul_of_nonneg_left (hχ m hm) (abs_nonneg _)
    _ ≤ M := by rw [mul_one]; exact hc m hm

/-- The square of the trivial height bound. -/
theorem poly_height_bound_sq (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ) (χ : ℕ → ℂ)
    {M : ℝ} (hc : ∀ m ∈ S, |c m| ≤ M) (hχ : ∀ m ∈ S, ‖χ m‖ ≤ 1) (v : ℝ) :
    ‖∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (v : ℂ) * I)‖ ^ 2
      ≤ M ^ 2 * (∑ m ∈ S, (m : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (poly_height_bound S hS c χ hc hχ v) 2

/-- One block of shifts with the trivial height bound, P0069 page 43 display 5.2: the
squared norm of the polynomial cut to `[U1, U2]` is at most
`(1/π^2) (log (U2/U1))^2 M^2 (∑ m^(-1/2))^2`. -/
theorem cut_block_trivial {U1 U2 N : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2) (hN : 0 < N)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ) (χ : ℕ → ℂ)
    {M : ℝ} (hc : ∀ m ∈ S, |c m| ≤ M) (hχ : ∀ m ∈ S, ‖χ m‖ ≤ 1) (t : ℝ) :
    ‖∑ m ∈ S, (((c m * (cutWeight U2 N m - cutWeight U1 N m) : ℝ) : ℂ) * χ m) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      1 / Real.pi ^ 2 * Real.log (U2 / U1) ^ 2 *
        (M ^ 2 * (∑ m ∈ S, (m : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2) := by
  refine (cut_block_norm_sq_le hU1 hU hN S hS c χ t).trans ?_
  set B : ℝ := M ^ 2 * (∑ m ∈ S, (m : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 with hB
  have hlog : 0 ≤ Real.log (U2 / U1) :=
    Real.log_nonneg (by rw [le_div_iff₀ hU1]; simpa using hU)
  have hG : ∀ f : ℝ → ℝ, Continuous f → Continuous fun u : ℝ =>
      ∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((f u : ℝ) : ℂ) * I) := by
    intro f hf
    refine continuous_finsetSum _ fun m hm => ?_
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hS m hm).ne'
    refine Continuous.div continuous_const (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
      fun u => ?_
    rw [Complex.cpow_def_of_ne_zero hm0]; exact Complex.exp_ne_zero _
  have hinvc : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc U1 U2) := by
    intro u hu
    rw [Set.uIcc_of_le hU] at hu
    exact (continuousAt_inv₀ (lt_of_lt_of_le hU1 hu.1).ne').continuousWithinAt
  have hi1 : IntervalIntegrable (fun u : ℝ =>
      (‖∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I)‖ ^ 2 +
        ‖∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ^ 2)
        / u) volume U1 U2 := by
    simp only [div_eq_mul_inv]
    exact ((((hG (fun u => t + u) (by fun_prop)).norm.pow 2).add
      ((hG (fun u => t - u) (by fun_prop)).norm.pow 2)).continuousOn.mul hinvc).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u : ℝ => 2 * B * u⁻¹) volume U1 U2 :=
    (continuousOn_const.mul hinvc).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hU hi1 hi2 (fun u hu => by
    have hu0 : 0 < u := lt_of_lt_of_le hU1 hu.1
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hu0.le)
    have h1 := poly_height_bound_sq S hS c χ hc hχ (t + u)
    have h2 := poly_height_bound_sq S hS c χ hc hχ (t - u)
    linarith)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hU1 (hU1.trans_le hU)] at hmono
  have hpi : (0 : ℝ) < 1 / (2 * Real.pi ^ 2) := by positivity
  calc 1 / (2 * Real.pi ^ 2) * (Real.log (U2 / U1) * _)
      ≤ 1 / (2 * Real.pi ^ 2) * (Real.log (U2 / U1) * (2 * B * Real.log (U2 / U1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hlog) hpi.le
    _ = 1 / Real.pi ^ 2 * Real.log (U2 / U1) ^ 2 * B := by field_simp

end LeanLab.BHP1997.Fable1129M1FarTopStep
