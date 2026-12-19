/-
Split of the second upper-window difference-term estimate into four steps: monotonicity of
the squared-norm integral from the narrow window to the larger window, nonnegativity of the
common size factor, reassociation of a scalar constant with that factor, and enlargement of
the scalar constant by taking its maximum with one. All divisions are real divisions; the
leaves are open and the assembly is proved from them and the wide-window assembly input.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_bound

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Narrow-to-wide window comparison step. For `1 ≤ x` the lower endpoint `9Y/4`
lies above `Y/2` and below `3Y`, and the squared norm is nonnegative, so the integral over
`[9Y/4, 3Y]` is at most the integral over the larger window `[Y/2, 3Y]` whenever the
integrand is interval integrable there. -/
theorem LEAF_f8732_principal_upper_window_second_reference_diff_narrow_le_wide
    {ε v : ℝ} {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x) (q : ℕ) (z : ℝ)
    (hint : IntervalIntegrable (fun y : ℝ =>
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2)
      volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) :
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hca : x ^ (11 / 20 + ε) / 2 ≤ 9 * x ^ (11 / 20 + ε) / 4 := by
    linarith
  have hab : 9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by
    linarith
  have hf : 0 ≤ᵐ[volume.restrict (Set.Ioc (x ^ (11 / 20 + ε) / 2)
      (3 * x ^ (11 / 20 + ε)))]
      (fun y : ℝ => ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
        z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) :=
    ae_of_all _ (fun y => by positivity)
  exact intervalIntegral.integral_mono_interval hca hab le_rfl hf hint

/-- LEAF: Nonnegativity of the common size factor `((q : ℝ) * sieveQ ε x) ^ 2 *
x ^ (11 / 20 + ε) * Real.log x ^ (-A)` for `1 ≤ x`; the square and the real power are
nonnegative, and the logarithm is nonnegative, so its real power with any exponent is
nonnegative. -/
theorem LEAF_f8732_principal_upper_window_second_reference_diff_factor_nonneg
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) (q : ℕ) (A : ℝ) :
    0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _))
    (Real.rpow_nonneg (Real.log_nonneg hx) _)

/-- LEAF: Reassociation step moving a scalar constant across the common size factor,
valid for every real constant and every real `A`, `ε`, `x` and every modulus `q`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_diff_factor_reassoc
    (K A ε x : ℝ) (q : ℕ) :
    K * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
      K * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  linarith

/-- LEAF: Constant enlargement step: multiplying `C0 ≤ max C0 1` by a nonnegative factor
`F` preserves the inequality, covering zero, negative and large constants. -/
theorem LEAF_f8732_principal_upper_window_second_reference_diff_const_le_max_mul
    (C0 F : ℝ) (hF : 0 ≤ F) :
    C0 * F ≤ max C0 1 * F := by
  exact mul_le_mul_of_nonneg_right (le_max_left C0 1) hF

/-- The second upper-window difference-term estimate, assembled from the wide-window
assembly input, the narrow-to-wide comparison leaf, the factor nonnegativity leaf, the
reassociation identity and the constant-enlargement leaf. -/
theorem LEAF_f8732_principal_upper_window_second_reference_diff_bound_split
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ)
    {D : ℝ → ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
            z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C0, hC0⟩ := route1129_523_assembly hε hε8 v hc hDc A hA
  refine ⟨max C0 1, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hxC0 : C0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hint, hbound⟩ := hC0 x hxC0 q hq hqQ z hzlo hzhi
  have hmono := LEAF_f8732_principal_upper_window_second_reference_diff_narrow_le_wide
    (ε := ε) (v := v) (D := D) x hx1 q z hint
  have hF := LEAF_f8732_principal_upper_window_second_reference_diff_factor_nonneg
    (ε := ε) x hx1 q A
  have hassoc := LEAF_f8732_principal_upper_window_second_reference_diff_factor_reassoc
    C0 A ε x q
  have hmax := LEAF_f8732_principal_upper_window_second_reference_diff_const_le_max_mul
    C0 (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) hF
  calc
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2
      ≤ ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
            z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 := hmono
    _ ≤ C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hbound
    _ = C0 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := hassoc
    _ ≤ max C0 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := hmax
    _ = max C0 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      (LEAF_f8732_principal_upper_window_second_reference_diff_factor_reassoc
        (max C0 1) A ε x q).symm

end LeanLab.BHP1997.DecompF8732
