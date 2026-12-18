/-
Split the squared reference integral on the second upper window at its two characteristic
terms, writing `W = (W - z H) + z H`. The integral comparison leaf bounds the squared
integral of `W` by twice the integrals of the difference `W - z H` and of `z H`; the
difference and `H` leaves bound those two integrals separately; and the nonnegativity leaf
records that the common size factor is nonnegative for `x >= 1`. The assembly combines the
three bounds with the constant `2 * |C1| + 2 * |C2| + 2`. At `x = 1` the power factor is
one and the logarithm vanishes, so the common factor is zero; at `z = 0` both terms of the
decomposition remain well defined. All divisions are real divisions.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Integral decomposition step. Splitting
`route1129W = (route1129W - z * route1129H) + z * route1129H` and integrating the
squared-norm triangle inequality over `[9Y/4, 3Y]` bounds the squared `W` integral by
twice the squared difference integral plus twice the squared `z * route1129H` integral. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) +
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := by
  sorry

/-- LEAF: Difference-term estimate on the second upper window. The squared integral of
`route1129W - z * route1129H` over `[9Y/4, 3Y]` is at most the stated size, with the
same shape of constant as the target. -/
theorem LEAF_f8732_principal_upper_window_second_reference_diff_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ)
    {D : ℝ → ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
            z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Reference `H` term estimate on the second upper window. The squared integral of
`z * route1129H` over `[9Y/4, 3Y]` is at most the stated size. -/
theorem LEAF_f8732_principal_upper_window_second_reference_H_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Nonnegativity of the common size factor
`((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)` for `x >= 1`,
so the constants in the two integral bounds can be compared after multiplication. -/
theorem LEAF_f8732_principal_upper_window_second_reference_factor_nonneg
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) (q : ℕ) (A : ℝ) :
    0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The second upper-window reference estimate, assembled from the integral decomposition,
the difference-term estimate, the `H`-term estimate and the nonnegativity of the common
factor. -/
theorem LEAF_f8732_principal_upper_window_second_reference_bound_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ :=
    LEAF_f8732_principal_upper_window_second_reference_diff_bound
      (ε := ε) (D := D) (c := c) hε hε8 v hc hDc A hA
  obtain ⟨C2, hC2⟩ :=
    LEAF_f8732_principal_upper_window_second_reference_H_bound
      h4 h9 hε hε8 v hc hDc hDLip A hA
  refine ⟨2 * |C1| + 2 * |C2| + 2, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hxC1 : C1 ≤ x := by
    linarith [le_abs_self C1, abs_nonneg C1, abs_nonneg C2]
  have hxC2 : C2 ≤ x := by
    linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C2]
  have hx1 : 1 ≤ x := by
    linarith [abs_nonneg C1, abs_nonneg C2]
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ z := by
    refine le_trans (div_nonneg ?_ ?_) hzlo
    · positivity
    · linarith
  have htri :=
    LEAF_f8732_principal_upper_window_second_reference_integral_split
      (ε := ε) v (D := D) x hx1 q z hz0
  have hdiff0 := hC1 x hxC1 q hq hqQ z hzlo hzhi
  have hH0 := hC2 x hxC2 q hq hqQ z hzlo hzhi
  have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    LEAF_f8732_principal_upper_window_second_reference_factor_nonneg
      (ε := ε) x hx1 q A
  have e : ∀ c' : ℝ,
      c' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
        c' * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    fun c' => by ring
  rw [e] at hdiff0 hH0 ⊢
  have hdiff_abs :
      ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        |C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    hdiff0.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) hR)
  have hH_abs :
      ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        |C2| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    hH0.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) hR)
  calc
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2
      ≤ 2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
            z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) +
        2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := htri
    _ ≤ 2 * (|C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))) +
        2 * (|C2| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hdiff_abs (by norm_num))
        (mul_le_mul_of_nonneg_left hH_abs (by norm_num))
    _ = (2 * |C1| + 2 * |C2|) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      ring
    _ ≤ (2 * |C1| + 2 * |C2| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hR
    _ = (2 * |C1| + 2 * |C2| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      ring

end LeanLab.BHP1997.DecompF8732
