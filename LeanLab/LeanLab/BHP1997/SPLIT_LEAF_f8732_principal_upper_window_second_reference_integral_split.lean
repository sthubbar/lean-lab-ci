/-
Split the squared reference integral on the second upper window into elementary pieces. The
window endpoint leaves record positivity and ordering of the integration limits; the
continuity leaf supplies continuity of the two characteristic functions on the positive
half-line; the pointwise leaf is the squared complex-norm decomposition at each height; and
the assembly integrates the pointwise bound and splits the resulting integral.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_bound

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Positivity of the lower endpoint of the second upper window, namely
`9 * x ^ (11 / 20 + ε) / 4 > 0` for `x >= 1`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_window_lower_pos
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) :
    0 < 9 * x ^ (11 / 20 + ε) / 4 := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos h₁ _
  positivity

/-- LEAF: Ordering of the two window endpoints,
`9 * x ^ (11 / 20 + ε) / 4 <= 3 * x ^ (11 / 20 + ε)` for `x >= 1`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_window_endpoint_le
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) :
    9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by
  have h₁ : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have h₂ : (9 : ℝ) / 4 ≤ 3 := by norm_num
  calc
    9 * x ^ (11 / 20 + ε) / 4 = (9 / 4 : ℝ) * x ^ (11 / 20 + ε) := by ring
    _ ≤ 3 * x ^ (11 / 20 + ε) := by
      exact mul_le_mul_of_nonneg_left h₂ (le_of_lt h₁)

/-- LEAF: Continuity of the two characteristic coefficient functions on the positive
half-line, so their squared norms and linear combinations are interval integrable over the
second upper window. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_route_continuity
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ContinuousOn (fun y : ℝ =>
        route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z)
      (Set.Ioi (0 : ℝ)) ∧
      ContinuousOn (fun y : ℝ =>
        route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y)
      (Set.Ioi (0 : ℝ)) := by
  exact route1129_523_continuity ε (upperNormCoeff ε (fun x m => v / D x m)) x q z hz

/-- LEAF: Pointwise squared-norm decomposition in the complex plane,
`‖A‖ ^ 2 <= 2 * ‖A - B‖ ^ 2 + 2 * ‖B‖ ^ 2` for all complex `A` and `B`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_pointwise_sq_le
    (A B : ℂ) :
    ‖A‖ ^ 2 ≤ 2 * ‖A - B‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  have h₁ : ‖A‖ ≤ ‖A - B‖ + ‖B‖ := by
    calc
      ‖A‖ = ‖(A - B) + B‖ := by ring
      _ ≤ ‖A - B‖ + ‖B‖ := norm_add (A - B) B
  have h₂ : ‖A‖ ^ 2 ≤ (‖A - B‖ + ‖B‖) ^ 2 := by
    gcongr
  have h₃ : (‖A - B‖ + ‖B‖) ^ 2 ≤ 2 * ‖A - B‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
    nlinarith [sq_nonneg (‖A - B‖ - ‖B‖)]
  calc
    ‖A‖ ^ 2 ≤ (‖A - B‖ + ‖B‖) ^ 2 := h₂
    _ ≤ 2 * ‖A - B‖ ^ 2 + 2 * ‖B‖ ^ 2 := h₃

/-- The second upper-window squared reference integral is bounded by twice the squared
difference integral plus twice the squared reference-term integral, assembled from endpoint
positivity and ordering, continuity on the positive half-line, and the pointwise
squared-norm decomposition. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_split_split
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) +
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := by
  set a : ℝ := 9 * x ^ (11 / 20 + ε) / 4
  set b : ℝ := 3 * x ^ (11 / 20 + ε)
  have ha0 : 0 < a :=
    LEAF_f8732_principal_upper_window_second_reference_integral_split_window_lower_pos
      (ε := ε) x hx
  have hab : a ≤ b :=
    LEAF_f8732_principal_upper_window_second_reference_integral_split_window_endpoint_le
      (ε := ε) x hx
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact lt_of_lt_of_le ha0 hy.1
  obtain ⟨hWc, hHc⟩ :=
    LEAF_f8732_principal_upper_window_second_reference_integral_split_route_continuity
      (ε := ε) v (D := D) x q z hz
  have hWcont : ContinuousOn (fun y : ℝ => route1129W ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y z) (Set.uIcc a b) :=
    hWc.mono hsub
  have hHcont : ContinuousOn (fun y : ℝ => route1129H ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y) (Set.uIcc a b) :=
    hHc.mono hsub
  have hintW : IntervalIntegrable (fun y : ℝ => ‖route1129W ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) volume a b :=
    ((hWcont.norm).pow 2).intervalIntegrable
  have hintD : IntervalIntegrable (fun y : ℝ => ‖route1129W ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
        z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2)
      volume a b :=
    (((hWcont.sub (continuousOn_const.mul hHcont)).norm).pow 2).intervalIntegrable
  have hintH : IntervalIntegrable (fun y : ℝ => ‖z * route1129H ε
      (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) volume a b :=
    (((continuousOn_const.mul hHcont).norm).pow 2).intervalIntegrable
  have hpt : ∀ y : ℝ,
      ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
        2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 +
        2 * ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 := by
    intro y
    exact LEAF_f8732_principal_upper_window_second_reference_integral_split_pointwise_sq_le
      (route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z)
      (z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y)
  have hintg : IntervalIntegrable (fun y : ℝ =>
      2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
        z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 +
      2 * ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2)
      volume a b := (hintD.const_mul 2).add (hintH.const_mul 2)
  have hmono := intervalIntegral.integral_mono_on hab hintW hintg
    (fun y _ => hpt y)
  have hsplit : ∫ y in a..b,
      (2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 +
        2 * ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) =
      2 * (∫ y in a..b,
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) +
      2 * (∫ y in a..b,
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := by
    rw [intervalIntegral.integral_add (hintD.const_mul 2) (hintH.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact hmono.trans_eq hsplit

end LeanLab.BHP1997.DecompF8732
