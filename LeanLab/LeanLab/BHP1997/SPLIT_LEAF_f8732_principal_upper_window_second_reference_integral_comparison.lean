import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_H_bound

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF The lower-endpoint positivity step for the second upper window: the real power is
positive when `1 ≤ x`, and multiplication and real division by positive constants preserve
positivity. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_window_lower_pos
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) :
    0 < 9 * x ^ (11 / 20 + ε) / 4 := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < x ^ (11 / 20 + ε) := by
    -- A positive real number to any real power is positive (11 / 20 : ℝ = 11/20 here).
    exact Real.rpow_pos_of_pos h₁
  have h₃ : 0 < 9 * x ^ (11 / 20 + ε) := by
    exact mul_pos (by norm_num) h₂
  have h₄ : 0 < 9 * x ^ (11 / 20 + ε) / 4 := by
    exact div_pos h₃ (by norm_num)
  exact h₄

/-- LEAF The endpoint-order step for the second upper window: since `9 / 4 ≤ 3`, the same
nonnegative real power gives a lower endpoint no larger than the upper endpoint. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_window_endpoint_le
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) :
    9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < x ^ (11 / 20 + ε) := by
    exact Real.rpow_pos_of_pos h₁
  have h₃ : (9 : ℝ) / 4 ≤ 3 := by norm_num
  have h₄ : 0 ≤ x ^ (11 / 20 + ε) := le_of_lt h₂
  calc
    9 * x ^ (11 / 20 + ε) / 4 = (9 : ℝ) / 4 * x ^ (11 / 20 + ε) := by ring
    _ ≤ 3 * x ^ (11 / 20 + ε) := by
      exact mul_le_mul_of_nonneg_right h₃ h₄

/-- LEAF The pointwise squared-norm estimate: for complex `A` and `B`, write
`B = A - (A - B)` and combine the triangle inequality with `(u + v)² ≤ 2u² + 2v²`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_pointwise_sq_le
    (A B : ℂ) :
    ‖B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖A - B‖ ^ 2 := by
  have h₁ : ‖B‖ ≤ ‖A‖ + ‖(A - B : ℂ)‖ := by
    calc
      ‖B‖ = ‖A - (A - B : ℂ)‖ := by ring_nf
      _ ≤ ‖A‖ + ‖A - B‖ := norm_sub_le A (A - B)
  have h₂ : ‖B‖ ^ 2 ≤ (‖A‖ + ‖(A - B : ℂ)‖) ^ 2 := by
    have h₃ : 0 ≤ ‖A‖ + ‖(A - B : ℂ)‖ := by positivity
    exact pow_le_pow_of_le_left h₃ h₁
  calc
    ‖B‖ ^ 2 ≤ (‖A‖ + ‖(A - B : ℂ)‖) ^ 2 := h₂
    _ ≤ 2 * ‖A‖ ^ 2 + 2 * ‖(A - B : ℂ)‖ ^ 2 := by
      -- (u + v)² ≤ 2u² + 2v², since 0 ≤ (u - v)²
      nlinarith [sq_nonneg (‖A‖ - ‖(A - B : ℂ)‖)]

/-- LEAF The interval-integration estimate: on an ordered interval, a pointwise inequality
between two interval-integrable real functions remains valid after integration. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hfg : ∀ y ∈ Set.Icc a b, f y ≤ g y) :
    (∫ y in a..b, f y) ≤ ∫ y in a..b, g y := by
  have h₁ : ∀ y ∈ Set.Ioc a b, f y ≤ g y := by
    intro y hy
    have h₂ : y ∈ Set.Icc a b := by
      exact ⟨by linarith [hy.1], hy.2⟩
    exact hfg y h₂
  exact intervalIntegral_mono hab h₁ hf hg

/-- LEAF The integral-linearity identity: integration commutes with addition and with the two
real multiplications by `2`, without any sign or ordering assumption on the endpoints. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_two_mul_add
    {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ y in a..b, (2 * f y + 2 * g y)) =
      2 * (∫ y in a..b, f y) + 2 * (∫ y in a..b, g y) := by
  have h₁ : IntervalIntegrable (fun y : ℝ => (2 : ℝ) * f y) volume a b := by
    -- Multiplication by a positive constant preserves interval integrability.
    apply IntervalIntegrable.mul (continuousOn_const (2 : ℝ)).intervalIntegrable hf
  have h₂ : IntervalIntegrable (fun y : ℝ => (2 : ℝ) * g y) volume a b := by
    apply IntervalIntegrable.mul (continuousOn_const (2 : ℝ)).intervalIntegrable hg
  calc
    (∫ y in a..b, (2 * f y + 2 * g y)) =
        ∫ y in a..b, 2 * f y + ∫ y in a..b, 2 * g y := by
      rw [intervalIntegral_add h₁ h₂]
    _ = 2 * (∫ y in a..b, f y) + 2 * (∫ y in a..b, g y) := by
      rw [intervalIntegral_const_mul, intervalIntegral_const_mul]
      <;> ring_nf

/-- The second-window reference integral comparison, assembled from endpoint control, the
pointwise squared-norm estimate, monotonicity of the interval integral and its linearity. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_split
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x) (q : ℕ) (z : ℝ) (hz : 0 ≤ z) : ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)), ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤ 2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)), ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2) + 2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)), ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z - z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := by
  set a : ℝ := 9 * x ^ (11 / 20 + ε) / 4
  set b : ℝ := 3 * x ^ (11 / 20 + ε)
  have ha0 : 0 < a :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_window_lower_pos
      (ε := ε) x hx
  have hab : a ≤ b :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_window_endpoint_le
      (ε := ε) x hx
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    exact lt_of_lt_of_le ha0 hy.1
  obtain ⟨hWc, hHc⟩ := route1129_523_continuity ε
    (upperNormCoeff ε (fun x m => v / D x m)) x q hz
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
      ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 +
        2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 := by
    intro y
    exact LEAF_f8732_principal_upper_window_second_reference_integral_comparison_pointwise_sq_le
      (route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z)
      (z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y)
  have hintg : IntervalIntegrable (fun y : ℝ =>
      2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 +
      2 * ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
        z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2)
      volume a b := (hintW.const_mul 2).add (hintD.const_mul 2)
  have hmono :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_mono_on
      hab hintH hintg (fun y _ => hpt y)
  have hsplit :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_two_mul_add
      hintW hintD
  exact hmono.trans_eq hsplit

end LeanLab.BHP1997.DecompF8732
