/-
Split the first-half integral monotonicity leaf into its elementary steps: positivity of the
power factor, the two endpoint orderings, pointwise nonnegativity of the squared norm, the
integrability of the squared norm on the whole upper window, and the abstract monotonicity of
the integral over a subinterval for a nonnegative integrand. The assembly applies the abstract
monotonicity lemma to the concrete integrand. At `x = 1` the power factor is one; at `z = 0`
the filtered windows have zero width and empty sums vanish; all divisions are real divisions.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_first

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Positivity of the power factor `x ^ (11 / 20 + ε)` for `x ≥ 1`, used to compare the
three window endpoints. -/
theorem LEAF_f8732_principal_upper_window_first_interval_mono_pos
    (ε x : ℝ) (hx : 1 ≤ x) :
    0 < x ^ (11 / 20 + ε) := by
  sorry

/-- LEAF: The left endpoint is at most the midpoint of the upper window, dividing both sides
of `3 / 2 ≤ 9 / 4` by the positive power factor. -/
theorem LEAF_f8732_principal_upper_window_first_interval_mono_left_le_mid
    (ε x : ℝ) (hY : 0 < x ^ (11 / 20 + ε)) :
    3 * x ^ (11 / 20 + ε) / 2 ≤ 9 * x ^ (11 / 20 + ε) / 4 := by
  sorry

/-- LEAF: The midpoint of the upper window is at most its right endpoint, dividing both sides
of `9 / 4 ≤ 3` by the positive power factor. -/
theorem LEAF_f8732_principal_upper_window_first_interval_mono_mid_le_right
    (ε x : ℝ) (hY : 0 < x ^ (11 / 20 + ε)) :
    9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by
  sorry

/-- LEAF: The squared norm of the filtered exponential sum minus the window main term is
pointwise nonnegative, so the integrand is nonnegative on the whole upper window. -/
theorem LEAF_f8732_principal_upper_window_first_interval_mono_integrand_nonneg
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (q : ℕ) (z : ℝ) (y : ℝ) :
    0 ≤ ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 := by
  sorry

/-- LEAF: The squared-norm integrand is interval-integrable on the full upper window
`[3 * x ^ (11 / 20 + ε) / 2, 3 * x ^ (11 / 20 + ε)]` for `x ≥ 1` and `z ≥ 0`, from
measurability of the filtered sum and continuity of the window main term on the positive
half-line. -/
theorem LEAF_f8732_principal_upper_window_first_interval_mono_integrable
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    IntervalIntegrable (fun y : ℝ => ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2)
      volume (3 * x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  sorry

/-- LEAF: Abstract subinterval monotonicity for integrals: if `a ≤ b ≤ c`, `f` is pointwise
nonnegative, and `f` is interval-integrable on `[a, c]`, then the integral over `[a, b]` is at
most the integral over `[a, c]`. -/
theorem LEAF_f8732_principal_upper_window_first_interval_mono_integral_mono
    {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ∀ y : ℝ, 0 ≤ f y) (hint : IntervalIntegrable f volume a c) :
    ∫ y in a..b, f y ≤ ∫ y in a..c, f y := by
  sorry

theorem LEAF_f8732_principal_upper_window_first_interval_mono_split
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ∫ y in (3 * x ^ (11 / 20 + ε) / 2)..(9 * x ^ (11 / 20 + ε) / 4),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
      ∫ y in (3 * x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 := by
  have hY := LEAF_f8732_principal_upper_window_first_interval_mono_pos ε x hx
  have hab := LEAF_f8732_principal_upper_window_first_interval_mono_left_le_mid ε x hY
  have hbc := LEAF_f8732_principal_upper_window_first_interval_mono_mid_le_right ε x hY
  have hint := LEAF_f8732_principal_upper_window_first_interval_mono_integrable
    (ε := ε) (D := D) v x hx q z hz
  exact LEAF_f8732_principal_upper_window_first_interval_mono_integral_mono
    (f := fun y : ℝ => ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2)
    (a := 3 * x ^ (11 / 20 + ε) / 2) (b := 9 * x ^ (11 / 20 + ε) / 4)
    (c := 3 * x ^ (11 / 20 + ε))
    hab hbc
    (fun y => LEAF_f8732_principal_upper_window_first_interval_mono_integrand_nonneg
      (ε := ε) (D := D) v x q z y)
    hint

end LeanLab.BHP1997.DecompF8732
