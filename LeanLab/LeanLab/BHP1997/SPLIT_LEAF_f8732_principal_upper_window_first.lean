/-
Split the first upper-window half from the full upper-window estimate. One leaf restricts a
nonnegative integral to the subinterval and the other relaxes the multiplicative constant.
At `x = 1` the logarithm is zero; zero, one, and negative constants still satisfy `C₀ ≤ max C₀ 1`.
At `z = 0` the windows have zero width, and empty filters give zero sums. The interval leaf only
needs `0 ≤ z`, so those cases are not excluded. All divisions here are real divisions.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF: Restrict the nonnegative squared-error integral on the whole upper window to its
first half, using positivity of the integrand and the ordering of the three endpoints. -/
theorem LEAF_f8732_principal_upper_window_first_interval_mono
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
  sorry

/-- LEAF: Relax the full-window constant to its maximum with one; at `x ≥ 1` the squared,
power, and negative-logarithm factors multiplying that constant are all nonnegative. -/
theorem LEAF_f8732_principal_upper_window_first_constant_relax
    (C₀ A ε x : ℝ) (hx : 1 ≤ x) (q : ℕ) :
    C₀ * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max C₀ 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

theorem LEAF_f8732_principal_upper_window_first_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (3 * x ^ (11 / 20 + ε) / 2)..(9 * x ^ (11 / 20 + ε) / 4),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
            route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C₀, hC₀⟩ :=
    LEAF_f8732_principal_upper_window h4 h9 hε hε8 v hc hDc hDLip A hA
  refine ⟨max C₀ 1, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right C₀ 1) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hz0 : 0 ≤ z := le_trans (by positivity) hzlo
  calc
    _ ≤ ∫ y in (3 * x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 :=
      LEAF_f8732_principal_upper_window_first_interval_mono (D := D) v x hx1 q z hz0
    _ ≤ C₀ * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      hC₀ x (le_trans (le_max_left C₀ 1) hx) q hq hqQ z hzlo hzhi
    _ ≤ max C₀ 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      LEAF_f8732_principal_upper_window_first_constant_relax C₀ A ε x hx1 q

end LeanLab.BHP1997.DecompF8732
