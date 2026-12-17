/-
P0069 page 24, display 4.1. A height comparison for the upper sieve construction.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312aSupplyAdd
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131MeanValue861

open Classical Complex Decomp132 Decomp312c DecompC165b MinorantDefs1208 Task308

/-- Increasing epsilon lowers the upper height in display 4.1. -/
theorem meanValue41_mono_epsilon {ε₀ ε : ℝ} {a : ℝ → ℕ → ℝ}
    (hε : ε₀ ≤ ε) (h : MeanValue41 ε₀ a) : MeanValue41 ε a := by
  intro A hA
  obtain ⟨C, X, hC⟩ := h A hA
  refine ⟨C, max X 1, fun x hx q hq hqA χ σ hσ => ?_⟩
  have hx1 := (le_max_right X 1).trans hx
  have hX := (le_max_left X 1).trans hx
  let lowerHeight := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let height := x ^ (0.45 - 2 * ε / 3)
  let originalHeight := x ^ (0.45 - 2 * ε₀ / 3)
  let f (t : ℝ) := ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
    (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖
  have hheight : height ≤ originalHeight :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hcontinuous : Continuous f := Decomp312aSupplyAdd.integrand_continuous a x σ χ
  have htail : 0 ≤ ∫ t in height..originalHeight, f t :=
    intervalIntegral.integral_nonneg_of_forall hheight (fun _ => norm_nonneg _)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hcontinuous.intervalIntegrable lowerHeight height)
    (hcontinuous.intervalIntegrable height originalHeight)
  have hintegral : (∫ t in lowerHeight..height, f t) ≤
      ∫ t in lowerHeight..originalHeight, f t := by
    linarith
  exact hintegral.trans (hC x hX q hq hqA χ σ hσ)

/-- On the support of the upper taper, the prime indicator plus the page 41
rough excess is the top roughness indicator of display 4.24. -/
theorem tapered_prime_excess_eq_tapered_rho {x : ℝ} (hx : 4 ≤ x) (k : ℕ) :
    let φ : ContDiffBump (9 / 8 : ℝ) := ⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩
    φ ((k : ℝ) / x) * section4SiftedFamily
        (fun y n => primeWeight n + (if n = 0 then 0 else (1 - primeWeight n) * lowerRho y n)) x k =
      φ ((k : ℝ) / x) * section4SiftedFamily lowerRho x k := by
  let φ : ContDiffBump (9 / 8 : ℝ) := ⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩
  change φ ((k : ℝ) / x) * _ = φ ((k : ℝ) / x) * _
  by_cases hφ : φ ((k : ℝ) / x) = 0
  · simp [hφ]
  have hx0 : 0 < x := by linarith
  have hball : (k : ℝ) / x ∈ Metric.ball (9 / 8 : ℝ) φ.rOut := by
    rw [← φ.support_eq]
    exact hφ
  have hdist := Metric.mem_ball.mp hball
  have hdist' : |(k : ℝ) / x - 9 / 8| < 1 / 2 := by
    simpa only [Real.dist_eq] using hdist
  have hlo : 5 / 8 * x < (k : ℝ) :=
    (lt_div_iff₀ hx0).mp (by linarith [(abs_lt.mp hdist').1])
  have hk : k ≠ 0 := by
    intro hk
    simp only [hk, Nat.cast_zero] at hlo
    linarith
  by_cases hp : k.Prime
  · have hs : Real.sqrt x ≤ x / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx)]⟩
    have hsk : Real.sqrt x < (k : ℝ) := by linarith
    have hcut : topCut x ≤ k :=
      Nat.succ_le_of_lt ((Nat.floor_lt (Real.sqrt_nonneg x)).mpr hsk)
    have hrho : lowerRho x k = 1 := by
      unfold lowerRho roughIndicator
      rw [hp.minFac_eq]
      simp [hcut]
    simp [section4SiftedFamily, primeWeight, hp, hrho]
  · simp [section4SiftedFamily, primeWeight, hp, hk]

end LeanLab.BHP1997.T131MeanValue861
