import LeanLab.BHP1997.DQ517StrongPNTInput
import LeanLab.Cai2002.Split118SieveTwoHuxleyPNTPi

/-!
P0069 pages 24 and 42. Error scales of the principal reference interval.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.BHP1997.T131ReferenceError1208
open Filter Real Set
open scoped Topology

/-- P0069 page 42. The strong prime number theorem provides a relative
Chebyshev theta error of the square of the reference width fraction throughout
the range of prime factors. -/
theorem eventually_theta_power_band :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ t ∈ Set.Icc (x ^ (1 / 10 : ℝ)) x,
        |Chebyshev.theta t - t| ≤ K * t * Real.exp (-6 * Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨c, hc, K, hK⟩ := LeanLab.PNTPort.psi_explicit_strong
  let C := max K 0 + 8 * Real.exp (c ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have htheta := LeanLab.Cai2002.leaf118_theta_bound c K hc hK
  have hdec := DQ517StrongPNTInput.eventually_exp_sqrt_log_le
    (c := c / 4) (by positivity) 6
  refine ⟨C, hC, ?_⟩
  filter_upwards [hdec, eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop 2]
    with x hdec hx hpow
  intro t ht
  have ht2 : 2 ≤ t := hpow.trans ht.1
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) ht.1
  rw [Real.log_rpow hx0] at hlog
  have hs := Real.sqrt_le_sqrt (show Real.log x / 16 ≤ Real.log t by linarith)
  rw [Real.sqrt_div hL, show Real.sqrt 16 = 4 by norm_num] at hs
  have he : Real.exp (-c * Real.sqrt (Real.log t)) ≤
      Real.exp (-(c / 4) * Real.sqrt (Real.log x)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hs hc.le
    linarith only [hh]
  calc
    _ ≤ C * (t * Real.exp (-c * Real.sqrt (Real.log t))) := htheta t ht2
    _ = C * t * Real.exp (-c * Real.sqrt (Real.log t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans hdec) (by positivity [show 0 < t by linarith])

/-- P0069 page 24, reference interval scale. Its relative width tends to zero
faster than any fixed inverse power of the logarithm. -/
theorem eventually_reference_fraction_le_log_rpow (A : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.log x ^ (-A) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * A) 3 (by norm_num)).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp Real.tendsto_log_atTop)
  have he := ht.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hL := Real.log_pos hx1
  change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * A) *
    Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
  rw [← Real.rpow_mul hL.le, show (1 / 3 : ℝ) * (3 * A) = A by ring] at hx
  rw [Real.rpow_neg hL.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
  simpa only [mul_comm] using hx

/-- P0069 page 42. The size of a single atom in the prime measure is eventually
dominated by the square of the relative reference width. -/
theorem eventually_atom_le_reference_square :
    ∀ᶠ x : ℝ in atTop,
      (x ^ (1 / 10 : ℝ))⁻¹ ≤ Real.exp (-6 * Real.log x ^ (1 / 3 : ℝ)) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop (60 : ℝ), eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hL := Real.log_pos hx1
  have heq : Real.log x ^ (2 / 3 : ℝ) * Real.log x ^ (1 / 3 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hL]
    norm_num
  have hm := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hL.le (1 / 3 : ℝ))
  change 60 * Real.log x ^ (1 / 3 : ℝ) ≤
    Real.log x ^ (2 / 3 : ℝ) * Real.log x ^ (1 / 3 : ℝ) at hm
  rw [heq] at hm
  rw [← Real.rpow_neg (by linarith : 0 ≤ x), Real.rpow_def_of_pos (by linarith : 0 < x)]
  exact Real.exp_le_exp.mpr (by linarith only [hm])

/-- P0069 pages 24 and 42. Passing from a relative window to a logarithmic
window costs at most twice its width fraction for fractions at most one half. -/
theorem neg_log_one_sub_le_two_mul {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    -Real.log (1 - δ) ≤ 2 * δ := by
  have h1 : 0 < 1 - δ := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  calc
    _ ≤ (1 - δ)⁻¹ - 1 := h
    _ = δ / (1 - δ) := by field_simp; ring
    _ ≤ 2 * δ := (div_le_iff₀ h1).mpr (by nlinarith [mul_nonneg hδ (show 0 ≤ 1 - 2 * δ by linarith)])

end LeanLab.BHP1997.T131ReferenceError1208
