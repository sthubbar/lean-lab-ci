import LeanLab.ChirreHagen2025.SchoenfeldFinite
import LeanLab.ChirreHagen2025.SchoenfeldUpper
import LeanLab.BS2022GRH.SchoenfeldThetaBounds887

/-!
P0075 page 3 boundary estimate after equation 2.1.
Schoenfeld 1976 pages 337 to 339 Theorem 10 equation 6.2 and its proof.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp358b
open MeasureTheory ArithmeticFunction Filter Topology

/-- Schoenfeld 1976 page 339, proof of Theorem 10 equation 6.2.
The finite check treats ordinates below 1400. CONDITIONAL on the cited
Büthe theta estimates in the continuation from 1400. -/
theorem schoenfeld_psi_small (y : ℝ) (hy : 73.2 < y) (hytop : y < Real.exp 16) :
    |Chebyshev.psi y - y| ≤ Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) := by
  by_cases hsmall : y < 1400
  · exact SchoenfeldFinite.schoenfeld_psi_through_1400 y hy hsmall
  have hy1400 : 1400 ≤ y := le_of_not_gt hsmall
  have hy0 : 0 < y := by linarith
  have hy8 : y ≤ (10 : ℝ) ^ 8 := by
    have h16 : Real.exp 16 ≤ (10 : ℝ) ^ 8 := by
      rw [show (16 : ℝ) = ↑(16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 16).trans (by norm_num)
    exact hytop.le.trans h16
  have hRoot1 : 1 ≤ Real.sqrt y := by
    apply (Real.le_sqrt (by norm_num) hy0.le).2
    norm_num
    linarith
  have hRoot19 : Real.sqrt y ≤ (1e19 : ℝ) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · norm_num at hy8 ⊢
      linarith
  have hθroot := LeanLab.BS2022GRH.ThetaInputs224.theta_buthe_1e19
    (Real.sqrt y) hRoot1 hRoot19
  have hθ := LeanLab.BS2022GRH.SchoenfeldThetaBounds887.thm18_of_buthe
    LeanLab.BS2022GRH.ThetaLeavesS63.buthe2018_display16
    LeanLab.BS2022GRH.ThetaInputs224.theta_buthe_1e19 y hy0 hy8
  have hgap := SchoenfeldFinite.psi_sub_theta_before_exp16 y hy1400 hytop
    (by linarith [Real.sqrt_nonneg (Real.sqrt y)])
  have hlog : 7.2 ≤ Real.log y := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1400) hy1400
    have hq := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 175 / 128)
    rw [show (1400 : ℝ) = 2 ^ 10 * (175 / 128) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
    norm_num at h hq
    linarith [Real.log_two_gt_d9]
  have hcoeff : (2.05282 : ℝ) ≤ Real.log y ^ 2 / (8 * Real.pi) := by
    apply (le_div_iff₀ (by positivity)).2
    have hlog2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7.2) hlog 2
    linarith [Real.pi_lt_d4]
  have hscale := mul_le_mul_of_nonneg_left hcoeff (Real.sqrt_nonneg y)
  rw [← mul_div_assoc] at hscale
  rw [abs_le]
  constructor
  · nlinarith [hθ.1, Chebyshev.theta_le_psi y]
  · nlinarith [hθ.2, hgap, Real.sqrt_nonneg y]

/-- Schoenfeld 1976 pages 337 to 339, proof of Theorem 10 equation 6.2.
CONDITIONAL on the cited estimates in display 6.11. -/
theorem schoenfeld_psi_large (hRH : RiemannHypothesis) (y : ℝ)
    (hy : Real.exp 16 ≤ y) :
    |Chebyshev.psi y - y| ≤ Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) := by
  exact SchoenfeldUpper.psi_error_of_exp16 hRH y hy

/-- Schoenfeld 1976 page 337 Theorem 10 equation 6.2.
CONDITIONAL ON its separate finite and analytic range leaves. -/
theorem schoenfeld_psi (hRH : RiemannHypothesis) (y : ℝ) (hy : 73.2 < y) :
    |Chebyshev.psi y - y| ≤ Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) := by
  by_cases hlarge : Real.exp 16 ≤ y
  · exact schoenfeld_psi_large hRH y hlarge
  · exact schoenfeld_psi_small y hy (lt_of_not_ge hlarge)

/-- LEAF. P0075 page 3 equation 2.1, meaning of psi at N minus.
This finite step identity has no RH or analytic estimate. -/
theorem psi_left_limit (N : ℕ) (hN : 0 < N) :
    Tendsto Chebyshev.psi (𝓝[<] (N : ℝ))
      (𝓝 (∑ n ∈ Finset.Icc 1 (N - 1), vonMangoldt n)) := by
  have hlow : (N : ℝ) - 1 < (N : ℝ) := by linarith
  have heq : ∀ᶠ y in 𝓝[<] (N : ℝ),
      Chebyshev.psi y = ∑ n ∈ Finset.Icc 1 (N - 1), vonMangoldt n := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlow),
      self_mem_nhdsWithin] with y hylo hyhi
    simp only [Set.mem_Ioi, Set.mem_Iio] at hylo hyhi
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    have hy0 : 0 ≤ y := by
      have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hfloor : ⌊y⌋₊ = N - 1 := by
      apply (Nat.floor_eq_iff hy0).2
      constructor
      · rw [hcast]
        exact hylo.le
      · rw [hcast]
        simpa using hyhi
    rw [Chebyshev.psi_eq_sum_Icc, hfloor]
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Icc] at *
      omega
    · intro n hn hn'
      have hn0 : n = 0 := by
        simp only [Finset.mem_Icc] at *
        omega
      subst n
      simp
  exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm heq)

/-- P0075 page 3 boundary estimate, before division by the complex power.
CONDITIONAL ON Schoenfeld's psi estimate. The left limit includes prime powers. -/
theorem psi_left_error (hRH : RiemannHypothesis) (N : ℕ) (hN : 74 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 (N - 1), vonMangoldt n) - (N : ℝ)| ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 / (8 * Real.pi) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN73 : (73.2 : ℝ) < N := by
    have h : (74 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hl := ((psi_left_limit N (by omega)).sub nhdsWithin_le_nhds).abs
  have hr : Tendsto (fun y : ℝ => Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi))
      (𝓝[<] (N : ℝ))
      (𝓝 (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 / (8 * Real.pi))) := by
    have hc : ContinuousAt (fun y : ℝ => Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi))
        (N : ℝ) := by fun_prop
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hN73)] with y hy
  exact schoenfeld_psi hRH y hy

/-- P0075 page 3. Exact target statement from Decomp272c.
CONDITIONAL ON Schoenfeld's psi estimate and the finite left limit. -/
theorem psi_boundary_bound (hRH : RiemannHypothesis) (σ t : ℝ)
    (hσ : 1 < σ) (hσtop : σ < 2) (ht : 100 ≤ |t|) (N : ℕ) (hN : 74 ≤ N) :
    ‖(((∑ n ∈ Finset.Icc 1 (N - 1), vonMangoldt n) - (N : ℝ) : ℝ) : ℂ) /
      (N : ℂ) ^ ((σ : ℂ) + t * Complex.I)‖ ≤
        Real.log (N : ℝ) ^ 2 / (8 * Real.pi * Real.sqrt (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have herr := psi_left_error hRH N hN
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hN0]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hexp : (N : ℝ) ≤ (N : ℝ) ^ σ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 hσ.le
  calc
    _ ≤ (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 / (8 * Real.pi)) /
        (N : ℝ) ^ σ := div_le_div_of_nonneg_right herr (by positivity)
    _ ≤ (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 / (8 * Real.pi)) / (N : ℝ) := by
      exact div_le_div_of_nonneg_left (by positivity) hN0 hexp
    _ = _ := by
      have hs : Real.sqrt (N : ℝ) ≠ 0 := by positivity
      field_simp
      nlinarith [Real.sq_sqrt hN0.le]

end LeanLab.ChirreHagen2025.Decomp358b
