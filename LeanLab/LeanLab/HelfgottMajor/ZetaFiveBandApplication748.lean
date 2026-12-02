import LeanLab.HelfgottMajor.ZetaFiveBand748

/-! The first zeta zero in the open strip. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Real Set

/-- The five term approximation excludes every zero on the rectangle
with real part from one half to one and heights ten to fourteen. -/
theorem zeta_right_ten_fourteen_nonzero (s : ℂ) (hr : 1/2 ≤ s.re) (hr' : s.re ≤ 1)
    (hl : 10 ≤ s.im) (hu : s.im ≤ 14) : riemannZeta s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hl
  have hs1 : s ≠ 1 := by intro h; norm_num [h] at hl
  apply ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt (N := 5) (by decide) s (by linarith) hs1
  have hnorm (k : ℕ) (hk : k ≤ 3) : ‖s+k‖ ≤ 14.6 := by
    have hkr : (k:ℝ) ∈ Icc 0 3 := ⟨Nat.cast_nonneg _,by exact_mod_cast hk⟩
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤14.6)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [add_re,add_im,natCast_re,natCast_im,add_zero]
    nlinarith [mul_nonneg (show 0≤4-(s.re+k) by linarith [hkr.2])
      (show 0≤4+(s.re+k) by linarith [hkr.1]),mul_nonneg (sub_nonneg.mpr hu) (show 0≤14+s.im by linarith)]
  have h0 : ‖s‖ ≤ 14.6 := by simpa using hnorm 0 (by decide)
  have h1 : ‖s+1‖ ≤ 14.6 := by simpa using hnorm 1 (by decide)
  have h2 : ‖s+2‖ ≤ 14.6 := by simpa using hnorm 2 (by decide)
  have h3 : ‖s+3‖ ≤ 14.6 := by simpa using hnorm 3 (by decide)
  have hrpow : (5:ℝ)^(-s.re-3) ≤ 0.0036 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤5)
      (show -s.re-3 ≤ -(1/2:ℝ)-3 by linarith)).trans ?_
    rw [Real.rpow_sub (by norm_num),Real.rpow_neg (by norm_num),←Real.sqrt_eq_rpow]
    norm_num
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hh : (Real.sqrt 5)⁻¹ ≤ 0.45 := by
      apply (inv_le_comm₀ hpos (by norm_num)).2
      nlinarith
    linarith
  have hrem : ‖s‖ * ‖s+1‖ * ‖s+2‖ * ‖s+3‖ * (5:ℝ)^(-s.re-3)/(720*(s.re+3)) < 0.065 := by
    have hN : ‖s‖ * ‖s+1‖ * ‖s+2‖ * ‖s+3‖ * (5:ℝ)^(-s.re-3) ≤
        14.6*14.6*14.6*14.6*0.0036 := by gcongr
    apply (div_lt_iff₀ (by linarith)).mpr
    linarith only [hN,hr]
  let F := 5/(s-1)+1/2+s/60-s*(s+1)*(s+2)/90000
  let M := 1+(2:ℂ)^(-s)+(3:ℂ)^(-s)+(4:ℂ)^(-s)+(5:ℂ)^(-s)*F
  have hm : 0.065 ≤ ‖M‖ := by
    have h := zeta_five_rectangle_projection s hr hr' hl hu
    change 0.097 ≤ M.re-M.im at h
    have hsq : ‖M‖^2=M.re^2+M.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    by_contra! hh
    nlinarith [sq_nonneg (M.re+M.im),mul_nonneg (sub_nonneg.mpr h) (show 0≤M.re-M.im+0.097 by linarith),norm_nonneg M]
  refine hrem.trans_le (hm.trans_eq ?_)
  congr 1
  have hs : (∑ n ∈ Finset.range (5+1), 1/(n:ℂ)^s) =
      1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, Complex.zero_cpow hs0, Complex.one_cpow, Complex.cpow_neg, one_div,
      zero_add, inv_zero, inv_one]
  rw [hs]
  norm_num only [Nat.cast_ofNat]
  rw [show (5:ℂ)^(1-s) = 5*(5:ℂ)^(-s) by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one],
    Complex.cpow_sub _ 1 (by norm_num : (5:ℂ) ≠ 0), Complex.cpow_one,
    Complex.cpow_sub _ 3 (by norm_num : (5:ℂ) ≠ 0), Complex.cpow_ofNat]
  dsimp only [M,F]
  ring


end LeanLab.HelfgottMajor
