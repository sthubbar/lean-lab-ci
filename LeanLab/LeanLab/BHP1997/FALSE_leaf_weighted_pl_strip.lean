import LeanLab.BHP1997.SPLIT_leaf_strip_convexity_interpolation

/-!
Refutation of `leaf_weighted_pl_strip`: with `F z = 100 z / (100 + z)`, `a = 0`,
`b = 100`, `α = 1`, `A = 1`, `B = 100`, all hypotheses hold, but at `σ = 50`, `τ = 1/4`
the asserted bound is at most `25` while `‖F (50 + i/4)‖ > 25`.
-/

namespace LeanLab.BHP1997.DecompC165a.Contour230

open Classical Complex MeasureTheory Set Filter
open scoped Topology

private lemma F100_analytic_w8n4 :
    AnalyticOnNhd ℂ (fun z : ℂ => (100 : ℂ) * z / (100 + z))
      {s : ℂ | (0 : ℝ) ≤ s.re ∧ s.re ≤ 100} := by
  intro s hs
  have hden : (100 : ℂ) + s ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith [hs.1]
  exact (analyticAt_const (v := (100 : ℂ)).mul analyticAt_id).div
    (analyticAt_const.add analyticAt_id) hden

private lemma F100_den_ne_zero_w8n4 (s : ℂ) (hs : 0 ≤ s.re) :
    (100 : ℂ) + s ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
  linarith

private lemma F100_norm_le_w8n4 (s : ℂ) (hs : 0 ≤ s.re) :
    ‖(100 : ℂ) * s / (100 + s)‖ ≤ ‖s‖ := by
  have hden := F100_den_ne_zero_w8n4 s hs
  have hdenpos : 0 < ‖(100 : ℂ) + s‖ := norm_pos_iff.mpr hden
  have h100 : ‖(100 : ℂ)‖ = 100 := by norm_num
  rw [norm_div, norm_mul, h100]
  rw [div_le_iff₀ hdenpos]
  have hge : (100 : ℝ) ≤ ‖(100 : ℂ) + s‖ := by
    have hre : ((100 : ℂ) + s).re = 100 + s.re := by simp
    have habs : |((100 : ℂ) + s).re| = 100 + s.re := by
      rw [hre, abs_of_nonneg (by linarith [hs])]
    calc (100 : ℝ) ≤ 100 + s.re := by linarith [hs]
      _ = |((100 : ℂ) + s).re| := by rw [habs]
      _ ≤ ‖(100 : ℂ) + s‖ := Complex.abs_re_le_norm _
  have hsn : 0 ≤ ‖s‖ := norm_nonneg s
  nlinarith

private lemma F100_growth_bound_w8n4 (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 100) :
    ‖(100 : ℂ) * s / (100 + s)‖ ≤ 100 * (|s.im| + 1) := by
  have h1 := F100_norm_le_w8n4 s hs0
  have h2 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
  have h3 : |s.re| = s.re := abs_of_nonneg hs0
  have h4 : |s.im| + 1 = |s.im| + 1 := rfl
  have h5 : 0 ≤ |s.im| := abs_nonneg s.im
  nlinarith [h1, h2, h3, h5]

private lemma F100_imag_norm_eq_w8n4 (u : ℝ) :
    ‖(100 : ℂ) * ((0 : ℂ) + (u : ℂ) * I) / (100 + ((0 : ℂ) + (u : ℂ) * I))‖ ≤ |u| := by
  have hre : ((0 : ℂ) + (u : ℂ) * I).re = 0 := by simp
  have h := F100_norm_le_w8n4 ((0 : ℂ) + (u : ℂ) * I) (by rw [hre])
  have hnorm : ‖(0 : ℂ) + (u : ℂ) * I‖ = |u| := by
    rw [zero_add, norm_mul, Complex.norm_I, mul_one]
    exact Complex.norm_real u
  rwa [hnorm] at h

private lemma F100_right_norm_w8n4 (u : ℝ) :
    ‖(100 : ℂ) * ((100 : ℂ) + (u : ℂ) * I) / (100 + ((100 : ℂ) + (u : ℂ) * I))‖ ≤ 100 := by
  have hden : (100 : ℂ) + ((100 : ℂ) + (u : ℂ) * I) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    norm_num at hre
  have hdenpos : 0 < ‖(100 : ℂ) + ((100 : ℂ) + (u : ℂ) * I)‖ := norm_pos_iff.mpr hden
  have h100 : ‖(100 : ℂ)‖ = 100 := by norm_num
  rw [norm_div, norm_mul, h100]
  rw [div_le_iff₀ hdenpos]
  -- 100 * ‖100 + u I‖ ≤ 100 * ‖200 + u I‖
  have hsq : ‖(100 : ℂ) + (u : ℂ) * I‖ ^ 2 ≤
      ‖(100 : ℂ) + ((100 : ℂ) + (u : ℂ) * I)‖ ^ 2 := by
    have e1 : ((100 : ℂ) + (u : ℂ) * I).re = 100 := by
      simp
    have e1' : ((100 : ℂ) + (u : ℂ) * I).im = u := by
      simp
    have e2 : ((100 : ℂ) + ((100 : ℂ) + (u : ℂ) * I)).re = 200 := by
      simp
      norm_num
    have e2' : ((100 : ℂ) + ((100 : ℂ) + (u : ℂ) * I)).im = u := by
      simp
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      e1, e1', e2, e2']
    nlinarith [sq_nonneg u]
  have hle : ‖(100 : ℂ) + (u : ℂ) * I‖ ≤ ‖(100 : ℂ) + ((100 : ℂ) + (u : ℂ) * I)‖ := by
    nlinarith [norm_nonneg ((100 : ℂ) + (u : ℂ) * I),
      norm_nonneg ((100 : ℂ) + ((100 : ℂ) + (u : ℂ) * I))]
  have hpos : 0 ≤ ‖(100 : ℂ) + (u : ℂ) * I‖ := norm_nonneg _
  nlinarith

/-- The leaf `leaf_weighted_pl_strip` is false: `F z = 100 z / (100 + z)` on
`0 <= Re z <= 100` satisfies every hypothesis, but at `σ = 50`, `τ = 1/4` the asserted
bound is at most `25` while `‖F (50 + i/4)‖ > 25`. -/
theorem not_leaf_weighted_pl_strip :
    ¬ (type_of% @leaf_weighted_pl_strip) := by
  intro h
  have hangr : ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
      ∀ s : ℂ, (0 : ℝ) ≤ s.re → s.re ≤ 100 →
        ‖(100 : ℂ) * s / (100 + s)‖ ≤ C * (|s.im| + 1) ^ k := by
    refine ⟨100, 1, by norm_num, by norm_num, ?_⟩
    intro s hs0 hs1
    have := F100_growth_bound_w8n4 s hs0 hs1
    simpa [Real.rpow_one] using this
  have hleft : ∀ u : ℝ,
      ‖(100 : ℂ) * ((0 : ℂ) + (u : ℂ) * I) / (100 + ((0 : ℂ) + (u : ℂ) * I))‖ ≤
        1 * (|u| + 1) ^ (1 : ℝ) := by
    intro u
    have h := F100_imag_norm_eq_w8n4 u
    rw [Real.rpow_one, one_mul]
    linarith [abs_nonneg u]
  have hright : ∀ u : ℝ,
      ‖(100 : ℂ) * ((100 : ℂ) + (u : ℂ) * I) / (100 + ((100 : ℂ) + (u : ℂ) * I))‖ ≤ 100 :=
    F100_right_norm_w8n4
  have hmain := h (fun z : ℂ => (100 : ℂ) * z / (100 + z)) 0 100 1 1 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    F100_analytic_w8n4 hangr hleft hright 50 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hR : 2 * (|(1 / 4 : ℝ)| + 1) ^ ((1 : ℝ) * ((100 : ℝ) - 50) / ((100 : ℝ) - 0)) *
      (1 : ℝ) ^ (((100 : ℝ) - 50) / ((100 : ℝ) - 0)) *
      (100 : ℝ) ^ (((50 : ℝ) - 0) / ((100 : ℝ) - 0)) ≤ 25 := by
    have habs : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
    rw [habs]
    have h1 : ((1 : ℝ) * ((100 : ℝ) - 50) / ((100 : ℝ) - 0)) = (1 / 2 : ℝ) := by norm_num
    have h2 : (((100 : ℝ) - 50) / ((100 : ℝ) - 0)) = (1 / 2 : ℝ) := by norm_num
    have h3 : (((50 : ℝ) - 0) / ((100 : ℝ) - 0)) = (1 / 2 : ℝ) := by norm_num
    rw [h1, h2, h3, Real.one_rpow]
    have hsqrt100 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    rw [hsqrt100]
    have h54 : (5 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤ 5 / 4 := by
      have hbase : (1 : ℝ) ≤ 5 / 4 := by norm_num
      have := Real.rpow_le_rpow_of_exponent_le hbase (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      simpa using this
    have h54pos : 0 ≤ (5 / 4 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  have hz_gt : 25 < ‖(100 : ℂ) * (((50 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * I) /
      (100 + (((50 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * I))‖ := by
    set z : ℂ := ((50 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * I with hz
    have hzsq : ‖z‖ ^ 2 = 40001 / 16 := by
      rw [Complex.sq_norm]
      simp [z, Complex.normSq_apply]
      norm_num
    have hwsq : ‖(100 : ℂ) + z‖ ^ 2 = 360001 / 16 := by
      rw [Complex.sq_norm]
      simp [z, Complex.normSq_apply]
      norm_num
    have hsq : ‖(100 : ℂ) * z / (100 + z)‖ ^ 2 = 10000 * 40001 / 360001 := by
      have h100 : ‖(100 : ℂ)‖ = 100 := by norm_num
      rw [norm_div, norm_mul, h100]
      have hden : (100 : ℂ) + z ≠ 0 := F100_den_ne_zero_w8n4 z (by simp [z])
      have hnz : ‖(100 : ℂ) + z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
      calc (100 * ‖z‖ / ‖(100 : ℂ) + z‖) ^ 2
          = (100 ^ 2 * ‖z‖ ^ 2) / ‖(100 : ℂ) + z‖ ^ 2 := by field_simp
        _ = (100 ^ 2 * (40001 / 16)) / (360001 / 16) := by rw [hzsq, hwsq]
        _ = 10000 * 40001 / 360001 := by norm_num
    have h625 : (625 : ℝ) < 10000 * 40001 / 360001 := by norm_num
    have hsqgt : (625 : ℝ) < ‖(100 : ℂ) * z / (100 + z)‖ ^ 2 := by
      rw [hsq]; exact h625
    have hnn : 0 ≤ ‖(100 : ℂ) * z / (100 + z)‖ := norm_nonneg _
    have hgt : 25 < ‖(100 : ℂ) * z / (100 + z)‖ := by nlinarith
    simpa [z] using hgt
  exact (not_le_of_gt hz_gt) (le_trans hmain hR)

end LeanLab.BHP1997.DecompC165a.Contour230
