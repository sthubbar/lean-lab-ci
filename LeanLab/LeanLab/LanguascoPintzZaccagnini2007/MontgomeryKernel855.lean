import LeanLab.LanguascoPintzZaccagnini2007.JutilaMellin855
import LeanLab.LanguascoPintzZaccagnini2007.MontgomeryLargeValues855
import LeanLab.PNTPort.StrongPNT.ZetaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
The smoothed Dirichlet series of Montgomery page 68 and Appendix II.
The exponential difference removes the Gamma pole at zero. The shifted
regular zeta factor supplies the term involving the zeta upper bound.
The residue gives the decaying term used in the ordinate row sum.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Complex MeasureTheory Set Finset Filter
open LeanLab.BHP1997.SplitDecomp488a830
open scoped Topology

noncomputable section

private noncomputable def montGamma855 (s : ℂ) : ℂ :=
  dslope (fun z : ℂ => (2 : ℂ) ^ z) 0 s * Gamma (s + 1)

private theorem montGamma_diff_task855 (s : ℂ) (hs : -1 < s.re) :
    DifferentiableAt ℂ montGamma855 s := by
  have hd : Differentiable ℂ (fun z : ℂ => (2 : ℂ) ^ z) :=
    differentiable_id.const_cpow (Or.inl (by norm_num))
  have hds : Differentiable ℂ (dslope (fun z : ℂ => (2 : ℂ) ^ z) 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).2 hd.differentiableOn)
  exact (hds s).mul ((hasDerivAt_Gamma_of_re_pos (by simp; linarith)).differentiableAt.comp s (by fun_prop))

private theorem montGamma_eq_task855 (s : ℂ) (hs : s ≠ 0) :
    montGamma855 s = ((2 : ℂ) ^ s - 1) * Gamma s := by
  unfold montGamma855
  rw [dslope_of_ne _ hs, Gamma_add_one _ hs]
  simp only [slope_def_field, cpow_zero, sub_zero]
  field_simp

private theorem montGamma_decay_task855 :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -(3 / 4 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖montGamma855 s‖ ≤ C * (1 + s.im ^ 2)⁻¹ ^ 2 := by
  obtain ⟨G, hG, hGamma⟩ := LeanLab.BHP1997.Decomp560a.Gamma_bounded_on_positive_strip (a := 3) (b := 6)
    (by norm_num) (by norm_num)
  let S := Icc (-(3 / 4 : ℝ)) 2 ×ˢ Icc (-1 : ℝ) 1
  let z (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * I
  have hcont : ContinuousOn (fun p => ‖montGamma855 (z p)‖) S := by
    apply ContinuousOn.norm
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hzr : -1 < (z p).re := by simp [z]; linarith [hp.1.1]
    exact (montGamma_diff_task855 _ hzr).continuousAt.comp (by dsimp [z]; fun_prop)
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show S.Nonempty from ⟨(0, 0), by norm_num [S]⟩) hcont
  refine ⟨5 * (G / (1 / 4) ^ 4) + 4 * ‖montGamma855 (z p)‖, by positivity, ?_⟩
  intro s sa sb
  rcases le_or_gt 1 |s.im| with h | h
  · have hs : s ≠ 0 := by intro h₀; norm_num [h₀] at h
    have hpow : ‖(2 : ℂ) ^ s‖ ≤ 4 := by
      rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) sb).trans (by norm_num [Real.rpow_two])
    have hfac : ‖(2 : ℂ) ^ s - 1‖ ≤ 5 := (norm_sub_le ((2 : ℂ) ^ s) 1).trans (by simp; linarith)
    rw [montGamma_eq_task855 _ hs, norm_mul]
    have hΓ := jutila_gamma_decay_task855 (ε := 1 / 4) (by norm_num) (by norm_num) hGamma s
      (by linarith) sb (Or.inr h)
    exact (mul_le_mul hfac hΓ (norm_nonneg _) (by norm_num)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hs : z (s.re, s.im) = s := by simp [z, Complex.re_add_im]
    have hc : ‖montGamma855 s‖ ≤ ‖montGamma855 (z p)‖ := by
      rw [← hs]
      exact isMaxOn_iff.mp hmax _ ⟨⟨sa, sb⟩, abs_le.mp h.le⟩
    have hsq : s.im ^ 2 ≤ 1 := by
      rw [← sq_abs s.im]
      simpa using pow_le_pow_left₀ (abs_nonneg _) h.le 2
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖montGamma855 (z p)‖ * 4 := mul_le_mul hc (by nlinarith) (by positivity) (norm_nonneg _)
      _ ≤ _ := by linarith [show 0 ≤ 5 * (G / (1 / 4 : ℝ) ^ 4) by positivity]

#print axioms montGamma_decay_task855

private theorem montgomery_simple_pole_shift_task855 {a b C : ℝ} {p : ℂ}
    (ha : -1 < a) (hpa : a < p.re) (hpb : p.re < b)
    (A : ℂ → ℂ) (hA : DifferentiableOn ℂ A {z : ℂ | -1 < z.re})
    (hbound : ∀ x t : ℝ, x ∈ Icc a b → ‖A ((x : ℂ) + t * I)‖ ≤ C * (1 + t ^ 2)⁻¹) :
    (∫ t : ℝ, A ((b : ℂ) + t * I) / (((b : ℂ) + t * I) - p)) =
      (∫ t : ℝ, A ((a : ℂ) + t * I) / (((a : ℂ) + t * I) - p)) + (2 * Real.pi : ℂ) * A p := by
  let f (w : ℂ) := A w / (w - p)
  let U : Set ℂ := {z | -1 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hpU : p ∈ U := ha.trans hpa
  have hd : DifferentiableOn ℂ (dslope A p) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hpU)).2 hA
  have hab : a ≤ b := (hpa.trans hpb).le
  have hint (x : ℝ) (hx : x ∈ Icc a b) (hxp : x ≠ p.re) :
      Integrable (fun t : ℝ => f ((x : ℂ) + t * I)) := by
    have hdx : 0 < |x - p.re| := abs_pos.mpr (sub_ne_zero.mpr hxp)
    have hnorm (t : ℝ) : |x - p.re| ≤ ‖((x : ℂ) + t * I) - p‖ := by
      simpa using Complex.abs_re_le_norm (((x : ℂ) + t * I) - p)
    have hc : Continuous (fun t : ℝ => f ((x : ℂ) + t * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hw : ((x : ℂ) + t * I) ∈ U := by simpa [U] using ha.trans_le hx.1
      apply ContinuousAt.div
      · have hz : ContinuousAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) t := by fun_prop
        exact ContinuousAt.comp' (f := fun t : ℝ => (x : ℂ) + (t : ℂ) * I)
          ((hA.differentiableAt (hU.mem_nhds hw)).continuousAt) hz
      · fun_prop
      · exact norm_pos_iff.mp (hdx.trans_le (hnorm t))
    refine (integrable_inv_one_add_sq.const_mul (C / |x - p.re|)).mono'
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [f]
    rw [norm_div]
    calc
      _ ≤ (C * (1 + t ^ 2)⁻¹) / |x - p.re| :=
        div_le_div₀ ((norm_nonneg _).trans (hbound x t hx)) (hbound x t hx) hdx (hnorm t)
      _ = _ := by ring
  have hhigh (H x : ℝ) (hx : x ∈ Icc a b) (hH : |p.im| + 1 ≤ |H|) :
      ‖f ((x : ℂ) + H * I)‖ ≤ C * (1 + H ^ 2)⁻¹ := by
    have hdist := Complex.abs_im_le_norm (((x : ℂ) + H * I) - p)
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, zero_add, add_zero] at hdist
    have htri := abs_sub_abs_le_abs_sub H p.im
    have hpos : 1 ≤ ‖((x : ℂ) + H * I) - p‖ := by linarith
    dsimp only [f]
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hpos).trans (hbound x H hx)
  have hl := leaf_horizontal_decay (ε := -1) hab (B := C) (f := f) (by
    filter_upwards [Filter.eventually_ge_atTop (|p.im| + 1)] with H hH x hx
    have hH0 : 0 ≤ H := by linarith [abs_nonneg p.im]
    simpa [abs_of_nonneg hH0] using hhigh (-H) x hx (by simpa [abs_of_nonneg hH0] using hH))
  have hu := leaf_horizontal_decay (ε := 1) hab (B := C) (f := f) (by
    filter_upwards [Filter.eventually_ge_atTop (|p.im| + 1)] with H hH x hx
    have hH0 : 0 ≤ H := by linarith [abs_nonneg p.im]
    simpa using hhigh H x hx (by simpa [abs_of_nonneg hH0] using hH))
  have hrect : ∀ᶠ H : ℝ in Filter.atTop,
      RectangleIntegral f ((a : ℂ) - I * H) ((b : ℂ) + I * H) = (2 * Real.pi * I) * A p := by
    filter_upwards [Filter.eventually_ge_atTop (|p.im| + 1)] with H hH
    let z := (a : ℂ) - I * H
    let w := (b : ℂ) + I * H
    have hzr : z.re = a := by simp [z]
    have hwr : w.re = b := by simp [w]
    have hzi : z.im = -H := by simp [z]
    have hwi : w.im = H := by simp [w]
    have hr : z.re ≤ w.re := by rwa [hzr, hwr]
    have hi : z.im ≤ w.im := by rw [hzi, hwi]; linarith [abs_nonneg p.im]
    have hpin : Rectangle z w ∈ 𝓝 p := by
      rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_le hr, Set.uIoo_of_le hi,
        hzr, hwr, hzi, hwi]
      exact ⟨⟨hpa, hpb⟩, ⟨by linarith [neg_abs_le p.im], by linarith [le_abs_self p.im]⟩⟩
    have hg : HolomorphicOn (dslope A p) (Rectangle z w) := hd.mono fun u hu => by
      have h := (Complex.mem_reProdIm.mp hu).1
      rw [Set.uIcc_of_le hr, hzr, hwr] at h
      exact ha.trans_le h.1
    have hprincipal : EqOn (f - fun u => A p / (u - p)) (dslope A p) (Rectangle z w \ {p}) := by
      intro u hu
      have hn : u ≠ p := hu.2
      rw [dslope_of_ne _ hn, slope_def_field]
      change A u / (u - p) - A p / (u - p) = (A u - A p) / (u - p)
      rw [sub_div]
    have he := ResidueTheoremOnRectangleWithSimplePole hr hi hpin hg hprincipal
    change RectangleIntegral f z w = _
    simp only [RectangleIntegral', smul_eq_mul, one_div] at he
    have hnorm : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    exact (inv_mul_eq_iff_eq_mul₀ hnorm).mp he
  have he := leaf_vertical_difference_of_rectangles
    (hint a ⟨le_rfl, hab⟩ hpa.ne) (hint b ⟨hab, le_rfl⟩ hpb.ne')
    (by simpa only [neg_one_mul] using hl) (by simpa only [one_mul] using hu) hrect
  simp only [VerticalIntegral, smul_eq_mul] at he
  dsimp only [f] at he
  apply (mul_left_cancel₀ Complex.I_ne_zero ?_)
  linear_combination he

#print axioms montgomery_simple_pole_shift_task855

private theorem montgomery_right_task855
    (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 0 ≤ s.re) :
    (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ,
        (N : ℂ) ^ (2 + t * I) * montGamma855 (2 + t * I) * riemannZeta (s + (2 + t * I))) =
      ∑' n : ℕ, (montgomeryWeight855 N n : ℂ) * (n : ℂ) ^ (-s) := by
  have hΓ : VerticalIntegrable Gamma 2 := gamma_vertical_integrable_two
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  let z (t : ℝ) : ℂ := 2 + t * I
  let E (y : ℝ) (t : ℝ) := (y : ℂ) ^ (-z t) * (LSeries 1 (s + z t) * Gamma (z t))
  have hsz (t : ℝ) : 1 < (s + z t).re := by simp [z]; linarith
  have hs₂ : LSeriesSummable 1 (s + 2) := LSeriesSummable_one_iff.mpr (by simp; linarith)
  have hIntegrable (y : ℝ) (hy : 0 < y) : Integrable (E y) := by
    have hz : Continuous z := by dsimp [z]; fun_prop
    have hcont : Continuous (E y) := by
      apply Continuous.mul
      · exact hz.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
      · have hL : Continuous (fun t => LSeries 1 (s + z t)) := by
          apply continuous_iff_continuousAt.mpr
          intro t
          have he : (fun q => riemannZeta (s + z q)) =ᶠ[𝓝 t] (fun q => LSeries 1 (s + z q)) :=
            Filter.Eventually.of_forall fun q => (LSeries_one_eq_riemannZeta (hsz q)).symm
          apply ContinuousAt.congr _ he
          have hne : s + z t ≠ 1 := by
            intro e
            have hzpos := hsz t
            norm_num [e] at hzpos
          have hc : ContinuousAt (fun t => s + z t) t := continuous_const.continuousAt.add hz.continuousAt
          exact ContinuousAt.comp' (f := fun t => s + z t) (differentiableAt_riemannZeta hne).continuousAt hc
        have hG : Continuous (fun t => Gamma (z t)) := by
          apply continuous_iff_continuousAt.mpr
          intro t
          exact (hasDerivAt_Gamma_of_re_pos (by norm_num [z])).continuousAt.comp hz.continuousAt
        exact hL.mul hG
    let B := ∑' n : ℕ, ‖LSeries.term 1 (s + 2) n‖
    have hB (t : ℝ) : ‖LSeries 1 (s + z t)‖ ≤ B := by
      have hh (n : ℕ) : ‖LSeries.term 1 (s + z t) n‖ = ‖LSeries.term 1 (s + 2) n‖ := by
        simp [LSeries.norm_term_eq, z]
      change ‖∑' n, LSeries.term 1 (s + z t) n‖ ≤ _
      exact (norm_tsum_le_tsum_norm (LSeriesSummable_one_iff.mpr (hsz t)).norm).trans_eq
        (tsum_congr hh)
    refine (hΓ.norm.const_mul (y ^ (-2 : ℝ) * B)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [E]
    simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos hy, neg_re]
    have hzre : (z t).re = 2 := by simp [z]
    rw [hzre, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _)) (by positivity)
  let y₁ := (2 * (N : ℝ))⁻¹
  let y₂ := ((N : ℝ))⁻¹
  have h₁ : 0 < y₁ := by positivity
  have h₂ : 0 < y₂ := by positivity
  have hdiff (t : ℝ) :
      (N : ℂ) ^ z t * montGamma855 (z t) * riemannZeta (s + z t) = E y₁ t - E y₂ t := by
    have hzne : z t ≠ 0 := by
      intro he
      have h := congrArg Complex.re he
      norm_num [z] at h
    rw [montGamma_eq_task855 _ hzne, ← LSeries_one_eq_riemannZeta (hsz t)]
    dsimp only [E, y₁, y₂]
    have hPow (r : ℝ) (hr : 0 ≤ r) : (r⁻¹ : ℝ) ^ (-z t) = (r : ℂ) ^ z t := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hr, ← Complex.cpow_neg, neg_neg]
    rw [hPow _ (by positivity), hPow _ (by positivity), Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg N)]
    push_cast
    ring
  change (1 / (2 * Real.pi) : ℝ) • (∫ t, (N : ℂ) ^ z t * montGamma855 (z t) * riemannZeta (s + z t)) = _
  simp_rw [hdiff]
  rw [integral_sub (hIntegrable _ h₁) (hIntegrable _ h₂), smul_sub]
  change mellinInv 2 (fun w => LSeries 1 (s + w) * Gamma w) y₁ -
    mellinInv 2 (fun w => LSeries 1 (s + w) * Gamma w) y₂ = _
  rw [jutila_mellin_right_task855 1 s h₁ hs₂, jutila_mellin_right_task855 1 s h₂ hs₂]
  have hseries (y : ℝ) (hy : 0 < y) :
      Summable fun n : ℕ => LSeries.term 1 s n * (Real.exp (-((n : ℝ) * y)) : ℂ) := by
    have hh : Summable fun n : ℕ => Real.exp (-y * n) := by
      simpa only [← Real.exp_nat_mul, mul_comm (-y)] using
        (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)))
    refine hh.of_norm_bounded fun n => ?_
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, show -((n : ℝ) * y) = -y * n by ring]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn.ne', Pi.one_apply, norm_div, norm_one, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
    rw [one_div]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hn) hs)
  rw [← (hseries y₁ h₁).tsum_sub (hseries y₂ h₂)]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [montgomeryWeight855]
  rw [LSeries.term_of_ne_zero hn.ne', Pi.one_apply, one_div, ← cpow_neg]
  simp only [montgomeryWeight855, y₁, y₂, Complex.ofReal_sub]
  rw [show -((n : ℝ) * (2 * (N : ℝ))⁻¹) = -(n : ℝ) / (2 * (N : ℝ)) by rw [div_eq_mul_inv, neg_mul],
    show -((n : ℝ) * ((N : ℝ))⁻¹) = -(n : ℝ) / N by rw [div_eq_mul_inv, neg_mul]]
  ring

/-- The regular part of zeta has at most linear growth on the closed right half strip. -/
theorem montgomery_zeta_regular_growth_task855 (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖riemannZeta₀ s‖ ≤ (1 / 2 : ℝ) + 2 * ‖s‖ := by
  by_cases h : s = 1
  · subst s
    rw [riemannZeta₀_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [Real.one_half_lt_eulerMascheroniConstant]), norm_one]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hre : 0 < s.re := by linarith
  rw [riemannZeta₀, ite_eq_right h, ← Zeta0EqZeta (N := 1) (by decide) hre h, riemannZeta0_apply]
  have hz : s ≠ 0 := by intro hz; simp [hz] at hre
  have hsum : (∑ n ∈ Finset.range (1 + 1), (1 : ℂ) / (n : ℂ) ^ s) = 1 := by
    norm_num [Finset.sum_range_succ, zero_cpow hz]
  simp only [hsum, Nat.cast_one, one_cpow, neg_div]
  rw [show -(1 / (1 - s)) = (s - 1)⁻¹ by rw [show 1 - s = -(s - 1) by ring, div_neg, neg_neg, one_div]]
  rw [show 1 + ((s - 1)⁻¹ + -(1 / 2) + s *
       (∫ x in Ioi (1 : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-(s + 1)))) - (s - 1)⁻¹ =
       1 / 2 + s * (∫ x in Ioi (1 : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-(s + 1))) by ring]
  have hI : ‖∫ x in Ioi (1 : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-(s + 1))‖ ≤ 2 := by
    have hsdec : (s.re : ℂ) + (s.im : ℂ) * I = s := by apply Complex.ext <;> simp
    have hb := ZetaBnd_aux1b 1 (by decide) (t := s.im) hre
    simp only [hsdec, Nat.cast_one, Real.one_rpow] at hb
    simp_rw [div_eq_mul_inv, ← cpow_neg] at hb
    exact hb.trans ((div_le_iff₀ hre).2 (by linarith))
  calc
    _ ≤ ‖(1 / 2 : ℂ)‖ + ‖s‖ * 2 := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = _ := by rw [norm_div, norm_one, Complex.norm_two]; ring


set_option maxHeartbeats 1200000 in
/-- The smoothed zeta kernel of Montgomery page 68. A filled-in Gamma
factor and a separate pole shift give a bound with inverse square decay. -/
theorem montgomery_zeta_kernel_task855 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (θ T M : ℝ), 1 ≤ N → 1 / 2 ≤ θ → θ ≤ 1 → 2 ≤ T → 1 ≤ M →
      (∀ u : ℂ, θ ≤ u.re → |u.im| ≤ 4 * T → 1 ≤ ‖u - 1‖ → ‖riemannZeta u‖ ≤ M) →
      ∀ s : ℂ, 0 ≤ s.re → |s.im| ≤ 2 * T →
        ‖∑' n : ℕ, (montgomeryWeight855 N n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
          C * (M * (N : ℝ) ^ θ + N * (1 + |s.im|)⁻¹ ^ 2) := by
  obtain ⟨G, hG, hg⟩ := montGamma_decay_task855
  let d (t : ℝ) := (1 + t ^ 2)⁻¹
  have hd (t : ℝ) : 0 < d t := by dsimp [d]; positivity
  let J := ∫ t : ℝ, d t
  have hJ : 0 ≤ J := integral_nonneg fun t => (hd t).le
  let K := ∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ))
  have hK : 0 ≤ K := tsum_nonneg fun n => by positivity
  let C := 11 * G * J + 4 * G + K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro N θ T M hN hθ hθ₁ hT hM hζ s hs hst
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hMA : 1 ≤ M * (N : ℝ) ^ θ :=
    one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hNR (by linarith))
  rcases le_or_gt s.re (5 / 4) with hσ | hσ
  swap
  · have hpoint (n : ℕ) : ‖(montgomeryWeight855 N n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [montgomeryWeight855]
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_of_nonneg (montgomery_weight_nonneg_task855 _ _),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn₀, Complex.neg_re]
      have hw : montgomeryWeight855 N n ≤ 1 := by
        unfold montgomeryWeight855
        exact (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)))
      exact (mul_le_of_le_one_left (by positivity) hw).trans
        (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith))
    have hsumm := Real.summable_nat_rpow.mpr (by norm_num : (-(5 / 4 : ℝ)) < -1)
    have hsumm' := hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
    calc
      _ ≤ K := (norm_tsum_le_tsum_norm hsumm').trans (hsumm'.tsum_le_tsum hpoint hsumm)
      _ ≤ C := by dsimp [C]; nlinarith [mul_nonneg hG.le hJ]
      _ ≤ _ := le_mul_of_one_le_right hC (hMA.trans (le_add_of_nonneg_right (by positivity)))
  let A (w : ℂ) := (N : ℂ) ^ w * montGamma855 w
  let p := 1 - s
  let a := θ - s.re
  let b : ℝ := -(3 / 4)
  let F (w : ℂ) := A w * riemannZeta₀ (s + w)
  let P (w : ℂ) := A w / (w - p)
  let z (x t : ℝ) := (x : ℂ) + (t : ℂ) * I
  have hzr (x t : ℝ) : (z x t).re = x := by simp [z]
  have hzi (x t : ℝ) : (z x t).im = t := by simp [z]
  have ha : b ≤ a := by dsimp [a, b]; linarith
  have ha₂ : a ≤ 2 := by dsimp [a]; linarith
  have hp₁ : b < p.re := by simp [b, p]; linarith
  have hp₂ : p.re < 2 := by simp [p]; linarith
  have hA (w : ℂ) (hw : -1 < w.re) : DifferentiableAt ℂ A w :=
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hNp.ne'))).mul
      (montGamma_diff_task855 w hw)
  have hAb (w : ℂ) (hw : b ≤ w.re) (hw' : w.re ≤ 2) :
      ‖A w‖ ≤ G * (N : ℝ) ^ w.re * d w.im ^ 2 := by
    dsimp [A, d]
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNp, mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg w hw hw') (by positivity)
  have hD (t : ℝ) : d t ^ 2 ≤ d t := by
    have hle : d t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
    rw [pow_two]
    exact mul_le_of_le_one_left (hd t).le hle
  have hAb' (x t : ℝ) (hx : x ∈ Icc b 2) : ‖A (z x t)‖ ≤ (G * (N : ℝ) ^ (2 : ℝ)) * d t := by
    have hg' := hAb (z x t) (by simpa only [hzr] using hx.1) (by simpa only [hzr] using hx.2)
    rw [hzr, hzi] at hg'
    refine hg'.trans (mul_le_mul ?_ (hD t) (by positivity) (by positivity))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR hx.2) hG.le
  have hFdiff (w : ℂ) (hw : b ≤ w.re) : DifferentiableAt ℂ F w :=
    (hA w (by dsimp [b] at hw; linarith)).mul (differentiable_riemannZeta₀.differentiableAt.comp w (by fun_prop))
  have hZθ (t : ℝ) : ‖riemannZeta₀ (s + z a t)‖ ≤ 9 * M * (1 + t ^ 2) := by
    let u := s + z a t
    have hur : u.re = θ := by simp [u, hzr, a]
    have hui : u.im = s.im + t := by simp [u, hzi]
    have hU := montgomery_zeta_regular_growth_task855 u (by simpa [hur] using hθ)
    have ht0 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    have hm0 : 1 ≤ M * (1 + t ^ 2) := one_le_mul_of_one_le_of_one_le hM (by linarith [sq_nonneg t])
    change ‖riemannZeta₀ u‖ ≤ _
    by_cases ht : |u.im| ≤ 4 * T
    · by_cases hu : 1 ≤ ‖u - 1‖
      · have hne : u ≠ 1 := by intro he; norm_num [he] at hu
        rw [riemannZeta₀, ite_eq_right hne]
        have hInv : ‖(u - 1)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hu
        have hm := (norm_sub_le (riemannZeta u) (u - 1)⁻¹).trans
          (add_le_add (hζ u (by rw [hur]) ht hu) hInv)
        exact hm.trans (by nlinarith [mul_nonneg (show 0 ≤ M by linarith) (sq_nonneg t)])
      · have hu' : ‖u‖ ≤ 2 := by
          have := norm_add_le (u - 1) (1 : ℂ)
          rw [sub_add_cancel, norm_one] at this
          linarith
        exact hU.trans (by linarith)
    · have htri := abs_add_le s.im t
      rw [hui] at ht
      have hst' : |s.im| ≤ |t| := by linarith
      have hnorm := Complex.norm_le_abs_re_add_abs_im u
      rw [hur, abs_of_nonneg (by linarith : 0 ≤ θ), hui] at hnorm
      exact hU.trans (by nlinarith [mul_nonneg (show 0 ≤ M - 1 by linarith) (sq_nonneg t)])
  have hFvert (x t : ℝ) (hx : x ∈ Icc a 2) :
      ‖F (z x t)‖ ≤ (G * (N : ℝ) ^ (2 : ℝ) * (12 + 2 * |s.im|)) * d t := by
    let u := s + z x t
    have hur : u.re = s.re + x := by simp [u, hzr]
    have hui : u.im = s.im + t := by simp [u, hzi]
    have hu₀ : 1 / 2 ≤ u.re := by rw [hur]; dsimp [a] at hx; linarith [hx.1]
    have hu₁ : u.re ≤ 4 := by rw [hur]; linarith [hx.2]
    have hnorm := Complex.norm_le_abs_re_add_abs_im u
    rw [abs_of_nonneg (by linarith : 0 ≤ u.re), hui] at hnorm
    have ht0 := abs_add_le s.im t
    have ht1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    have hZ : ‖riemannZeta₀ u‖ ≤ (12 + 2 * |s.im|) * (1 + t ^ 2) :=
      (montgomery_zeta_regular_growth_task855 u hu₀).trans
        (by nlinarith [mul_nonneg (abs_nonneg s.im) (sq_nonneg t)])
    have hA' := hAb (z x t) (by rw [hzr]; exact ha.trans hx.1) (by rw [hzr]; exact hx.2)
    rw [hzr, hzi] at hA'
    dsimp only [F]
    rw [norm_mul]
    calc
      _ ≤ (G * (N : ℝ) ^ x * d t ^ 2) * ((12 + 2 * |s.im|) * (1 + t ^ 2)) :=
        mul_le_mul hA' hZ (norm_nonneg _) (by positivity)
      _ = G * (N : ℝ) ^ x * (12 + 2 * |s.im|) * d t := by dsimp [d]; field_simp
      _ ≤ _ := by gcongr; exact hx.2
  have hFshift : (∫ t, F (z 2 t)) = ∫ t, F (z a t) := by
    exact leaf_vertical_shift_holomorphic ha₂ (fun w hw => hFdiff w (ha.trans hw.1))
      (fun t x hx => hFvert x t hx)
  have hFleft (t : ℝ) : ‖F (z a t)‖ ≤ (9 * G * (M * (N : ℝ) ^ θ)) * d t := by
    have hA' := hAb (z a t) (by simpa [hzr] using ha) (by simpa [hzr] using ha₂)
    rw [hzr, hzi] at hA'
    dsimp only [F]
    rw [norm_mul]
    have hp : (N : ℝ) ^ a ≤ (N : ℝ) ^ θ :=
      Real.rpow_le_rpow_of_exponent_le hNR (by dsimp [a]; linarith)
    calc
      _ ≤ (G * (N : ℝ) ^ θ * d t ^ 2) * (9 * M * (1 + t ^ 2)) :=
        mul_le_mul (hA'.trans (by gcongr)) (hZθ t) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [d]; field_simp
  have hFleftI : ‖∫ t, F (z a t)‖ ≤ (9 * G * (M * (N : ℝ) ^ θ)) * J := by
    have h := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (9 * G * (M * (N : ℝ) ^ θ)))
      (Filter.Eventually.of_forall hFleft)
    simpa only [d, J, integral_const_mul] using h
  have hPshift : (∫ t, P (z 2 t)) = (∫ t, P (z b t)) + (2 * Real.pi : ℂ) * A p :=
    montgomery_simple_pole_shift_task855 (by dsimp [b]; norm_num) hp₁ hp₂ A
      (fun w hw => (hA w hw).differentiableWithinAt) hAb'
  have hPleft (t : ℝ) : ‖P (z b t)‖ ≤ 2 * G * d t := by
    have hnorm := Complex.abs_re_le_norm (z b t - p)
    rw [sub_re, hzr, abs_of_neg (sub_neg.mpr hp₁)] at hnorm
    have hdist : (1 / 2 : ℝ) ≤ ‖z b t - p‖ := by
      dsimp [b, p] at hnorm
      linarith
    have hA' := hAb (z b t) (by rw [hzr]) (by rw [hzr]; dsimp [b]; norm_num)
    rw [hzr, hzi] at hA'
    have hNp' := Real.rpow_le_one_of_one_le_of_nonpos hNR (show b ≤ 0 by norm_num [b])
    dsimp [P]
    rw [norm_div]
    calc
      _ ≤ (G * (N : ℝ) ^ b * d t ^ 2) / (1 / 2) :=
        div_le_div₀ (by positivity) hA' (by norm_num) hdist
      _ ≤ _ := by nlinarith [hD t, mul_le_mul_of_nonneg_right hNp' (show 0 ≤ G * d t ^ 2 by positivity)]
  have hPleftI : ‖∫ t, P (z b t)‖ ≤ 2 * G * J := by
    have hh := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (2 * G))
      (Filter.Eventually.of_forall hPleft)
    simpa only [d, J, integral_const_mul] using hh
  have hRes : ‖A p‖ ≤ 4 * G * (N : ℝ) * (1 + |s.im|)⁻¹ ^ 2 := by
    have h := hAb p hp₁.le hp₂.le
    have hpre : p.re ≤ 1 := by simp [p]; linarith
    have hpim : p.im = -s.im := by simp [p]
    have hdec : d p.im ^ 2 ≤ 4 * (1 + |s.im|)⁻¹ ^ 2 := by
      rw [hpim]
      have he : d (-s.im) ≤ 2 * (1 + |s.im|)⁻¹ := by
        dsimp [d]
        rw [neg_sq, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_abs s.im, sq_nonneg (|s.im| - 1)]
      calc _ ≤ (2 * (1 + |s.im|)⁻¹) ^ 2 := pow_le_pow_left₀ (hd _).le he 2
           _ = _ := by ring
    have hnr := (Real.rpow_le_rpow_of_exponent_le hNR hpre).trans_eq (Real.rpow_one _)
    exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hnr hG.le) hdec (by positivity)
      (by positivity)).trans_eq (by ring))
  have hFright : Integrable (fun t : ℝ => F (z 2 t)) := by
    have hc : Continuous (fun t : ℝ => F (z 2 t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact ContinuousAt.comp' (f := z 2) (hFdiff _ (by norm_num [hzr, b])).continuousAt
        (by dsimp [z]; fun_prop)
    exact (integrable_inv_one_add_sq.const_mul _).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => hFvert 2 t ⟨ha₂, le_rfl⟩)
  have hPright : Integrable (fun t : ℝ => P (z 2 t)) := by
    have hd' (t : ℝ) : 1 ≤ ‖z 2 t - p‖ := by
      have h := Complex.abs_re_le_norm (z 2 t - p)
      rw [sub_re, hzr, abs_of_nonneg (sub_nonneg.mpr hp₂.le)] at h
      simp [p] at h
      linarith
    have hnonzero (t : ℝ) : z 2 t - p ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1).trans_le (hd' t))
    have hc : Continuous (fun t : ℝ => P (z 2 t)) := by
      apply Continuous.div
      · apply continuous_iff_continuousAt.mpr
        intro t
        exact ContinuousAt.comp' (f := z 2) (hA _ (by norm_num [hzr])).continuousAt (by dsimp [z]; fun_prop)
      · dsimp [z]; fun_prop
      · exact hnonzero
    refine (integrable_inv_one_add_sq.const_mul (G * (N : ℝ) ^ (2 : ℝ))).mono'
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [P]
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (hd' t)).trans (hAb' 2 t ⟨by norm_num [b], le_rfl⟩)
  have hrightSum (t : ℝ) :
      (N : ℂ) ^ z 2 t * montGamma855 (z 2 t) * riemannZeta (s + z 2 t) = F (z 2 t) + P (z 2 t) := by
    have hne : s + z 2 t ≠ 1 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [add_re, hzr, one_re] at hr
      linarith
    change A (z 2 t) * riemannZeta (s + z 2 t) = _
    rw [riemannZeta_eq_inv_sub_add hne, mul_add]
    dsimp only [F, P, p]
    rw [show z 2 t - (1 - s) = s + z 2 t - 1 by ring, div_eq_mul_inv, add_comm]
  rw [← montgomery_right_task855 N hN s hs]
  change ‖(1 / (2 * Real.pi) : ℝ) • (∫ t,
      (N : ℂ) ^ z 2 t * montGamma855 (z 2 t) * riemannZeta (s + z 2 t))‖ ≤ _
  simp_rw [hrightSum]
  rw [integral_add hFright hPright, hFshift, hPshift, ← add_assoc, smul_add]
  have hscale : (1 / (2 * Real.pi) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Real.pi_gt_three])
  have hcancel : (1 / (2 * Real.pi) : ℝ) • ((2 * Real.pi : ℂ) * A p) = A p := by
    rw [Complex.real_smul]
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hcancel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hscale).trans
    ((norm_add_le _ _).trans (add_le_add hFleftI hPleftI))) hRes).trans ?_
  have hJ0 : 0 ≤ G * J := by positivity
  have hAbs : 0 ≤ (N : ℝ) * (1 + |s.im|)⁻¹ ^ 2 := by positivity
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_left hMA (by positivity : 0 ≤ 2 * G * J),
    mul_nonneg hK (show 0 ≤ M * (N : ℝ) ^ θ + (N : ℝ) * (1 + |s.im|)⁻¹ ^ 2 by positivity),
    mul_nonneg hJ0 hAbs,
    mul_nonneg hG.le (show 0 ≤ M * (N : ℝ) ^ θ by positivity)]

#print axioms montgomery_zeta_kernel_task855

#print axioms montGamma_diff_task855
#print axioms montGamma_eq_task855
#print axioms montgomery_right_task855
#print axioms montgomery_zeta_regular_growth_task855

end

end LeanLab.LPZ2007
