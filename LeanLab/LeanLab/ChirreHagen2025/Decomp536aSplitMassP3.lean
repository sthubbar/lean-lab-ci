import LeanLab.ChirreHagen2025.Decomp536aSplitMassP2
import LeanLab.ChenExplicit.GammaBounds

/-!
Third split, of the LEAF `Decomp536aSplitMassP2.critical_line_mass`, burst-20261122,
session S132. Ramare 2013 page 118 Lemma 4.3.
The Lemma 4.3 identity, the sum over all nontrivial zeros of 1/(rho (1 - rho)), equivalently
of 2 Re(1/rho) by the symmetry rho to 1 - conj rho, equals 2 + gamma - log 4 pi, with every
term positive. It is kept as one cited LEAF in the form: every finite multiset of nontrivial
zeros has weighted mass of 2 Re(1/rho) at most 2 + gamma - log 4 pi.
Proved here: on the critical line 2 Re(1/rho) = 1/(1/4 + gamma ^ 2), and the numerical bound
2 + gamma - log 4 pi < 0.0462, from the lab bound gamma < 0.57722, log 2 > 0.6931471803 and
log pi > 1.144729.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp536aSplitMassP3

open Real

section P3Helpers
open MeasureTheory Complex Filter Topology

private lemma norm_Gamma_le_Gamma_re (z : ℂ) (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  calc ‖∫ x in Set.Ioi (0 : ℝ), (↑(Real.exp (-x)) * (x : ℂ) ^ (z - 1))‖
      ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(↑(Real.exp (-x)) * (x : ℂ) ^ (z - 1))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (z.re - 1) := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        have hx0 : 0 < x := hx
        have he : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
        rw [norm_mul, Complex.norm_of_nonneg he]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp [Complex.sub_re, Complex.one_re]

private lemma Gamma_le_one_of_mem_Icc (u : ℝ) (h1 : 1 ≤ u) (h2 : u ≤ 2) :
    Real.Gamma u ≤ 1 := by
  have hconv := Real.convexOn_log_Gamma
  have hcomb : (Real.log ∘ Real.Gamma) ((2 - u) • (1 : ℝ) + (u - 1) • (2 : ℝ)) ≤
      (2 - u) • (Real.log ∘ Real.Gamma) 1 + (u - 1) • (Real.log ∘ Real.Gamma) 2 :=
    hconv.2 (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
      (by linarith : (0 : ℝ) ≤ 2 - u) (by linarith : (0 : ℝ) ≤ u - 1)
      (by ring : (2 - u) + (u - 1) = 1)
  have hG2 : Real.Gamma 2 = 1 := by
    have h := Real.Gamma_add_one (s := (1 : ℝ)) one_ne_zero
    simpa using h
  have hval : (2 - u) • (Real.log ∘ Real.Gamma) 1 + (u - 1) • (Real.log ∘ Real.Gamma) 2
      = 0 := by
    simp [Function.comp_apply, Real.Gamma_one, hG2]
  have hu : (2 - u) • (1 : ℝ) + (u - 1) • (2 : ℝ) = u := by
    simp [smul_eq_mul]; ring
  rw [hu, hval] at hcomb
  have hpos : 0 < Real.Gamma u := Real.Gamma_pos_of_pos (by linarith)
  have hlog : Real.log (Real.Gamma u) ≤ 0 := by
    simpa [Function.comp_apply] using hcomb
  have := (Real.log_le_iff_le_exp hpos).mp hlog
  simpa using this

private lemma Gamma_le_four_of_quarter_le_two (u : ℝ) (h1 : 1 / 4 ≤ u) (h2 : u ≤ 2) :
    Real.Gamma u ≤ 4 := by
  rcases le_or_gt 1 u with hu | hu
  · exact (Gamma_le_one_of_mem_Icc u hu h2).trans (by norm_num)
  · have hle1 : u + 1 ≤ 2 := by linarith
    have hmem : 1 ≤ u + 1 := by linarith
    have hG := Gamma_le_one_of_mem_Icc (u + 1) hmem hle1
    have hrec := Real.Gamma_add_one (s := u) (by linarith : u ≠ 0)
    have hu0 : 0 < u := by linarith
    have hmul : u * Real.Gamma u ≤ 1 := by rw [← hrec]; exact hG
    have hle : Real.Gamma u ≤ u⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hu0, mul_comm]
      exact hmul
    have hinv : u⁻¹ ≤ 4 := by
      rw [inv_eq_one_div, div_le_iff₀ hu0]
      linarith
    exact hle.trans hinv

private lemma Gamma_add_nat (w : ℂ) (n : ℕ) (hw : ∀ j < n, w + (j : ℂ) ≠ 0) :
    Complex.Gamma (w + (n : ℂ)) = Complex.Gamma w * ∏ j ∈ Finset.range n, (w + (j : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hlt : ∀ j < n, w + (j : ℂ) ≠ 0 := fun j hj => hw j (Nat.lt_succ_of_lt hj)
    have hn : w + (n : ℂ) ≠ 0 := hw n (Nat.lt_succ_self n)
    have hrec := Complex.Gamma_add_one (w + (n : ℂ)) hn
    have hcast : w + ((n + 1 : ℕ) : ℂ) = (w + (n : ℂ)) + 1 := by push_cast; ring
    rw [hcast, hrec, ih hlt]
    ring

private lemma Gamma_growth (z : ℂ) (hz : 1 / 4 ≤ z.re) :
    ‖Complex.Gamma z‖ ≤ Real.exp (100 * (‖z‖ + 2) * Real.log (‖z‖ + 4)) := by
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog1 : 1 < Real.log (‖z‖ + 4) := by
    have hle : (4 : ℝ) ≤ ‖z‖ + 4 := by linarith [norm_nonneg z]
    exact hlog4.trans_le (Real.log_le_log (by norm_num) hle)
  have hBpos : 0 < 2 * (‖z‖ + 2) := by positivity
  have hlogB : Real.log (2 * (‖z‖ + 2)) ≤ 2 * Real.log (‖z‖ + 4) := by
    have hsq : (2 : ℝ) * Real.log (‖z‖ + 4) = Real.log ((‖z‖ + 4) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [hsq]
    apply Real.log_le_log (by positivity)
    nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
  by_cases hsmall : z.re < 3 / 2
  · have hzpos : 0 < z.re := by linarith
    have hG := (norm_Gamma_le_Gamma_re z hzpos).trans
      (Gamma_le_four_of_quarter_le_two z.re hz (by linarith))
    have h4exp : (4 : ℝ) ≤ Real.exp (100 * (‖z‖ + 2) * Real.log (‖z‖ + 4)) := by
      have harg : Real.log 4 ≤ 100 * (‖z‖ + 2) * Real.log (‖z‖ + 4) := by
        have hlog4le : Real.log 4 ≤ 4 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
          linarith
        have hprod : 2 ≤ (‖z‖ + 2) * Real.log (‖z‖ + 4) := by
          nlinarith [norm_nonneg z, hlog1]
        nlinarith
      calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.mpr harg
    exact hG.trans h4exp
  · push Not at hsmall
    set n : ℕ := Nat.floor (z.re - 1 / 4) with hn
    set w : ℂ := z - (n : ℂ) with hwdef
    have hw_re_lo : (1 / 4 : ℝ) ≤ w.re := by
      rw [hwdef]
      simp only [Complex.sub_re, Complex.natCast_re]
      have := Nat.floor_le (show 0 ≤ z.re - 1 / 4 by linarith)
      linarith
    have hw_re_hi : w.re < 5 / 4 := by
      rw [hwdef]
      simp only [Complex.sub_re, Complex.natCast_re]
      have := Nat.lt_floor_add_one (z.re - 1 / 4)
      linarith
    have hn_le : (n : ℝ) ≤ z.re := by
      have := Nat.floor_le (show 0 ≤ z.re - 1 / 4 by linarith)
      linarith
    have hwz : w + (n : ℂ) = z := by rw [hwdef]; ring
    have hwnz : ∀ j < n, w + (j : ℂ) ≠ 0 := by
      intro j hj hzero
      have hre : (w + (j : ℂ)).re > 0 := by
        simp only [Complex.add_re, Complex.natCast_re]
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      have := congr_arg Complex.re hzero
      simp at this
      linarith
    have hGadd := Gamma_add_nat w n hwnz
    have hprodnorm : ‖∏ j ∈ Finset.range n, (w + (j : ℂ))‖ ≤ (2 * (‖z‖ + 2)) ^ n := by
      rw [norm_prod]
      have hbase : (1 : ℝ) ≤ 2 * (‖z‖ + 2) := by nlinarith [norm_nonneg z]
      calc ∏ j ∈ Finset.range n, ‖w + (j : ℂ)‖
          ≤ ∏ j ∈ Finset.range n, (2 * (‖z‖ + 2)) := by
            apply Finset.prod_le_prod₀
            · intro j hj; exact norm_nonneg _
            · intro j hj
              have hjn_lt : j < n := Finset.mem_range.mp hj
              have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt hjn_lt
              calc ‖w + (j : ℂ)‖ = ‖z - ((n - j : ℕ) : ℂ)‖ := by
                    rw [← hwz]
                    rw [Nat.cast_sub (Nat.le_of_lt hjn_lt)]
                    push_cast
                    ring_nf
                _ ≤ ‖z‖ + ‖((n - j : ℕ) : ℂ)‖ := norm_sub_le _ _
                _ = ‖z‖ + ((n - j : ℕ) : ℝ) := by simp
                _ ≤ ‖z‖ + (n : ℝ) := by
                    have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
                    linarith
                _ ≤ ‖z‖ + z.re := by linarith
                _ ≤ 2 * (‖z‖ + 2) := by
                    have hzre : z.re ≤ ‖z‖ := Complex.re_le_norm z
                    nlinarith
          _ = (2 * (‖z‖ + 2)) ^ n := by simp
    have hGw : ‖Complex.Gamma w‖ ≤ 4 :=
      (norm_Gamma_le_Gamma_re w (by linarith)).trans
        (Gamma_le_four_of_quarter_le_two w.re hw_re_lo (by linarith))
    have hGz_eq : Complex.Gamma z = Complex.Gamma w * ∏ j ∈ Finset.range n, (w + (j : ℂ)) := by
      rw [← hwz]; exact hGadd
    have hprod_le_exp : (2 * (‖z‖ + 2)) ^ n ≤
        Real.exp (2 * (‖z‖ + 2) * Real.log (‖z‖ + 4)) := by
      have hBpow : (2 * (‖z‖ + 2)) ^ n = Real.exp ((n : ℝ) * Real.log (2 * (‖z‖ + 2))) := by
        rw [Real.exp_nat_mul, Real.exp_log hBpos]
      rw [hBpow]
      apply Real.exp_le_exp.mpr
      have hnR : (n : ℝ) ≤ ‖z‖ + 2 := by
        have : (n : ℝ) ≤ z.re := hn_le
        nlinarith [Complex.re_le_norm z]
      have hlogBnn : 0 ≤ Real.log (2 * (‖z‖ + 2)) := Real.log_nonneg (by nlinarith [norm_nonneg z])
      calc (n : ℝ) * Real.log (2 * (‖z‖ + 2))
          ≤ (‖z‖ + 2) * Real.log (2 * (‖z‖ + 2)) :=
            mul_le_mul_of_nonneg_right hnR hlogBnn
        _ ≤ (‖z‖ + 2) * (2 * Real.log (‖z‖ + 4)) :=
            mul_le_mul_of_nonneg_left hlogB (by positivity)
        _ = 2 * (‖z‖ + 2) * Real.log (‖z‖ + 4) := by ring
    have hfinal : Real.log 4 + 2 * (‖z‖ + 2) * Real.log (‖z‖ + 4) ≤
        100 * (‖z‖ + 2) * Real.log (‖z‖ + 4) := by
      have hlog4le : Real.log 4 ≤ 4 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
        linarith
      have hApos : 0 ≤ (‖z‖ + 2) * Real.log (‖z‖ + 4) := by positivity
      nlinarith [norm_nonneg z]
    calc ‖Complex.Gamma z‖
        = ‖Complex.Gamma w * ∏ j ∈ Finset.range n, (w + (j : ℂ))‖ := by rw [hGz_eq]
      _ = ‖Complex.Gamma w‖ * ‖∏ j ∈ Finset.range n, (w + (j : ℂ))‖ := norm_mul _ _
      _ ≤ 4 * (2 * (‖z‖ + 2)) ^ n := mul_le_mul hGw hprodnorm (norm_nonneg _) (by norm_num)
      _ ≤ 4 * Real.exp (2 * (‖z‖ + 2) * Real.log (‖z‖ + 4)) :=
          mul_le_mul_of_nonneg_left hprod_le_exp (by norm_num)
      _ = Real.exp (Real.log 4) * Real.exp (2 * (‖z‖ + 2) * Real.log (‖z‖ + 4)) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 4 + 2 * (‖z‖ + 2) * Real.log (‖z‖ + 4)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (100 * (‖z‖ + 2) * Real.log (‖z‖ + 4)) := Real.exp_le_exp.mpr hfinal


private theorem zeta_sub_leading_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - (1 + 1 / (s - 1))‖ ≤ ‖s‖ / s.re := by
  have domBound {x : ℝ} (hu : x ∈ Set.Ioi 1) :
      |Int.fract x| * ‖(x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-s.re - 1) := by
    rw [Set.mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Int.abs_fract]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (Int.fract_lt_one x).le
  have domIntegral : MeasureTheory.Integrable (fun x : ℝ => x ^ (-s.re - 1))
      (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint : ‖∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      1 / s.re := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hI := integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) one_pos
    simp only [sub_add_cancel, Real.one_rpow, neg_div_neg_eq] at hI
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hI]
    refine MeasureTheory.integral_mono_ae (domIntegral.mono' (((measurable_fract).abs.mul
      ((Complex.measurable_ofReal.pow_const _).norm)).aestronglyMeasurable) ?_) domIntegral
      (by filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
          using domBound hx)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_abs, norm_norm]
    exact domBound hx
  have hmul : ‖s * ∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      ‖s‖ / s.re := by
    rw [norm_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hint (norm_nonneg _)
  rw [ZetaAltFormula hs hs1, riemannZeta1]
  have heq : (1 + 1 / (s - 1) -
        s * ∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)) -
        (1 + 1 / (s - 1)) = -(s * ∫ (u : ℝ) in Set.Ioi 1,
          (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    ring
  rw [heq, norm_neg]
  exact hmul

private lemma xi_formula {s : ℂ} (hsre : 0 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 =
      (s * (s - 1) * (riemannZeta s * Complex.Gammaℝ s)) / 2 := by
  have hΛ := completedRiemannZeta_eq s
  have hζ := riemannZeta_def_of_ne_zero hs0
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
  have hprod : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [hζ, div_mul_cancel₀ _ hΓ]
  rw [show completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + 1 / (1 - s) by
    rw [hΛ]; ring]
  rw [hprod]
  field_simp [hs0, hs1]
  ring

private lemma xi_growth {s : ℂ} (hsre : 1 / 2 ≤ s.re) :
    ‖(s * (s - 1) * completedRiemannZeta₀ s + 1) / 2‖ ≤
      Real.exp (2000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := by
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hT2 : 1 ≤ ‖s‖ + 2 := by linarith [norm_nonneg s]
  have hlog1 : 1 < Real.log (‖s‖ + 4) := by
    have hle : (4 : ℝ) ≤ ‖s‖ + 4 := by linarith [norm_nonneg s]
    exact hlog4.trans_le (Real.log_le_log (by norm_num) hle)
  have hlogT : Real.log (‖s‖ + 2) ≤ Real.log (‖s‖ + 4) :=
    Real.log_le_log (by positivity) (by linarith)
  by_cases hs1 : s = 1
  · subst hs1
    have hval : ((1 : ℂ) * ((1 : ℂ) - 1) * completedRiemannZeta₀ 1 + 1) / 2 = 1 / 2 := by
      ring
    rw [hval]
    have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [norm_div, Complex.norm_ofNat, norm_one]
    rw [hnorm]
    have hexp : (1 : ℝ) ≤ Real.exp (2000 * (‖(1 : ℂ)‖ + 2) * Real.log (‖(1 : ℂ)‖ + 4)) :=
      Real.one_le_exp (by positivity)
    exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1) hexp
  · have hs0 : s ≠ 0 := by
      intro h
      have := congr_arg Complex.re h
      simp at this
      linarith
    have hsrepos : 0 < s.re := by linarith
    have hxi := xi_formula hsrepos hs0 hs1
    have hΓbound : ‖Complex.Gammaℝ s‖ ≤
        Real.exp (1000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := by
      have hdef : Complex.Gammaℝ s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
        Complex.Gammaℝ_def s
      rw [hdef]
      have hpi : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
        have hre : (-s / 2).re = -(s.re / 2) := by
          simp
          ring
        rw [hre]
        have hle : Real.log Real.pi * (-(s.re / 2)) ≤ 0 := by
          have hpi1 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
          nlinarith
        have hcrit : (Real.pi : ℝ) ^ (-(s.re / 2)) = Real.exp (Real.log Real.pi * (-(s.re / 2))) := by
          rw [Real.rpow_def_of_pos Real.pi_pos]
        rw [hcrit]
        have := Real.exp_le_exp.mpr hle
        simpa using this
      have hGam := Gamma_growth (s / 2) (by simp; linarith)
      have hnormdiv : ‖s / 2‖ = ‖s‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
      have hexp_le : 100 * (‖s / 2‖ + 2) * Real.log (‖s / 2‖ + 4) ≤
          1000 * (‖s‖ + 2) * Real.log (‖s‖ + 4) := by
        rw [hnormdiv]
        have hL : 0 ≤ Real.log (‖s‖ + 4) := by linarith
        have hT : 0 ≤ ‖s‖ := norm_nonneg s
        have hlogs : Real.log (‖s‖ / 2 + 4) ≤ Real.log (‖s‖ + 4) :=
          Real.log_le_log (by positivity) (by linarith)
        have := mul_le_mul_of_nonneg_left hlogs (by positivity : 0 ≤ 100 * (‖s‖ / 2 + 2))
        nlinarith
      have hGam' : ‖Complex.Gamma (s / 2)‖ ≤
          Real.exp (100 * (‖s / 2‖ + 2) * Real.log (‖s / 2‖ + 4)) := hGam
      calc ‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖
          = ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ := norm_mul _ _
        _ ≤ 1 * Real.exp (100 * (‖s / 2‖ + 2) * Real.log (‖s / 2‖ + 4)) :=
            mul_le_mul hpi hGam' (norm_nonneg _) (by norm_num)
        _ ≤ Real.exp (100 * (‖s / 2‖ + 2) * Real.log (‖s / 2‖ + 4)) := by rw [one_mul]
        _ ≤ Real.exp (1000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := Real.exp_le_exp.mpr hexp_le
    have hzeta_bound : ‖s‖ * ‖s - 1‖ * ‖riemannZeta s‖ ≤ 20 * (‖s‖ + 2) ^ 4 := by
      have hT : 0 ≤ ‖s‖ := norm_nonneg s
      have hζ := zeta_sub_leading_le hsrepos hs1
      have hζ_le : ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + 2 * ‖s‖ := by
        have h1 : ‖riemannZeta s‖ ≤ ‖s‖ / s.re + ‖1 + 1 / (s - 1)‖ := by
          calc ‖riemannZeta s‖
              = ‖(riemannZeta s - (1 + 1 / (s - 1))) + (1 + 1 / (s - 1))‖ := by ring_nf
            _ ≤ ‖riemannZeta s - (1 + 1 / (s - 1))‖ + ‖1 + 1 / (s - 1)‖ := norm_add_le _ _
            _ ≤ ‖s‖ / s.re + ‖1 + 1 / (s - 1)‖ := by gcongr
        have h2 : ‖1 + 1 / (s - 1)‖ ≤ 1 + 1 / ‖s - 1‖ := by
          have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
          calc ‖1 + 1 / (s - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
            _ = 1 + 1 / ‖s - 1‖ := by
              rw [norm_one, norm_div, norm_one]
        have h3 : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
          rw [div_le_iff₀ hsrepos]
          nlinarith [norm_nonneg s]
        linarith
      have hne1 : 0 ≤ ‖s - 1‖ := norm_nonneg _
      have hpos1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
      have hsub : ‖s - 1‖ ≤ ‖s‖ + 1 := by
        calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖s‖ + 1 := by rw [norm_one]
      have hmul : ‖s‖ * ‖s - 1‖ * ‖riemannZeta s‖ ≤
          ‖s‖ * ‖s - 1‖ * (1 + 1 / ‖s - 1‖ + 2 * ‖s‖) :=
        mul_le_mul_of_nonneg_left hζ_le (by positivity)
      have heq : ‖s‖ * ‖s - 1‖ * (1 + 1 / ‖s - 1‖ + 2 * ‖s‖) =
          ‖s‖ * ‖s - 1‖ + ‖s‖ + 2 * ‖s‖ ^ 2 * ‖s - 1‖ := by
        field_simp [hpos1.ne']
      rw [heq] at hmul
      have hstep1 : ‖s‖ * ‖s - 1‖ + ‖s‖ + 2 * ‖s‖ ^ 2 * ‖s - 1‖ ≤
          ‖s‖ * (‖s‖ + 1) + ‖s‖ + 2 * ‖s‖ ^ 2 * (‖s‖ + 1) := by
        nlinarith [hT, hsub, hne1]
      have hstep2 : ‖s‖ * (‖s‖ + 1) + ‖s‖ + 2 * ‖s‖ ^ 2 * (‖s‖ + 1) ≤
          20 * (‖s‖ + 2) ^ 4 := by
        have hT2 : 2 ≤ ‖s‖ + 2 := by linarith
        nlinarith [sq_nonneg (‖s‖ + 2), pow_nonneg (by linarith : 0 ≤ ‖s‖ + 2) 3,
          pow_nonneg (by linarith : 0 ≤ ‖s‖ + 2) 4, sq_nonneg ‖s‖]
      linarith
    have hpoly_exp : 20 * (‖s‖ + 2) ^ 4 ≤ Real.exp (1000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := by
      have hpospoly : 0 < 20 * (‖s‖ + 2) ^ 4 := by positivity
      rw [← Real.exp_log hpospoly]
      apply Real.exp_le_exp.mpr
      have hlog20 : Real.log 20 ≤ 20 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20)
        linarith
      have hlog4pow : Real.log ((‖s‖ + 2) ^ 4) = 4 * Real.log (‖s‖ + 2) := by
        rw [Real.log_pow]; norm_num
      rw [Real.log_mul (by norm_num) (by positivity), hlog4pow]
      have hT : 0 ≤ ‖s‖ := norm_nonneg s
      have hL : 1 ≤ Real.log (‖s‖ + 4) := le_of_lt hlog1
      nlinarith [mul_le_mul_of_nonneg_left hlogT (by positivity : (0 : ℝ) ≤ 4)]
    have hexp_final : ‖(s * (s - 1) * completedRiemannZeta₀ s + 1) / 2‖ ≤
        (1 / 2 : ℝ) * (‖s‖ * ‖s - 1‖ * ‖riemannZeta s‖) * ‖Complex.Gammaℝ s‖ := by
      rw [hxi]
      have hnorm : ‖(s * (s - 1) * (riemannZeta s * Complex.Gammaℝ s)) / 2‖ =
          ‖s‖ * ‖s - 1‖ * ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ / 2 := by
        simp only [norm_div, norm_mul, Complex.norm_ofNat]
        ring
      rw [hnorm]
      ring_nf
      exact le_rfl
    have hfinal : (1 / 2 : ℝ) * (‖s‖ * ‖s - 1‖ * ‖riemannZeta s‖) * ‖Complex.Gammaℝ s‖ ≤
        (1 / 2 : ℝ) * (20 * (‖s‖ + 2) ^ 4) *
          Real.exp (1000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := by
      gcongr
    have hsmall : (1 / 2 : ℝ) * (20 * (‖s‖ + 2) ^ 4) ≤ 20 * (‖s‖ + 2) ^ 4 := by
      have : 0 ≤ (‖s‖ + 2) ^ 4 := by positivity
      nlinarith
    calc ‖(s * (s - 1) * completedRiemannZeta₀ s + 1) / 2‖
        ≤ (1 / 2 : ℝ) * (20 * (‖s‖ + 2) ^ 4) *
            Real.exp (1000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := hexp_final.trans hfinal
      _ ≤ (20 * (‖s‖ + 2) ^ 4) *
            Real.exp (1000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := by
          gcongr
      _ ≤ Real.exp (1000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) *
            Real.exp (1000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := by
          gcongr
      _ = Real.exp (2000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := by
          rw [← Real.exp_add]; ring_nf



private lemma blaschke_normSq_sub (R : ℝ) (u w : ℂ) :
    Complex.normSq ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w) -
        Complex.normSq ((R : ℂ) * (w - u)) =
      (R ^ 2 - Complex.normSq w) * (R ^ 2 - Complex.normSq u) := by
  simp only [pow_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_phi_le_one {R : ℝ} (hR : 0 < R) (u w : ℂ) (hu : ‖u‖ < R)
    (hw : ‖w‖ ≤ R) :
    ‖(R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)‖ ≤ 1 := by
  by_cases hA : (R : ℂ) ^ 2 - (starRingEnd ℂ) u * w = 0
  · rw [hA, div_zero, norm_zero]
    norm_num
  · rw [norm_div, div_le_one (norm_pos_iff.mpr hA)]
    have hid := blaschke_normSq_sub R u w
    have hu2 : Complex.normSq u ≤ R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg u) hu.le 2
    have hw2 : Complex.normSq w ≤ R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg w) hw 2
    have hprod : 0 ≤ (R ^ 2 - Complex.normSq w) * (R ^ 2 - Complex.normSq u) :=
      mul_nonneg (sub_nonneg.mpr hw2) (sub_nonneg.mpr hu2)
    have hsq : ‖(R : ℂ) * (w - u)‖ ^ 2 ≤
        ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) u * w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      linarith
    nlinarith [norm_nonneg ((R : ℂ) * (w - u)),
      norm_nonneg ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)]

private lemma norm_phi_half_le {R R2 : ℝ} (hR : 2 ≤ R) (hR2 : 2 * R < R2) (u : ℂ)
    (hu : ‖u‖ < R) :
    ‖(R2 : ℂ) * ((1 / 2 : ℂ) - u) / ((R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2))‖ ≤
      5 / 6 := by
  have hRpos : 0 < R := by linarith
  have hR2pos : 0 < R2 := by linarith
  by_cases hA : (R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2) = 0
  · rw [hA, div_zero, norm_zero]
    norm_num
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hA)]
    have hnum : ‖(R2 : ℂ) * ((1 / 2 : ℂ) - u)‖ ≤ R2 * (5 / 4 * R) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR2pos]
      have h1 : ‖(1 / 2 : ℂ) - u‖ ≤ 1 / 2 + ‖u‖ := by
        have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
          rw [norm_div, Complex.norm_ofNat, norm_one]
        simpa [hnorm] using norm_sub_le (1 / 2 : ℂ) u
      have h2 : 1 / 2 + ‖u‖ ≤ 5 / 4 * R := by nlinarith [norm_nonneg u, hu]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hR2pos.le
    have hden : R2 ^ 2 - R / 2 ≤
        ‖(R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2)‖ := by
      have htri := norm_sub_norm_le ((R2 : ℂ) ^ 2) ((starRingEnd ℂ) u * (1 / 2))
      have hnorm1 : ‖(R2 : ℂ) ^ 2‖ = R2 ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR2pos]
      have hnorm2 : ‖(starRingEnd ℂ) u * (1 / 2)‖ ≤ R / 2 := by
        rw [norm_mul, Complex.norm_conj]
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
          rw [norm_div, Complex.norm_ofNat, norm_one]
        rw [hhalf]
        nlinarith [hu]
      linarith
    have hstep : R2 * (5 / 4 * R) ≤ (5 / 6) * (R2 ^ 2 - R / 2) := by
      nlinarith [hR, hR2, hRpos, hR2pos]
    calc ‖(R2 : ℂ) * ((1 / 2 : ℂ) - u)‖
        ≤ R2 * (5 / 4 * R) := hnum
      _ ≤ (5 / 6) * (R2 ^ 2 - R / 2) := hstep
      _ ≤ (5 / 6) * ‖(R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2)‖ := by
          exact mul_le_mul_of_nonneg_left hden (by norm_num)

private lemma differentiableAt_phi {R : ℝ} (hR : 0 < R) (u : ℂ) (hu : ‖u‖ < R)
    (w : ℂ) (hw : ‖w‖ ≤ R) :
    DifferentiableAt ℂ (fun z : ℂ => (R : ℂ) * (z - u) /
      ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * z)) w := by
  have hden : (R : ℂ) ^ 2 - (starRingEnd ℂ) u * w ≠ 0 := by
    intro hzero
    have heq : (starRingEnd ℂ) u * w = (R : ℂ) ^ 2 := by linear_combination -hzero
    have hlt : ‖(starRingEnd ℂ) u * w‖ < ‖(R : ℂ) ^ 2‖ := by
      rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
      have h1 : ‖u‖ * ‖w‖ ≤ ‖u‖ * R := mul_le_mul_of_nonneg_left hw (norm_nonneg u)
      have h2 : ‖u‖ * R < R * R := by nlinarith [hu, hR]
      linarith
    rw [← heq] at hlt
    exact lt_irrefl _ hlt
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (R : ℂ) * (z - u)) w :=
    (differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (R : ℂ) ^ 2 - (starRingEnd ℂ) u * z) w :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  exact h1.div h2 hden

private lemma logDeriv_phi {R : ℝ} (hR : 0 < R) (u w : ℂ) (hw : w ≠ u)
    (hden : (R : ℂ) ^ 2 - (starRingEnd ℂ) u * w ≠ 0) :
    logDeriv (fun z : ℂ => (R : ℂ) * (z - u) /
        ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * z)) w
      = 1 / (w - u) + (starRingEnd ℂ) u / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w) := by
  have hnum_ne : (R : ℂ) * (w - u) ≠ 0 := by
    refine mul_ne_zero ?_ (sub_ne_zero.mpr hw)
    exact_mod_cast hR.ne'
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (R : ℂ) * (z - u)) w :=
    (differentiableAt_const _).mul ((differentiableAt_id).sub (differentiableAt_const _))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (R : ℂ) ^ 2 - (starRingEnd ℂ) u * z) w :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  have hdiv := logDeriv_div (f := fun z : ℂ => (R : ℂ) * (z - u))
    (g := fun z : ℂ => (R : ℂ) ^ 2 - (starRingEnd ℂ) u * z) w hnum_ne hden h1 h2
  rw [show (fun z : ℂ => (R : ℂ) * (z - u) /
        ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * z))
      = (fun z : ℂ => (R : ℂ) * (z - u)) /
        (fun z : ℂ => (R : ℂ) ^ 2 - (starRingEnd ℂ) u * z) from rfl, hdiv]
  have hf : logDeriv (fun z : ℂ => (R : ℂ) * (z - u)) w = 1 / (w - u) := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - u)) (R : ℂ) w := by
      have h := ((hasDerivAt_id w).sub_const u).const_mul (R : ℂ)
      simpa using h
    rw [hd.deriv]
    field_simp [hR.ne', sub_ne_zero.mpr hw]
  have hg : logDeriv (fun z : ℂ => (R : ℂ) ^ 2 - (starRingEnd ℂ) u * z) w
      = (-(starRingEnd ℂ) u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w) := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - (starRingEnd ℂ) u * z)
        (-(starRingEnd ℂ) u) w := by
      exact (hasDerivAt_const_mul (x := w) ((starRingEnd ℂ) u)).const_sub ((R : ℂ) ^ 2)
    rw [hd.deriv]
  rw [hf, hg]
  field_simp [hden]
  ring


private lemma differentiableAt_Gammaℝ_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gammaℝ z := by
  have hinv : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) z :=
    Complex.differentiable_Gammaℝ_inv z
  have hne : (Complex.Gammaℝ z)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz)
  have hcomp : DifferentiableAt ℂ (fun s : ℂ => ((Complex.Gammaℝ s)⁻¹)⁻¹) z := by
    exact (differentiableAt_inv (x := (Complex.Gammaℝ z)⁻¹) hne).comp z hinv
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with s hs
  exact (inv_inv (Complex.Gammaℝ s)).symm

private lemma analyticAt_Gammaℝ_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.Gammaℝ z := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hdiff : DifferentiableOn ℂ Complex.Gammaℝ {s : ℂ | 0 < s.re} :=
    fun s hs => (differentiableAt_Gammaℝ_of_re_pos hs).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hz)

private lemma differentiable_xi :
    Differentiable ℂ (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => s * (s - 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const _))
  have h2 : DifferentiableAt ℂ completedRiemannZeta₀ s :=
    differentiable_completedZeta₀.differentiableAt
  exact ((h1.mul h2).add (differentiableAt_const _)).div_const 2

private lemma xi_even (s : ℂ) :
    ((1 - s) * (1 - s - 1) * completedRiemannZeta₀ (1 - s) + 1) / 2 =
      (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 := by
  rw [completedRiemannZeta₀_one_sub s]
  ring

private lemma deriv_xi_one :
    deriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) 1 =
      ((1 + ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ)) / 2 := by
  have hd0 : DifferentiableAt ℂ completedRiemannZeta₀ 1 :=
    differentiable_completedZeta₀.differentiableAt
  have hpoly : HasDerivAt (fun s : ℂ => s * (s - 1)) 1 1 := by
    have h : HasDerivAt (fun s : ℂ => s * (s - 1))
        (1 * (1 - 1) + 1 * (1 - 0)) 1 :=
      (hasDerivAt_id' (x := (1 : ℂ))).mul
        ((hasDerivAt_id' (x := (1 : ℂ))).sub
          (hasDerivAt_const (x := (1 : ℂ)) (c := (1 : ℂ))))
    simpa using h
  have hmul : HasDerivAt (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s)
      (1 * completedRiemannZeta₀ 1 + (1 * (1 - 1)) * deriv completedRiemannZeta₀ 1) 1 :=
    hpoly.mul hd0.hasDerivAt
  have hadd : HasDerivAt (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1)
      (1 * completedRiemannZeta₀ 1 + (1 * (1 - 1)) * deriv completedRiemannZeta₀ 1 + 0) 1 :=
    hmul.add (hasDerivAt_const (1 : ℂ) (1 : ℂ))
  have hfin := hadd.div_const (2 : ℂ)
  rw [hfin.deriv]
  rw [completedRiemannZeta₀_one]
  have hlog : Complex.log (4 * (Real.pi : ℂ)) = ((Real.log (4 * Real.pi) : ℝ) : ℂ) := by
    rw [show (4 : ℂ) * (Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_log (by positivity)]
  rw [hlog]
  push_cast
  ring

private lemma deriv_f_center :
    deriv (fun w : ℂ => (((1 / 2 + w) * ((1 / 2 + w) - 1) *
        completedRiemannZeta₀ (1 / 2 + w) + 1) / 2)) (1 / 2) =
      ((1 + ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ)) / 2 := by
  have hshift : HasDerivAt (fun w : ℂ => (1 / 2) + w) 1 (1 / 2) := by
    exact (hasDerivAt_id' (x := (1 / 2 : ℂ))).const_add (1 / 2 : ℂ)
  have hξ : HasDerivAt (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)
      (deriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) 1) 1 :=
    (differentiable_xi.differentiableAt (x := (1 : ℂ))).hasDerivAt
  have hξ' : HasDerivAt (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)
      (deriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) 1)
      ((1 / 2 : ℂ) + 1 / 2) := by
    have hsum : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
    rw [hsum]; exact hξ
  have hcomp : HasDerivAt (fun w : ℂ => (((1 / 2 + w) * ((1 / 2 + w) - 1) *
      completedRiemannZeta₀ (1 / 2 + w) + 1) / 2))
      (deriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) 1 * 1) (1 / 2) := by
    simpa only [Function.comp_def] using hξ'.comp (1 / 2 : ℂ) hshift
  rw [hcomp.deriv, deriv_xi_one]
  ring

private lemma even_analyticOrderNatAt_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (heven : ∀ w, f (-w) = f w) (hne : f ≠ 0) :
    Even (analyticOrderNatAt f 0) := by
  have hanal : ∀ z : ℂ, AnalyticAt ℂ f z := fun z =>
    (analyticOnNhd_univ_iff_differentiable.mpr hf) z (Set.mem_univ z)
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    exact hne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (f := f) 0 hanal).mp h)
  set m := analyticOrderNatAt f 0 with hmdef
  have hm : analyticOrderAt f 0 = (m : ℕ∞) := (Nat.cast_analyticOrderNatAt htop).symm
  have hderiv : iteratedDeriv m f 0 ≠ 0 :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf := hanal 0)).mp hm).2
  have hiter : iteratedDeriv m (fun x : ℂ => f (-x)) 0 = iteratedDeriv m f 0 := by
    rw [show (fun x : ℂ => f (-x)) = f from funext heven]
  rw [iteratedDeriv_comp_neg m f 0] at hiter
  simp only [neg_zero, smul_eq_mul] at hiter
  by_contra hodd
  have hodd' : Odd m := Nat.not_even_iff_odd.mp hodd
  have hneg1 : (-1 : ℂ) ^ m = -1 := by
    obtain ⟨k, hk⟩ := hodd'
    rw [hk, pow_add, pow_mul]
    norm_num
  rw [hneg1, neg_one_mul] at hiter
  have h2 : (2 : ℂ) * iteratedDeriv m f 0 = 0 := by
    linear_combination -hiter
  exact hderiv ((mul_eq_zero.mp h2).resolve_left (by norm_num))

private lemma analyticOrderNatAt_neg {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (heven : ∀ w, f (-w) = f w) (z : ℂ) :
    analyticOrderNatAt f (-z) = analyticOrderNatAt f z := by
  have hg_an : AnalyticAt ℂ (fun w : ℂ => -w) (-z) := by
    have h : AnalyticAt ℂ (fun w : ℂ => (0 : ℂ) - w) (-z) :=
      (analyticAt_const (x := (-z)) (v := (0 : ℂ))).sub (analyticAt_id (z := (-z)))
    simpa using h
  have hg_deriv : deriv (fun w : ℂ => -w) (-z) ≠ 0 := by
    have h : HasDerivAt (fun w : ℂ => -w) (-1) (-z) := by
      simpa using (hasDerivAt_neg (-z))
    rw [h.deriv]
    norm_num
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun w : ℂ => -w)
    (z₀ := -z) hg_an hg_deriv
  have hfun : (f ∘ fun w : ℂ => -w) = f := funext heven
  rw [hfun, neg_neg] at h
  exact congrArg ENat.toNat h

private lemma analyticOrderNatAt_f_eq_zeta {z : ℂ} (hre : 0 < z.re) (hre1 : z.re < 1) :
    analyticOrderNatAt (fun w : ℂ =>
      (((1 / 2 + w) * ((1 / 2 + w) - 1) * completedRiemannZeta₀ (1 / 2 + w) + 1) / 2))
      (z - 1 / 2) = analyticOrderNatAt riemannZeta z := by
  let ξ : ℂ → ℂ := fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
  let f : ℂ → ℂ := fun w => ξ (1 / 2 + w)
  have hf_eq : (fun w : ℂ => (((1 / 2 + w) * ((1 / 2 + w) - 1) *
      completedRiemannZeta₀ (1 / 2 + w) + 1) / 2)) = f := rfl
  rw [hf_eq]
  have hg_an : AnalyticAt ℂ (fun w : ℂ => (1 / 2) + w) (z - 1 / 2) := by
    have h : AnalyticAt ℂ (fun w : ℂ => (1 / 2 : ℂ) + w) (z - 1 / 2) :=
      (analyticAt_const (x := (z - 1 / 2)) (v := (1 / 2 : ℂ))).add
        (analyticAt_id (z := (z - 1 / 2)))
    exact h
  have hg_deriv : deriv (fun w : ℂ => (1 / 2) + w) (z - 1 / 2) ≠ 0 := by
    have h : HasDerivAt (fun w : ℂ => (1 / 2) + w) 1 (z - 1 / 2) := by
      exact (hasDerivAt_id' (x := (z - 1 / 2))).const_add (1 / 2 : ℂ)
    rw [h.deriv]
    norm_num
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := ξ) (g := fun w : ℂ => (1 / 2) + w)
    (z₀ := z - 1 / 2) hg_an hg_deriv
  have hcomp' : analyticOrderAt f (z - 1 / 2) = analyticOrderAt ξ z := by
    have harg : (1 / 2) + (z - 1 / 2) = z := by ring
    simpa [f, Function.comp_def, harg] using hcomp
  have hz0 : z ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hz1 : z ≠ 1 := by intro h; rw [h] at hre1; simp at hre1
  have hΓan : AnalyticAt ℂ Complex.Gammaℝ z := analyticAt_Gammaℝ_of_re_pos hre
  have hu_an : AnalyticAt ℂ (fun s : ℂ => (s * (s - 1) / 2) * Complex.Gammaℝ s) z := by
    have hpoly : AnalyticAt ℂ (fun s : ℂ => s * (s - 1) / 2) z := by
      have h1 : AnalyticAt ℂ (fun s : ℂ => s) z := analyticAt_id
      have h2 : AnalyticAt ℂ (fun s : ℂ => s - 1) z := analyticAt_id.sub analyticAt_const
      exact (h1.mul h2).div (analyticAt_const (v := (2 : ℂ))) (by norm_num)
    exact hpoly.mul hΓan
  have hu_ne : ((z * (z - 1) / 2) * Complex.Gammaℝ z) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) ?_) ?_
    · norm_num
    · exact Complex.Gammaℝ_ne_zero_of_re_pos hre
  have hu_order : analyticOrderAt (fun s : ℂ => (s * (s - 1) / 2) * Complex.Gammaℝ s) z = 0 :=
    (hu_an.analyticOrderAt_eq_zero).mpr hu_ne
  have heq_near : ξ =ᶠ[𝓝 z] fun s : ℂ =>
      ((s * (s - 1) / 2) * Complex.Gammaℝ s) * riemannZeta s := by
    filter_upwards [eventually_ne_nhds hz0, eventually_ne_nhds hz1,
      (isOpen_lt continuous_const continuous_re).mem_nhds hre] with s hs0 hs1 hsre
    have hΓne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
    have hζ := riemannZeta_def_of_ne_zero hs0
    have hΛ := completedRiemannZeta_eq s
    simp only [ξ]
    rw [hζ, hΛ]
    field_simp [hs0, hs1, hΓne]
    ring
  have horderξ : analyticOrderAt ξ z =
      analyticOrderAt (fun s : ℂ => ((s * (s - 1) / 2) * Complex.Gammaℝ s) * riemannZeta s) z :=
    analyticOrderAt_congr heq_near
  have hζan : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simp [hz1])
  have hmul := analyticOrderAt_mul hu_an hζan
  have horderζ : analyticOrderAt (fun s : ℂ =>
      ((s * (s - 1) / 2) * Complex.Gammaℝ s) * riemannZeta s) z
      = analyticOrderAt riemannZeta z := by
    change analyticOrderAt ((fun s : ℂ => (s * (s - 1) / 2) * Complex.Gammaℝ s) *
      riemannZeta) z = _
    rw [hmul, hu_order, zero_add]
  have hcomp_nat : analyticOrderNatAt f (z - 1 / 2) = (analyticOrderAt ξ z).toNat := by
    have := congrArg ENat.toNat hcomp'
    simpa [analyticOrderNatAt, f] using this
  rw [hcomp_nat, horderξ, horderζ]
  rfl

private lemma exists_zero_free_circle (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (a : ℝ) (ha : 0 < a) :
    ∃ r ∈ Set.Ioo a (a + 1), ∀ w : ℂ, ‖w‖ = r → f w ≠ 0 := by
  have hanal : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_univ_iff_differentiable.mpr hf
  have hmer : MeromorphicOn f (Metric.closedBall 0 (a + 2)) := by
    intro x hx
    exact hanal.meromorphicOn x (Set.mem_univ x)
  have hfin := MeromorphicOn.divisor_ball_support_finite (f := f) (R := a + 2) hmer
  let F : Finset ℝ := hfin.toFinset.image (fun u : ℂ => ‖u‖)
  have hIoo : (Set.Ioo a (a + 1)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨r, hrIoo, hrF⟩ := hIoo.exists_notMem_finset F
  refine ⟨r, hrIoo, ?_⟩
  intro w hw heq
  apply hrF
  apply Finset.mem_image.mpr
  refine ⟨w, ?_, hw⟩
  rw [Set.Finite.mem_toFinset]
  have hwball : w ∈ Metric.ball 0 (a + 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hrlt : r < a + 1 := hrIoo.2
    rw [hw]; linarith
  have hfball : MeromorphicOn f (Metric.ball 0 (a + 2)) := by
    intro x hx
    exact hmer x (Metric.ball_subset_closedBall hx)
  rw [Function.mem_support, MeromorphicOn.divisor_apply hfball hwball]
  have han_w : AnalyticAt ℂ f w := hanal w (Set.mem_univ w)
  have hord_ne_top : analyticOrderAt f w ≠ ⊤ := by
    intro h
    exact hne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (f := f) w
      (fun z => hanal z (Set.mem_univ z))).mp h)
  have hm_ne : analyticOrderNatAt f w ≠ 0 := by
    intro hm0
    have hord0 : analyticOrderAt f w = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hord_ne_top, hm0]
      rfl
    exact (analyticOrderAt_eq_zero.mp hord0).resolve_left (by
      intro hna; exact hna han_w) heq
  rw [han_w.meromorphicOrderAt_eq]
  have hcast : analyticOrderAt f w = ((analyticOrderNatAt f w : ℕ) : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hord_ne_top).symm
  rw [hcast]
  simp only [ENat.map_coe, WithTop.untop₀_coe, ne_eq, Int.natCast_eq_zero]
  exact hm_ne


private lemma phi_den_ne_zero {R : ℝ} (hR : 0 < R) {u w : ℂ} (hu : ‖u‖ < R)
    (hw : ‖w‖ ≤ R) :
    (R : ℂ) ^ 2 - (starRingEnd ℂ) u * w ≠ 0 := by
  intro hzero
  have heq : (starRingEnd ℂ) u * w = (R : ℂ) ^ 2 := by linear_combination -hzero
  have hlt : ‖(starRingEnd ℂ) u * w‖ < ‖(R : ℂ) ^ 2‖ := by
    rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
    have h1 : ‖u‖ * ‖w‖ ≤ ‖u‖ * R := mul_le_mul_of_nonneg_left hw (norm_nonneg u)
    have h2 : ‖u‖ * R < R * R := by nlinarith [hu, hR]
    linarith
  rw [← heq] at hlt
  exact lt_irrefl _ hlt

private lemma canonicalFactor_inv_eq (R : ℝ) (u w : ℂ) :
    (Complex.canonicalFactor R u w)⁻¹ =
      (R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w) := by
  rw [Complex.canonicalFactor_apply]
  by_cases hA : (R : ℂ) ^ 2 - (starRingEnd ℂ) u * w = 0
  · simp [hA]
  · by_cases hB : (R : ℂ) * (w - u) = 0
    · simp [hB]
    · field_simp [hA, hB]

private lemma phi_neg_formula (R : ℝ) (u w : ℂ) :
    (R : ℂ) * ((-w) - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * (-w))
      = - ((R : ℂ) * (w - (-u)) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) (-u) * w)) := by
  rw [map_neg]
  have h1 : (-w) - u = -(w + u) := by ring
  have h2 : (R : ℂ) ^ 2 - (starRingEnd ℂ) u * (-w) =
      (R : ℂ) ^ 2 - -(starRingEnd ℂ) u * w := by ring
  have h3 : w - (-u) = w + u := by ring
  have h4 : (R : ℂ) ^ 2 - -(starRingEnd ℂ) u * w =
      (R : ℂ) ^ 2 + (starRingEnd ℂ) u * w := by ring
  rw [h1, h3, h4]
  rw [show (R : ℂ) ^ 2 - (starRingEnd ℂ) u * (-w) = (R : ℂ) ^ 2 + (starRingEnd ℂ) u * w by ring]
  rw [show (R : ℂ) * -(w + u) = -((R : ℂ) * (w + u)) by ring]
  rw [neg_div]

private lemma neg_neg_finset_image (Z : Finset ℂ) (hsym : ∀ u ∈ Z, -u ∈ Z) :
    Z.image (fun u : ℂ => -u) = Z := by
  ext v
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hsym u hu
  · intro hv
    exact ⟨-v, by simpa using hsym v hv, by simp⟩

private lemma blaschke_prod_even (R : ℝ) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hsym : ∀ u ∈ Z, -u ∈ Z) (hmsym : ∀ u ∈ Z, m (-u) = m u)
    (heven_sum : Even (∑ u ∈ Z, m u)) (w : ℂ) :
    (∏ u ∈ Z, ((R : ℂ) * ((-w) - u) /
        ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * (-w))) ^ (m u))
      = ∏ u ∈ Z, ((R : ℂ) * (w - u) /
        ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^ (m u) := by
  let φ : ℂ → ℂ → ℂ := fun u w => (R : ℂ) * (w - u) /
    ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)
  have hstep : ∀ u ∈ Z, φ u (-w) ^ (m u) = (-1 : ℂ) ^ (m u) * φ (-u) w ^ (m u) := by
    intro u hu
    have h1 : φ u (-w) = - φ (-u) w := by
      simp only [φ]
      exact phi_neg_formula R u w
    rw [h1, neg_eq_neg_one_mul, mul_pow]
  have hprod : (∏ u ∈ Z, φ u (-w) ^ (m u)) =
      (-1 : ℂ) ^ (∑ u ∈ Z, m u) * (∏ u ∈ Z, φ (-u) w ^ (m u)) := by
    calc (∏ u ∈ Z, φ u (-w) ^ (m u))
        = ∏ u ∈ Z, ((-1 : ℂ) ^ (m u) * φ (-u) w ^ (m u)) :=
          Finset.prod_congr rfl fun u hu => hstep u hu
      _ = (∏ u ∈ Z, (-1 : ℂ) ^ (m u)) * (∏ u ∈ Z, φ (-u) w ^ (m u)) := by
          rw [Finset.prod_mul_distrib]
      _ = (-1 : ℂ) ^ (∑ u ∈ Z, m u) * (∏ u ∈ Z, φ (-u) w ^ (m u)) := by
          rw [Finset.prod_pow_eq_pow_sum]
  have hreindex : (∏ u ∈ Z, φ (-u) w ^ (m u)) = ∏ u ∈ Z, φ u w ^ (m u) := by
    have himg := neg_neg_finset_image Z hsym
    have hinj : Function.Injective (fun u : ℂ => -u) := neg_injective
    calc (∏ u ∈ Z, φ (-u) w ^ (m u))
        = ∏ u ∈ Z, φ (-u) w ^ (m (-u)) := by
            apply Finset.prod_congr rfl
            intro u hu
            rw [hmsym u hu]
      _ = ∏ v ∈ Z.image (fun u : ℂ => -u), φ v w ^ (m v) := by
            rw [Finset.prod_image (fun a _ b _ hab => hinj hab)]
      _ = ∏ v ∈ Z, φ v w ^ (m v) := by rw [himg]
  rw [hprod, hreindex, heven_sum.neg_one_pow, one_mul]

private lemma norm_phi_reflect_pair_le {R : ℝ} (hR : 2 ≤ R) {u : ℂ} (hu : ‖u‖ < R) :
    ‖(starRingEnd ℂ) u / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2)) +
      (starRingEnd ℂ) (-u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) (-u) * (1 / 2))‖ ≤
      2 / R ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hw : ‖(1 / 2 : ℂ)‖ ≤ R := by
    rw [norm_div, Complex.norm_ofNat, norm_one]
    linarith
  have hden1 : (R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2) ≠ 0 :=
    phi_den_ne_zero hRpos hu hw
  have hden2 : (R : ℂ) ^ 2 - (starRingEnd ℂ) (-u) * (1 / 2) ≠ 0 :=
    phi_den_ne_zero hRpos (by simpa using hu) hw
  have hsum_eq : (starRingEnd ℂ) u / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2)) +
      (starRingEnd ℂ) (-u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) (-u) * (1 / 2))
      = ((starRingEnd ℂ) u) ^ 2 /
        ((R : ℂ) ^ 4 - ((starRingEnd ℂ) u) ^ 2 / 4) := by
    have hB : (R : ℂ) ^ 2 + (starRingEnd ℂ) u * (1 / 2) ≠ 0 := by
      have := hden2
      rwa [map_neg, neg_mul, sub_neg_eq_add] at this
    have hA : (2 : ℂ) * (R : ℂ) ^ 2 - (starRingEnd ℂ) u ≠ 0 := by
      intro h0
      apply hden1
      have hEq : (R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2) =
          ((2 : ℂ) * (R : ℂ) ^ 2 - (starRingEnd ℂ) u) / 2 := by ring
      rw [hEq, h0]
      simp
    have hB2 : (2 : ℂ) * (R : ℂ) ^ 2 + (starRingEnd ℂ) u ≠ 0 := by
      intro h0
      apply hB
      have hEq : (R : ℂ) ^ 2 + (starRingEnd ℂ) u * (1 / 2) =
          ((2 : ℂ) * (R : ℂ) ^ 2 + (starRingEnd ℂ) u) / 2 := by ring
      rw [hEq, h0]
      simp
    have h1 : (R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2) =
        ((2 : ℂ) * (R : ℂ) ^ 2 - (starRingEnd ℂ) u) / 2 := by ring
    have h2 : (R : ℂ) ^ 2 - (-(starRingEnd ℂ) u) * (1 / 2) =
        ((2 : ℂ) * (R : ℂ) ^ 2 + (starRingEnd ℂ) u) / 2 := by ring
    have h3 : (R : ℂ) ^ 4 - ((starRingEnd ℂ) u) ^ 2 / 4 =
        (((2 : ℂ) * (R : ℂ) ^ 2 - (starRingEnd ℂ) u) *
          ((2 : ℂ) * (R : ℂ) ^ 2 + (starRingEnd ℂ) u)) / 4 := by ring
    have hA' : ((2 : ℂ) * (R : ℂ) ^ 2 - (starRingEnd ℂ) u) / 2 ≠ 0 :=
      div_ne_zero hA (by norm_num)
    have hB' : ((2 : ℂ) * (R : ℂ) ^ 2 + (starRingEnd ℂ) u) / 2 ≠ 0 :=
      div_ne_zero hB2 (by norm_num)
    have hP' : (((2 : ℂ) * (R : ℂ) ^ 2 - (starRingEnd ℂ) u) *
        ((2 : ℂ) * (R : ℂ) ^ 2 + (starRingEnd ℂ) u)) / 4 ≠ 0 :=
      div_ne_zero (mul_ne_zero hA hB2) (by norm_num)
    simp only [map_neg]
    rw [h1, h2, h3]
    field_simp [hA', hB', hP']
    ring
  rw [hsum_eq, norm_div]
  have hnum : ‖((starRingEnd ℂ) u) ^ 2‖ = ‖u‖ ^ 2 := by
    rw [norm_pow, Complex.norm_conj]
  have hden_lower : R ^ 4 - ‖u‖ ^ 2 / 4 ≤
      ‖(R : ℂ) ^ 4 - ((starRingEnd ℂ) u) ^ 2 / 4‖ := by
    have htri := norm_sub_norm_le ((R : ℂ) ^ 4) (((starRingEnd ℂ) u) ^ 2 / 4)
    have h1 : ‖(R : ℂ) ^ 4‖ = R ^ 4 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
    have h2 : ‖((starRingEnd ℂ) u) ^ 2 / 4‖ = ‖u‖ ^ 2 / 4 := by
      rw [norm_div, norm_pow, Complex.norm_conj, Complex.norm_ofNat]
    linarith
  have hdenpos : 0 < R ^ 4 - ‖u‖ ^ 2 / 4 := by
    have hu2 : ‖u‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg u, hu]
    have hR2 : 0 < R ^ 2 := by positivity
    have hprod : 0 < R ^ 2 * (R ^ 2 - 1 / 4) := mul_pos hR2 (by nlinarith)
    nlinarith [hu2, hprod]
  rw [hnum]
  calc ‖u‖ ^ 2 / ‖(R : ℂ) ^ 4 - ((starRingEnd ℂ) u) ^ 2 / 4‖
      ≤ ‖u‖ ^ 2 / (R ^ 4 - ‖u‖ ^ 2 / 4) := by
        exact div_le_div_of_nonneg_left (sq_nonneg _) hdenpos hden_lower
    _ ≤ 2 / R ^ 2 := by
        rw [div_le_div_iff₀ hdenpos (by positivity)]
        have hu2 : ‖u‖ ^ 2 ≤ R ^ 2 := by
          have := hu.le
          nlinarith [norm_nonneg u]
        have hprod : ‖u‖ ^ 2 * R ^ 2 ≤ R ^ 2 * R ^ 2 :=
          mul_le_mul_of_nonneg_right hu2 (sq_nonneg R)
        have hR2 : (1 / 2 : ℝ) ≤ R ^ 2 := by nlinarith
        have h2 : R ^ 4 ≤ 2 * (R ^ 4 - ‖u‖ ^ 2 / 4) := by
          have hR4 : R ^ 4 = R ^ 2 * R ^ 2 := by ring
          nlinarith [hR2, hu2, sq_nonneg R]
        nlinarith [hprod, h2]

private lemma blaschke_E_bound {R : ℝ} (hR : 2 ≤ R) (Z : Finset ℂ) (m : ℂ → ℕ)
    (huZ : ∀ u ∈ Z, ‖u‖ < R) (hsym : ∀ u ∈ Z, -u ∈ Z)
    (hmsym : ∀ u ∈ Z, m (-u) = m u) :
    ‖∑ u ∈ Z, (m u : ℂ) * ((starRingEnd ℂ) u /
        ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2)))‖ ≤
      (∑ u ∈ Z, (m u : ℝ)) / R ^ 2 := by
  let g : ℂ → ℂ := fun u => (starRingEnd ℂ) u /
    ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2))
  have hreindex : (∑ u ∈ Z, (m u : ℂ) * g u) =
      ∑ u ∈ Z, (m u : ℂ) * g (-u) := by
    have himg := neg_neg_finset_image Z hsym
    have h1 : (∑ u ∈ Z, (m u : ℂ) * g (-u)) =
        ∑ u ∈ Z.image (fun x : ℂ => -x), (m u : ℂ) * g (-u) := by rw [himg]
    rw [h1, Finset.sum_image (fun a _ b _ hab => neg_injective hab)]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hmsym u hu, neg_neg]
  have hEeq : (∑ u ∈ Z, (m u : ℂ) * g u) =
      (1 / 2 : ℂ) * ∑ u ∈ Z, (m u : ℂ) * (g u + g (-u)) := by
    have h2 : (∑ u ∈ Z, (m u : ℂ) * (g u + g (-u))) =
        (∑ u ∈ Z, (m u : ℂ) * g u) + ∑ u ∈ Z, (m u : ℂ) * g (-u) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    rw [h2, ← hreindex]
    ring
  rw [hEeq, norm_mul, norm_div, Complex.norm_ofNat, norm_one]
  have hsum_bound : ‖∑ u ∈ Z, (m u : ℂ) * (g u + g (-u))‖ ≤
      (2 / R ^ 2) * ∑ u ∈ Z, (m u : ℝ) := by
    calc ‖∑ u ∈ Z, (m u : ℂ) * (g u + g (-u))‖
        ≤ ∑ u ∈ Z, ‖(m u : ℂ) * (g u + g (-u))‖ := norm_sum_le _ _
      _ = ∑ u ∈ Z, (m u : ℝ) * ‖g u + g (-u)‖ := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [norm_mul, Complex.norm_natCast]
      _ ≤ ∑ u ∈ Z, (m u : ℝ) * (2 / R ^ 2) := by
          apply Finset.sum_le_sum
          intro u hu
          exact mul_le_mul_of_nonneg_left (norm_phi_reflect_pair_le hR (huZ u hu)) (Nat.cast_nonneg _)
      _ = (2 / R ^ 2) * ∑ u ∈ Z, (m u : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u hu
          ring
  calc (1 / 2 : ℝ) * ‖∑ u ∈ Z, (m u : ℂ) * (g u + g (-u))‖
      ≤ (1 / 2 : ℝ) * ((2 / R ^ 2) * ∑ u ∈ Z, (m u : ℝ)) := by
        gcongr
    _ = (∑ u ∈ Z, (m u : ℝ)) / R ^ 2 := by ring

private lemma logDeriv_blaschke_prod (R : ℝ) (hR : 0 < R) (Z : Finset ℂ) (m : ℂ → ℕ)
    (huZ : ∀ u ∈ Z, ‖u‖ < R) (hw0 : ‖(1 / 2 : ℂ)‖ ≤ R)
    (hu0 : ∀ u ∈ Z, u ≠ (1 / 2 : ℂ)) :
    logDeriv (fun w : ℂ => ∏ u ∈ Z,
      ((R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^ (m u)) (1 / 2)
      = ∑ u ∈ Z, (m u : ℂ) * (1 / ((1 / 2 : ℂ) - u) +
          (starRingEnd ℂ) u / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2))) := by
  have hfun : (fun w : ℂ => ∏ u ∈ Z,
      ((R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^ (m u)) =
      ∏ u ∈ Z, fun w : ℂ => ((R : ℂ) * (w - u) /
        ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^ (m u) := by
    funext w
    exact (Finset.prod_apply w Z (fun u w : ℂ =>
      ((R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^ (m u))).symm
  rw [hfun]
  rw [logDeriv_prod]
  · apply Finset.sum_congr rfl
    intro u hu
    have hdiff := differentiableAt_phi hR u (huZ u hu) (1 / 2) hw0
    have hden := phi_den_ne_zero hR (u := u) (w := (1 / 2 : ℂ)) (huZ u hu) hw0
    have hne : (R : ℂ) * ((1 / 2 : ℂ) - u) /
        ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2)) ≠ 0 := by
      refine div_ne_zero ?_ hden
      refine mul_ne_zero ?_ (sub_ne_zero.mpr ?_)
      · exact_mod_cast hR.ne'
      · exact (hu0 u hu).symm
    rw [logDeriv_fun_pow hdiff (m u), logDeriv_phi hR u (1 / 2) (by
      intro h; exact (hu0 u hu) h.symm) hden]
  · intro u hu
    have hden := phi_den_ne_zero hR (u := u) (w := (1 / 2 : ℂ)) (huZ u hu) hw0
    exact pow_ne_zero _ (div_ne_zero (mul_ne_zero (by exact_mod_cast hR.ne')
      (sub_ne_zero.mpr (by intro h; exact (hu0 u hu) h.symm))) hden)
  · intro u hu
    exact (differentiableAt_phi hR u (huZ u hu) (1 / 2) hw0).pow (m u)

private lemma exists_int_shift_Ioc (x : ℝ) :
    ∃ k : ℤ, -Real.pi < x + (k : ℝ) * (2 * Real.pi) ∧
      x + (k : ℝ) * (2 * Real.pi) ≤ Real.pi := by
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨Int.floor ((-Real.pi - x) / (2 * Real.pi)) + 1, ?_, ?_⟩
  · have hlt : (-Real.pi - x) / (2 * Real.pi) <
        ((Int.floor ((-Real.pi - x) / (2 * Real.pi)) + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.lt_floor_add_one ((-Real.pi - x) / (2 * Real.pi))
    have hmul := (div_lt_iff₀ hpi).mp hlt
    push_cast at hmul ⊢
    linarith
  · have hle : ((Int.floor ((-Real.pi - x) / (2 * Real.pi)) : ℤ) : ℝ) ≤
        (-Real.pi - x) / (2 * Real.pi) := by
      exact_mod_cast Int.floor_le ((-Real.pi - x) / (2 * Real.pi))
    have hmul := (le_div_iff₀ hpi).mp hle
    push_cast at hmul ⊢
    nlinarith

private lemma untop₀_map_cast_analyticOrderAt (f : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (htop : analyticOrderAt f z ≠ ⊤) :
    ((analyticOrderAt f z).map Nat.cast).untop₀ = (analyticOrderNatAt f z : ℤ) := by
  have hcast : analyticOrderAt f z = ((analyticOrderNatAt f z : ℕ) : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt htop).symm
  rw [hcast]
  simp

private theorem exists_blaschke_factor
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (R : ℝ) (hR : 0 < R) (hcircle : ∀ w : ℂ, ‖w‖ = R → f w ≠ 0) :
    ∃ (Z : Finset ℂ) (g : ℂ → ℂ),
      (∀ w : ℂ, ‖w‖ ≤ R → f w =
        (∏ u ∈ Z, ((R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^
            (analyticOrderNatAt f u)) * g w) ∧
      (∀ w : ℂ, ‖w‖ ≤ R → g w ≠ 0) ∧
      AnalyticOnNhd ℂ g (Metric.closedBall 0 R) ∧
      (∀ u ∈ Z, ‖u‖ < R ∧ analyticOrderNatAt f u ≠ 0) ∧
      (∀ u : ℂ, u ∈ Z ↔ ‖u‖ < R ∧ f u = 0) := by
  have hanal : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_univ_iff_differentiable.mpr hf
  have hanal_univ : ∀ z : ℂ, AnalyticAt ℂ f z := fun z => hanal z (Set.mem_univ z)
  have hmer : MeromorphicOn f (Metric.closedBall 0 R) := by
    intro x hx
    exact hanal.meromorphicOn x (Set.mem_univ x)
  have hmer_ball : MeromorphicOn f (Metric.ball 0 R) := by
    intro x hx
    exact hmer x (Metric.ball_subset_closedBall hx)
  let d := MeromorphicOn.divisor f (Metric.ball 0 R)
  have hfin : d.support.Finite := hmer.divisor_ball_support_finite
  let Z : Finset ℂ := hfin.toFinset
  have hZ_mem_supp : ∀ u : ℂ, u ∈ Z ↔ u ∈ d.support := by
    intro u
    simp [Z, hfin]
  have hfinite_order : ∀ z : ℂ, analyticOrderAt f z ≠ ⊤ := by
    intro z h
    exact hne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (f := f) z
      hanal_univ).mp h)
  have h2f : ∀ u : Metric.closedBall (0 : ℂ) R, meromorphicOrderAt f (u : ℂ) ≠ ⊤ := by
    intro u
    rw [(hanal_univ (u : ℂ)).meromorphicOrderAt_eq]
    simp [hfinite_order (u : ℂ)]
  obtain ⟨g, D⟩ := MeromorphicOn.exists_ecanonicalDecomp (f := f) hmer h2f
  have hd_eq : ∀ u ∈ Z, d u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    have hdu_supp : u ∈ d.support := (hZ_mem_supp u).mp hu
    have hdu_ne : d u ≠ 0 := Function.mem_support.mp hdu_supp
    have hu_ball : u ∈ Metric.ball (0 : ℂ) R := d.supportWithinDomain hdu_ne
    have hval : d u = (meromorphicOrderAt f u).untop₀ :=
      MeromorphicOn.divisor_apply hmer_ball hu_ball
    rw [hval, (hanal_univ u).meromorphicOrderAt_eq]
    exact untop₀_map_cast_analyticOrderAt f u (hanal_univ u) (hfinite_order u)
  have hZ_mem : ∀ u : ℂ, u ∈ Z ↔ ‖u‖ < R ∧ f u = 0 := by
    intro u
    constructor
    · intro hu
      have hdu_supp : u ∈ d.support := (hZ_mem_supp u).mp hu
      have hdu_ne : d u ≠ 0 := Function.mem_support.mp hdu_supp
      have hu_ball : u ∈ Metric.ball (0 : ℂ) R := d.supportWithinDomain hdu_ne
      have hunorm : ‖u‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
      have hdval := hd_eq u hu
      have hm_ne : analyticOrderNatAt f u ≠ 0 := by
        intro h0
        have hdval := hd_eq u hu
        rw [h0] at hdval
        exact hdu_ne (by simpa using hdval)
      have hfu : f u = 0 := by
        by_contra hne0
        have hord0 : analyticOrderAt f u = 0 :=
          ((hanal_univ u).analyticOrderAt_eq_zero).mpr hne0
        have hm0 : analyticOrderNatAt f u = 0 := by
          have := congrArg ENat.toNat hord0
          simpa [analyticOrderNatAt] using this
        exact hm_ne hm0
      exact ⟨hunorm, hfu⟩
    · rintro ⟨hunorm, hfu⟩
      have hu_ball : u ∈ Metric.ball (0 : ℂ) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hunorm
      have hdu_ne : d u ≠ 0 := by
        have hval : d u = (meromorphicOrderAt f u).untop₀ :=
          MeromorphicOn.divisor_apply hmer_ball hu_ball
        rw [hval, (hanal_univ u).meromorphicOrderAt_eq]
        have hord_ne0 : analyticOrderAt f u ≠ 0 :=
          ((hanal_univ u).analyticOrderAt_ne_zero).mpr hfu
        have hm_ne : analyticOrderNatAt f u ≠ 0 := by
          intro hm0
          apply hord_ne0
          rw [← Nat.cast_analyticOrderNatAt (hfinite_order u), hm0]
          rfl
        have hval2 := untop₀_map_cast_analyticOrderAt f u (hanal_univ u)
          (hfinite_order u)
        rw [hval2]
        exact_mod_cast hm_ne
      exact (hZ_mem_supp u).mpr (Function.mem_support.mpr hdu_ne)
  have hZ_props : ∀ u ∈ Z, ‖u‖ < R ∧ analyticOrderNatAt f u ≠ 0 := by
    intro u hu
    obtain ⟨huR, hfu⟩ := (hZ_mem u).mp hu
    refine ⟨huR, ?_⟩
    intro hm0
    have hord_ne0 : analyticOrderAt f u ≠ 0 :=
      ((hanal_univ u).analyticOrderAt_ne_zero).mpr hfu
    apply hord_ne0
    rw [← Nat.cast_analyticOrderNatAt (hfinite_order u), hm0]
    rfl
  have hdsphere : MeromorphicOn.divisor f (Metric.sphere (0 : ℂ) R) = 0 := by
    ext v
    by_cases hv : v ∈ Metric.sphere (0 : ℂ) R
    · rw [MeromorphicOn.divisor_apply (hmer.mono_set (Metric.sphere_subset_closedBall)) hv]
      have hvR : ‖v‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hv
      have hfv : f v ≠ 0 := hcircle v hvR
      have hord0 : analyticOrderAt f v = 0 :=
        ((hanal_univ v).analyticOrderAt_eq_zero).mpr hfv
      rw [(hanal_univ v).meromorphicOrderAt_eq, hord0]
      simp
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hv]
      rfl
  have hF1_supp : Function.HasFiniteMulSupport
      (fun u : ℂ => (Complex.canonicalFactor R u) ^ (-(d u))) := by
    refine hfin.subset ?_
    intro u hu
    by_contra hnot
    have hdu0 : d u = 0 := by
      by_contra hdu
      exact hnot (Function.mem_support.mpr hdu)
    rw [Function.mem_mulSupport] at hu
    exact hu (by simp [hdu0])
  have hfinprod_w : ∀ w : ℂ,
      (∏ᶠ u : ℂ, (Complex.canonicalFactor R u w) ^ (-(d u))) =
        ∏ u ∈ Z, ((R : ℂ) * (w - u) /
          ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^ (analyticOrderNatAt f u) := by
    intro w
    calc (∏ᶠ u : ℂ, (Complex.canonicalFactor R u w) ^ (-(d u)))
        = ∏ u ∈ Z, (Complex.canonicalFactor R u w) ^ (-(d u)) := by
          refine finprod_eq_prod_of_mulSupport_subset _ ?_
          intro u hu
          have hu_supp : u ∈ d.support := by
            by_contra hns
            have hdu0 : d u = 0 := by
              by_contra hdu
              exact hns (Function.mem_support.mpr hdu)
            rw [Function.mem_mulSupport] at hu
            exact hu (by simp [hdu0])
          exact (hZ_mem_supp u).mpr hu_supp
      _ = ∏ u ∈ Z, ((R : ℂ) * (w - u) /
            ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^ (analyticOrderNatAt f u) := by
          apply Finset.prod_congr rfl
          intro u hu
          rw [hd_eq u hu]
          rw [zpow_neg, zpow_natCast, ← inv_pow, canonicalFactor_inv_eq]
  have hsphere_prod : ∀ y : ℂ,
      (∏ᶠ v : ℂ, (fun x : ℂ => x - v) ^
        (MeromorphicOn.divisor f (Metric.sphere (0 : ℂ) R) v)) y = 1 := by
    intro y
    have hG1 : (fun v : ℂ => (fun x : ℂ => x - v) ^
        (MeromorphicOn.divisor f (Metric.sphere (0 : ℂ) R) v)) = fun _ => (1 : ℂ → ℂ) := by
      funext v
      rw [show MeromorphicOn.divisor f (Metric.sphere (0 : ℂ) R) = 0 from hdsphere]
      simp
    rw [hG1]
    simp
  have hRHS_eval : ∀ y : ℂ,
      (((∏ᶠ u : ℂ, (Complex.canonicalFactor R u) ^ (-(d u))) *
          (∏ᶠ v : ℂ, (fun x : ℂ => x - v) ^
            (MeromorphicOn.divisor f (Metric.sphere (0 : ℂ) R) v))) • g) y
        = (∏ u ∈ Z, ((R : ℂ) * (y - u) /
            ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * y)) ^ (analyticOrderNatAt f u)) * g y := by
    intro y
    rw [Pi.smul_apply', smul_eq_mul, Pi.mul_apply]
    have h1 : (∏ᶠ u : ℂ, (Complex.canonicalFactor R u) ^ (-(d u))) y =
        ∏ u ∈ Z, ((R : ℂ) * (y - u) /
          ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * y)) ^ (analyticOrderNatAt f u) := by
      rw [finprod_apply hF1_supp y]
      change (∏ᶠ u : ℂ, (Complex.canonicalFactor R u y) ^ (-(d u))) = _
      exact hfinprod_w y
    rw [h1, hsphere_prod y, mul_one]
  let B : ℂ → ℂ := fun y => ∏ u ∈ Z, ((R : ℂ) * (y - u) /
    ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * y)) ^ (analyticOrderNatAt f u)
  have hBdiff : ∀ y ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℂ B y := by
    intro y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hprod : DifferentiableAt ℂ (∏ u ∈ Z, fun y : ℂ =>
        ((R : ℂ) * (y - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * y)) ^
          (analyticOrderNatAt f u)) y := by
      apply DifferentiableAt.finsetProd
      intro u hu
      exact (differentiableAt_phi hR u ((hZ_props u hu).1) y hyR).pow _
    have hprod' : DifferentiableAt ℂ (fun y : ℂ => ∏ u ∈ Z,
        ((R : ℂ) * (y - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * y)) ^
          (analyticOrderNatAt f u)) y := by
      convert hprod using 1
      funext w
      exact (Finset.prod_apply w Z (fun u w : ℂ =>
        ((R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^
          (analyticOrderNatAt f u))).symm
    simpa [B] using hprod'
  have heq_ball : ∀ w ∈ Metric.ball (0 : ℂ) R, f w = B w * g w := by
    intro w hw
    have hw_closed : w ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hw
    have hev := (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp
      D.eventuallyEq) w hw_closed
    have hball_nhds : Metric.ball (0 : ℂ) R ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
    have hev2 : ∀ᶠ y in 𝓝[≠] w, f y = B y * g y := by
      filter_upwards [nhdsWithin_le_nhds hball_nhds, hev] with y hyball hyeq
      have hyclosed : y ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hyball
      rw [hRHS_eval y] at hyeq
      simpa [B] using hyeq hyclosed
    have hlim1 : Filter.Tendsto f (𝓝[≠] w) (𝓝 (f w)) :=
      hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Filter.Tendsto (fun y => B y * g y) (𝓝[≠] w) (𝓝 (B w * g w)) :=
      ((hBdiff w hw_closed).mul (D.analyticOnNhd w hw_closed).differentiableAt).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique_of_eventuallyEq hlim1 hlim2 hev2
  have heq_closed : ∀ w : ℂ, ‖w‖ ≤ R → f w = B w * g w := by
    have hcont_f : ContinuousOn f (Metric.closedBall (0 : ℂ) R) := hf.continuous.continuousOn
    have hcont_Bg : ContinuousOn (fun y => B y * g y) (Metric.closedBall (0 : ℂ) R) := by
      intro y hy
      exact ((hBdiff y hy).mul (D.analyticOnNhd y hy).differentiableAt).continuousAt.continuousWithinAt
    have hclosure_le : Metric.closedBall (0 : ℂ) R ⊆ closure (Metric.ball (0 : ℂ) R) := by
      rw [closure_ball 0 hR.ne']
    intro w hw
    have hw_closed : w ∈ Metric.closedBall (0 : ℂ) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact Set.EqOn.of_subset_closure heq_ball hcont_f hcont_Bg
      Metric.ball_subset_closedBall hclosure_le hw_closed
  refine ⟨Z, g, ?_, ?_, D.analyticOnNhd, ?_, ?_⟩
  · intro w hw
    simpa [B] using heq_closed w hw
  · intro w hw
    have hw_closed : w ∈ Metric.closedBall (0 : ℂ) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact D.ne_zero w hw_closed
  · intro u hu
    exact hZ_props u hu
  · intro u
    exact hZ_mem u


private lemma even_card_of_neg_invariant (T : Finset ℂ)
    (hT : ∀ u ∈ T, -u ∈ T) (h0 : (0 : ℂ) ∉ T) : Even T.card := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · have hnu : -u ∈ T := hT u hu
      have hne : -u ≠ u := by
        intro h
        have h2 : (2 : ℂ) * u = 0 := by linear_combination -h
        have hu0 : u = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
        exact h0 (hu0 ▸ hu)
      have hpair_sub : ({u, -u} : Finset ℂ) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hnu
      have hpair_card : ({u, -u} : Finset ℂ).card = 2 := by
        rw [Finset.card_insert_of_notMem]
        · simp
        · simpa [eq_comm] using hne
      have hT' : ∀ v ∈ T \ {u, -u}, -v ∈ T \ {u, -u} := by
        intro v hv
        rw [Finset.mem_sdiff] at hv ⊢
        refine ⟨hT v hv.1, ?_⟩
        intro hmem
        apply hv.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with h | h
        · right
          have := congr_arg Neg.neg h
          simpa using this
        · left
          have := congr_arg Neg.neg h
          simpa using this
      have h0' : (0 : ℂ) ∉ T \ {u, -u} := by
        intro hmem
        exact h0 (Finset.mem_sdiff.mp hmem).1
      have hpair_nonempty : ({u, -u} : Finset ℂ).Nonempty := ⟨u, by simp⟩
      have ih' := ih (T \ {u, -u}) (Finset.sdiff_ssubset hpair_sub hpair_nonempty) hT' h0'
      have hcard : T.card = (T \ {u, -u}).card + 2 := by
        have hunion : (T \ {u, -u}) ∪ {u, -u} = T := Finset.sdiff_union_of_subset hpair_sub
        have hdisj : Disjoint (T \ {u, -u}) ({u, -u} : Finset ℂ) :=
          Finset.sdiff_disjoint
        have h := Finset.card_union_of_disjoint hdisj
        rw [hunion, hpair_card] at h
        exact h
      rw [hcard]
      obtain ⟨k, hk⟩ := ih'
      exact ⟨k + 1, by omega⟩

private lemma deriv_circleIntegral_repr (h : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) r)) (w : ℂ) (hw : ‖w‖ < r) :
    deriv h w = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(0, r), (z - w) ^ (-2 : ℤ) • h z := by
  have hcont : ContinuousOn h (Metric.sphere (0 : ℂ) r) :=
    hh.continuousOn.mono Metric.sphere_subset_closedBall
  have hci : CircleIntegrable h 0 r := hcont.circleIntegrable hr.le
  have hwball : w ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hw_sphere : w ∉ Metric.sphere (0 : ℂ) |r| := by
    simp [Metric.mem_sphere, dist_zero_right, abs_of_pos hr, ne_of_lt hw]
  have hderiv_cauchy := Complex.hasDerivAt_circleIntegral_sub_inv_smul (f := h)
    (R := r) (c := 0) (w := w) hci hw_sphere
  have hdc_ball : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) r) :=
    hh.diffContOnCl_ball subset_rfl
  have hEq : (fun y : ℂ => (2 * Real.pi * Complex.I : ℂ) * h y) =ᶠ[𝓝 w]
      fun y => ∮ z in C(0, r), (z - y)⁻¹ • h z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hwball] with y hy
    have hcy := hdc_ball.circleIntegral_sub_inv_smul hy
    simpa [smul_eq_mul] using hcy.symm
  have hderiv2 : HasDerivAt (fun y : ℂ => (2 * Real.pi * Complex.I : ℂ) * h y)
      (∮ z in C(0, r), (z - w) ^ (-2 : ℤ) • h z) w :=
    hderiv_cauchy.congr_of_eventuallyEq hEq
  have hw_nhds : Metric.closedBall (0 : ℂ) r ∈ 𝓝 w :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hwball) Metric.ball_subset_closedBall
  have hdiff_at_w : DifferentiableAt ℂ h w := hh.differentiableAt hw_nhds
  have hderiv_h : HasDerivAt (fun y : ℂ => (2 * Real.pi * Complex.I : ℂ) * h y)
      ((2 * Real.pi * Complex.I : ℂ) * deriv h w) w :=
    hdiff_at_w.hasDerivAt.const_mul _
  have huniq := hderiv2.unique hderiv_h
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero]
  calc deriv h w = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ((2 * Real.pi * Complex.I : ℂ) * deriv h w) := by field_simp [hne]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, r), (z - w) ^ (-2 : ℤ) • h z := by rw [huniq]

private lemma norm_phi_eq_one_sphere {R : ℝ} (hR : 0 < R) (u w : ℂ) (hu : ‖u‖ < R)
    (hw : ‖w‖ = R) :
    ‖(R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)‖ = 1 := by
  have hA : (R : ℂ) ^ 2 - (starRingEnd ℂ) u * w ≠ 0 :=
    phi_den_ne_zero hR hu hw.le
  rw [norm_div]
  have hid := blaschke_normSq_sub R u w
  have hzero : R ^ 2 - Complex.normSq w = 0 := by
    rw [Complex.normSq_eq_norm_sq, hw, sub_self]
  have hsq : Complex.normSq ((R : ℂ) * (w - u)) =
      Complex.normSq ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w) := by
    have h := hid
    rw [hzero, zero_mul, sub_eq_zero] at h
    exact h.symm
  have hsq2 : ‖(R : ℂ) * (w - u)‖ ^ 2 =
      ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) u * w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact hsq
  have hnorm_eq : ‖(R : ℂ) * (w - u)‖ = ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) u * w‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq2
  rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hA)]

private lemma even_deriv_bound (h : ℂ → ℂ) (R B : ℝ) (hR : 4 ≤ R)
    (hh : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) (R / 2)))
    (heven : ∀ w ∈ Metric.ball (0 : ℂ) (R / 2), h (-w) = h w)
    (hB : ∀ w : ℂ, ‖w‖ = R / 2 → ‖h w‖ ≤ B) :
    ‖deriv h (1 / 2)‖ ≤ 8 * B / R ^ 2 := by
  set r : ℝ := R / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat, norm_one]
  have hlt : (1 / 2 : ℝ) < r := by rw [hrdef]; linarith
  have ha_norm : ‖(1 / 2 : ℂ)‖ < r := by rw [hhalf_norm]; exact hlt
  have hna_norm : ‖(-(1 / 2 : ℂ))‖ < r := by
    rw [norm_neg, hhalf_norm]; exact hlt
  have ha_mem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using ha_norm
  have hna_mem : (-(1 / 2 : ℂ)) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hna_norm
  have hd1 := deriv_circleIntegral_repr h r hr hh (1 / 2) ha_norm
  have hd2 := deriv_circleIntegral_repr h r hr hh (-(1 / 2 : ℂ)) hna_norm
  have heven_near : (fun w : ℂ => h (-w)) =ᶠ[𝓝 (1 / 2 : ℂ)] h := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha_mem] with w hw
    exact heven w hw
  have hneg_mem : (-(1 / 2 : ℂ)) ∈ Metric.ball (0 : ℂ) r := hna_mem
  have hdiff_neg : DifferentiableAt ℂ h (-(1 / 2 : ℂ)) :=
    hh.differentiableAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hneg_mem)
      Metric.ball_subset_closedBall)
  have hcomp : HasDerivAt (fun w : ℂ => h (-w)) (- deriv h (-(1 / 2 : ℂ))) (1 / 2) := by
    have hnegderiv : HasDerivAt (fun w : ℂ => -w) (-1) (1 / 2) := by
      simpa using (hasDerivAt_neg (1 / 2 : ℂ))
    simpa [Function.comp_def] using (hdiff_neg.hasDerivAt.comp (1 / 2 : ℂ) hnegderiv)
  have hd_a : HasDerivAt h (- deriv h (-(1 / 2 : ℂ))) (1 / 2) :=
    hcomp.congr_of_eventuallyEq heven_near.symm
  have hdiff_a : DifferentiableAt ℂ h (1 / 2) :=
    hh.differentiableAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ha_mem)
      Metric.ball_subset_closedBall)
  have hderiv_neg : deriv h (-(1 / 2 : ℂ)) = - deriv h (1 / 2) := by
    have h := hd_a.unique hdiff_a.hasDerivAt
    linear_combination -h
  have hint1 : CircleIntegrable (fun z : ℂ => (z - (1 / 2 : ℂ)) ^ (-2 : ℤ) • h z) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    have hcont : ContinuousOn h (Metric.sphere (0 : ℂ) r) :=
      hh.continuousOn.mono Metric.sphere_subset_closedBall
    refine ContinuousOn.smul (f := fun z : ℂ => (z - (1 / 2 : ℂ)) ^ (-2 : ℤ))
      (g := h) ?_ hcont
    refine (continuousOn_id.sub continuousOn_const).zpow₀ (-2) ?_
    intro z hz
    left
    intro hzero
    have hznorm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have heq : z = 1 / 2 := sub_eq_zero.mp hzero
    rw [heq, hhalf_norm] at hznorm
    linarith
  have hint2 : CircleIntegrable (fun z : ℂ => (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ) • h z) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    have hcont : ContinuousOn h (Metric.sphere (0 : ℂ) r) :=
      hh.continuousOn.mono Metric.sphere_subset_closedBall
    refine ContinuousOn.smul (f := fun z : ℂ => (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ))
      (g := h) ?_ hcont
    refine (continuousOn_id.sub continuousOn_const).zpow₀ (-2) ?_
    intro z hz
    left
    intro hzero
    have hznorm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have heq : z = -(1 / 2 : ℂ) := by
      have : z - (-(1 / 2 : ℂ)) = 0 := hzero
      exact sub_eq_zero.mp this
    rw [heq, norm_neg, hhalf_norm] at hznorm
    linarith
  have hsub : (∮ z in C(0, r), (z - (1 / 2 : ℂ)) ^ (-2 : ℤ) • h z) -
      (∮ z in C(0, r), (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ) • h z) =
      ∮ z in C(0, r), (((z - (1 / 2 : ℂ)) ^ (-2 : ℤ) -
        (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ)) • h z) := by
    rw [← circleIntegral.integral_sub hint1 hint2]
    apply circleIntegral.integral_congr hr.le
    intro z hz
    dsimp only
    rw [sub_smul]
  have hpair : deriv h (1 / 2) = (1 / 2 : ℂ) *
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(0, r), (((z - (1 / 2 : ℂ)) ^ (-2 : ℤ) -
          (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ)) • h z)) := by
    have hthis : deriv h (1 / 2) - deriv h (-(1 / 2 : ℂ)) =
        2 * deriv h (1 / 2) := by rw [hderiv_neg]; ring
    have hdiffeq : (∮ z in C(0, r), (z - (1 / 2 : ℂ)) ^ (-2 : ℤ) • h z) -
        (∮ z in C(0, r), (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ) • h z) =
        (2 * Real.pi * Complex.I : ℂ) * (deriv h (1 / 2) - deriv h (-(1 / 2 : ℂ))) := by
      have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      have hA : (2 * Real.pi * Complex.I : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(0, r), (z - (1 / 2 : ℂ)) ^ (-2 : ℤ) • h z) =
          ∮ z in C(0, r), (z - (1 / 2 : ℂ)) ^ (-2 : ℤ) • h z := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      have hB : (2 * Real.pi * Complex.I : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(0, r), (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ) • h z) =
          ∮ z in C(0, r), (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ) • h z := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [hd1, hd2, mul_sub, hA, hB]
    rw [hsub] at hdiffeq
    rw [hthis] at hdiffeq
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    calc deriv h (1 / 2) = (1 / 2 : ℂ) * (2 * deriv h (1 / 2)) := by ring
      _ = (1 / 2 : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ((2 * Real.pi * Complex.I : ℂ) * (2 * deriv h (1 / 2)))) := by
          field_simp [hne]
      _ = (1 / 2 : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ z in C(0, r), (((z - (1 / 2 : ℂ)) ^ (-2 : ℤ) -
              (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ)) • h z)) := by rw [← hdiffeq]
  have hnorm_two_pi_i : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hcircle_bound : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖(((z - (1 / 2 : ℂ)) ^ (-2 : ℤ) - (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ)) • h z)‖ ≤
        B * (2 * r / (r ^ 2 - 1 / 4) ^ 2) := by
    intro z hz
    have hznorm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hzB : ‖h z‖ ≤ B := hB z (by rw [hznorm])
    rw [norm_smul]
    have hden1 : z - (1 / 2 : ℂ) ≠ 0 := by
      intro h0
      have hzeq : z = 1 / 2 := sub_eq_zero.mp h0
      rw [hzeq, hhalf_norm] at hznorm
      linarith
    have hden2 : z - (-(1 / 2 : ℂ)) ≠ 0 := by
      intro h0
      have hzeq : z = -(1 / 2 : ℂ) := by
        have := sub_eq_zero.mp h0
        simpa using this
      rw [hzeq, norm_neg, hhalf_norm] at hznorm
      linarith
    have hdiff : (z - (1 / 2 : ℂ)) ^ (-2 : ℤ) - (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ) =
        (4 * (1 / 2 : ℂ) * z) /
          (((z - (1 / 2 : ℂ)) ^ 2) * ((z - (-(1 / 2 : ℂ))) ^ 2)) := by
      have hsq1 : (z - (1 / 2 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
      have hsq2 : (z - (-(1 / 2 : ℂ))) ^ 2 ≠ 0 := pow_ne_zero 2 hden2
      have hsq12 : (z - (1 / 2 : ℂ)) ^ 2 * (z - (-(1 / 2 : ℂ))) ^ 2 ≠ 0 :=
        mul_ne_zero hsq1 hsq2
      simp only [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num,
        zpow_neg_coe_of_pos _ (by norm_num : 0 < 2)]
      rw [eq_div_iff hsq12]
      have hc1 : ((z - (1 / 2 : ℂ)) ^ 2)⁻¹ *
          ((z - (1 / 2 : ℂ)) ^ 2 * (z - (-(1 / 2 : ℂ))) ^ 2) =
          (z - (-(1 / 2 : ℂ))) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hsq1, one_mul]
      have hc2 : ((z - (-(1 / 2 : ℂ))) ^ 2)⁻¹ *
          ((z - (1 / 2 : ℂ)) ^ 2 * (z - (-(1 / 2 : ℂ))) ^ 2) =
          (z - (1 / 2 : ℂ)) ^ 2 := by
        rw [mul_comm ((z - (1 / 2 : ℂ)) ^ 2) ((z - (-(1 / 2 : ℂ))) ^ 2),
          ← mul_assoc, inv_mul_cancel₀ hsq2, one_mul]
      rw [sub_mul, hc1, hc2]
      ring
    rw [hdiff, norm_div]
    have hdennorm : ‖((z - (1 / 2 : ℂ)) ^ 2) * ((z - (-(1 / 2 : ℂ))) ^ 2)‖ =
        ‖z - (1 / 2 : ℂ)‖ ^ 2 * ‖z - (-(1 / 2 : ℂ))‖ ^ 2 := by
      rw [norm_mul, norm_pow, norm_pow]
    rw [hdennorm]
    have hnum : ‖(4 : ℂ) * (1 / 2 : ℂ) * z‖ = 2 * r := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, hhalf_norm, hznorm]
      ring
    rw [hnum]
    have hd1norm : ‖z - (1 / 2 : ℂ)‖ ≥ r - 1 / 2 := by
      have := norm_sub_norm_le z (1 / 2 : ℂ)
      rw [hznorm, hhalf_norm] at this
      linarith
    have hd2norm : ‖z - (-(1 / 2 : ℂ))‖ ≥ r - 1 / 2 := by
      have := norm_sub_norm_le z (-(1 / 2 : ℂ))
      rw [hznorm, norm_neg, hhalf_norm] at this
      linarith
    have hd1pos : 0 < ‖z - (1 / 2 : ℂ)‖ := norm_pos_iff.mpr hden1
    have hd2pos : 0 < ‖z - (-(1 / 2 : ℂ))‖ := norm_pos_iff.mpr hden2
    have hdenlower : (r ^ 2 - 1 / 4) ≤ ‖z - (1 / 2 : ℂ)‖ * ‖z - (-(1 / 2 : ℂ))‖ := by
      have hmul : ‖z - (1 / 2 : ℂ)‖ * ‖z - (-(1 / 2 : ℂ))‖ =
          ‖(z - (1 / 2 : ℂ)) * (z - (-(1 / 2 : ℂ)))‖ := (norm_mul _ _).symm
      rw [hmul]
      have hprod_eq : (z - (1 / 2 : ℂ)) * (z - (-(1 / 2 : ℂ))) = z ^ 2 - (1 / 4 : ℂ) := by
        ring
      rw [hprod_eq]
      have htri := norm_sub_norm_le (z ^ 2) ((1 / 4 : ℂ))
      have hz2 : ‖z ^ 2‖ = r ^ 2 := by rw [norm_pow, hznorm]
      have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [hz2, hq] at htri
      exact htri
    have hdenpos : 0 < r ^ 2 - 1 / 4 := by nlinarith [hr]
    calc 2 * r / (‖z - (1 / 2 : ℂ)‖ ^ 2 * ‖z - (-(1 / 2 : ℂ))‖ ^ 2) * ‖h z‖
        ≤ 2 * r / (r ^ 2 - 1 / 4) ^ 2 * ‖h z‖ := by
          have hsqden : (r ^ 2 - 1 / 4) ^ 2 ≤
              ‖z - (1 / 2 : ℂ)‖ ^ 2 * ‖z - (-(1 / 2 : ℂ))‖ ^ 2 := by
            have hA0 : 0 ≤ ‖z - (1 / 2 : ℂ)‖ * ‖z - (-(1 / 2 : ℂ))‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            have hsq0 := (sq_le_sq₀ hdenpos.le hA0).mpr hdenlower
            simpa [mul_pow] using hsq0
          gcongr
      _ ≤ 2 * r / (r ^ 2 - 1 / 4) ^ 2 * B := by
          gcongr
      _ = B * (2 * r / (r ^ 2 - 1 / 4) ^ 2) := by ring
  have hcirc := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := r)
    hr.le hcircle_bound
  -- combine bounds
  have hRpos : 0 < R := by linarith
  have hr_bound_ineq : r ^ 2 - 1 / 4 = (R ^ 2 - 1) / 4 := by
    rw [hrdef]; ring
  calc ‖deriv h (1 / 2)‖
      = ‖((1 / 2 : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(0, r), (((z - (1 / 2 : ℂ)) ^ (-2 : ℤ) -
            (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ)) • h z)))‖ := by rw [hpair]
    _ = (1 / 2) * ((2 * Real.pi)⁻¹ * ‖∮ z in C(0, r),
          (((z - (1 / 2 : ℂ)) ^ (-2 : ℤ) -
            (z - (-(1 / 2 : ℂ))) ^ (-2 : ℤ)) • h z)‖) := by
          rw [norm_mul, norm_mul, norm_inv, hnorm_two_pi_i]
          have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := hhalf_norm
          rw [hhalf]
    _ ≤ (1 / 2) * ((2 * Real.pi)⁻¹ * (2 * Real.pi * r *
          (B * (2 * r / (r ^ 2 - 1 / 4) ^ 2)))) := by
          gcongr
    _ = B * (r ^ 2 / (r ^ 2 - 1 / 4) ^ 2) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]
    _ = B * (4 * R ^ 2 / (R ^ 2 - 1) ^ 2) := by
          rw [hr_bound_ineq, hrdef]
          field_simp
          ring
    _ ≤ 8 * B / R ^ 2 := by
          have hR2 : 0 < R ^ 2 := by positivity
          have hdenbase : 0 < R ^ 2 - 1 := by nlinarith [hR]
          have hden : 0 < (R ^ 2 - 1) ^ 2 := pow_pos hdenbase 2
          have hB0 : 0 ≤ B := by
            have := hB (r : ℂ) (by simp [Complex.norm_real, abs_of_pos hr])
            exact le_trans (norm_nonneg _) this
          have hineq : 4 * R ^ 2 / (R ^ 2 - 1) ^ 2 ≤ 8 / R ^ 2 := by
            rw [div_le_div_iff₀ hden hR2]
            have h1 : R ^ 2 - 1 ≥ (15 / 16) * R ^ 2 := by nlinarith [hR]
            have ha0 : 0 ≤ R ^ 2 - 1 := by nlinarith [hR]
            have hb0 : 0 ≤ (15 / 16) * R ^ 2 := by positivity
            have hsq' : ((15 / 16) * R ^ 2) ^ 2 ≤ (R ^ 2 - 1) ^ 2 :=
              (sq_le_sq₀ hb0 ha0).mpr h1
            have hR4 : 0 ≤ R ^ 4 := by positivity
            nlinarith [hsq', hR4, sq_nonneg R]
          calc B * (4 * R ^ 2 / (R ^ 2 - 1) ^ 2)
              ≤ B * (8 / R ^ 2) := mul_le_mul_of_nonneg_left hineq hB0
            _ = 8 * B / R ^ 2 := by ring


private lemma exists_mem_ball_notMem_finset (R : ℝ) (hR : 0 < R) (Z : Finset ℂ) :
    ∃ z0 ∈ Metric.ball (0 : ℂ) R, z0 ∉ Z := by
  have hIoo : (Set.Ioo (-(R / 2)) (R / 2)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨t, ht, htZ⟩ := hIoo.exists_notMem_finset (Z.image (fun z : ℂ => z.re))
  refine ⟨(t : ℂ), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · intro hmem
    apply htZ
    exact Finset.mem_image.mpr ⟨(t : ℂ), hmem, by simp⟩

private lemma exists_log_on_ball
    (g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hg_an : AnalyticOnNhd ℂ g (Metric.closedBall 0 R))
    (hg_ne : ∀ z ∈ Metric.closedBall 0 R, g z ≠ 0)
    (a : ℂ) (ha : ‖a‖ < R) :
    ∃ h : ℂ → ℂ,
      (∀ z ∈ Metric.ball 0 R, HasDerivAt h (deriv g z / g z) z) ∧
      (∀ z ∈ Metric.ball 0 R, Complex.exp (h z) = g z) ∧
      |(h a).im| ≤ Real.pi := by
  have hopen_ball : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hg_diff_ball : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) :=
    hg_an.differentiableOn.mono Metric.ball_subset_closedBall
  have hq_diff : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.ball (0 : ℂ) R) := by
    intro z hz
    have hderiv : DifferentiableWithinAt ℂ (deriv g) (Metric.ball (0 : ℂ) R) z :=
      (DifferentiableOn.deriv hg_diff_ball hopen_ball) z hz
    have hgz_diff : DifferentiableWithinAt ℂ g (Metric.ball (0 : ℂ) R) z := hg_diff_ball z hz
    have hgz : g z ≠ 0 := hg_ne z (Metric.ball_subset_closedBall hz)
    exact hderiv.div hgz_diff hgz
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simp [Metric.mem_ball, hR]
  obtain ⟨H0, hH0_0, hH0⟩ :=
    (DifferentiableOn.isExactOn_ball hq_diff).with_val_at (0 : ℂ) (0 : ℂ)
  have hF_deriv_zero : ∀ z ∈ Metric.ball (0 : ℂ) R,
      deriv (fun y : ℂ => Complex.exp (-H0 y) * g y) z = 0 := by
    intro z hz
    have hHd := hH0 z hz
    have hgd : DifferentiableAt ℂ g z :=
      hg_diff_ball.differentiableAt (hopen_ball.mem_nhds hz)
    have hexp : HasDerivAt (fun y : ℂ => Complex.exp (-H0 y))
        (Complex.exp (-H0 z) * (-(deriv g z / g z))) z := hHd.neg.cexp
    have hmul : HasDerivAt (fun y : ℂ => Complex.exp (-H0 y) * g y)
        (Complex.exp (-H0 z) * (-(deriv g z / g z)) * g z +
          Complex.exp (-H0 z) * deriv g z) z :=
      hexp.mul hgd.hasDerivAt
    rw [hmul.deriv]
    have hgz : g z ≠ 0 := hg_ne z (Metric.ball_subset_closedBall hz)
    field_simp [hgz]
    ring
  have hF_diff : DifferentiableOn ℂ (fun y : ℂ => Complex.exp (-H0 y) * g y)
      (Metric.ball (0 : ℂ) R) := by
    intro z hz
    have hHd := hH0 z hz
    have hgd : DifferentiableAt ℂ g z :=
      hg_diff_ball.differentiableAt (hopen_ball.mem_nhds hz)
    have hmul : HasDerivAt (fun y : ℂ => Complex.exp (-H0 y) * g y)
        (Complex.exp (-H0 z) * (-(deriv g z / g z)) * g z +
          Complex.exp (-H0 z) * deriv g z) z :=
      hHd.neg.cexp.mul hgd.hasDerivAt
    exact hmul.differentiableAt.differentiableWithinAt
  have hF_const : ∀ z ∈ Metric.ball (0 : ℂ) R,
      Complex.exp (-H0 z) * g z = Complex.exp (-H0 0) * g 0 := by
    intro z hz
    exact (hopen_ball.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
      hF_diff hF_deriv_zero h0_mem hz).symm
  have hg_eq : ∀ z ∈ Metric.ball (0 : ℂ) R, g z = Complex.exp (H0 z) * g 0 := by
    intro z hz
    have h := hF_const z hz
    have h1 : Complex.exp (H0 z) * (Complex.exp (-H0 z) * g z) = g z := by
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [h] at h1
    simpa [hH0_0] using h1.symm
  have hg0_ne : g 0 ≠ 0 := hg_ne 0 (by simp [Metric.mem_closedBall, hR.le])
  let C0 : ℂ := Complex.log (g 0)
  have hexp_C0 : Complex.exp C0 = g 0 := Complex.exp_log hg0_ne
  let omega : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  obtain ⟨k, hk1, hk2⟩ := exists_int_shift_Ioc (H0 a + C0).im
  let C : ℂ := C0 + (k : ℂ) * omega
  have hexp_omega : Complex.exp ((k : ℂ) * omega) = 1 := by
    have h : Complex.exp ((k : ℂ) * omega) = Complex.exp 0 := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨k, ?_⟩
      simp only [omega]
      ring_nf
    simpa using h
  have hexp_C : Complex.exp C = g 0 := by
    rw [show C = C0 + (k : ℂ) * omega from rfl, Complex.exp_add, hexp_C0,
      hexp_omega, mul_one]
  let h : ℂ → ℂ := fun z => H0 z + C
  have hh_deriv : ∀ z ∈ Metric.ball (0 : ℂ) R, HasDerivAt h (deriv g z / g z) z := by
    intro z hz
    exact (hH0 z hz).add_const C
  have hh_exp : ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.exp (h z) = g z := by
    intro z hz
    rw [show h z = H0 z + C from rfl, Complex.exp_add, hexp_C]
    exact (hg_eq z hz).symm
  have hh_im : |(h a).im| ≤ Real.pi := by
    have him : (h a).im = (H0 a + C0).im + (k : ℝ) * (2 * Real.pi) := by
      simp only [h, C, omega, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re,
        Complex.I_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im]
      ring
    rw [him, abs_le]
    constructor <;> linarith
  exact ⟨h, hh_deriv, hh_exp, hh_im⟩

private theorem blaschke_mass_bound
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (heven : ∀ w, f (-w) = f w) (hne : f ≠ 0)
    (hcenter : f (1 / 2) = 1 / 2)
    (hderiv : deriv f (1 / 2) / f (1 / 2) =
      ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ))
    (C : ℝ) (hC : 0 < C)
    (hgrowth : ∀ R : ℝ, 2 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R →
      ‖f w‖ ≤ Real.exp (C * R * Real.log (R + 4)))
    (R : ℝ) (hR : 4 ≤ R) (hcircle : ∀ w : ℂ, ‖w‖ = R → f w ≠ 0)
    (Z : Finset ℂ) (hZ_mem : ∀ u : ℂ, u ∈ Z ↔ ‖u‖ < R ∧ f u = 0) :
    (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ) * (1 / ((1 / 2 : ℂ) + u)).re) ≤
      (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) +
      (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ)) / R ^ 2 +
      120 * ((C * R * Real.log (R + 4) + Real.log 2) / R ^ 2) := by
  have hRpos : 0 < R := by linarith
  let m : ℂ → ℕ := fun u => analyticOrderNatAt f u
  obtain ⟨Z0, g, hfg0, hg_ne0, hg_an, hZ0_props, hZ0_mem⟩ :=
    exists_blaschke_factor f hf hne R hRpos hcircle
  have hZeq : Z0 = Z := by
    ext u
    rw [hZ0_mem u, hZ_mem u]
  subst Z0
  let B : ℂ → ℂ := fun z => ∏ u ∈ Z,
    ((R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * z)) ^ (m u)
  have hfg : ∀ w : ℂ, ‖w‖ ≤ R → f w = B w * g w := by
    intro w hw
    simpa [B, m] using hfg0 w hw
  have hg_ne : ∀ w : ℂ, ‖w‖ ≤ R → g w ≠ 0 := hg_ne0
  have hZ_props : ∀ u ∈ Z, ‖u‖ < R ∧ m u ≠ 0 := by
    intro u hu
    simpa [m] using hZ0_props u hu
  have hZ_mem' : ∀ u : ℂ, u ∈ Z ↔ ‖u‖ < R ∧ f u = 0 := hZ_mem
  -- symmetry of Z and m
  have hZ_symm : ∀ u ∈ Z, -u ∈ Z := by
    intro u hu
    rw [hZ_mem'] at hu ⊢
    refine ⟨?_, ?_⟩
    · rw [norm_neg]
      exact hu.1
    · rw [heven u]
      exact hu.2
  have hm_symm : ∀ u ∈ Z, m (-u) = m u := by
    intro u hu
    exact analyticOrderNatAt_neg hf heven u
  have hsum_even : Even (∑ u ∈ Z, m u) := by
    rw [Finset.even_sum_iff_even_card_odd]
    let T : Finset ℂ := Z.filter (fun u => Odd (m u))
    have hTneg : ∀ u ∈ T, -u ∈ T := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨hZ_symm u hu.1, ?_⟩
      rw [hm_symm u hu.1]
      exact hu.2
    have hT0 : (0 : ℂ) ∉ T := by
      intro h0
      rw [Finset.mem_filter] at h0
      have hev0 : Even (m 0) := even_analyticOrderNatAt_zero hf heven hne
      exact (Nat.not_odd_iff_even.mpr hev0) h0.2
    simpa [T] using even_card_of_neg_invariant T hTneg hT0
  have hBeven : ∀ w : ℂ, B (-w) = B w := by
    intro w
    simpa [B, m] using blaschke_prod_even R Z m hZ_symm hm_symm hsum_even w
  -- differentiability of B on the closed ball
  have hBdiff : ∀ y ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℂ B y := by
    intro y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hprod : DifferentiableAt ℂ (∏ u ∈ Z, fun y : ℂ =>
        ((R : ℂ) * (y - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * y)) ^ (m u)) y := by
      apply DifferentiableAt.finsetProd
      intro u hu
      exact (differentiableAt_phi hRpos u ((hZ_props u hu).1) y hyR).pow _
    have hprod' : DifferentiableAt ℂ (fun y : ℂ => ∏ u ∈ Z,
        ((R : ℂ) * (y - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * y)) ^ (m u)) y := by
      convert hprod using 1
      funext w
      exact (Finset.prod_apply w Z (fun u w : ℂ =>
        ((R : ℂ) * (w - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * w)) ^ (m u))).symm
    simpa [B] using hprod'
  -- local nonvanishing of B away from Z
  have hB_ne_of_notMem : ∀ z ∈ Metric.ball (0 : ℂ) R, z ∉ Z → B z ≠ 0 := by
    intro z hz hzZ hB0
    have hznorm : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    dsimp only [B] at hB0
    rw [Finset.prod_eq_zero_iff] at hB0
    obtain ⟨u, hu, hpow⟩ := hB0
    have hbase_ne : ((R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * z)) ≠ 0 := by
      refine div_ne_zero (mul_ne_zero (by exact_mod_cast hRpos.ne') (sub_ne_zero.mpr ?_))
        (phi_den_ne_zero hRpos (hZ_props u hu).1 hznorm.le)
      intro hzu
      apply hzZ
      rw [hZ_mem']
      refine ⟨?_, ?_⟩
      · rw [hzu]; exact (hZ_props u hu).1
      · rw [hzu]; exact (hZ_mem' u).mp hu |>.2
    exact hbase_ne (eq_zero_of_pow_eq_zero hpow)
  -- g is even
  obtain ⟨z0, hz0ball, hz0Z⟩ := exists_mem_ball_notMem_finset R hRpos Z
  have hz0_closed : z0 ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hz0ball
  have hB0ne : B z0 ≠ 0 := hB_ne_of_notMem z0 hz0ball hz0Z
  have hg_even : ∀ w ∈ Metric.ball (0 : ℂ) R, g (-w) = g w := by
    have hk_diff : DifferentiableOn ℂ (fun w : ℂ => g (-w) - g w) (Metric.ball 0 R) := by
      intro z hz
      have hzneg : -z ∈ Metric.ball (0 : ℂ) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => g (-w)) z :=
        (hg_an (-z) (Metric.ball_subset_closedBall hzneg)).differentiableAt.comp z
          ((hasDerivAt_neg' (x := z)).differentiableAt)
      have h2 : DifferentiableAt ℂ g z :=
        (hg_an z (Metric.ball_subset_closedBall hz)).differentiableAt
      exact (h1.sub h2).differentiableWithinAt
    have hk_an : AnalyticOnNhd ℂ (fun w : ℂ => g (-w) - g w) (Metric.ball 0 R) :=
      hk_diff.analyticOnNhd Metric.isOpen_ball
    have hB_cont : ContinuousAt B z0 := (hBdiff z0 hz0_closed).continuousAt
    have hev_zero : (fun w : ℂ => g (-w) - g w) =ᶠ[𝓝 z0] 0 := by
      filter_upwards [hB_cont.eventually_ne hB0ne, Metric.isOpen_ball.mem_nhds hz0ball]
        with y hyB hyball
      have hyRlt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hyball
      have hyR : ‖y‖ ≤ R := hyRlt.le
      have hnegR : ‖-y‖ ≤ R := by simpa using hyR
      have h1 := hfg y hyR
      have h2 := hfg (-y) hnegR
      rw [hBeven y] at h2
      have hf := heven y
      have : B y * g y = B y * g (-y) := by rw [← h1, ← hf, h2]
      have := mul_left_cancel₀ hyB this
      simp [this]
    have hk0 : ∀ w ∈ Metric.ball (0 : ℂ) R, g (-w) - g w = 0 := by
      intro w hw
      have hpre : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball 0 R).isPreconnected
      have h := hk_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz0ball hev_zero hw
      exact h
    intro w hw
    have := hk0 w hw
    linear_combination this
  -- derivative of g is odd
  have hg_deriv_odd : ∀ w ∈ Metric.ball (0 : ℂ) R, deriv g (-w) = - deriv g w := by
    intro w hw
    have hwneg : -w ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hfun : (fun x : ℂ => g (-x)) =ᶠ[𝓝 w] g := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
      exact hg_even y hy
    have h1 : HasDerivAt (fun x : ℂ => g (-x)) (- deriv g (-w)) w := by
      have hnegderiv : HasDerivAt (fun x : ℂ => -x) (-1) w := by
        simpa using (hasDerivAt_neg w)
      simpa [Function.comp_def] using
        ((hg_an (-w) (Metric.ball_subset_closedBall hwneg)).differentiableAt.hasDerivAt.comp
          w hnegderiv)
    have h2 : HasDerivAt (fun x : ℂ => g (-x)) (deriv g w) w :=
      (hg_an w (Metric.ball_subset_closedBall hw)).differentiableAt.hasDerivAt.congr_of_eventuallyEq
        hfun
    have hut := h1.unique h2
    linear_combination -hut
  -- holomorphic logarithm of g on the ball
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat, norm_one]
  have hhalf_lt : ‖(1 / 2 : ℂ)‖ < R := by rw [hhalf_norm]; linarith
  obtain ⟨h, hh_deriv, hh_exp, hh_im⟩ :=
    exists_log_on_ball g R hRpos hg_an
      (fun z hz => hg_ne z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
      (1 / 2) hhalf_lt
  have hball_half : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right] using hhalf_lt
  have hh_diff_ball : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) R) := by
    intro z hz
    exact (hh_deriv z hz).differentiableAt.differentiableWithinAt
  -- h is even
  have hh_even : ∀ w ∈ Metric.ball (0 : ℂ) R, h (-w) = h w := by
    have hdiff_even : DifferentiableOn ℂ (fun w : ℂ => h (-w) - h w) (Metric.ball 0 R) := by
      intro z hz
      have hzneg : -z ∈ Metric.ball (0 : ℂ) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => h (-w)) z :=
        (hh_diff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hzneg)).comp z
          ((hasDerivAt_neg' (x := z)).differentiableAt)
      have h2 : DifferentiableAt ℂ h z :=
        hh_diff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
      exact (h1.sub h2).differentiableWithinAt
    have hderiv_zero : ∀ w ∈ Metric.ball (0 : ℂ) R,
        deriv (fun x : ℂ => h (-x) - h x) w = 0 := by
      intro w hw
      have hwneg : -w ∈ Metric.ball (0 : ℂ) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      have h1 : HasDerivAt (fun x : ℂ => h (-x)) (- (deriv g (-w) / g (-w))) w := by
        have hnegderiv : HasDerivAt (fun x : ℂ => -x) (-1) w := by
          simpa using (hasDerivAt_neg w)
        have := (hh_deriv (-w) hwneg).comp w hnegderiv
        simpa [Function.comp_def] using this
      have h2 : HasDerivAt (fun x : ℂ => h x) (deriv g w / g w) w := hh_deriv w hw
      have hsub := h1.sub h2
      have hderiv_eq : deriv (fun x : ℂ => h (-x) - h x) w =
          (-(deriv g (-w) / g (-w)) - deriv g w / g w) := by
        have h0 := hsub.deriv
        rw [show ((fun x : ℂ => h (-x)) - fun x : ℂ => h x) =
            (fun x : ℂ => h (-x) - h x) from rfl] at h0
        exact h0
      rw [hderiv_eq]
      have hgw : g (-w) = g w := hg_even w hw
      rw [hg_deriv_odd w hw, hgw]
      ring
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, hRpos]
    intro w hw
    have hthis := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
      hdiff_even hderiv_zero h0mem hw
    have hz : h (-w) - h w = 0 := by simpa using hthis.symm
    exact sub_eq_zero.mp hz
  -- growth bound on the boundary and inside
  let M : ℝ := C * R * Real.log (R + 4)
  have hlogR4 : 0 < Real.log (R + 4) := Real.log_pos (by linarith)
  have hMpos : 0 < M := by
    dsimp only [M]
    positivity
  have hB_sphere : ∀ z : ℂ, ‖z‖ = R → ‖B z‖ = 1 := by
    intro z hz
    dsimp only [B]
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro u hu
    rw [norm_pow, norm_phi_eq_one_sphere hRpos u z (hZ_props u hu).1 hz, one_pow]
  have hgbound_sphere : ∀ z : ℂ, ‖z‖ = R → ‖g z‖ ≤ Real.exp M := by
    intro z hz
    have hzle : ‖z‖ ≤ R := hz.le
    have h1 := hfg z hzle
    have hB1 := hB_sphere z hz
    have hBne : B z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hB1
      norm_num at hB1
    have hgz : g z = f z / B z := by
      rw [eq_div_iff hBne, mul_comm]
      exact h1.symm
    rw [hgz, norm_div, hB1, div_one]
    exact hgrowth R (by linarith) z hzle
  have hgbound_closed : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖g w‖ ≤ Real.exp M := by
    have hdiff : DiffContOnCl ℂ g (Metric.ball 0 R) :=
      hg_an.differentiableOn.diffContOnCl_ball subset_rfl
    have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R), ‖g z‖ ≤ Real.exp M := by
      intro z hz
      have hzsphere : z ∈ Metric.sphere (0 : ℂ) R := by
        rwa [frontier_ball (0 : ℂ) (by linarith : R ≠ 0)] at hz
      have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hzsphere
      exact hgbound_sphere z hzR
    intro w hw
    have hwcl := hw
    rw [← closure_ball (0 : ℂ) hRpos.ne'] at hwcl
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hdiff hfront hwcl
  have hRe_bound : ∀ w ∈ Metric.ball (0 : ℂ) R, (h w).re ≤ M := by
    intro w hw
    have hgw := hgbound_closed w (Metric.ball_subset_closedBall hw)
    have hexp := hh_exp w hw
    have hnorm : ‖g w‖ = Real.exp (h w).re := by
      rw [← hexp, Complex.norm_exp]
    rw [hnorm] at hgw
    have := Real.log_le_log (Real.exp_pos _) hgw
    simpa using this
  have hB_half_le : ‖B (1 / 2)‖ ≤ 1 := by
    dsimp only [B]
    rw [norm_prod]
    apply Finset.prod_le_one₀
    · intro u hu
      positivity
    · intro u hu
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _)
        (norm_phi_le_one hRpos u (1 / 2) (hZ_props u hu).1 (by linarith))
  have hfg_half := hfg (1 / 2) (by rw [hhalf_norm]; linarith)
  have hg_half_ne : g (1 / 2) ≠ 0 := hg_ne (1 / 2) (by rw [hhalf_norm]; linarith)
  have hBhalf_ne : B (1 / 2) ≠ 0 := by
    intro hB0
    have := hfg_half
    rw [hB0, zero_mul] at this
    rw [hcenter] at this
    norm_num at this
  have hg_half_eq : g (1 / 2) = f (1 / 2) / B (1 / 2) := by
    rw [eq_div_iff hBhalf_ne, mul_comm]
    exact hfg_half.symm
  have hg_half_ge : (1 / 2 : ℝ) ≤ ‖g (1 / 2)‖ := by
    rw [hg_half_eq, norm_div, hcenter, norm_div, Complex.norm_ofNat, norm_one]
    have hBpos : 0 < ‖B (1 / 2)‖ := norm_pos_iff.mpr hBhalf_ne
    rw [div_le_div_iff₀ (by norm_num) hBpos]
    nlinarith [hB_half_le, hBpos]
  have hRe_half : -Real.log 2 ≤ (h (1 / 2)).re := by
    have hexp := hh_exp (1 / 2) hball_half
    have hnorm : ‖g (1 / 2)‖ = Real.exp (h (1 / 2)).re := by
      rw [← hexp, Complex.norm_exp]
    rw [hnorm] at hg_half_ge
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hg_half_ge
    have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    rw [hloghalf, Real.log_exp] at hlog
    exact hlog
  -- Borel-Carathéodory bound on h on the circle of radius R / 2
  let G : ℂ → ℂ := fun v => h (v + 1 / 2) - h (1 / 2)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (R - 1 / 2)) := by
    intro v hv
    have hvR : ‖v‖ < R - 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hwball : v + 1 / 2 ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖v + 1 / 2‖ ≤ ‖v‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ = ‖v‖ + 1 / 2 := by rw [hhalf_norm]
        _ < R := by linarith
    have h1 : DifferentiableAt ℂ (fun v : ℂ => h (v + 1 / 2)) v := by
      have hshift : HasDerivAt (fun x : ℂ => x + 1 / 2) 1 v := by
        simpa using (hasDerivAt_id v).add_const (1 / 2 : ℂ)
      exact ((hh_deriv (v + 1 / 2) hwball).differentiableAt).comp v hshift.differentiableAt
    have h2 : DifferentiableAt ℂ (fun _ : ℂ => h (1 / 2)) v := differentiableAt_const _
    exact (h1.sub h2).differentiableWithinAt
  have hG_maps : Set.MapsTo G (Metric.ball (0 : ℂ) (R - 1 / 2))
      {z : ℂ | z.re ≤ M + Real.log 2} := by
    intro v hv
    have hvR : ‖v‖ < R - 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hwball : v + 1 / 2 ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖v + 1 / 2‖ ≤ ‖v‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ = ‖v‖ + 1 / 2 := by rw [hhalf_norm]
        _ < R := by linarith
    have h1 := hRe_bound (v + 1 / 2) hwball
    have h2 := hRe_half
    simp only [Set.mem_ofPred_eq, G, Complex.sub_re]
    linarith
  have hG0 : G 0 = 0 := by simp [G]
  have hBC_bound : ∀ w : ℂ, ‖w‖ = R / 2 → ‖h w‖ ≤ 13 * (M + Real.log 2) := by
    intro w hw
    let v : ℂ := w - 1 / 2
    have hv_norm : ‖v‖ ≤ R / 2 + 1 / 2 := by
      have := norm_sub_le w (1 / 2 : ℂ)
      rw [hw, hhalf_norm] at this
      exact this
    have hv_lt : ‖v‖ < R - 1 / 2 := by
      have : R / 2 + 1 / 2 < R - 1 / 2 := by linarith
      linarith
    have hv_mem : v ∈ Metric.ball (0 : ℂ) (R - 1 / 2) := by
      simpa [Metric.mem_ball, dist_zero_right] using hv_lt
    have hbc := Complex.borelCaratheodory_zero (f := G) (M := M + Real.log 2)
      (R := R - 1 / 2) (by positivity) hG_diff hG_maps (by linarith) hv_mem hG0
    have hv_le : ‖v‖ ≤ (5 / 8) * R := by
      have : R / 2 + 1 / 2 ≤ (5 / 8) * R := by linarith
      linarith
    have hdenom : R / 4 ≤ (R - 1 / 2) - ‖v‖ := by linarith [hv_norm]
    have hMnonneg : 0 ≤ M + Real.log 2 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hratio : 2 * (M + Real.log 2) * ‖v‖ / ((R - 1 / 2) - ‖v‖) ≤
        5 * (M + Real.log 2) := by
      have hdenpos : 0 < (R - 1 / 2) - ‖v‖ := by linarith
      rw [div_le_iff₀ hdenpos]
      have hsmall : 2 * ‖v‖ ≤ 5 * ((R - 1 / 2) - ‖v‖) := by nlinarith
      nlinarith [hMnonneg]
    have hG_bound : ‖G v‖ ≤ 5 * (M + Real.log 2) := hbc.trans hratio
    have hw_eq : v + 1 / 2 = w := by simp [v]
    have hGv : G v = h w - h (1 / 2) := by
      dsimp only [G]
      rw [show v + 1 / 2 = w by simp [v]]
    rw [hGv] at hG_bound
    have hh_half_le : ‖h (1 / 2)‖ ≤ 8 * (M + Real.log 2) := by
      have hre1 : (h (1 / 2)).re ≤ M := hRe_bound (1 / 2) hball_half
      have hre2 : -Real.log 2 ≤ (h (1 / 2)).re := hRe_half
      have hpi_le : Real.pi ≤ 7 * (M + Real.log 2) := by
        have hlog2 := Real.log_two_gt_d9
        have hpi4 := Real.pi_lt_four
        have hMnonneg2 : 0 ≤ M := hMpos.le
        nlinarith
      have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have habsre : |(h (1 / 2)).re| ≤ M + Real.log 2 := by
        rw [abs_le]
        constructor <;> linarith [hre1, hre2, hlog2pos]
      have habsim : |(h (1 / 2)).im| ≤ 7 * (M + Real.log 2) := by
        exact hh_im.trans hpi_le
      calc ‖h (1 / 2)‖ ≤ |(h (1 / 2)).re| + |(h (1 / 2)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (M + Real.log 2) + 7 * (M + Real.log 2) := by linarith
        _ = 8 * (M + Real.log 2) := by ring
    calc ‖h w‖ = ‖(h w - h (1 / 2)) + h (1 / 2)‖ := by ring_nf
      _ ≤ ‖h w - h (1 / 2)‖ + ‖h (1 / 2)‖ := norm_add_le _ _
      _ ≤ 5 * (M + Real.log 2) + 8 * (M + Real.log 2) := by linarith
      _ = 13 * (M + Real.log 2) := by ring
  have hh_diff_closed_half : DifferentiableOn ℂ h (Metric.closedBall 0 (R / 2)) := by
    intro z hz
    have hzR : ‖z‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hzball : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    exact (hh_deriv z hzball).differentiableAt.differentiableWithinAt
  have hh_even_half : ∀ w ∈ Metric.ball (0 : ℂ) (R / 2), h (-w) = h w := by
    intro w hw
    apply hh_even
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    linarith
  have hh_deriv_bound : ‖deriv h (1 / 2)‖ ≤ 120 * ((M + Real.log 2) / R ^ 2) := by
    have hb := even_deriv_bound h R (13 * (M + Real.log 2)) hR hh_diff_closed_half
      hh_even_half hBC_bound
    have hnonneg : 0 ≤ M + Real.log 2 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hR2 : 0 < R ^ 2 := by positivity
    calc ‖deriv h (1 / 2)‖ ≤ 8 * (13 * (M + Real.log 2)) / R ^ 2 := hb
      _ = 104 * ((M + Real.log 2) / R ^ 2) := by ring
      _ ≤ 120 * ((M + Real.log 2) / R ^ 2) := by
        gcongr
        norm_num
  -- derivative identity
  have hBdiff_half : DifferentiableAt ℂ B (1 / 2) :=
    hBdiff (1 / 2) (by
      rw [Metric.mem_closedBall, dist_zero_right, hhalf_norm]; linarith)
  have hgdiff_half : DifferentiableAt ℂ g (1 / 2) :=
    (hg_an (1 / 2) (Metric.ball_subset_closedBall hball_half)).differentiableAt
  have hlog_f_eq : logDeriv f (1 / 2) = logDeriv B (1 / 2) + logDeriv g (1 / 2) := by
    have heq_near : f =ᶠ[𝓝 (1 / 2 : ℂ)] fun w => B w * g w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball_half] with w hw
      have hwlt : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
      exact hfg w hwlt.le
    have hL : logDeriv f (1 / 2) = logDeriv (fun w => B w * g w) (1 / 2) := by
      simp only [logDeriv_apply]
      rw [heq_near.deriv_eq, heq_near.self_of_nhds]
    rw [hL]
    have h := logDeriv_mul (f := B) (g := g) (x := (1 / 2 : ℂ)) hBhalf_ne hg_half_ne hBdiff_half hgdiff_half
    rw [show B * g = (fun w : ℂ => B w * g w) from rfl] at h
    exact h
  have hh_deriv_eq : deriv h (1 / 2) = deriv g (1 / 2) / g (1 / 2) :=
    (hh_deriv (1 / 2) hball_half).deriv
  have huZ : ∀ u ∈ Z, ‖u‖ < R := fun u hu => (hZ_props u hu).1
  have hw0 : ‖(1 / 2 : ℂ)‖ ≤ R := by rw [hhalf_norm]; linarith
  have hu0 : ∀ u ∈ Z, u ≠ (1 / 2 : ℂ) := by
    intro u hu h
    have hfu := (hZ_mem' u).mp hu |>.2
    rw [h, hcenter] at hfu
    norm_num at hfu
  have hB_log := logDeriv_blaschke_prod R hRpos Z m huZ hw0 hu0
  let S : ℂ := ∑ u ∈ Z, (m u : ℂ) * (1 / ((1 / 2 : ℂ) + u))
  let E : ℂ := ∑ u ∈ Z, (m u : ℂ) * ((starRingEnd ℂ) u /
    ((R : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2)))
  have hS_reindex : (∑ u ∈ Z, (m u : ℂ) * (1 / ((1 / 2 : ℂ) - u))) = S := by
    have himg := neg_neg_finset_image Z hZ_symm
    have h1 : (∑ u ∈ Z.image (fun x : ℂ => -x),
        (m u : ℂ) * (1 / ((1 / 2 : ℂ) - u))) =
        ∑ x ∈ Z, (m (-x) : ℂ) * (1 / ((1 / 2 : ℂ) - (-x))) :=
      Finset.sum_image (fun a _ b _ h => neg_injective h)
    rw [himg] at h1
    rw [h1]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hm_symm u hu, sub_neg_eq_add]
  have hB_split : logDeriv B (1 / 2) = S + E := by
    rw [hB_log, ← hS_reindex]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    ring
  have hS_eq : S = deriv f (1 / 2) / f (1 / 2) - deriv h (1 / 2) - E := by
    have h2 : logDeriv g (1 / 2) = deriv h (1 / 2) := by
      rw [hh_deriv_eq]; rfl
    have h3 : deriv f (1 / 2) / f (1 / 2) = logDeriv B (1 / 2) + deriv h (1 / 2) := by
      change logDeriv f (1 / 2) = logDeriv B (1 / 2) + deriv h (1 / 2)
      rw [hlog_f_eq, h2]
    rw [h3, hB_split]
    ring
  have hS_re : (∑ u ∈ Z, (m u : ℝ) * (1 / ((1 / 2 : ℂ) + u)).re) =
      (deriv f (1 / 2) / f (1 / 2)).re - (deriv h (1 / 2)).re - E.re := by
    have h := congrArg Complex.re hS_eq
    simpa [S, E, Complex.re_sum, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re] using h
  have hconst_re : (deriv f (1 / 2) / f (1 / 2)).re =
      1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
    rw [hderiv]
    simp
  have hE_bound := blaschke_E_bound (by linarith : 2 ≤ R) Z m huZ hZ_symm hm_symm
  have hE_re_le : -E.re ≤ (∑ u ∈ Z, (m u : ℝ)) / R ^ 2 := by
    have h1 : -E.re ≤ ‖E‖ := by
      have := Complex.abs_re_le_norm E
      linarith [neg_le_abs E.re]
    exact h1.trans hE_bound
  have hh_re_le : -(deriv h (1 / 2)).re ≤ 120 * ((M + Real.log 2) / R ^ 2) := by
    have h1 : -(deriv h (1 / 2)).re ≤ ‖deriv h (1 / 2)‖ := by
      have := Complex.abs_re_le_norm (deriv h (1 / 2))
      linarith [neg_le_abs (deriv h (1 / 2)).re]
    exact h1.trans hh_deriv_bound
  calc (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ) * (1 / ((1 / 2 : ℂ) + u)).re)
      = (∑ u ∈ Z, (m u : ℝ) * (1 / ((1 / 2 : ℂ) + u)).re) := by rfl
    _ = (deriv f (1 / 2) / f (1 / 2)).re - (deriv h (1 / 2)).re - E.re := hS_re
    _ = (deriv f (1 / 2) / f (1 / 2)).re + (-(deriv h (1 / 2)).re) + (-E.re) := by ring
    _ ≤ (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) +
          (∑ u ∈ Z, (m u : ℝ)) / R ^ 2 + 120 * ((M + Real.log 2) / R ^ 2) := by
        rw [hconst_re]
        linarith
    _ = (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) +
          (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ)) / R ^ 2 +
          120 * ((C * R * Real.log (R + 4) + Real.log 2) / R ^ 2) := by rfl


private theorem blaschke_zero_count_bound
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (hcenter : f (1 / 2) = 1 / 2)
    (C : ℝ) (hC : 0 < C)
    (hgrowth : ∀ R : ℝ, 2 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R →
      ‖f w‖ ≤ Real.exp (C * R * Real.log (R + 4)))
    (R : ℝ) (hR : 4 ≤ R) (hcircle : ∀ w : ℂ, ‖w‖ = R → f w ≠ 0)
    (Z : Finset ℂ) (hZ_mem : ∀ u : ℂ, u ∈ Z ↔ ‖u‖ < R ∧ f u = 0) :
    (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ)) ≤
      60 * (6 * C + 1) * R * Real.log (R + 4) := by
  have hRpos : 0 < R := by linarith
  let m : ℂ → ℕ := fun u => analyticOrderNatAt f u
  obtain ⟨R2, hR2Ioo, hcircle2⟩ := exists_zero_free_circle f hf hne (2 * R) (by linarith)
  have hR2pos : 0 < R2 := by linarith [hR2Ioo.1]
  have hR2_gt : R < R2 := by linarith [hR2Ioo.1]
  obtain ⟨Z2, g2, hfg2, hg2_ne, hg2_an, hZ2_props, hZ2_mem⟩ :=
    exists_blaschke_factor f hf hne R2 hR2pos hcircle2
  have hZ_sub : Z ⊆ Z2 := by
    intro u hu
    rw [hZ2_mem]
    obtain ⟨huR, hfu⟩ := (hZ_mem u).mp hu
    exact ⟨by linarith, hfu⟩
  let B2 : ℂ → ℂ := fun z => ∏ u ∈ Z2,
    ((R2 : ℂ) * (z - u) / ((R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * z)) ^ (m u)
  have hfg2' : ∀ w : ℂ, ‖w‖ ≤ R2 → f w = B2 w * g2 w := by
    intro w hw
    simpa [B2, m] using hfg2 w hw
  let M2 : ℝ := C * R2 * Real.log (R2 + 4)
  have hlogR2_4 : 0 < Real.log (R2 + 4) := Real.log_pos (by linarith)
  have hM2pos : 0 < M2 := by
    dsimp only [M2]; positivity
  have hB2_sphere : ∀ z : ℂ, ‖z‖ = R2 → ‖B2 z‖ = 1 := by
    intro z hz
    dsimp only [B2]
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro u hu
    rw [norm_pow, norm_phi_eq_one_sphere hR2pos u z (hZ2_props u hu).1 hz, one_pow]
  have hg2_bound_closed : ∀ w ∈ Metric.closedBall (0 : ℂ) R2, ‖g2 w‖ ≤ Real.exp M2 := by
    have hdiff : DiffContOnCl ℂ g2 (Metric.ball 0 R2) :=
      hg2_an.differentiableOn.diffContOnCl_ball subset_rfl
    have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R2), ‖g2 z‖ ≤ Real.exp M2 := by
      intro z hz
      have hzsphere : z ∈ Metric.sphere (0 : ℂ) R2 := by
        rwa [frontier_ball (0 : ℂ) (by linarith : R2 ≠ 0)] at hz
      have hzR : ‖z‖ = R2 := by simpa [Metric.mem_sphere, dist_zero_right] using hzsphere
      have hzle : ‖z‖ ≤ R2 := hzR.le
      have h1 := hfg2' z hzle
      have hB1 := hB2_sphere z hzR
      have hBne : B2 z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hB1; norm_num at hB1
      have hgz : g2 z = f z / B2 z := by
        rw [eq_div_iff hBne, mul_comm]
        exact h1.symm
      rw [hgz, norm_div, hB1, div_one]
      exact hgrowth R2 (by linarith [hR2Ioo.1]) z hzle
    intro w hw
    have hwcl := hw
    rw [← closure_ball (0 : ℂ) hR2pos.ne'] at hwcl
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hdiff hfront hwcl
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat, norm_one]
  have hhalf_le : ‖(1 / 2 : ℂ)‖ ≤ R2 := by rw [hhalf_norm]; linarith
  have hfg2_half := hfg2' (1 / 2) hhalf_le
  have hg2_half_ne : g2 (1 / 2) ≠ 0 := hg2_ne (1 / 2) hhalf_le
  have hB2_half_ne : B2 (1 / 2) ≠ 0 := by
    intro hB0
    have := hfg2_half
    rw [hB0, zero_mul] at this
    rw [hcenter] at this
    norm_num at this
  have hB2_lower : (1 / 2 : ℝ) * Real.exp (-M2) ≤ ‖B2 (1 / 2)‖ := by
    have hg2close := hg2_bound_closed (1 / 2) (by
      rw [Metric.mem_closedBall, dist_zero_right, hhalf_norm]; linarith)
    have hnormeq : ‖B2 (1 / 2)‖ * ‖g2 (1 / 2)‖ = (1 / 2 : ℝ) := by
      have := congrArg (fun z : ℂ => ‖z‖) hfg2_half
      simp only [hcenter, norm_mul, norm_div, Complex.norm_ofNat, norm_one] at this
      exact this.symm
    have hBpos : 0 < ‖B2 (1 / 2)‖ := norm_pos_iff.mpr hB2_half_ne
    have hgpos : 0 < ‖g2 (1 / 2)‖ := norm_pos_iff.mpr hg2_half_ne
    have h1 : ‖B2 (1 / 2)‖ = (1 / 2) / ‖g2 (1 / 2)‖ := by
      field_simp [hgpos.ne']; linarith [hnormeq]
    rw [h1]
    rw [le_div_iff₀ hgpos]
    calc (1 / 2 : ℝ) * Real.exp (-M2) * ‖g2 (1 / 2)‖
        ≤ (1 / 2 : ℝ) * Real.exp (-M2) * Real.exp M2 := by
          gcongr
      _ = 1 / 2 := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  set N : ℕ := ∑ u ∈ Z, m u
  have hB2_upper : ‖B2 (1 / 2)‖ ≤ ((5 : ℝ) / 6) ^ N := by
    dsimp only [B2]
    rw [norm_prod]
    have hprod_sdiff := Finset.prod_sdiff (s₁ := Z) (s₂ := Z2) hZ_sub
      (f := fun u : ℂ => ‖((R2 : ℂ) * ((1 / 2) - u) /
        ((R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2))) ^ (m u)‖)
    rw [← hprod_sdiff]
    have hleft_le : (∏ u ∈ Z2 \ Z, ‖((R2 : ℂ) * ((1 / 2) - u) /
        ((R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2))) ^ (m u)‖) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro u hu; positivity
      · intro u hu
        have huZ2 : u ∈ Z2 := (Finset.mem_sdiff.mp hu).1
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _)
          (norm_phi_le_one hR2pos u (1 / 2) (hZ2_props u huZ2).1 hhalf_le)
    have hright_le : (∏ u ∈ Z, ‖((R2 : ℂ) * ((1 / 2) - u) /
        ((R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2))) ^ (m u)‖) ≤ ((5 : ℝ) / 6) ^ N := by
      have hle : ∀ u ∈ Z, ‖((R2 : ℂ) * ((1 / 2) - u) /
          ((R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2))) ^ (m u)‖ ≤
          ((5 : ℝ) / 6) ^ (m u) := by
        intro u hu
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_phi_half_le (by linarith : 2 ≤ R) (by linarith [hR2Ioo.1] : 2 * R < R2) u
            ((hZ_mem u).mp hu).1) _
      calc (∏ u ∈ Z, ‖((R2 : ℂ) * ((1 / 2) - u) /
            ((R2 : ℂ) ^ 2 - (starRingEnd ℂ) u * (1 / 2))) ^ (m u)‖)
          ≤ ∏ u ∈ Z, ((5 : ℝ) / 6) ^ (m u) :=
            Finset.prod_le_prod₀ (fun u hu => norm_nonneg _) hle
        _ = ((5 : ℝ) / 6) ^ N := by rw [Finset.prod_pow_eq_pow_sum]
    exact (mul_le_mul hleft_le hright_le (by positivity) zero_le_one).trans_eq (one_mul _)
  have hB2_pos : 0 < ‖B2 (1 / 2)‖ := norm_pos_iff.mpr hB2_half_ne
  have hlog_lower := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-M2)) hB2_lower
  have hlog_expand : Real.log ((1 / 2 : ℝ) * Real.exp (-M2)) = -Real.log 2 - M2 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    rw [hloghalf]
    ring
  have hlog_upper : Real.log ‖B2 (1 / 2)‖ ≤ (N : ℝ) * Real.log (5 / 6) := by
    have := Real.log_le_log hB2_pos hB2_upper
    rwa [Real.log_pow] at this
  have hlog65 : Real.log (6 / 5) = -Real.log (5 / 6) := by
    rw [show (6 / 5 : ℝ) = (5 / 6)⁻¹ by norm_num, Real.log_inv]
  have hlog65_ge : (1 / 6 : ℝ) ≤ Real.log (6 / 5) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
    linarith
  have hN_bound : (N : ℝ) ≤ 6 * (M2 + Real.log 2) := by
    have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * Real.log (6 / 5) ≤ M2 + Real.log 2 := by
      rw [hlog_expand] at hlog_lower
      rw [hlog65] at hlog65_ge
      have h2 : (N : ℝ) * Real.log (5 / 6) = -((N : ℝ) * Real.log (6 / 5)) := by
        rw [hlog65]; ring
      linarith [hlog_lower, hlog_upper, h2]
    have h2 : (N : ℝ) * (1 / 6) ≤ (N : ℝ) * Real.log (6 / 5) :=
      mul_le_mul_of_nonneg_left hlog65_ge hN_nonneg
    linarith
  have hM2_bound : M2 + Real.log 2 ≤ (6 * C + 1) * R * Real.log (R + 4) := by
    have hR2_le : R2 ≤ 3 * R := by linarith [hR2Ioo.2]
    have hlog_le : Real.log (R2 + 4) ≤ 2 * Real.log (R + 4) := by
      have harg : R2 + 4 ≤ (R + 4) ^ 2 := by nlinarith [hR2Ioo.2, hR]
      calc Real.log (R2 + 4) ≤ Real.log ((R + 4) ^ 2) :=
            Real.log_le_log (by linarith) harg
        _ = 2 * Real.log (R + 4) := by rw [Real.log_pow]; norm_num
    have hlogpos : 0 ≤ Real.log (R + 4) := Real.log_nonneg (by linarith)
    have hlog2_le : Real.log 2 ≤ R * Real.log (R + 4) := by
      have hlog2 : Real.log 2 ≤ Real.log (R + 4) :=
        Real.log_le_log (by norm_num) (by linarith)
      nlinarith [hlogpos, hR]
    have h1 : M2 ≤ 6 * C * R * Real.log (R + 4) := by
      have hX : 0 ≤ C * (2 * Real.log (R + 4)) := by positivity
      calc M2 = R2 * (C * Real.log (R2 + 4)) := by dsimp [M2]; ring
        _ ≤ R2 * (C * (2 * Real.log (R + 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hC.le) hR2pos.le
        _ ≤ 3 * R * (C * (2 * Real.log (R + 4))) :=
            mul_le_mul_of_nonneg_right hR2_le hX
        _ = 6 * C * R * Real.log (R + 4) := by ring
    nlinarith [h1, hlog2_le]
  calc (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ)) = (N : ℝ) := by simp [N, m]
    _ ≤ 6 * (M2 + Real.log 2) := hN_bound
    _ ≤ 6 * ((6 * C + 1) * R * Real.log (R + 4)) := by gcongr
    _ ≤ 60 * (6 * C + 1) * R * Real.log (R + 4) := by
        have hnonneg : 0 ≤ (6 * C + 1) * R * Real.log (R + 4) := by
          have hlogpos : 0 ≤ Real.log (R + 4) := Real.log_nonneg (by linarith)
          positivity
        nlinarith

private lemma xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    ((s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    norm_num
  · have hrepos : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by
      intro h
      rw [h] at hs
      norm_num at hs
    have hxi := xi_formula hrepos hs0 h1
    rw [hxi]
    refine div_ne_zero ?_ (by norm_num)
    refine mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr h1)) ?_
    exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
      (Complex.Gammaℝ_ne_zero_of_re_pos hrepos)

private lemma xi_zero_re_bounds {s : ℂ}
    (hs : ((s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) = 0) :
    0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra h
    push Not at h
    have hle : 1 ≤ (1 - s).re := by simp; linarith
    have hnonzero := xi_ne_zero_of_one_le_re hle
    have heq := xi_even s
    exact hnonzero (heq.trans hs)
  · by_contra h
    push Not at h
    exact xi_ne_zero_of_one_le_re h hs

private lemma re_inv_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (1 / z).re := by
  rw [one_div, Complex.inv_re]
  refine div_pos hz (Complex.normSq_pos.mpr ?_)
  intro h0
  rw [h0] at hz
  simp at hz

private lemma f_shift_growth (w : ℂ) (R : ℝ) (hR : 2 ≤ R) (hwR : ‖w‖ ≤ R) :
    ‖(((1 / 2 + w) * ((1 / 2 + w) - 1) * completedRiemannZeta₀ (1 / 2 + w) + 1) / 2)‖ ≤
      Real.exp (25000 * R * Real.log (R + 4)) := by
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat, norm_one]
  have main : ∀ u : ℂ, 0 ≤ u.re → ‖u‖ ≤ R →
      ‖(((1 / 2 + u) * ((1 / 2 + u) - 1) * completedRiemannZeta₀ (1 / 2 + u) + 1) / 2)‖ ≤
        Real.exp (25000 * R * Real.log (R + 4)) := by
    intro u hu huR
    set s : ℂ := 1 / 2 + u with hsdef
    have hsre : 1 / 2 ≤ s.re := by
      rw [hsdef]; simp; linarith
    have hξ := xi_growth hsre
    have hws : ‖s‖ ≤ 2 * R := by
      have h := norm_add_le ((1 / 2 : ℂ)) u
      rw [hhalf_norm] at h
      rw [hsdef]
      nlinarith
    have hlog_le : Real.log (‖s‖ + 4) ≤ 2 * Real.log (R + 4) := by
      have harg : ‖s‖ + 4 ≤ (R + 4) ^ 2 := by
        nlinarith [norm_nonneg s, hws, hR]
      calc Real.log (‖s‖ + 4) ≤ Real.log ((R + 4) ^ 2) :=
            Real.log_le_log (by positivity) harg
        _ = 2 * Real.log (R + 4) := by rw [Real.log_pow]; norm_num
    have hlog_nonneg : 0 ≤ Real.log (‖s‖ + 4) := Real.log_nonneg (by linarith [norm_nonneg s])
    have hlogR_nonneg : 0 ≤ Real.log (R + 4) := Real.log_nonneg (by linarith)
    have hS_le : ‖s‖ + 2 ≤ 3 * R := by nlinarith [norm_nonneg s, hws, hR]
    have h1 : 2000 * (‖s‖ + 2) ≤ 6000 * R := by nlinarith
    have h2 : 2000 * (‖s‖ + 2) * Real.log (‖s‖ + 4) ≤
        6000 * R * (2 * Real.log (R + 4)) := by
      exact mul_le_mul h1 hlog_le hlog_nonneg (by positivity)
    have hexp_le : 2000 * (‖s‖ + 2) * Real.log (‖s‖ + 4) ≤
        25000 * R * Real.log (R + 4) := by
      have hRpos : 0 ≤ R := by linarith
      nlinarith
    calc ‖(((1 / 2 + u) * ((1 / 2 + u) - 1) * completedRiemannZeta₀ (1 / 2 + u) + 1) / 2)‖
        = ‖(s * (s - 1) * completedRiemannZeta₀ s + 1) / 2‖ := by rw [hsdef]
      _ ≤ Real.exp (2000 * (‖s‖ + 2) * Real.log (‖s‖ + 4)) := hξ
      _ ≤ Real.exp (25000 * R * Real.log (R + 4)) := Real.exp_le_exp.mpr hexp_le
  by_cases hw : 0 ≤ w.re
  · exact main w hw hwR
  · have hw' : 0 ≤ (-w).re := by simp; linarith
    have hwR' : ‖-w‖ ≤ R := by simpa using hwR
    have h := main (-w) hw' hwR'
    have heq := xi_even (1 / 2 + w)
    have harg : 1 - (1 / 2 + w) = 1 / 2 + (-w) := by ring
    have hfun : (((1 / 2 + (-w)) * ((1 / 2 + (-w)) - 1) *
        completedRiemannZeta₀ (1 / 2 + (-w)) + 1) / 2) =
        (((1 / 2 + w) * ((1 / 2 + w) - 1) *
        completedRiemannZeta₀ (1 / 2 + w) + 1) / 2) := by
      rw [← harg]
      exact heq
    rwa [hfun] at h

private lemma f_shift_zero_of_zeta_zero {z : ℂ} (hz0 : riemannZeta z = 0)
    (hre : 0 < z.re) (hre1 : z.re < 1) :
    (((1 / 2 + (z - 1 / 2)) * ((1 / 2 + (z - 1 / 2)) - 1) *
        completedRiemannZeta₀ (1 / 2 + (z - 1 / 2)) + 1) / 2) = 0 := by
  have hsum : (1 / 2 : ℂ) + (z - 1 / 2) = z := by ring
  rw [hsum]
  have hz0' : z ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hz1 : z ≠ 1 := by intro h; rw [h] at hre1; simp at hre1
  have hxi := xi_formula hre hz0' hz1
  rw [hxi, hz0, zero_mul, mul_zero, zero_div]

private theorem lemma43_zero_mass_proof (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re)) ≤
      2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  let f : ℂ → ℂ := fun w =>
    (((1 / 2 + w) * ((1 / 2 + w) - 1) * completedRiemannZeta₀ (1 / 2 + w) + 1) / 2)
  have hf : Differentiable ℂ f := by
    intro w
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 / 2) + w) w := by
      exact differentiableAt_id.const_add (1 / 2)
    have h2 := (differentiable_xi.differentiableAt (x := (1 / 2 + w))).comp w h1
    simpa [f, Function.comp_def] using h2
  have heven : ∀ w, f (-w) = f w := by
    intro w
    have h := xi_even (1 / 2 + w)
    have harg : 1 - (1 / 2 + w) = 1 / 2 + (-w) := by ring
    dsimp only [f]
    rw [← harg]
    exact h
  have hcenter : f (1 / 2) = 1 / 2 := by
    have h : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
    simp only [f, h]
    norm_num
  have hne : f ≠ 0 := by
    intro h0
    have := hcenter
    rw [h0] at this
    norm_num at this
  have hderiv : deriv f (1 / 2) / f (1 / 2) =
      ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ) := by
    have hd : deriv f (1 / 2) =
        ((1 + ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ)) / 2 := by
      simpa [f] using deriv_f_center
    rw [hd, hcenter]
    push_cast
    field_simp
    ring
  set Cg : ℝ := 25000 with hCgdef
  have hCg : 0 < Cg := by norm_num [Cg]
  have hgrowth : ∀ R : ℝ, 2 ≤ R → ∀ w : ℂ, ‖w‖ ≤ R →
      ‖f w‖ ≤ Real.exp (Cg * R * Real.log (R + 4)) := by
    intro R hR w hw
    simpa [f, Cg] using f_shift_growth w R hR hw
  set C0 : ℝ := 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 with hC0def
  let S_target : ℝ := ∑ z ∈ s,
    (analyticOrderNatAt riemannZeta z : ℝ) * (1 / z).re
  have hS_bound : S_target ≤ C0 := by
    by_contra hSle
    push Not at hSle
    have hδ : 0 < S_target - C0 := by linarith
    set K : ℝ := 480 * Cg + 180 with hKdef
    have hKpos : 0 < K := by dsimp only [K]; positivity
    have htend : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ))
        Filter.atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hshift : Filter.Tendsto (fun R : ℝ => R + 4) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_add tendsto_const_nhds
    have hcomp := htend.comp hshift
    have hev1 : ∀ᶠ R in Filter.atTop,
        Real.log (R + 4) / (R + 4) ^ (1 / 2 : ℝ) < (S_target - C0) / (2 * K) :=
      hcomp.eventually (Iio_mem_nhds (by positivity))
    have hev2 : ∀ᶠ R in Filter.atTop, (3 : ℝ) ≤ R := Filter.eventually_ge_atTop 3
    obtain ⟨A1, hA1⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
    set Dmax : ℝ := ∑ z ∈ s, ‖z - 1 / 2‖ with hDmaxdef
    set A : ℝ := max 5 (max (Dmax + 1) A1) with hAdef
    have hApos : 0 < A := by rw [hAdef]; linarith [le_max_left 5 (max (Dmax + 1) A1)]
    obtain ⟨R, hRIoo, hcircle⟩ := exists_zero_free_circle f hf hne A hApos
    have hRgeA : A ≤ R := le_of_lt hRIoo.1
    have hR4 : 4 ≤ R := by
      have : (5 : ℝ) ≤ A := le_max_left _ _
      linarith
    have hR3 : (3 : ℝ) ≤ R := by linarith
    have hA1R : A1 ≤ R := by
      have : A1 ≤ max (Dmax + 1) A1 := le_max_right _ _
      have : max (Dmax + 1) A1 ≤ A := le_max_right 5 _
      linarith
    have hDmaxR : Dmax + 1 ≤ R := by
      have : Dmax + 1 ≤ max (Dmax + 1) A1 := le_max_left _ _
      have : max (Dmax + 1) A1 ≤ A := le_max_right 5 _
      linarith
    have hRdist : ∀ z ∈ s, ‖z - 1 / 2‖ < R := by
      intro z hz
      have hle : ‖z - 1 / 2‖ ≤ Dmax :=
        Finset.single_le_sum (f := fun z : ℂ => ‖z - 1 / 2‖)
          (fun w _ => norm_nonneg _) hz
      linarith
    obtain ⟨Z, g, hfg, hg_ne, hg_an, hZ_props, hZ_mem⟩ :=
      exists_blaschke_factor f hf hne R (by linarith) hcircle
    have hm := blaschke_mass_bound f hf heven hne hcenter hderiv Cg hCg hgrowth
      R hR4 hcircle Z hZ_mem
    have hzc := blaschke_zero_count_bound f hf hne hcenter Cg hCg hgrowth
      R hR4 hcircle Z hZ_mem
    let Simg : Finset ℂ := s.image (fun z : ℂ => z - 1 / 2)
    have hS_img : S_target = ∑ u ∈ Simg,
        (analyticOrderNatAt f u : ℝ) * (1 / ((1 / 2 : ℂ) + u)).re := by
      simp only [S_target, Simg]
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro z hz
        have hz_sub : (1 / 2 : ℂ) + (z - 1 / 2) = z := by ring
        rw [hz_sub]
        have hord : analyticOrderNatAt f (z - 1 / 2) = analyticOrderNatAt riemannZeta z := by
          obtain ⟨hz0, hre, hre1⟩ := hs z hz
          simpa [f] using analyticOrderNatAt_f_eq_zeta (z := z) hre hre1
        rw [hord]
      · intro a _ b _ hab
        linear_combination hab
    have hSimg_sub : Simg ⊆ Z := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨z, hz, rfl⟩ := hu
      rw [hZ_mem]
      refine ⟨hRdist z hz, ?_⟩
      obtain ⟨hz0, hre, hre1⟩ := hs z hz
      have hzero := f_shift_zero_of_zeta_zero hz0 hre hre1
      simpa [f] using hzero
    have hZ_nonneg : ∀ u ∈ Z,
        0 ≤ (analyticOrderNatAt f u : ℝ) * (1 / ((1 / 2 : ℂ) + u)).re := by
      intro u hu
      have hfu : f u = 0 := ((hZ_mem u).mp hu).2
      have hxi0 : ((1 / 2 + u) * ((1 / 2 + u) - 1) *
          completedRiemannZeta₀ (1 / 2 + u) + 1) / 2 = 0 := by
        simpa [f] using hfu
      have hbounds := xi_zero_re_bounds hxi0
      exact mul_nonneg (Nat.cast_nonneg _) (re_inv_pos_of_re_pos hbounds.1).le
    have hsub_le : (∑ u ∈ Simg,
        (analyticOrderNatAt f u : ℝ) * (1 / ((1 / 2 : ℂ) + u)).re) ≤
        (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ) * (1 / ((1 / 2 : ℂ) + u)).re) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSimg_sub (fun u huZ _ => hZ_nonneg u huZ)
    have herr_bound : (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ)) / R ^ 2 +
        120 * ((Cg * R * Real.log (R + 4) + Real.log 2) / R ^ 2) < S_target - C0 := by
      have hRpos : 0 < R := by linarith
      have hlogpos : 0 ≤ Real.log (R + 4) := Real.log_nonneg (by linarith)
      have hN_nonneg : 0 ≤ ∑ u ∈ Z, (analyticOrderNatAt f u : ℝ) :=
        Finset.sum_nonneg fun u _ => Nat.cast_nonneg _
      have h1 : (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ)) / R ^ 2 ≤
          60 * (6 * Cg + 1) * R * Real.log (R + 4) / R ^ 2 :=
        div_le_div_of_nonneg_right hzc (by positivity)
      have h1' : 60 * (6 * Cg + 1) * R * Real.log (R + 4) / R ^ 2 =
          60 * (6 * Cg + 1) * Real.log (R + 4) / R := by
        field_simp
      have h2 : 120 * ((Cg * R * Real.log (R + 4) + Real.log 2) / R ^ 2) =
          120 * Cg * Real.log (R + 4) / R + 120 * Real.log 2 / R ^ 2 := by
        field_simp
      have hlog2_le : Real.log 2 ≤ Real.log (R + 4) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hR2ge : 1 ≤ R ^ 2 := by nlinarith
      have h3 : 120 * Real.log 2 / R ^ 2 ≤ 120 * Real.log (R + 4) / R := by
        have hR2pos : 0 < R ^ 2 := by positivity
        rw [div_le_iff₀ hR2pos]
        have hR1 : (1 : ℝ) ≤ R := by linarith
        have hEq : 120 * Real.log (R + 4) / R * R ^ 2 =
            120 * (Real.log (R + 4) * R) := by
          field_simp [hRpos.ne']
        rw [hEq]
        calc 120 * Real.log 2 ≤ 120 * Real.log (R + 4) := by linarith
          _ ≤ 120 * (Real.log (R + 4) * R) := by
              have hm : Real.log (R + 4) ≤ Real.log (R + 4) * R := by
                have := mul_le_mul_of_nonneg_left hR1 hlogpos
                simpa using this
              linarith
      have hsqrt_le : Real.sqrt (R + 4) ≤ R := by
        rw [Real.sqrt_le_iff]
        constructor <;> nlinarith [hR3]
      have hlog_div : Real.log (R + 4) / R ≤
          Real.log (R + 4) / (R + 4) ^ (1 / 2 : ℝ) := by
        rw [show (R + 4) ^ (1 / 2 : ℝ) = Real.sqrt (R + 4) by
          rw [Real.sqrt_eq_rpow]]
        exact div_le_div_of_nonneg_left hlogpos (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
      have hsmall := (hA1 R hA1R).1
      have herr_le : (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ)) / R ^ 2 +
          120 * ((Cg * R * Real.log (R + 4) + Real.log 2) / R ^ 2) ≤
          K * (Real.log (R + 4) / (R + 4) ^ (1 / 2 : ℝ)) := by
        calc (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ)) / R ^ 2 +
            120 * ((Cg * R * Real.log (R + 4) + Real.log 2) / R ^ 2)
            ≤ 60 * (6 * Cg + 1) * Real.log (R + 4) / R +
                (120 * Cg * Real.log (R + 4) / R + 120 * Real.log 2 / R ^ 2) := by
              rw [← h1', ← h2]; linarith [h1]
          _ ≤ 60 * (6 * Cg + 1) * Real.log (R + 4) / R +
                (120 * Cg * Real.log (R + 4) / R + 120 * Real.log (R + 4) / R) := by
              gcongr
          _ = (480 * Cg + 180) * (Real.log (R + 4) / R) := by ring
          _ ≤ (480 * Cg + 180) * (Real.log (R + 4) / (R + 4) ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = K * (Real.log (R + 4) / (R + 4) ^ (1 / 2 : ℝ)) := by rw [hKdef]
      have hmul : K * (Real.log (R + 4) / (R + 4) ^ (1 / 2 : ℝ)) <
          K * ((S_target - C0) / (2 * K)) :=
        mul_lt_mul_of_pos_left hsmall hKpos
      have hhalf : K * ((S_target - C0) / (2 * K)) = (S_target - C0) / 2 := by
        field_simp [hKpos.ne']
      linarith
    have hS_le_full : S_target ≤
        (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) +
        (∑ u ∈ Z, (analyticOrderNatAt f u : ℝ)) / R ^ 2 +
        120 * ((Cg * R * Real.log (R + 4) + Real.log 2) / R ^ 2) := by
      rw [hS_img]
      exact hsub_le.trans hm
    have hC0eq : C0 = 1 + Real.eulerMascheroniConstant / 2 -
        Real.log (4 * Real.pi) / 2 := rfl
    linarith
  have hD_eq : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re)) =
      2 * S_target := by
    simp only [S_target]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  calc (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re))
      = 2 * S_target := hD_eq
    _ ≤ 2 * C0 := by linarith
    _ = 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
        rw [hC0def]; ring


end P3Helpers

/-- LEAF: Ramare 2013 page 118 Lemma 4.3: the sum over all nontrivial zeros rho of
zeta, counted with multiplicity, of 1/(rho (1 - rho)) = 2 Re(1/rho) equals
2 + gamma - log 4 pi, and every term is positive since Re(1/rho) = Re rho/|rho| ^ 2 > 0;
hence every finite set of nontrivial zeros has weighted mass of 2 Re(1/rho) at most
2 + gamma - log 4 pi. Needs the Hadamard product of the completed zeta function,
not in Mathlib. Class HARD. -/
theorem lemma43_zero_mass (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re)) ≤
      2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  have h₁ : ∀ z ∈ s, 0 < (2 * (1 / z).re : ℝ) := by
    intro z hz
    have h₂ : 0 < z.re := (hs z hz).2.1
    have h₃ : z ≠ 0 := by
      intro h
      have h₄ : z.re = 0 := by
        have h₅ : z = 0 := h
        have h₆ : z.re = 0 ∧ z.im = 0 := by rw [Complex.ext_iff] at h₅; exact h₅
        exact h₆.1
      linarith
    have h₄ : (2 * (1 / z).re : ℝ) = 2 * z.re / (z.re * z.re + z.im * z.im) := by
      simp [Complex.inv_re, Complex.normSq_apply]
      <;> ring_nf
      <;> field_simp
      <;> ring_nf
    rw [h₄]
    have h₅ : 0 < z.re * z.re + z.im * z.im := by
      have h₅₁ : 0 < Complex.normSq z := Complex.normSq_pos.mpr h₃
      simpa [Complex.normSq_apply] using h₅₁
    have h₆ : 0 < 2 * z.re := by linarith
    positivity
  
  have h₂ : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re)) ≥ 0 := by
    apply Finset.sum_nonneg
    intro z a
    have h₃ : 0 ≤ (analyticOrderNatAt riemannZeta z : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have h₄ : 0 < (2 * (1 / z).re : ℝ) := h₁ z a
    have h₅ : 0 ≤ (2 * (1 / z).re : ℝ) := by linarith
    nlinarith
  
  -- The Hadamard product of the completed zeta function gives:
  -- ∑ over all nontrivial zeros ρ of 2 Re(1/ρ) = 2 + γ − log(4π)
  -- This identity is NOT in Mathlib (no Hadamard product / canonical product / explicit formula).
  -- Without it, no bound on arbitrary finite subset sums by 2 + γ − log(4π) is possible.
  exact lemma43_zero_mass_proof s hs

/-- Proved: on the critical line 2 Re(1/rho) = 1/(1/4 + gamma ^ 2). -/
theorem two_re_inv_of_re_half (z : ℂ) (h : z.re = 1 / 2) :
    2 * (1 / z).re = 1 / (1 / 4 + z.im ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, h]
  have hp : (0 : ℝ) < 1 / 4 + z.im ^ 2 := by positivity
  field_simp
  ring

/-- Proved: log pi > 1.144729. -/
theorem log_pi_gt' : (1.144729 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt pi_pos]
  have e : exp (1.144729 : ℝ) = exp 1 * exp 0.144729 := by rw [← exp_add]; norm_num
  have h1 := exp_one_lt_d9
  have h2 := Real.exp_bound' (x := (0.144729 : ℝ)) (by norm_num) (by norm_num) (n := 7)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  have := pi_gt_d6
  rw [e]; nlinarith [exp_pos (0.144729 : ℝ), exp_pos 1]

/-- Proved: 2 + gamma - log 4 pi < 0.0462; true value 0.0461914. -/
theorem lemma43_constant_lt : 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) <
    0.0462 := by
  have hg := LeanLab.ChenExplicit.Gamma.gamma_lt
  have hl2 := Real.log_two_gt_d9
  have hlp := log_pi_gt'
  have h4 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) pi_ne_zero,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [h4]
  linarith

/-- Exact statement of `Decomp536aSplitMassP2.critical_line_mass`.
CONDITIONAL ON `lemma43_zero_mass`. -/
theorem critical_line_mass_of_leaves (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ z.re = 1 / 2) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / (1 / 4 + z.im ^ 2)) ≤ 0.0462 := by
  have heq : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / (1 / 4 + z.im ^ 2)) =
      ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [two_re_inv_of_re_half z (hs z hz).2, div_eq_mul_one_div]
  rw [heq]
  have hm := lemma43_zero_mass s (fun z hz => by
    refine ⟨(hs z hz).1, ?_, ?_⟩ <;> rw [(hs z hz).2] <;> norm_num)
  linarith [lemma43_constant_lt]

end LeanLab.ChirreHagen2025.Decomp536aSplitMassP3

#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP3.two_re_inv_of_re_half
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP3.log_pi_gt'
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP3.lemma43_constant_lt
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP3.critical_line_mass_of_leaves
