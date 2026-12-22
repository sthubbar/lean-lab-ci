import LeanLab.LanguascoPintzZaccagnini2007.HuxleyRightMellin901
import LeanLab.LanguascoPintzZaccagnini2007.MontgomeryKernel855
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
Huxley 1972 page 166. The finite and vertical forms of the detector contour shift.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Complex Filter Set
open scoped Topology

/-- Huxley 1972 page 166, displays 3.5 and 3.6. The Gamma pole at zero is
removable and the rectangle integral is the residue at the shifted zeta pole. -/
theorem huxley_mellin_rectangle901 (ρ : ℂ) (hρ : riemannZeta ρ = 0)
    (Y : ℝ) (hY : 0 < Y) (M : ℂ → ℂ) (hM : Differentiable ℂ M)
    (a b H : ℝ) (ha : -1 < a) (ha₀ : a < 0) (hb : (1 - ρ).re < b) (hH : |ρ.im| < H) :
    RectangleIntegral' (fun w => riemannZeta (ρ + w) * M (ρ + w) *
      (Y : ℂ) ^ w * Gamma w) ((a : ℂ) - I * H) ((b : ℂ) + I * H) =
        M 1 * (Y : ℂ) ^ (1 - ρ) * Gamma (1 - ρ) := by
  let p := 1 - ρ
  let z := (a : ℂ) - I * H
  let w := (b : ℂ) + I * H
  let F (v : ℂ) := riemannZeta (ρ + v) * M (ρ + v) * (Y : ℂ) ^ v * Gamma v
  have hρ₁ : ρ.re < 1 :=
    lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hρ
  have hp : 0 < p.re := by simpa [p] using sub_pos.mpr hρ₁
  have hp₀ : p ≠ 0 := fun h => by simp [h] at hp
  have hp₁ : ρ + p = 1 := by dsimp [p]; ring
  have hb₀ : 0 < b := hp.trans hb
  have hH₀ : 0 < H := (abs_nonneg _).trans_lt hH
  have hab : a ≤ b := by linarith
  have hHH : -H ≤ H := by linarith
  have hzr : z.re = a := by simp [z]
  have hwr : w.re = b := by simp [w]
  have hzi : z.im = -H := by simp [z]
  have hwi : w.im = H := by simp [w]
  have hr : z.re ≤ w.re := by rwa [hzr, hwr]
  have hi : z.im ≤ w.im := by rwa [hzi, hwi]
  have hpin : Rectangle z w ∈ 𝓝 p := by
    simp only [rectangle_mem_nhds_iff, hzr, hwr, hzi, hwi, uIoo_of_le hab, uIoo_of_le hHH,
      mem_reProdIm, mem_Ioo]
    have hpi : p.im = -ρ.im := by simp [p]
    have him := abs_lt.mp hH
    exact ⟨⟨ha₀.trans hp, hb⟩, ⟨by linarith, by linarith⟩⟩
  have h0in : Rectangle z w ∈ 𝓝 (0 : ℂ) := by
    simp only [rectangle_mem_nhds_iff, hzr, hwr, hzi, hwi, uIoo_of_le hab, uIoo_of_le hHH,
      mem_reProdIm, mem_Ioo, zero_re, zero_im]
    exact ⟨⟨ha₀, hb₀⟩, ⟨by linarith, hH₀⟩⟩
  have hU : IsOpen {v : ℂ | -1 < v.re} := isOpen_lt continuous_const Complex.continuous_re
  let N (v : ℂ) := riemannZeta₁ (ρ + v) * M (ρ + v) * (Y : ℂ) ^ v
  let _ : NeZero (Y : ℂ) := ⟨ofReal_ne_zero.mpr hY.ne'⟩
  have hshift : Differentiable ℂ (fun v : ℂ => ρ + v) := by fun_prop
  have hN : Differentiable ℂ N :=
    ((differentiable_riemannZeta₁.comp hshift).mul (hM.comp hshift)).mul
      (differentiable_const_cpow_of_neZero _)
  have hζ (v : ℂ) (hv : v ≠ p) :
      riemannZeta₁ (ρ + v) = (v - p) * riemannZeta (ρ + v) := by
    have hne : ρ + v ≠ 1 := fun he => hv (by linear_combination he - hp₁)
    rw [riemannZeta_eq_inv_sub_mul hne, show ρ + v - 1 = v - p by dsimp [p]; ring]
    exact (mul_inv_cancel_left₀ (sub_ne_zero.mpr hv) _).symm
  have hN₀ : N 0 = 0 := by
    dsimp only [N]
    rw [hζ 0 (Ne.symm hp₀), add_zero, hρ]
    simp
  let G (v : ℂ) := dslope N 0 v * Gamma (v + 1)
  have hG : DifferentiableOn ℂ G {v : ℂ | -1 < v.re} := by
    apply ((Complex.differentiableOn_dslope (hU.mem_nhds (by norm_num))).2
      hN.differentiableOn).mul
    intro v hv
    have hpos : 0 < (v + 1).re := by
      change -1 < v.re at hv
      simp only [add_re, one_re]
      linarith
    exact ((hasDerivAt_Gamma_of_re_pos hpos).differentiableAt.comp v
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  have hG_eq (v : ℂ) (hv : v ≠ p) (hv₀ : v ≠ 0) : G v = (v - p) * F v := by
    dsimp [G, F]
    rw [Gamma_add_one v hv₀, ← mul_assoc, mul_comm (dslope N 0 v) v]
    have h := sub_smul_dslope N (0 : ℂ) v
    simp only [sub_zero, smul_eq_mul, hN₀] at h
    rw [h]
    dsimp only [N]
    rw [hζ v hv]
    ring
  have hGp : G p = M 1 * (Y : ℂ) ^ p * Gamma p := by
    dsimp only [G]
    rw [Gamma_add_one p hp₀, ← mul_assoc, mul_comm (dslope N 0 p) p]
    have h := sub_smul_dslope N (0 : ℂ) p
    simp only [sub_zero, smul_eq_mul, hN₀] at h
    rw [h]
    simp [N, hp₁]
  have hrect : Rectangle z w ⊆ {v : ℂ | -1 < v.re} := by
    intro v hv
    have h := (mem_reProdIm.mp hv).1
    rw [uIcc_of_le hr, hzr, hwr] at h
    exact ha.trans_le h.1
  let Fhat (v : ℂ) := G v / (v - p)
  have hbdr : Set.EqOn F Fhat (RectangleBorder z w) := by
    intro v hv
    have hvp : v ≠ p := fun he => not_mem_rectangleBorder_of_rectangle_mem_nhds hpin (he ▸ hv)
    have hv₀ : v ≠ 0 := fun he => not_mem_rectangleBorder_of_rectangle_mem_nhds h0in (he ▸ hv)
    change F v = G v / (v - p)
    rw [hG_eq v hvp hv₀, mul_comm (v - p), mul_div_cancel_right₀ _ (sub_ne_zero.mpr hvp)]
  change RectangleIntegral' F z w = _
  rw [RectangleIntegral'_congr hbdr, ← hGp]
  apply ResidueTheoremOnRectangleWithSimplePole hr hi hpin
    ((Complex.differentiableOn_dslope hpin).mpr (hG.mono hrect))
  intro v hv
  have hvp : v ≠ p := hv.2
  change G v / (v - p) - G p / (v - p) = dslope G p v
  rw [dslope_of_ne G hvp, slope_def_field, sub_div]

#print axioms huxley_mellin_rectangle901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Complex Filter MeasureTheory Set
open LeanLab.BHP1997
open scoped Topology

/-- Huxley 1972 page 166, displays 3.5 and 3.6. The vertical contour
can be moved to the line on which the zeta argument has real part one half. -/
theorem huxley_mellin_vertical_shift901 (ρ : ℂ) (hρ : riemannZeta ρ = 0)
    (hβ : 5 / 6 ≤ ρ.re) (Y : ℝ) (hY : 0 < Y) (M : ℂ → ℂ) (hM : Differentiable ℂ M)
    (B : ℝ) (hB : 0 ≤ B) (hMbound : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖M s‖ ≤ B) :
    let F (w : ℂ) := riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w * Gamma w
    VerticalIntegral' F 2 = VerticalIntegral' F (1 / 2 - ρ.re) +
      M 1 * (Y : ℂ) ^ (1 - ρ) * Gamma (1 - ρ) := by
  intro F
  let a : ℝ := 1 / 2 - ρ.re
  let w (x t : ℝ) := (x : ℂ) + (t : ℂ) * I
  let z (x t : ℝ) := ρ + w x t
  have hβ₁ : ρ.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hρ
  have ha₀ : -1 / 2 < a := by dsimp [a]; linarith
  have ha₁ : a ≤ -1 / 3 := by dsimp [a]; linarith
  have hab : a ≤ 2 := by linarith
  have hwre (x t : ℝ) : (w x t).re = x := by simp [w]
  have hwim (x t : ℝ) : (w x t).im = t := by simp [w]
  have hzre (x t : ℝ) : (z x t).re = ρ.re + x := by simp [z, hwre]
  have hzim (x t : ℝ) : (z x t).im = ρ.im + t := by simp [z, hwim]
  obtain ⟨G, -, hγ⟩ := Decomp560a.Gamma_bounded_on_positive_strip
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 6)
  let P : ℝ := Y ^ a + Y ^ (2 : ℝ)
  let L : ℝ := 12 + 2 * |ρ.im|
  let K : ℝ := G / (1 / 4 : ℝ) ^ 4
  let C : ℝ := L * B * P * K
  have hpow (x : ℝ) (hx : x ∈ Icc a 2) : Y ^ x ≤ P := by
    by_cases hy : 1 ≤ Y
    · exact (Real.rpow_le_rpow_of_exponent_le hy hx.2).trans
        (le_add_of_nonneg_left (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_ge hY (le_of_not_ge hy) hx.1).trans
        (le_add_of_nonneg_right (by positivity))
  have hzr (x t : ℝ) (hx : x ∈ Icc a 2) : 1 / 2 ≤ (z x t).re := by
    rw [hzre]
    have h := hx.1
    dsimp [a] at h
    linarith
  have hζ (x t : ℝ) (hx : x ∈ Icc a 2) (hd : 1 / 2 ≤ ‖z x t - 1‖) :
      ‖riemannZeta (z x t)‖ ≤ L * (1 + t ^ 2) := by
    have hne : z x t ≠ 1 := by
      intro he
      norm_num [he] at hd
    have hnorm := Complex.norm_le_abs_re_add_abs_im (z x t)
    rw [abs_of_nonneg (by linarith [hzr x t hx]), hzre, hzim] at hnorm
    have hbound : ‖z x t‖ ≤ 3 + |ρ.im| + |t| := by
      linarith [abs_add_le ρ.im t, hx.2]
    have hinv : ‖(z x t - 1)⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖z x t - 1‖)]
      linarith
    rw [riemannZeta_eq_inv_sub_add hne]
    refine (norm_add_le _ _).trans ?_
    have hgrowth := montgomery_zeta_regular_growth_task855 _ (hzr x t hx)
    have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    dsimp [L]
    nlinarith [mul_nonneg (abs_nonneg ρ.im) (sq_nonneg t)]
  have hF (x t : ℝ) (hx : x ∈ Icc a 2) (hd : 1 / 2 ≤ ‖z x t - 1‖)
      (ht : 1 / 4 ≤ |x| ∨ 1 ≤ |t|) : ‖F (w x t)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    have hgamma := jutila_gamma_decay_task855 (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hγ (w x t)
      (by rw [hwre]; linarith [hx.1]) (by rw [hwre]; exact hx.2)
      (by rwa [hwre, hwim])
    rw [hwim] at hgamma
    change ‖riemannZeta (z x t) * M (z x t) * (Y : ℂ) ^ w x t * Gamma (w x t)‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hY, hwre]
    have hL₀ : 0 ≤ L := by dsimp [L]; positivity
    have hP₀ : 0 ≤ P := by dsimp [P]; positivity
    have hLP : 0 ≤ L * (1 + t ^ 2) * B * P := by positivity
    calc
      _ ≤ L * (1 + t ^ 2) * B * P * (K * (1 + t ^ 2)⁻¹ ^ 2) :=
        mul_le_mul (mul_le_mul (mul_le_mul (hζ x t hx hd) (hMbound _ (hzr x t hx))
          (norm_nonneg _) (by positivity)) (hpow x hx) (by positivity) (by positivity))
          hgamma (norm_nonneg _) hLP
      _ = _ := by
        dsimp [C]
        field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
  have hLeftDist (t : ℝ) : 1 / 2 ≤ ‖z a t - 1‖ := by
    have h := abs_re_le_norm (z a t - 1)
    rw [sub_re, one_re, hzre, show ρ.re + a - 1 = -(1 / 2 : ℝ) by dsimp [a]; ring] at h
    simpa using h
  have hRightDist (t : ℝ) : 1 / 2 ≤ ‖z 2 t - 1‖ := by
    have h := abs_re_le_norm (z 2 t - 1)
    rw [sub_re, one_re, hzre, abs_of_nonneg (by linarith)] at h
    linarith
  have hcont (x : ℝ) (hx : -1 < x) (hx₀ : x ≠ 0)
      (hd : ∀ t : ℝ, 1 / 2 ≤ ‖z x t - 1‖) : Continuous (fun t : ℝ => F (w x t)) := by
    have hw : Continuous (w x) := by dsimp [w]; fun_prop
    have hz : Continuous (z x) := by dsimp [z]; fun_prop
    let _ : NeZero (Y : ℂ) := ⟨ofReal_ne_zero.mpr hY.ne'⟩
    have hYc : Continuous (fun v : ℂ => (Y : ℂ) ^ v) :=
      (differentiable_const_cpow_of_neZero (Y : ℂ)).continuous
    apply continuous_iff_continuousAt.mpr
    intro t
    have hne : z x t ≠ 1 := by
      intro he
      have h := hd t
      norm_num [he] at h
    have hzcont := (analyticAt_riemannZeta hne).continuousAt.comp hz.continuousAt
    have hΓ : DifferentiableAt ℂ Gamma (w x t) := by
      apply differentiableAt_Gamma
      intro n hn
      have hre := congrArg Complex.re hn
      rw [hwre, neg_re, natCast_re] at hre
      rcases n with _ | n
      · exact hx₀ (by simpa using hre)
      · have hn₁ : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        linarith
    exact ((hzcont.mul (hM.continuous.continuousAt.comp hz.continuousAt)).mul
      (hYc.continuousAt.comp hw.continuousAt)).mul (hΓ.continuousAt.comp hw.continuousAt)
  have hLeft : Integrable (fun t : ℝ => F (w a t)) := by
    refine (integrable_inv_one_add_sq.const_mul C).mono'
      (hcont a (by linarith) (by linarith) hLeftDist).aestronglyMeasurable ?_
    exact Eventually.of_forall fun t => hF a t ⟨le_rfl, hab⟩ (hLeftDist t)
      (Or.inl (by rw [abs_of_nonpos (by linarith)]; linarith))
  have hRight : Integrable (fun t : ℝ => F (w 2 t)) := by
    refine (integrable_inv_one_add_sq.const_mul C).mono'
      (hcont 2 (by norm_num) (by norm_num) hRightDist).aestronglyMeasurable ?_
    exact Eventually.of_forall fun t => hF 2 t ⟨hab, le_rfl⟩ (hRightDist t)
      (Or.inl (by norm_num))
  have hHorizDist (x t : ℝ) (ht : 1 + |ρ.im| ≤ |t|) : 1 / 2 ≤ ‖z x t - 1‖ := by
    have h := abs_im_le_norm (z x t - 1)
    rw [sub_im, one_im, sub_zero, hzim] at h
    have h' := abs_add_le (ρ.im + t) (-ρ.im)
    rw [abs_neg, show ρ.im + t + -ρ.im = t by ring] at h'
    linarith
  have hHoriz (sign : ℝ) (hsign : |sign| = 1) :
      Tendsto (fun H : ℝ => HIntegral F a 2 (sign * H)) atTop (𝓝 0) := by
    apply SplitDecomp488a830.leaf_horizontal_decay hab (B := C)
    filter_upwards [eventually_ge_atTop (1 + |ρ.im|)] with H hH x hx
    have hHp : 0 ≤ H := by linarith [abs_nonneg ρ.im]
    have ht : |sign * H| = H := by rw [abs_mul, hsign, abs_of_nonneg hHp, one_mul]
    have h := hF x (sign * H) hx (hHorizDist x _ (by rwa [ht]))
      (Or.inr (by rw [ht]; linarith [abs_nonneg ρ.im]))
    rw [← sq_abs (sign * H), ht] at h
    exact h
  let R := M 1 * (Y : ℂ) ^ (1 - ρ) * Gamma (1 - ρ)
  have hrect : ∀ᶠ H : ℝ in atTop,
      RectangleIntegral F ((a : ℂ) - I * H) ((2 : ℂ) + I * H) = (2 * Real.pi * I) * R := by
    filter_upwards [eventually_ge_atTop (1 + |ρ.im|)] with H hH
    have he := huxley_mellin_rectangle901 ρ hρ Y hY M hM a 2 H
      (by linarith) (by linarith) (by simp; linarith) (by linarith)
    change (1 / (2 * (Real.pi : ℂ) * I)) *
      RectangleIntegral F ((a : ℂ) - I * H) ((2 : ℂ) + I * H) = R at he
    have hn : 2 * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    rw [one_div] at he
    exact (inv_mul_eq_iff_eq_mul₀ hn).mp he
  have hd := SplitDecomp488a830.leaf_vertical_difference_of_rectangles hLeft hRight
    (by simpa only [neg_one_mul] using hHoriz (-1) (by norm_num))
    (by simpa only [one_mul] using hHoriz 1 (by norm_num)) hrect
  have hsub : VerticalIntegral' F 2 - VerticalIntegral' F a = R := by
    change (1 / (2 * (Real.pi : ℂ) * I)) * VerticalIntegral F 2 -
      (1 / (2 * (Real.pi : ℂ) * I)) * VerticalIntegral F a = R
    rw [← mul_sub, hd, ← mul_assoc, one_div_mul_cancel, one_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hsub

#print axioms huxley_mellin_vertical_shift901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Complex Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- Huxley 1972 page 166, display 3.2. On the closed right half-plane
starting at one half, the truncated Möbius polynomial has norm at most its cutoff. -/
theorem huxley_mobius_polynomial_bound901 (X : ℕ) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖∑ m ∈ Finset.Icc 1 X, (μ m : ℂ) * (m : ℂ) ^ (-s)‖ ≤ X := by
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 X, ‖(μ m : ℂ) * (m : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 X, (1 : ℝ) := Finset.sum_le_sum fun m hm => by
      have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm₁
      rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hm₀, Complex.neg_re]
      apply mul_le_mul_of_nonneg_right
        (show (↑|μ m| : ℝ) ≤ 1 by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))) (by positivity)
        |>.trans
      simpa using (Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by linarith : -s.re ≤ 0))
    _ = X := by simp [Nat.card_Icc]

#print axioms huxley_mobius_polynomial_bound901

/-- Huxley 1972 page 166, displays 3.5 and 3.6. The smoothed series
equals the shifted vertical integral and the one residue. -/
theorem huxley_shifted_detector_identity901 (X : ℕ) (hX : 1 ≤ X) (Y : ℝ) (hY : 0 < Y)
    (ρ : ℂ) (hρ : riemannZeta ρ = 0) (hβ : 5 / 6 ≤ ρ.re) :
    let M (s : ℂ) := ∑ m ∈ Finset.Icc 1 X, (μ m : ℂ) * (m : ℂ) ^ (-s)
    let F (w : ℂ) := riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w * Gamma w
    (Real.exp (-1 / Y) : ℂ) + (∑' n : ℕ,
      if X < n then (∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)) *
        (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0) =
      VerticalIntegral' F (1 / 2 - ρ.re) + M 1 * (Y : ℂ) ^ (1 - ρ) * Gamma (1 - ρ) := by
  intro M F
  have hM : Differentiable ℂ M := by
    apply Differentiable.fun_sum
    intro n hn
    obtain ⟨hn₁, -⟩ := Finset.mem_Icc.mp hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact (differentiable_const (μ n : ℂ) : Differentiable ℂ (fun _ : ℂ => (μ n : ℂ))).mul
      (differentiable_neg.const_cpow (Or.inl hn0))
  have hV : VerticalIntegral' F 2 =
      mellinInv 2 (fun w => riemannZeta (ρ + w) * M (ρ + w) * Gamma w) (1 / Y) := by
    unfold VerticalIntegral' VerticalIntegral mellinInv
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← mul_assoc]
    have hnorm : (1 / (2 * (Real.pi : ℂ) * I)) * I = 1 / (2 * (Real.pi : ℂ)) := by
      have hn : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hn, Complex.I_ne_zero]
    rw [hnorm]
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    let w : ℂ := 2 + (t : ℂ) * I
    change F w = ((1 / (Y : ℂ)) ^ (-w)) * (riemannZeta (ρ + w) * M (ρ + w) * Gamma w)
    rw [one_div, Complex.inv_cpow_ofReal_nonneg hY.le, Complex.cpow_neg,
      inv_inv]
    dsimp only [F]
    ring
  rw [← huxley_display35_901 X hX Y hY ρ (by linarith), ← hV]
  exact huxley_mellin_vertical_shift901 ρ hρ hβ Y hY M hM X (by positivity) (huxley_mobius_polynomial_bound901 X)

#print axioms huxley_shifted_detector_identity901

end LeanLab.LPZ2007
