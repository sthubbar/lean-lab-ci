import LeanLab.HelfgottMajor.GaussOppDeepS1

/-!
Route burst S1 burst-20261127, unit S1-22, a second proved regime of the open leaf
`Feed1122Pairing1604.leaf_gaussian_mellin_norm_le`. No existing file is edited.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, Theorem 3.1, display 3.2 on
page 9, proved on main as `Decomp511a.opposite_sign_contour`.

In the opposite sign case, deep in the Gaussian regime where `r = |τ| / (π δ)^2` is at most
1/4, the exponent of display 3.2 satisfies `E r ≥ 0.1197 r`, `E_ge_small`, against the
constant 0.1065 of the Gaussian branch, and the square of `τ / (π δ)` is at least
`16 π^2` under the height hypothesis, so the proved bound is below the two branch envelope of
the leaf with constant 1, `opposite_deep_gauss_le_envelope`. With `GaussOppDeepS1`, the
opposite sign case of the leaf is open only in the band `1/4 < r < 3`, which contains the
crossover `r = 3/2`. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussOppSmallS1
open Real SplitGaussian123

/-- The cubic Taylor lower bound for `arctan` on the nonnegative half line. -/
theorem sub_cube_le_arctan {w : ℝ} (hw : 0 ≤ w) : w - w ^ 3 / 3 ≤ arctan w := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => arctan x - (x - x ^ 3 / 3))
      (1 / (1 + x ^ 2) - (1 - x ^ 2)) x := by
    intro x
    have h := (hasDerivAt_arctan x).sub ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3))
    convert h using 1
    norm_num
  have hmono : Monotone (fun x => arctan x - (x - x ^ 3 / 3)) := by
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have : 1 / (1 + x ^ 2) - (1 - x ^ 2) = x ^ 4 / (1 + x ^ 2) := by
      field_simp; ring
    rw [this]; positivity
  have := hmono hw
  simp at this
  linarith

/-- The exponent `E r` of P0014 display 3.2 is at least `0.1197 r` for `0 < r ≤ 1/4`. -/
theorem E_ge_small {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) : 0.1197 * r ≤ BookE.E r := by
  set s := √(1 + r ^ 2) with hs
  have hsU : s ≤ 1 + r ^ 2 / 2 := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have hr2 : r ^ 2 ≤ 1 / 16 := by nlinarith
  have h8 : r ^ 8 ≤ 8 * r ^ 6 := by
    have := mul_le_mul_of_nonneg_left hr2 (pow_pos hr0 6).le
    have e : r ^ 8 = r ^ 6 * r ^ 2 := by ring
    rw [e]; nlinarith [pow_pos hr0 6]
  have h6 : r ^ 6 ≤ 4 * r ^ 4 := by
    have := mul_le_mul_of_nonneg_left hr2 (pow_pos hr0 4).le
    have e : r ^ 6 = r ^ 4 * r ^ 2 := by ring
    rw [e]; nlinarith [pow_pos hr0 4]
  have hsL : 1 + r ^ 2 / 2 - r ^ 4 / 8 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hu : BookE.ups r = √((1 + s) / 2) := rfl
  have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hu2 : BookE.ups r ^ 2 = (1 + s) / 2 := by rw [hu, sq_sqrt (by linarith)]
  have hu0 : 0 ≤ BookE.ups r := by rw [hu]; exact Real.sqrt_nonneg _
  have hu1 : 1 ≤ BookE.ups r := by nlinarith
  set x := √(BookE.ups r ^ 2 - 1) with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxU : x ≤ r / 2 := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have hxL : r / 2 * (1 - r ^ 2 / 4) ≤ x := Real.le_sqrt_of_sq_le (by nlinarith)
  have harc := sub_cube_le_arctan hx0
  have hcube : x ^ 3 ≤ (r / 2) ^ 3 := pow_le_pow_left₀ hx0 hxU 3
  have hfrac : (BookE.ups r - 1) / r ≤ r / 8 := by
    rw [div_le_iff₀ hr0]
    nlinarith
  unfold BookE.E
  rw [BookE.arccos_inv hu1]
  nlinarith [pow_pos hr0 3]

set_option maxHeartbeats 800000 in
/-- Opposite sign, deep Gaussian regime, constant 1. For `0 ≤ Re s ≤ 1`, the height
hypothesis of the leaf, `δ Im s < 0` and `|Im s| / (π δ)^2` at most 1/4, the conclusion of
`Feed1122Pairing1604.leaf_gaussian_mellin_norm_le` holds. Proved from
`Decomp511a.opposite_sign_contour`. -/
theorem opposite_deep_gauss_le_envelope (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) (hsign : δ * s.im < 0)
    (hr : |s.im| / (π * δ) ^ 2 ≤ 1 / 4) :
    ‖gaussianMellin δ s‖ ≤
      Real.exp (-0.1598 * |s.im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
  set t := |s.im| with htdef
  have hd : δ ≠ 0 := by intro h; simp [h] at hsign
  rw [if_neg hd]
  have ht : 100 ≤ t := (le_max_left _ _).trans hτ
  have htd : 4 * π ^ 2 * |δ| ≤ t := (le_max_right _ _).trans hτ
  have ht0 : 0 < t := by linarith
  have hdpos : 0 < |δ| := abs_pos.mpr hd
  have hpd : 0 < (π * δ) ^ 2 := by
    have : π * δ ≠ 0 := mul_ne_zero Real.pi_ne_zero hd
    positivity
  have h := Decomp511a.opposite_sign_contour δ s hσ0 hσ1 ht hsign
  rw [← htdef] at h
  set r := t / (π * δ) ^ 2 with hrdef
  have hr0 : 0 < r := div_pos ht0 hpd
  set G := (s.im / (π * |δ|)) ^ 2 with hG
  have hG' : (s.im / (π * δ)) ^ 2 = G := by
    rw [hG, div_pow, div_pow, mul_pow, mul_pow, sq_abs]
  have hGr : G = t * r := by
    rw [← hG', hrdef, div_pow, htdef, ← sq_abs s.im]; ring
  have hG158 : 157.9 ≤ G := by
    have hq : 4 * π ≤ t / (π * |δ|) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hG2 : G = (t / (π * |δ|)) ^ 2 := by
      rw [hG, div_pow, div_pow, htdef, ← sq_abs s.im]
    have hpi : (3.141592 : ℝ) < π := Real.pi_gt_d6
    rw [hG2]; nlinarith
  set X := Real.exp (-0.1598 * t) with hX
  set Y := Real.exp (-0.1065 * G) with hY
  have hX0 : 0 < X := Real.exp_pos _
  have hY0 : 0 < Y := Real.exp_pos _
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have he4 : Real.exp (-2) ≤ 0.136 := by nlinarith [Real.exp_pos (-2)]
  -- main term
  have hM := Decomp511a.mainCoefficient_le s.re t δ hσ0 hσ1 hd ht htd
  have hE := E_ge_small hr0 (by rw [hrdef]; exact hr)
  have he1 : Real.exp (-BookE.E r * t) ≤ Real.exp (-0.0132 * G) * Y := by
    rw [hY, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hGr]; nlinarith
  have he2 : Real.exp (-0.0132 * G) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by nlinarith)
  have hmain : Decomp511a.mainCoefficient s.re t δ * Real.exp (-BookE.E r * t) ≤ 0.6 * Y := by
    calc _ ≤ 4.217 * (0.136 * Y) := by
          apply mul_le_mul hM _ (Real.exp_pos _).le (by norm_num)
          exact he1.trans (mul_le_mul_of_nonneg_right (he2.trans he4) hY0.le)
      _ ≤ 0.6 * Y := by nlinarith
  -- first term
  have hF := Decomp511a.firstCoefficient_le s.re t hσ1 ht
  have hF2 := Decomp511a.first_prefactor_le t ht
  have hsq : √t ≤ t := (Real.sqrt_le_iff).mpr ⟨ht0.le, by nlinarith⟩
  have hpoly := Decomp511a.polynomial_error_absorption t ht
  have hsplit2 : Real.exp (-0.4798 * t) = Real.exp (-0.3 * t) * Real.exp (-0.02 * t) * X := by
    rw [hX, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have he5 : Real.exp (-0.02 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hfirst : Decomp511a.firstCoefficient s.re t * Real.exp (-0.4798 * t) ≤ 0.001 * X := by
    have hA : Decomp511a.firstCoefficient s.re t ≤ 1.0242 * t := by
      have : (1 + (1 + √2) / t) * √t ≤ 1.0242 * t :=
        mul_le_mul hF2 hsq (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hB : t * Real.exp (-0.3 * t) ≤ 0.0008 / 9 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    have hE3 : 0 ≤ Real.exp (-0.3 * t) := (Real.exp_pos _).le
    rw [hsplit2]
    calc Decomp511a.firstCoefficient s.re t *
          (Real.exp (-0.3 * t) * Real.exp (-0.02 * t) * X)
        ≤ (1.0242 * t) * (Real.exp (-0.3 * t) * 1 * X) := by
          apply mul_le_mul hA _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ hX0.le
          exact mul_le_mul_of_nonneg_left he5 hE3
      _ = 1.0242 * (t * Real.exp (-0.3 * t)) * X := by ring
      _ ≤ 1.0242 * (0.0008 / 9) * X := by
          apply mul_le_mul_of_nonneg_right _ hX0.le
          exact mul_le_mul_of_nonneg_left hB (by norm_num)
      _ ≤ 0.001 * X := mul_le_mul_of_nonneg_right (by norm_num) hX0.le
  -- last term
  have hL := Decomp511a.lastCoefficient_le s.re t δ hσ1 hd ht htd
  have hmin1 : 1 ≤ min (t / (2 * π * |δ|)) (5 / 4 * √t) := by
    apply le_min
    · rw [le_div_iff₀ (by positivity)]
      have h2 : 2 * π * |δ| ≤ 4 * π ^ 2 * |δ| := by
        have := Real.pi_gt_three
        have h3 : 2 * π ≤ 4 * π ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right h3 hdpos.le
      linarith
    · have : (10 : ℝ) ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
  have hL1 : Decomp511a.lastCoefficient s.re t δ ≤ 1 :=
    hL.trans (inv_le_one_of_one_le₀ hmin1)
  have hmin2 : (1 / 8 : ℝ) * G ≤
      min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2) ((25 / 32 : ℝ) * t) := by
    rw [hG']
    refine le_min le_rfl ?_
    rw [hGr]; nlinarith
  have he6 : Real.exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2) ((25 / 32 : ℝ) * t)) ≤
      0.136 * Y := by
    calc _ ≤ Real.exp (-0.0185 * G) * Y := by
          rw [hY, ← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
      _ ≤ Real.exp (-2) * Y :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hY0.le
      _ ≤ 0.136 * Y := mul_le_mul_of_nonneg_right he4 hY0.le
  have hlast : Decomp511a.lastCoefficient s.re t δ *
      Real.exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2) ((25 / 32 : ℝ) * t)) ≤ 0.136 * Y :=
    calc _ ≤ 1 * (0.136 * Y) := mul_le_mul hL1 he6 (Real.exp_pos _).le (by norm_num)
      _ = 0.136 * Y := one_mul _
  linarith [h, hmain, hfirst, hlast]

end LeanLab.HelfgottMajor.GaussOppSmallS1

#print axioms LeanLab.HelfgottMajor.GaussOppSmallS1.sub_cube_le_arctan
#print axioms LeanLab.HelfgottMajor.GaussOppSmallS1.E_ge_small
#print axioms LeanLab.HelfgottMajor.GaussOppSmallS1.opposite_deep_gauss_le_envelope
