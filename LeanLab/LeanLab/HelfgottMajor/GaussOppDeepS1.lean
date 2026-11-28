import LeanLab.HelfgottMajor.Decomp511a

/-!
Route burst S1 burst-20261127, unit S1-22, a proved regime of the open leaf
`Feed1122Pairing1604.leaf_gaussian_mellin_norm_le`. No existing file is edited.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, Theorem 3.1, display 3.2 on
page 9, with the coefficient reductions of pages 27 and 28, all proved on main in
Decomp511a.lean as `opposite_sign_contour`, `mainCoefficient_le`, `lastCoefficient_le`,
`firstCoefficient_le` and `polynomial_error_absorption`.

In the opposite sign case, deep in the exponential regime where `r = |τ| / (π δ)^2` is at
least 3, the exponent `E r` of display 3.2 is at least 0.18, `E_ge_of_three_le`, so the
proved bound of display 3.2 is below `exp (-0.1598 |τ|)` with constant 1, and hence below
the two branch envelope of the leaf, `opposite_deep_exp_le_envelope`. The remaining
opposite sign regime, `r` below 3, contains the crossover `r = 3/2` where the printed bound
is about twice the envelope, see notes/burst-20261127/HelfgottMajor-S1-22.md.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussOppDeepS1
open Real SplitGaussian123

/-- The exponent `E r` of P0014 display 3.2 is at least 0.18 for `r` at least 3. -/
theorem E_ge_of_three_le {r : ℝ} (hr : 3 ≤ r) : (0.18 : ℝ) ≤ BookE.E r := by
  set s := √(1 + r ^ 2) with hs
  have hs3 : 3 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsr : s ≤ 1 + r := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have hu : BookE.ups r = √((1 + s) / 2) := rfl
  have hu2 : BookE.ups r ^ 2 = (1 + s) / 2 := by rw [hu, sq_sqrt (by linarith)]
  have hu0 : 0 ≤ BookE.ups r := by rw [hu]; exact Real.sqrt_nonneg _
  have hu1 : 1 ≤ BookE.ups r := by nlinarith
  have hul : (1.414 : ℝ) ≤ BookE.ups r := by nlinarith
  have hX : (1 : ℝ) ≤ √(BookE.ups r ^ 2 - 1) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hat : π / 4 ≤ arctan √(BookE.ups r ^ 2 - 1) := by
    rw [← Real.arctan_one]; exact arctan_strictMono.monotone hX
  have hfrac : (BookE.ups r - 1) / r ≤ 0.2072 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hpi : (3.141592 : ℝ) < π := Real.pi_gt_d6
  unfold BookE.E
  rw [BookE.arccos_inv hu1]
  linarith

set_option maxHeartbeats 800000 in
/-- Opposite sign, deep exponential regime, constant 1. For `0 ≤ Re s ≤ 1`, the height
hypothesis of the leaf, `δ Im s < 0` and `|Im s| / (π δ)^2` at least 3, the norm of the
Mellin transform is at most `exp (-0.1598 |Im s|)`. Proved from `opposite_sign_contour`. -/
theorem opposite_deep_exp_le (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) (hsign : δ * s.im < 0)
    (hr : 3 ≤ |s.im| / (π * δ) ^ 2) :
    ‖gaussianMellin δ s‖ ≤ Real.exp (-0.1598 * |s.im|) := by
  set t := |s.im| with htdef
  have hd : δ ≠ 0 := by intro h; simp [h] at hsign
  have ht : 100 ≤ t := (le_max_left _ _).trans hτ
  have htd : 4 * π ^ 2 * |δ| ≤ t := (le_max_right _ _).trans hτ
  have ht0 : 0 < t := by linarith
  have h := Decomp511a.opposite_sign_contour δ s hσ0 hσ1 ht hsign
  set X := Real.exp (-0.1598 * t) with hX
  have hX0 : 0 < X := Real.exp_pos _
  -- main term
  have hM := Decomp511a.mainCoefficient_le s.re t δ hσ0 hσ1 hd ht htd
  have hE := E_ge_of_three_le hr
  have he1 : Real.exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤ Real.exp (-0.18 * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsplit1 : Real.exp (-0.18 * t) = Real.exp (-0.0202 * t) * X := by
    rw [hX, ← Real.exp_add]; ring_nf
  have he2 : Real.exp (-0.0202 * t) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by nlinarith)
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have he4 : Real.exp (-2) ≤ 0.136 := by nlinarith [Real.exp_pos (-2)]
  have hMc0 : 0 ≤ Decomp511a.mainCoefficient s.re t δ := by
    unfold Decomp511a.mainCoefficient
    apply mul_nonneg
    · apply mul_nonneg
      · apply le_min (by norm_num); positivity
      · positivity
    · apply Real.rpow_nonneg
      apply div_nonneg (by norm_num)
      apply le_min (by positivity) (Real.sqrt_nonneg _)
  have hmain : Decomp511a.mainCoefficient s.re t δ *
      Real.exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤ 0.6 * X := by
    calc _ ≤ 4.217 * (0.136 * X) := by
          apply mul_le_mul hM _ (Real.exp_pos _).le (by norm_num)
          calc _ ≤ Real.exp (-0.18 * t) := he1
            _ = Real.exp (-0.0202 * t) * X := hsplit1
            _ ≤ 0.136 * X := mul_le_mul_of_nonneg_right (he2.trans he4) hX0.le
      _ ≤ 0.6 * X := by nlinarith
  -- first term
  have hF := Decomp511a.firstCoefficient_le s.re t hσ1 ht
  have hF2 := Decomp511a.first_prefactor_le t ht
  have hsq : √t ≤ t := by
    exact (Real.sqrt_le_iff).mpr ⟨ht0.le, by nlinarith⟩
  have hpoly := Decomp511a.polynomial_error_absorption t ht
  have hsplit2 : Real.exp (-0.4798 * t) = Real.exp (-0.3 * t) * Real.exp (-0.02 * t) * X := by
    rw [hX, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have he5 : Real.exp (-0.02 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hF0 : 0 ≤ Decomp511a.firstCoefficient s.re t := by
    unfold Decomp511a.firstCoefficient; positivity
  have hfirst : Decomp511a.firstCoefficient s.re t * Real.exp (-0.4798 * t) ≤ 0.001 * X := by
    have hA : Decomp511a.firstCoefficient s.re t ≤ 1.0242 * t := by
      have : (1 + (1 + √2) / t) * √t ≤ 1.0242 * t :=
        mul_le_mul hF2 hsq (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hB : t * Real.exp (-0.3 * t) ≤ 0.0008 / 9 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    have hE3 : 0 ≤ Real.exp (-0.3 * t) := (Real.exp_pos _).le
    have hE4 : 0 ≤ Real.exp (-0.02 * t) := (Real.exp_pos _).le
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
    have hdpos : 0 < |δ| := abs_pos.mpr hd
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
  have hL0 : 0 ≤ Decomp511a.lastCoefficient s.re t δ := by
    unfold Decomp511a.lastCoefficient
    apply Real.rpow_nonneg
    apply le_min (by positivity) (by positivity)
  have hpd : 0 < (π * δ) ^ 2 := by
    have : π * δ ≠ 0 := mul_ne_zero Real.pi_ne_zero hd
    positivity
  have hsq2 : (s.im / (π * δ)) ^ 2 = t * (t / (π * δ) ^ 2) := by
    rw [div_pow, htdef, ← sq_abs s.im]; ring
  have hgauss : (3 / 8 : ℝ) * t ≤ (1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2 := by
    rw [hsq2]; nlinarith
  have hmin2 : (3 / 8 : ℝ) * t ≤
      min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2) ((25 / 32 : ℝ) * t) :=
    le_min hgauss (by nlinarith)
  have hsplit3 : Real.exp (-(3 / 8 : ℝ) * t) = Real.exp (-0.2152 * t) * X := by
    rw [hX, ← Real.exp_add]; ring_nf
  have he6 : Real.exp (-0.2152 * t) ≤ 0.05 := by
    have h1 := Real.add_one_le_exp (0.2152 * t)
    have h2 : Real.exp (-0.2152 * t) * Real.exp (0.2152 * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [Real.exp_pos (-0.2152 * t), Real.exp_pos (0.2152 * t)]
  have hlast : Decomp511a.lastCoefficient s.re t δ *
      Real.exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2) ((25 / 32 : ℝ) * t)) ≤ 0.05 * X := by
    have hE7 : Real.exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2) ((25 / 32 : ℝ) * t)) ≤
        Real.exp (-(3 / 8 : ℝ) * t) := Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ 1 * Real.exp (-(3 / 8 : ℝ) * t) :=
          mul_le_mul hL1 hE7 (Real.exp_pos _).le (by norm_num)
      _ = Real.exp (-0.2152 * t) * X := by rw [one_mul, hsplit3]
      _ ≤ 0.05 * X := mul_le_mul_of_nonneg_right he6 hX0.le
  rw [← htdef] at h
  linarith [h, hmain, hfirst, hlast]

/-- The same regime against the two branch envelope of the leaf
`Feed1122Pairing1604.leaf_gaussian_mellin_norm_le`: its conclusion holds whenever
`δ Im s < 0` and `|Im s| / (π δ)^2` is at least 3. -/
theorem opposite_deep_exp_le_envelope (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) (hsign : δ * s.im < 0)
    (hr : 3 ≤ |s.im| / (π * δ) ^ 2) :
    ‖gaussianMellin δ s‖ ≤
      Real.exp (-0.1598 * |s.im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
  have h := opposite_deep_exp_le δ s hσ0 hσ1 hτ hsign hr
  have h0 : (0 : ℝ) ≤ if δ = 0 then 0 else Real.exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  linarith

end LeanLab.HelfgottMajor.GaussOppDeepS1

#print axioms LeanLab.HelfgottMajor.GaussOppDeepS1.E_ge_of_three_le
#print axioms LeanLab.HelfgottMajor.GaussOppDeepS1.opposite_deep_exp_le
#print axioms LeanLab.HelfgottMajor.GaussOppDeepS1.opposite_deep_exp_le_envelope
