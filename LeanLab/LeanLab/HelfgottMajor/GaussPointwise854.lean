import LeanLab.HelfgottMajor.GaussBand854
import LeanLab.HelfgottMajor.Decomp526a
import LeanLab.HelfgottMajor.Decomp503a
import LeanLab.HelfgottMajor.SPLIT_tail_window_book_mellin_neg

/-!
Comparison of the book saddle bound with the two exponential branches
from Helfgott, Major arcs for Goldbach’s problem, Corollary 3.2.
The source for the bound is Part IV, Theorem 15.1, page 380.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussBand854

open Real SplitGaussian123

private theorem book_prefactor_le (σ t δ : ℝ) (hσ₁ : σ ≤ 1)
    (ht : 100 ≤ t) (hδ : δ ≠ 0) (hcut : 4 * π ^ 2 * |δ| ≤ t) :
    (1 + 5.6 / t) *
        (sqrt (2 * π) * t ^ (σ - 1 / 2) / (max (sqrt t) (2 * π * |δ|)) ^ σ) ≤
      2.65 * min 1 (sqrt (t / (π * δ) ^ 2) / 2) := by
  let m := max (sqrt t) (2 * π * |δ|)
  have ht₀ : 0 < t := by linarith
  have hs₀ : 0 < sqrt t := sqrt_pos.mpr ht₀
  have hm₀ : 0 < m := hs₀.trans_le (le_max_left _ _)
  have hℓ₀ : 0 < 2 * π * |δ| := by positivity
  have hℓ : 2 * π * |δ| ≤ t := by
    have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
    nlinarith only [hcut, mul_le_mul_of_nonneg_right hπ hℓ₀.le]
  have hm : m ≤ t := max_le ((sqrt_le_self_iff).mpr (Or.inr (by linarith))) hℓ
  have hbase : 1 ≤ t / m := (one_le_div hm₀).mpr hm
  have hpow : (t / m) ^ σ ≤ t / m := by
    simpa using rpow_le_rpow_of_exponent_le hbase hσ₁
  have hrw : t ^ (σ - 1 / 2) / m ^ σ = (t / m) ^ σ / sqrt t := by
    rw [rpow_sub ht₀, div_rpow ht₀.le hm₀.le, sqrt_eq_rpow]
    ring
  have hdiv : (t / m) / sqrt t = sqrt t / m := by
    field_simp
    nlinarith only [sq_sqrt ht₀.le]
  have hrat : t ^ (σ - 1 / 2) / m ^ σ ≤ sqrt t / m := by
    rw [hrw, ← hdiv]
    exact div_le_div_of_nonneg_right hpow hs₀.le
  have hrroot : sqrt (t / (π * δ) ^ 2) = sqrt t / (π * |δ|) := by
    rw [sqrt_div ht₀.le, sqrt_sq_eq_abs, abs_mul, abs_of_pos pi_pos]
  have hwidth : sqrt t / m ≤ min 1 (sqrt (t / (π * δ) ^ 2) / 2) := by
    apply le_min
    · exact (div_le_one hm₀).mpr (le_max_left _ _)
    · rw [hrroot, div_div]
      rw [show π * |δ| * 2 = 2 * π * |δ| by ring]
      exact div_le_div_of_nonneg_left hs₀.le hℓ₀ (le_max_right _ _)
  have htcoef : 1 + 5.6 / t ≤ (1.056 : ℝ) := by
    have := (div_le_iff₀ ht₀).mpr (show (5.6 : ℝ) ≤ 0.056 * t by linarith)
    linarith
  have hπcoef : sqrt (2 * π) ≤ (2.509 : ℝ) := by
    apply sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith [pi_lt_d4]
  have hcoef : (1 + 5.6 / t) * sqrt (2 * π) ≤ 2.65 :=
    (mul_le_mul htcoef hπcoef (sqrt_nonneg _) (by positivity)).trans (by norm_num)
  calc
    _ = ((1 + 5.6 / t) * sqrt (2 * π)) * (t ^ (σ - 1 / 2) / m ^ σ) := by
      dsimp [m]
      ring
    _ ≤ 2.65 * min 1 (sqrt (t / (π * δ) ^ 2) / 2) :=
      mul_le_mul hcoef (hrat.trans hwidth) (by positivity) (by norm_num)

/-- The opposite sign bound with the coefficient one envelope of Corollary 3.2. -/
theorem gaussian_opposite_le (δ : ℝ) (s : ℂ) (hσ₀ : 0 ≤ s.re) (hσ₁ : s.re ≤ 1)
    (ht : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) (hsgn : δ * s.im < 0) :
    ‖gaussianMellin δ s‖ ≤ exp (-0.1598 * |s.im|) +
      exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
  let t := |s.im|
  let r := t / (π * δ) ^ 2
  have ht₁ : 100 ≤ t := (le_max_left _ _).trans ht
  have ht₀ : 0 < t := by linarith
  have hcut : 4 * π ^ 2 * |δ| ≤ t := (le_max_right _ _).trans ht
  have hδ : δ ≠ 0 := by intro hd; simp [hd] at hsgn
  have hden : 0 < (π * δ) ^ 2 := by positivity
  have hr : 0 < r := div_pos ht₀ hden
  have hbook : max (4 * π * |δ|) 40 ≤ t := by
    apply max_le _ (by linarith)
    have hp : 1 ≤ π := by linarith [pi_gt_three]
    have hpp := mul_le_mul_of_nonneg_right hp (show 0 ≤ 4 * π * |δ| by positivity)
    nlinarith only [hcut, hpp]
  have hrel : 157 ≤ r * t := by
    have hp : 157 ≤ 16 * π ^ 2 := by nlinarith [pi_gt_d2]
    have hsq := pow_le_pow_left₀ (show 0 ≤ 4 * π ^ 2 * |δ| by positivity) hcut 2
    have hcomp := mul_le_mul_of_nonneg_right hp hden.le
    dsimp [r]
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    rw [mul_pow, sq_abs] at hsq
    nlinarith only [hsq, hcomp]
  have hbranch : (s.im / (π * |δ|)) ^ 2 = r * t := by
    rw [div_pow, mul_pow, sq_abs]
    dsimp [r, t]
    rw [mul_pow, div_mul_eq_mul_div, ← sq_abs s.im, pow_two]
  have hM := book_mellin_opposite_sign_closed_strip δ s hσ₀ hσ₁ hδ hsgn hbook
  rw [hbranch]
  exact hM.trans ((mul_le_mul_of_nonneg_right
    (book_prefactor_le s.re t δ hσ₁ ht₁ hδ hcut) (exp_nonneg _)).trans
    (by simpa only [mul_assoc] using book_saddle_envelope r t hr ht₁ hrel))

end LeanLab.HelfgottMajor.GaussBand854

namespace LeanLab.HelfgottMajor.Feed1122Pairing1604
open Real LeanLab.HelfgottMajor.SplitGaussian123

/-! The pointwise lemmas are upstream of DecompF1604 so its original leaf can use them. -/

/-- SCALAR HELPER (private, added 2026-11-27 prove pass; no statement changed).
At height at least 100 the whole polynomial prefactor of the equal sign contour and of the
zero shift decay is absorbed by the single branch `exp (-0.1598 t)`. -/
private lemma nine_mul_decay (t : ℝ) (ht : 100 ≤ t) :
    9 * t * sqrt t * exp (-(π / 4) * t) ≤ exp (-0.1598 * t) := by
  have ht0 : 0 < t := by linarith
  have hpi4 : (0.7853 : ℝ) ≤ π / 4 := by
    have := Real.pi_gt_d6
    linarith
  have hsq : 9 * sqrt t ≤ t := by
    have h9 : (9 : ℝ) ≤ sqrt t := le_sqrt_of_sq_le (by nlinarith)
    have hsq := sq_sqrt ht0.le
    nlinarith [sqrt_nonneg t]
  have hstep1 : 9 * t * sqrt t ≤ t ^ 2 := by nlinarith [hsq, ht0.le]
  have hx : (0 : ℝ) ≤ 0.6255 * t := by linarith
  have hseries := Real.sum_le_exp_of_nonneg hx 4
  have hmem : (3 : ℕ) ∈ Finset.range 4 := by decide
  have hterm : (0.6255 * t) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range 4, (0.6255 * t) ^ i / ((Nat.factorial i : ℕ) : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => (0.6255 * t) ^ i / ((Nat.factorial i : ℕ) : ℝ))
      (fun i _ => by positivity) hmem
  norm_num at hterm
  have hexp_lb : t ^ 2 ≤ exp (0.6255 * t) := by
    have hcube : 0.0407 * t ^ 3 ≤ (0.6255 * t) ^ 3 / 6 := by nlinarith [ht]
    have h1 : (1 : ℝ) ≤ 0.0407 * t := by nlinarith
    have h2 : t ^ 2 ≤ 0.0407 * t ^ 3 := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
      nlinarith [this]
    linarith [hcube, hterm, hseries]
  have hpoly : 9 * t * sqrt t * exp (-0.6255 * t) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_right hstep1 (exp_nonneg (-0.6255 * t))
    have hone : exp (0.6255 * t) * exp (-0.6255 * t) = 1 := by
      rw [← exp_add]
      simp
    have h4 := mul_le_mul_of_nonneg_right hexp_lb (exp_nonneg (-0.6255 * t))
    rw [hone] at h4
    linarith [h3, h4]
  have hdec : exp (-(π / 4) * t) ≤ exp (-0.6255 * t) * exp (-0.1598 * t) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hpi4 ht0.le
    linarith
  calc 9 * t * sqrt t * exp (-(π / 4) * t)
      ≤ 9 * t * sqrt t * (exp (-0.6255 * t) * exp (-0.1598 * t)) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = (9 * t * sqrt t * exp (-0.6255 * t)) * exp (-0.1598 * t) := by ring
    _ ≤ 1 * exp (-0.1598 * t) :=
        mul_le_mul_of_nonneg_right hpoly (exp_nonneg _)
    _ = exp (-0.1598 * t) := one_mul _

/-- CASE HELPER (private): `leaf_gaussian_mellin_norm_le` at `δ = 0`, from the proved
zero shift decay of display 3.3. TRUE and proved; no input missing. -/
private lemma gaussian_zero_shift_le (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : 100 ≤ |s.im|) :
    ‖gaussianMellin 0 s‖ ≤ exp (-0.1598 * |s.im|) := by
  have h := LeanLab.HelfgottMajor.Decomp503a.zero_shift_mellin_decay s hσ0 hσ1 hτ
  have hpow : |s.im| ^ (s.re / 2) ≤ sqrt |s.im| := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hcoef : exp (π / 2) / 2 ≤ 9 * |s.im| := by
    have he2 : exp (π / 2) ≤ 9 := by
      calc exp (π / 2) ≤ exp 2 := exp_le_exp.mpr (by linarith [pi_lt_four])
        _ = (exp 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 2 := by
            have := exp_one_lt_three
            nlinarith [exp_pos 1]
        _ = 9 := by norm_num
    nlinarith [abs_nonneg s.im]
  calc ‖gaussianMellin 0 s‖
      ≤ exp (π / 2) / 2 * |s.im| ^ (s.re / 2) * exp (-(π / 4) * |s.im|) := h
    _ ≤ exp (π / 2) / 2 * sqrt |s.im| * exp (-(π / 4) * |s.im|) := by
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 9 * |s.im| * sqrt |s.im| * exp (-(π / 4) * |s.im|) := by
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        exact mul_le_mul_of_nonneg_right hcoef (sqrt_nonneg _)
    _ ≤ exp (-0.1598 * |s.im|) := nine_mul_decay |s.im| hτ

/-- CASE HELPER (private): `leaf_gaussian_mellin_norm_le` for `0 < δ * Im s`, from the
proved equal sign contour of display 3.3, which decays like `exp (-(π/4) t)`. -/
private lemma gaussian_same_sign_le (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) (hsign : 0 < δ * s.im) :
    ‖gaussianMellin δ s‖ ≤
      exp (-0.1598 * |s.im|) +
        if δ = 0 then 0 else exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
  have ht : 100 ≤ |s.im| := (le_max_left _ _).trans hτ
  have htd : 4 * π ^ 2 * |δ| ≤ |s.im| := (le_max_right _ _).trans hτ
  have hδ : δ ≠ 0 := by intro h; rw [h] at hsign; simp at hsign
  have h := LeanLab.HelfgottMajor.Decomp511a.same_sign_contour δ s hσ0 hσ1 ht hsign
  have hc := LeanLab.HelfgottMajor.Decomp511a.sameCoefficient_le s.re |s.im| δ hσ1 ht htd
  have hbound : ‖gaussianMellin δ s‖ ≤ exp (-0.1598 * |s.im|) := by
    calc ‖gaussianMellin δ s‖
        ≤ LeanLab.HelfgottMajor.Decomp511a.sameCoefficient s.re |s.im| δ *
            exp (-(π / 4) * |s.im|) := h
      _ ≤ 9 * |s.im| * sqrt |s.im| * exp (-(π / 4) * |s.im|) :=
          mul_le_mul_of_nonneg_right hc (exp_nonneg _)
      _ ≤ exp (-0.1598 * |s.im|) := nine_mul_decay |s.im| ht
  have hnn : 0 ≤ (if δ = 0 then (0 : ℝ) else exp (-0.1065 * (s.im / (π * |δ|)) ^ 2)) := by
    split_ifs <;> positivity
  linarith [hbound, hnn]

/-- LEAF: P0014 Theorem 3.1 and Corollary 3.2, pages 9 and 10, display 3.4 with k equal to 0,
sharpened to constant 1. HARD. For s in the closed critical strip with abs Im s at least
max of 100 and 4 pi squared abs delta, the norm of the Mellin transform F_delta of
exp of minus t squared over 2 times e of delta t is at most exp of minus 0.1598 abs Im s plus,
away from zero shift, exp of minus 0.1065 times the square of Im s over pi abs delta.
A statement about the Gaussian alone. Corollary 3.2 gives this with the factor 4.226 for the
sum of F_delta at s and at 1 - s; the lab mpmath check of 2026-11-13, PROGRESS.md, gives
ratio at most 0.22 of that bound at the threshold, so the constant 1 form looks true. -/
theorem leaf_gaussian_mellin_norm_le (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      Real.exp (-0.1598 * |s.im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
  have hT : 100 ≤ |s.im| := (le_max_left _ _).trans hτ
  by_cases hδ : δ = 0
  · subst δ
    simpa using gaussian_zero_shift_le s hσ0 hσ1 hT
  by_cases hsgn : δ * s.im < 0
  · simpa [hδ] using GaussBand854.gaussian_opposite_le δ s hσ0 hσ1 hτ hsgn
  have him : s.im ≠ 0 := abs_pos.mp (by linarith : 0 < |s.im|)
  exact gaussian_same_sign_le δ s hσ0 hσ1 hτ
    (lt_of_le_of_ne (not_lt.mp hsgn) (mul_ne_zero hδ him).symm)

/-- Assembled from `leaf_gaussian_mellin_norm_le`. The statement of
`DecompF1604.leaf_pointwise_mass_bound` character for character. -/
theorem leaf_pointwise_mass_bound_feed1122 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}) :
    mellinMassTerm χ δ ρ.val ≤
      (ZeroCount1623.mult χ ρ.val : ℝ) *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
  have hT' : max 100 (4 * π ^ 2 * |δ|) ≤ |ρ.val.im| := by
    rw [max_comm]; exact hT.trans ρ.property.2.2.2.le
  have hn := leaf_gaussian_mellin_norm_le δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le hT'
  unfold mellinMassTerm
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

end LeanLab.HelfgottMajor.Feed1122Pairing1604
