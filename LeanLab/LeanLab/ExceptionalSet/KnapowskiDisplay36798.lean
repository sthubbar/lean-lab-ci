import LeanLab.ExceptionalSet.KnapowskiKernel798
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
Knapowski 1962 pages 172 to 174, display 3.6, the left contour and the far squares.
https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.KnapowskiKernel798

open Complex Finset ArithmeticFunction MeasureTheory
open scoped LSeries.notation

/-- Knapowski page 172, display 3.6. The term by term integral identity and
the support and norm of its contour kernel give the printed bound. -/
theorem knapowski_display36 (c₁₂ c₁₃ α : ℝ) (hc12 : 0 < c₁₂) (hc13 : c₁₂ ≤ c₁₃)
    (hα : 1 < α) {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    (β : ℝ) (hβ : β < 1) (hquad : χ₁ * χ₁ = 1)
    (ρ : ℂ) (hρ0 : 1 / 2 ≤ ρ.re) (hρ1 : ρ.re < 1)
    (r : ℕ) (hr : 2 ≤ r) :
    let X : ℝ := m * (1 + |ρ.im|)
    let η := 1 - ρ.re
    let d := 1 - β
    let B := α / η
    let A := 2 * α / η
    let w : ℝ → ℂ := fun t => 2 + (t : ℂ) * Complex.I
    let K : ℂ → ℂ := fun z =>
      (Complex.exp (B * z) - Complex.exp (-(B * z))) / (2 * B * z)
    let f : ℂ → ℂ := fun s => χ.LFunction s * (χ * χ₁).LFunction (s + (d : ℂ))
    let J := -(((2 * Real.pi : ℝ)⁻¹) : ℂ) *
      ∫ t : ℝ, (Complex.exp (A * w t) * K (w t)) ^ r * logDeriv f (ρ + w t)
    c₁₂ * (η * Real.log X) ≤ (r : ℝ) → (r : ℝ) ≤ c₁₃ * (η * Real.log X) →
      ‖J‖ ≤ 3 * c₁₃ * Real.exp ((3 * α * c₁₃ + 1) * (η * Real.log X)) *
        ∑ n ∈ (Finset.Icc ⌈X ^ (α * c₁₂)⌉₊ ⌊X ^ (3 * α * c₁₃)⌋₊).filter IsPrimePow,
          (1 + (χ₁ (n : ZMod m)).re * (n : ℝ) ^ (-d)) / n := by
  dsimp only
  intro hrlo hrhi
  let X : ℝ := m * (1 + |ρ.im|)
  let η := 1 - ρ.re
  let d := 1 - β
  let A := 2 * α / η
  let B := α / η
  let w : ℝ → ℂ := fun t => 2 + (t : ℂ) * Complex.I
  let K : ℂ → ℂ := fun z =>
    (Complex.exp (B * z) - Complex.exp (-(B * z))) / (2 * B * z)
  let Q : ℂ := ((2 * Real.pi : ℝ)⁻¹ : ℂ)
  let f : ℂ → ℂ := fun s => χ.LFunction s * (χ * χ₁).LFunction (s + (d : ℂ))
  let J := -Q * ∫ t : ℝ, (Complex.exp (A * w t) * K (w t)) ^ r * logDeriv f (ρ + w t)
  let T : ℕ → ℝ := fun n => (r : ℝ) * A - Real.log n
  let R : ℕ → ℂ := fun n => Q * ∫ t : ℝ, Complex.exp ((T n : ℂ) * w t) * K (w t) ^ r
  let S := Finset.Icc ⌈Real.exp ((A - B) * r)⌉₊ ⌊Real.exp ((A + B) * r)⌋₊
  let V := (Finset.Icc ⌈X ^ (α * c₁₂)⌉₊ ⌊X ^ (3 * α * c₁₃)⌋₊).filter IsPrimePow
  let W : ℕ → ℝ := fun n => 1 + (χ₁ (n : ZMod m)).re * (n : ℝ) ^ (-d)
  let c : ℕ → ℂ := fun n => (χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) *
       (n : ℂ) ^ (-(d : ℂ)))) * (vonMangoldt n : ℂ) * Complex.exp (-(Real.log n : ℂ) * ρ)
  have hX : 1 ≤ X := by
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
    exact one_le_mul_of_one_le_of_one_le hm₁ (by linarith [abs_nonneg ρ.im])
  have hX0 : 0 < X := by linarith
  have hη : 0 < η := by dsimp [η]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  have hα0 : 0 < α := by linarith
  have hc : 0 < c₁₃ := hc12.trans_le hc13
  have hB : 0 < B := div_pos hα0 hη
  have h₀ : c 0 = 0 := by simp [c]
  have hW (n : ℕ) (hn : 1 ≤ n) : 0 ≤ W n := by
    dsimp [W]
    rw [← quadratic_coefficient_norm χ₁ hquad d hd.le n hn]
    exact norm_nonneg _
  have hW₂ (n : ℕ) (hn : 1 ≤ n) : W n ≤ 2 := by
    dsimp [W]
    rw [← quadratic_coefficient_norm χ₁ hquad d hd.le n hn]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hz := Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr hd.le)
    apply (norm_add_le _ _).trans
    rw [norm_one, norm_mul, norm_natCast_cpow_of_pos hn, Complex.neg_re, Complex.ofReal_re]
    have hp : 0 ≤ (n : ℝ) ^ (-d) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right (χ₁.norm_le_one (n : ZMod m)) hp, hz]
  have hNorm (n : ℕ) (hn : 1 ≤ n) : ‖c n‖ ≤ W n * vonMangoldt n * (n : ℝ) ^ (-ρ.re) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [c]
    rw [norm_mul, norm_mul, norm_mul, quadratic_coefficient_norm χ₁ hquad d hd.le n hn,
      Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero]
    have he : Real.exp (-Real.log n * ρ.re) = (n : ℝ) ^ (-ρ.re) := by
      rw [Real.rpow_def_of_pos hn']
      congr 1
      ring
    rw [he]
    change ‖χ (n : ZMod m)‖ * W n * vonMangoldt n * (n : ℝ) ^ (-ρ.re) ≤ _
    have h := mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod m)) (hW n hn)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h vonMangoldt_nonneg)
      (by positivity)).trans_eq (by rw [one_mul])
  have hSumm : Summable (fun n : ℕ => ‖c n‖ * (n : ℝ) ^ (-2 : ℝ)) := by
    have habs := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm.mul_left (2 : ℝ)
    apply habs.of_nonneg_of_le (fun n => by positivity)
    intro n
    by_cases hn : n = 0
    · subst n
      simp [h₀, LSeries.term]
    have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    have hp : (n : ℝ) ^ (-ρ.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnR (by linarith)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg, norm_natCast_cpow_of_pos hn',
      show (2 : ℂ).re = 2 by norm_num, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_nonneg n)]
    calc
      _ ≤ (W n * vonMangoldt n * (n : ℝ) ^ (-ρ.re)) * (n : ℝ) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (hNorm n hn') (by positivity)
      _ ≤ (2 * vonMangoldt n * 1) * (n : ℝ) ^ (-2 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right (hW₂ n hn') vonMangoldt_nonneg)
            hp (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have hJ : J = ∑ n ∈ S, c n * R n := by
    refine (show J =
      Q * (∫ t : ℝ, (∑' n : ℕ, c n * cexp ((T n : ℂ) * w t)) * K (w t) ^ r) from ?_).trans
      (interval_power_dirichlet_sum A B hB r hr c h₀ hSumm)
    have hEq : J =
        Q * ∫ t : ℝ, (Complex.exp (A * w t) * K (w t)) ^ r * (-logDeriv (f) (ρ + w t)) := by
      simp only [J, mul_neg, integral_neg, neg_mul]
    rw [hEq]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    have hz : 1 < (ρ + w t).re := by
      have hw : (w t).re = 2 := by simp [w, Complex.mul_re]
      simp only [Complex.add_re, hw]
      linarith
    dsimp only [f]
    rw [shifted_logDeriv_series χ₁ χ d hd.le _ hz]
    have hKer : (Complex.exp (A * w t) * K (w t)) ^ r =
        cexp ((r : ℂ) * A * w t) * K (w t) ^ r := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2
      ring
    rw [hKer, ← tsum_mul_left, ← tsum_mul_right]
    apply tsum_congr
    intro n
    dsimp [c, T]
    have he : ((r : ℂ) * A * w t) + (-(Real.log n : ℂ) * (ρ + w t)) =
        -(Real.log n : ℂ) * ρ + (((r : ℝ) * A - Real.log n : ℝ) : ℂ) * w t := by push_cast; ring
    have hExp : cexp ((r : ℂ) * A * w t) * cexp (-(Real.log n : ℂ) * (ρ + w t)) =
        cexp (-(Real.log n : ℂ) * ρ) *
          cexp ((((r : ℝ) * A - Real.log n : ℝ) : ℂ) * w t) := by
      rw [← Complex.exp_add, ← Complex.exp_add, he]
    calc
      _ = (χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) * (n : ℂ) ^ (-(d : ℂ)))) *
          (vonMangoldt n : ℂ) * K (w t) ^ r *
          (cexp ((r : ℂ) * A * w t) * cexp (-(Real.log n : ℂ) * (ρ + w t))) := by ring
      _ = _ := by rw [hExp]; ring
  change c₁₂ * (η * Real.log X) ≤ (r : ℝ) at hrlo
  change (r : ℝ) ≤ c₁₃ * (η * Real.log X) at hrhi
  have hLower : X ^ (α * c₁₂) ≤ Real.exp ((A - B) * r) := by
    rw [Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    dsimp [A, B]
    rw [show (2 * α / η - α / η) * r = α / η * r by ring]
    have h := mul_le_mul_of_nonneg_left hrlo (by positivity : 0 ≤ α / η)
    rw [show α / η * (c₁₂ * (η * Real.log X)) = α * c₁₂ * Real.log X by field_simp] at h
    nlinarith only [h]
  have hUpper : Real.exp ((A + B) * r) ≤ X ^ (3 * α * c₁₃) := by
    rw [Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    dsimp [A, B]
    rw [show (2 * α / η + α / η) * r = 3 * α / η * r by ring]
    have h := mul_le_mul_of_nonneg_left hrhi (by positivity : 0 ≤ 3 * α / η)
    rw [show 3 * α / η * (c₁₃ * (η * Real.log X)) = 3 * α * c₁₃ * Real.log X by field_simp] at h
    nlinarith only [h]
  have hSubset : S.filter IsPrimePow ⊆ V := by
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hp⟩
    · exact (Nat.ceil_mono hLower).trans hnlo
    · exact hnhi.trans (Nat.floor_mono hUpper)
  have hKeep : (∑ n ∈ S, ‖c n * R n‖) = ∑ n ∈ S.filter IsPrimePow, ‖c n * R n‖ := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hnS hn
    have hp : ¬ IsPrimePow n := fun hp => hn (mem_filter.mpr ⟨hnS, hp⟩)
    have h : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr hp
    simp [c, h]
  let C : ℝ := 3 * c₁₃ * Real.exp ((3 * α * c₁₃ + 1) * (η * Real.log X))
  have hCompare (n : ℕ) (hn : n ∈ S.filter IsPrimePow) : ‖c n * R n‖ ≤ C * (W n / n) := by
    obtain ⟨hnS, hp⟩ := mem_filter.mp hn
    have hn1 : 1 ≤ n := hp.one_lt.le
    have hnX : (n : ℝ) ≤ X ^ (3 * α * c₁₃) :=
      ((Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Icc.mp hnS).2).trans hUpper
    have hR : ‖R n‖ ≤ (2 * B)⁻¹ := by
      simpa only [R, w, K, Q, Complex.ofReal_neg, neg_neg] using
        (interval_power_contour B hB r hr (-T n)).2.1
    have hR' : ‖R n‖ ≤ η / α := by
      apply hR.trans
      have he : (2 * B)⁻¹ = (η / α) / 2 := by dsimp [B]; field_simp
      rw [he]
      exact div_le_self (by positivity) (by norm_num)
    rw [norm_mul]
    calc
      _ ≤ (W n * vonMangoldt n * (n : ℝ) ^ (-ρ.re)) * (η / α) :=
        mul_le_mul (hNorm n hn1) hR' (norm_nonneg _) (by positivity [hW n hn1])
      _ ≤ (W n * Real.log n * (n : ℝ) ^ (-ρ.re)) * (η / α) := by
        gcongr
        · exact hW n hn1
        · exact vonMangoldt_le_log
      _ = η / α * (n : ℝ) ^ (-(1 - η)) * Real.log n * W n := by
        rw [show 1 - η = ρ.re by dsimp [η]; ring]
        ring
      _ ≤ _ := display36_term_bound X η α c₁₃ n (W n) hX hη hα0 hc
        (by exact_mod_cast hn1) hnX (hW n hn1)
  change ‖J‖ ≤
    C * ∑ n ∈ V, W n / n
  rw [hJ, mul_sum]
  calc
    _ ≤ ∑ n ∈ S, ‖c n * R n‖ := norm_sum_le _ _
    _ = ∑ n ∈ S.filter IsPrimePow, ‖c n * R n‖ := hKeep
    _ ≤ ∑ n ∈ S.filter IsPrimePow, C * (W n / n) := sum_le_sum hCompare
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSubset fun n hn _ => by
      have hnp := (mem_filter.mp hn).2.one_lt.le
      exact mul_nonneg (by dsimp [C]; positivity)
        (div_nonneg (hW n hnp) (Nat.cast_nonneg _))

private noncomputable def contourKernel (A B : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w))

/-- LEAF. Class EASY. Knapowski 1962 pages 172 and 173, the kernel in
display 4.1. On the left the exponential factor remaining after the
numerator estimate is `exp (B * re w)`. -/
private theorem left_kernel_bound (B : ℝ) (hB : 0 < B) (w : ℂ) (hw : w ≠ 0)
    (hwre : w.re ≤ 0) :
    ‖contourKernel (2 * B) B w‖ ≤ Real.exp (B * w.re) / (B * ‖w‖) := by
  have hmul : (↑B * w : ℂ).re = B * w.re := by simp [Complex.mul_re]
  have hmul₂ : (↑(2 * B) * w : ℂ).re = 2 * B * w.re := by simp [Complex.mul_re]
  have hnegative : B * w.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB.le hwre
  have hexp : Real.exp (B * w.re) ≤ Real.exp (-(B * w.re)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hNum : ‖Complex.exp (B * w) - Complex.exp (-(B * w))‖ ≤
      2 * Real.exp (-(B * w.re)) := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, hmul]
    linarith
  rw [contourKernel, norm_mul, norm_div, norm_mul, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_of_nonneg hB.le,
    Complex.norm_exp, hmul₂]
  calc
    _ ≤ Real.exp (2 * B * w.re) *
        ((2 * Real.exp (-(B * w.re))) / (2 * B * ‖w‖)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNum (by positivity)) (by positivity)
    _ = _ := by
      rw [show (2 * Real.exp (-(B * w.re))) / (2 * B * ‖w‖) =
        Real.exp (-(B * w.re)) / (B * ‖w‖) by
          field_simp [hB.ne', norm_ne_zero_iff.mpr hw]]
      rw [← mul_div_assoc, ← Real.exp_add]
      ring_nf

/-- LEAF. Class MEDIUM. Knapowski 1962 page 173, the error integral after
display 4.1. The kernel on that line has an integrable quadratic tail and an
explicit exponential factor independent of the height. -/
private theorem left_kernel_power_bound (α : ℝ) (hα : 0 < α) (β : ℝ)
    (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β < 1) (r : ℕ) (hr : 2 ≤ r) (t : ℝ) :
    let B := α / (1 - β)
    let w : ℂ := (-1 / 2 - β : ℝ) + (t : ℂ) * Complex.I
    ‖contourKernel (2 * B) B w ^ r‖ ≤
      (Real.exp (-B) / B) ^ r * (1 + t ^ 2)⁻¹ := by
  dsimp only
  let B := α / (1 - β)
  let w : ℂ := ((-1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hB : 0 < B := div_pos hα (by linarith)
  have hRe : w.re = -1 / 2 - β := by simp [w, Complex.mul_re]
  have hRe' : w.re ≤ -1 := by linarith
  have hw : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hRe'
    norm_num at hRe'
  have hNorm : 1 + t ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hRe]
    have hIm : w.im = t := by simp [w, Complex.mul_im]
    rw [hIm]
    nlinarith only [mul_nonneg (show 0 ≤ β - 1 / 2 by linarith)
      (show 0 ≤ β + 3 / 2 by linarith)]
  have hw1 : 1 ≤ ‖w‖ := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    (by linarith only [hNorm, sq_nonneg t])
  have hpow : 1 + t ^ 2 ≤ ‖w‖ ^ r := hNorm.trans (pow_le_pow_right₀ hw1 hr)
  have hK : ‖contourKernel (2 * B) B w‖ ≤ (Real.exp (-B) / B) / ‖w‖ := by
    rw [div_div]
    apply (left_kernel_bound B hB w hw (by linarith)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hRe' hB.le]
  change ‖contourKernel (2 * B) B w ^ r‖ ≤ (Real.exp (-B) / B) ^ r * (1 + t ^ 2)⁻¹
  rw [norm_pow]
  calc
    _ ≤ ((Real.exp (-B) / B) / ‖w‖) ^ r := pow_le_pow_left₀ (norm_nonneg _) hK _
    _ ≤ _ := by
      rw [div_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by positivity)

/-- LEAF. Class MEDIUM. Knapowski 1962 page 173, before display 4.2.
For the upper bound on the shifted contour, the rth power of the kernel
gives the factor `X ^ (-12)` in addition to the reciprocal quadratic weight. -/
theorem left_contour_kernel_majorant (X α β c : ℝ)
    (hX : 1 ≤ X) (hα : 1 < α) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β < 1)
    (hc : 12 ≤ c) (r : ℕ) (hr : 2 ≤ r) (hr' : c * ((1 - β) * Real.log X) ≤ (r : ℝ))
    (t : ℝ) :
    let B := α / (1 - β)
    let w : ℂ := (-1 / 2 - β : ℝ) + (t : ℂ) * Complex.I
    ‖(Complex.exp (2 * B * w) *
      ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w))) ^ r‖ ≤
      (X ^ (-12 : ℝ) / α ^ r) * (1 + t ^ 2)⁻¹ := by
  dsimp only
  let B := α / (1 - β)
  have hα0 : 0 < α := by linarith
  have hB : 0 < B := div_pos hα0 (by linarith)
  have hβ : 0 < 1 - β := by linarith
  have hBα : α ≤ B := le_div_self hα0.le hβ (by linarith)
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hProd : 12 * Real.log X ≤ B * (r : ℝ) := calc
    _ ≤ (α * c) * Real.log X := by
      apply mul_le_mul_of_nonneg_right _ hlog
      exact hc.trans (le_mul_of_one_le_left (by linarith) hα.le)
    _ = B * (c * ((1 - β) * Real.log X)) := by
      dsimp [B]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' hB.le
  have hExp : Real.exp (-B) ^ r ≤ X ^ (-12 : ℝ) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith : 0 < X), Real.exp_le_exp]
    nlinarith only [hProd]
  have hfac : (Real.exp (-B) / B) ^ r ≤ X ^ (-12 : ℝ) / α ^ r := by
    rw [div_pow]
    exact div_le_div₀ (by positivity) hExp (pow_pos hα0 _) (pow_le_pow_left₀ hα0.le hBα _)
  simpa only [contourKernel, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    (left_kernel_power_bound α hα0 β hβ₀ hβ₁ r hr t).trans
      (mul_le_mul_of_nonneg_right hfac (by positivity))

private theorem log_height_bound (t : ℝ) :
    Real.log (1 + |t|) * (1 + t ^ 2)⁻¹ ≤ 4 * (1 + t ^ 2) ^ (-3 / 4 : ℝ) := by
  let A := 1 + t ^ 2
  have hA : 0 < A := by positivity [A]
  have hA₁ : 1 ≤ A := by dsimp [A]; linarith [sq_nonneg t]
  have h₂A : 1 + |t| ≤ 2 * A := by
    dsimp [A]
    nlinarith [sq_nonneg (|t| - 1 / 4), sq_abs t]
  have hlogA := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hA (1 / 4))
  rw [Real.log_rpow hA] at hlogA
  have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog : Real.log (1 + |t|) ≤ 4 * A ^ (1 / 4 : ℝ) := calc
    _ ≤ Real.log (2 * A) := Real.log_le_log (by positivity) h₂A
    _ = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hA.ne'
    _ ≤ _ := by linarith
  change _ * A⁻¹ ≤ 4 * A ^ (-3 / 4 : ℝ)
  calc
    _ ≤ (4 * A ^ (1 / 4 : ℝ)) * A⁻¹ :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hA]
      norm_num

/-- Knapowski 1962 pages 172 and 173, the error integral in display 4.1.
The logarithmic derivative bound cited on page 172 is retained as a named
pointwise hypothesis. The error is at most one over alpha to the r. -/
theorem left_contour_error_of_log_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ X α β c : ℝ, K ≤ X → 1 < α → 1 / 2 ≤ β → β < 1 →
      12 ≤ c → ∀ r : ℕ, 2 ≤ r → c * ((1 - β) * Real.log X) ≤ (r : ℝ) →
      ∀ g : ℝ → ℂ, AEStronglyMeasurable g volume →
        (∀ t : ℝ, ‖g t‖ ≤ M * (Real.log X + Real.log (1 + |t|))) →
        let B := α / (1 - β)
        let w : ℝ → ℂ := fun t => (-1 / 2 - β : ℝ) + (t : ℂ) * Complex.I
        let F : ℝ → ℂ := fun t =>
          (Complex.exp (2 * B * w t) *
          ((Complex.exp (B * w t) - Complex.exp (-(B * w t))) / (2 * B * w t))) ^ r * g t
        Integrable F ∧ ‖∫ t : ℝ, F t‖ ≤ 1 / α ^ r := by
  let H : ℝ → ℝ := fun t => (1 + t ^ 2) ^ (-3 / 4 : ℝ)
  have hH : Integrable H := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
    norm_num [H, Real.norm_eq_abs, sq_abs] at h ⊢
    exact h
  let C := ∫ t, H t
  have hC : 0 ≤ C := integral_nonneg fun t => by positivity [H]
  refine ⟨max 1 (5 * C * M), le_max_left _ _, ?_⟩
  intro X α β c hX hα hβ₀ hβ₁ hc r hr hr' g hg hlog
  dsimp only
  let B := α / (1 - β)
  let w : ℝ → ℂ := fun t => ((-1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let T : ℝ → ℂ := fun t =>
    (Complex.exp (2 * B * w t) *
    ((Complex.exp (B * w t) - Complex.exp (-(B * w t))) / (2 * B * w t))) ^ r
  let D := (X ^ (-12 : ℝ) / α ^ r) * M * (Real.log X + 4)
  have hX₁ : 1 ≤ X := (le_max_left _ _).trans hX
  have hX₀ : 0 < X := by linarith
  have hα₀ : 0 < α := by linarith
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity [Real.log_nonneg hX₁]
  have hm : AEStronglyMeasurable (fun t => T t * g t) volume := by
    have hT : Measurable T := by dsimp [T, w]; fun_prop
    exact hT.aestronglyMeasurable.mul hg
  have hBnd : ∀ t : ℝ, ‖T t * g t‖ ≤ D * H t := by
    intro t
    have hBase : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    have hWeight : (1 + t ^ 2)⁻¹ ≤ H t := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
    have hCont := left_contour_kernel_majorant X α β c hX₁ hα hβ₀ hβ₁ hc r hr hr' t
    change ‖T t‖ ≤ _ at hCont
    rw [norm_mul]
    calc
      _ ≤ (X ^ (-12 : ℝ) / α ^ r * (1 + t ^ 2)⁻¹) *
          (M * (Real.log X + Real.log (1 + |t|))) :=
        mul_le_mul hCont (hlog t) (norm_nonneg _) (by positivity)
      _ = (X ^ (-12 : ℝ) / α ^ r) * M *
          (Real.log X * (1 + t ^ 2)⁻¹ + Real.log (1 + |t|) * (1 + t ^ 2)⁻¹) := by ring
      _ ≤ (X ^ (-12 : ℝ) / α ^ r) * M *
          (Real.log X * H t + 4 * H t) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hWeight (Real.log_nonneg hX₁)) (log_height_bound t))
          (by positivity)
      _ = D * H t := by dsimp [D]; ring
  have hDC : D * C ≤ 1 / α ^ r := by
    have hX₅ : 5 * C * M ≤ X := (le_max_right _ _).trans hX
    have hlogX := Real.log_le_sub_one_of_pos hX₀
    have hprod : 0 ≤ C * M := mul_nonneg hC hM
    have hpow : X ^ (-12 : ℝ) ≤ (X ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast X 2, ← Real.rpow_neg hX₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num)
    dsimp [D]
    apply (le_div_iff₀ (pow_pos hα₀ r)).mpr
    calc
      _ = (C * M) * (Real.log X + 4) * X ^ (-12 : ℝ) := by
        field_simp
      _ ≤ (C * M) * (5 * X) * (X ^ 2)⁻¹ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hprod) hpow
          (by positivity) (by positivity)
      _ = (5 * C * M) / X := by
        field_simp
      _ ≤ 1 := (div_le_one hX₀).mpr hX₅
  refine ⟨(hH.const_mul D).mono' hm (Filter.Eventually.of_forall hBnd), ?_⟩
  calc
    _ ≤ ∫ t : ℝ, D * H t :=
      norm_integral_le_of_norm_le (hH.const_mul D) (Filter.Eventually.of_forall hBnd)
    _ = D * C := integral_const_mul _ _
    _ ≤ _ := hDC

/-- Knapowski 1962 page 173, section 5. A left square in the upper half
of the far region contributes at most its multiplicity bound times the
printed kernel factor. The multiplicity bound of lemma iii stays explicit. -/
theorem far_left_square_of_multiplicity (α d μ ν : ℝ) (hα : 0 < α) (hd : 0 < d)
    (hμ : 1 ≤ μ) (hν : 0 < ν) (ρ : ℂ) (r : ℕ) (S : Finset ℂ) (a : ℂ → ℝ) (V : ℝ)
    (ha : ∀ z ∈ S, 0 ≤ a z)
    (hS : ∀ z ∈ S, z.re ≤ ρ.re - (μ - 1) * d ∧ ρ.im + ν * d ≤ z.im)
    (hcount : ∑ z ∈ S, a z ≤ V) :
    let B := α / d
    let K : ℂ → ℂ := fun w => Complex.exp (2 * B * w) *
      ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w))
    ∑ z ∈ S, a z * ‖K (z - ρ)‖ ^ r ≤ V * (Real.exp (-α * (μ - 1) * r) / (α * ν) ^ r) := by
  dsimp only
  let B := α / d
  let C := Real.exp (-α * (μ - 1) * r) / (α * ν) ^ r
  have hB : 0 < B := div_pos hα hd
  have hKC (z : ℂ) (hz : z ∈ S) : ‖contourKernel (2 * B) B (z - ρ)‖ ^ r ≤ C := by
    let w := z - ρ
    have hre : w.re ≤ -(μ - 1) * d := by
      dsimp [w]
      linarith [(hS z hz).1]
    have hre₀ : w.re ≤ 0 := hre.trans (by
      have h := mul_nonneg (sub_nonneg.mpr hμ) hd.le
      linarith)
    have him : ν * d ≤ w.im := by
      dsimp [w]
      linarith [(hS z hz).2]
    have hnorm : ν * d ≤ ‖w‖ :=
      him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm w))
    have hw : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((mul_pos hν hd).trans_le hnorm))
    have hExp : Real.exp (B * w.re) ≤ Real.exp (-α * (μ - 1)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ B * (-(μ - 1) * d) := mul_le_mul_of_nonneg_left hre hB.le
        _ = _ := by dsimp [B]; field_simp
    have hDen : α * ν ≤ B * ‖w‖ := calc
      _ = B * (ν * d) := by dsimp [B]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hB.le
    have h := (left_kernel_bound B hB w hw hre₀).trans
      (div_le_div₀ (by positivity) hExp (mul_pos hα hν) hDen)
    dsimp [C]
    rw [mul_comm (-α * (μ - 1)), Real.exp_nat_mul, ← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  have hSumm : ∑ z ∈ S, a z * ‖contourKernel (2 * B) B (z - ρ)‖ ^ r ≤ V * C := calc
    _ ≤ ∑ z ∈ S, a z * C := sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_left (hKC z hz) (ha z hz)
    _ = (∑ z ∈ S, a z) * C := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity [C])
  simpa only [C, contourKernel, Complex.ofReal_mul, Complex.ofReal_ofNat] using hSumm

/-- Knapowski 1962 pages 173 and 174, the sum over the upper left squares.
The printed individual bounds are the hypothesis. The double sum is
bounded by a constant independent of alpha times lambda over alpha to r.
Use zero based indices for both families of squares. -/
theorem far_left_grid_of_square_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ α lam c : ℝ, 1 < α → 0 ≤ lam → 0 ≤ c →
      ∀ r : ℕ, 12 ≤ r → ∀ J : ℕ × ℕ → ℝ, (∀ p, 0 ≤ J p) →
        (∀ p : ℕ × ℕ, J p ≤ c * lam / α ^ r *
          (((p.1 : ℝ) + 2) * Real.exp (-α * p.1 * r)) * (((p.2 : ℝ) + 1) ^ (r - 1))⁻¹) →
        Summable J ∧ (∑' p, J p) ≤ C * c * lam / α ^ r := by
  let μ : ℕ → ℝ := fun n => ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n
  let ν : ℕ → ℝ := fun n => (((n : ℝ) + 1) ^ 2)⁻¹
  have hμ : Summable μ := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
    have hh := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (2 : ℝ)
    simpa only [μ, add_mul] using h.add hh
  have hν : Summable ν := by
    have h := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
    simpa only [ν, Function.comp_def, Nat.cast_add, Nat.cast_one] using h.comp_injective
      (show Function.Injective (fun n : ℕ => n + 1) from fun _ _ h => Nat.add_right_cancel h)
  let H : ℕ × ℕ → ℝ := fun p => μ p.1 * ν p.2
  have hH : Summable H := hμ.mul_of_nonneg hν (fun _ => by positivity [μ])
    (fun _ => by positivity [ν])
  have hH₀ : 0 ≤ ∑' p, H p := tsum_nonneg fun _ => by positivity [H, μ, ν]
  refine ⟨1 + ∑' p, H p, by linarith, ?_⟩
  intro α lam c hα hlam hc r hr J hJ hb
  let scale := c * lam / α ^ r
  have hα₀ : 0 < α := by linarith
  have hL : 0 ≤ scale := by positivity [scale]
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hExp : Real.exp (-α * (r : ℝ)) ≤ 1 / 2 := by
    rw [neg_mul, Real.exp_neg, one_div]
    apply inv_anti₀ (by norm_num)
    have hA := mul_le_mul_of_nonneg_left hr' hα₀.le
    linarith [Real.add_one_le_exp (α * (r : ℝ))]
  have hBnd (p : ℕ × ℕ) : J p ≤ scale * H p := calc
    _ ≤ _ := hb p
    _ ≤ _ := by
      have he : Real.exp (-α * (p.1 : ℝ) * r) ≤ (1 / 2 : ℝ) ^ p.1 := by
        rw [show -α * (p.1 : ℝ) * r = p.1 * (-α * (r : ℝ)) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_nonneg _) hExp _
      have hp : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.2]
      have hn : ((((p.2 : ℝ) + 1) ^ (r - 1)) : ℝ)⁻¹ ≤ ν p.2 :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hp (by omega))
      have hm : (((p.1 : ℝ) + 2) * Real.exp (-α * p.1 * r)) ≤ μ p.1 :=
        mul_le_mul_of_nonneg_left he (by positivity)
      have hh := mul_le_mul hm hn (by positivity) (by positivity [μ] : 0 ≤ μ p.1)
      simpa only [H, scale, mul_assoc] using mul_le_mul_of_nonneg_left hh hL
  have hs : Summable fun p => scale * H p := hH.mul_left scale
  have hsum : Summable J := Summable.of_nonneg_of_le hJ hBnd hs
  refine ⟨hsum, (hsum.tsum_le_tsum hBnd hs).trans ?_⟩
  rw [tsum_mul_left]
  change scale * (∑' p, H p) ≤ _
  calc
    _ ≤ scale * (1 + ∑' p, H p) := mul_le_mul_of_nonneg_left (by linarith) hL
    _ = _ := by dsimp [scale]; ring

end LeanLab.ExceptionalSet.KnapowskiKernel798
