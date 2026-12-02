import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq
import LeanLab.HelfgottMajor.Feed1122ZetaEM4

/-! Estimates for the principal character from Edwards chapter 6.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory HurwitzZeta

/-- On the two short sides the fourth Bernoulli expansion gives a lower bound
for regularized zeta that preserves the margin in the ten term main sum. -/
theorem regularized_zeta_short_side_lower (s : ℂ) (h1 : 1 ≤ s.re) (h2 : s.re ≤ 6/5)
    (him : s.im = 3/2 ∨ s.im = -(3/2)) :
    1.187 ≤ ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ := by
  let x := s.re - 1
  have hx : x ∈ Icc 0 0.2 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  let V := (s-1)*s*(s+1)*(s+2)
  let W := V*(s+3)
  let Q := 60*(s+2)*(s+3) - V
  have hQ : 881 + 300*x ≤ ‖Q‖ := by
    apply (sq_le_sq₀ (by linarith [hx.1]) (norm_nonneg _)).mp
    rw [← sub_nonneg, Complex.sq_norm, Complex.normSq_apply]
    have he : Q.re * Q.re + Q.im * Q.im - (881 + 300*x)^2 =
        x*(x*(x*(x*(x*(x*(x*(x+12)-53)-1335)-3954.125)+33194.25)+183288.9375)+226902.1875)+687.53515625 := by
      rcases him with h | h <;> dsimp [Q,V,x] <;>
        norm_num [mul_re, mul_im, sub_re, add_re, sub_im, add_im, h] <;> ring
    rw [he]
    clear_value x
    dyadic_interval +kernel [prec := 14]
  have hW : ‖W‖ ≤ 103 + 200*x := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith [hx.1])).mp
    rw [← sub_nonneg, Complex.sq_norm, Complex.normSq_apply]
    have he : (103 + 200*x)^2 - (W.re * W.re + W.im * W.im) =
        x*(x*(x*(x*(x*(x*(x*(x*(x*(-x-20)-181.25)-980)-3538.625)-9087.5)-17310.15625)-25001.25)+12757.10546875)+20302.421875)+1225.5771484375 := by
      rcases him with h | h <;> dsimp [W,V,x] <;>
        norm_num [mul_re, mul_im, sub_re, add_re, sub_im, add_im, h] <;> ring
    rw [he]
    clear_value x
    dyadic_interval +kernel [prec := 14]
  let J := ∫ x in Ioi (1 : ℝ),
    ((((Int.fract x)^4 - 2*(Int.fract x)^3 + (Int.fract x)^2 - 1/30)/12 : ℝ) : ℂ) *
      (x : ℂ)^(-s-4)
  have hJ : ‖J‖ ≤ 1/360 / (-(-s-4).re-1) :=
    Feed1122ZetaEM4.norm_weight_int_le (by fun_prop) Feed1122ZetaEM4.abs_B4_le (by simp; linarith)
  have hJ' : ‖J‖ ≤ 1/1440 := by
    apply hJ.trans
    apply (div_le_iff₀ (by simp; linarith)).mpr
    simp
    linarith
  have hs : s ≠ 1 := by intro h; subst s; norm_num at him
  have he : Q = 720 * DirichletCharacter.LFunctionTrivChar₁ 1 s + 360*W*J := by
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    rw [Feed1122ZetaEM4.riemannZeta_eq_EM4 (by linarith) hs]
    dsimp only [Q, W, V, J]
    field_simp [sub_ne_zero.mpr hs] <;> ring
  have h := norm_add_le (720 * DirichletCharacter.LFunctionTrivChar₁ 1 s) (360*W*J)
  rw [← he] at h
  simp only [norm_mul, Complex.norm_ofNat] at h
  have herr : 360 * ‖W‖ * ‖J‖ ≤ 360 * (103+200*x) * (1/1440) := by gcongr
  linarith [hx.1]

/-- On the short sides the ten term main expression approximates the
regularized zeta function to within 83 thousandths. -/
theorem regularized_zeta_ten_term_error (s : ℂ) (h1 : 1 ≤ s.re) (h2 : s.re ≤ 6/5)
    (him : s.im = 3/2 ∨ s.im = -(3/2)) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s -
      ((s-1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ)^s) + (10 : ℂ)^(1-s))‖ ≤ 0.083 := by
  have hs : s ≠ 1 := by intro h; subst s; norm_num at him
  have hσ : 0 < s.re := by linarith
  let S := ∑ n ∈ Finset.range 9, ((n : ℂ) + 1)^(-s)
  let H := S + (10 : ℂ)^(1-s)/(s-1) + (10 : ℂ)^(-s)/2 + s*(10 : ℂ)^(-s-1)/12
  have h := Feed1127LowZeroEMHalf.hurwitzZeta_EM2_bound_proved
    (α := 1) (by norm_num) le_rfl hσ hs 9
  have hz : ((1 : ℝ) : UnitAddCircle) = 0 := by
    simpa using (AddCircle.coe_period (1 : ℝ))
  rw [hz, HurwitzZeta.hurwitzZeta_zero] at h
  norm_num only [Complex.ofReal_one, Nat.cast_ofNat, show (9 : ℂ) + 1 = 10 by norm_num,
    show (9 : ℝ) + 1 = 10 by norm_num] at h
  change ‖riemannZeta s - H‖ ≤ _ at h
  have hS : (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ)^s) = S + (10 : ℂ)^(-s) := by
    dsimp only [S]
    simp only [Complex.cpow_neg, one_div]
    rw [Finset.sum_Icc_succ_top (show 1 ≤ 9+1 by decide)]
    congr 1
    norm_num [Finset.sum_Icc_succ_top, Finset.sum_range_succ]
  have him2 : s.im^2 = 9/4 := by rcases him with h | h <;> rw [h] <;> norm_num
  have hdist (z : ℂ) (K : ℝ) (hK : 0 ≤ K) (hx : z.re^2 + z.im^2 ≤ K^2) : ‖z‖ ≤ K := by
    apply (sq_le_sq₀ (norm_nonneg _) hK).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith only [hx]
  have hsm : ‖s-1‖ ≤ 1.52 := by
    apply hdist _ _ (by norm_num)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, him2]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hs0 : ‖s‖ ≤ 1.93 := by
    apply hdist _ _ (by norm_num)
    rw [him2]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hs1 : ‖s+1‖ ≤ 2.67 := by
    apply hdist _ _ (by norm_num)
    simp only [add_re, one_re, add_im, one_im, add_zero, him2]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hp : (10 : ℝ)^(-s.re) ≤ 1/10 := by
    calc _ ≤ (10 : ℝ)^(-(1:ℝ)) :=
           Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = _ := by norm_num [Real.rpow_neg]
  have hp' : (10 : ℝ)^(-s.re-1) ≤ 1/100 := by
    calc _ ≤ (10 : ℝ)^(- (2 : ℝ)) :=
           Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = _ := by norm_num [Real.rpow_neg]
  have hres : ‖riemannZeta s - H‖ ≤ 1.93*2.67*(1/100)/(12*2) := by
    refine h.trans ?_
    gcongr
    linarith
  have ht : ‖(10 : ℂ)^(-s)‖ ≤ 1/10 := by
    change ‖((10 : ℝ) : ℂ)^(-s)‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    exact hp
  have ht' : ‖(10 : ℂ)^(-s-1)‖ ≤ 1/100 := by
    change ‖((10 : ℝ) : ℂ)^(-s-1)‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simpa using hp'
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq, hS]
  have he : (s-1)*riemannZeta s - ((s-1)*(S + (10 : ℂ)^(-s)) + (10 : ℂ)^(1-s)) =
      (s-1)*((riemannZeta s-H) - (10 : ℂ)^(-s)/2 + s*(10 : ℂ)^(-s-1)/12) := by
    dsimp only [H]
    field_simp [sub_ne_zero.mpr hs] <;> ring
  rw [he, norm_mul]
  calc
    _ ≤ ‖s-1‖ * ((‖riemannZeta s - H‖ + ‖(10 : ℂ)^(-s)/2‖) + ‖s*(10 : ℂ)^(-s-1)/12‖) := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 1.52 * ((1.93*2.67*(1/100)/(12*2) + (1/10)/2) + 1.93*(1/100)/12) := by
      simp only [norm_div, norm_mul, Complex.norm_ofNat]
      gcongr
    _ ≤ _ := by norm_num

/-- The ten term main expression has norm at least 1.104 on both short sides. -/
theorem principal_ten_terms_short_side_lower (s : ℂ) (h1 : 1 ≤ s.re) (h2 : s.re ≤ 6/5)
    (him : s.im = 3/2 ∨ s.im = -(3/2)) :
    1.104 ≤ ‖(s-1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ)^s) + (10 : ℂ)^(1-s)‖ := by
  have hlo := regularized_zeta_short_side_lower s h1 h2 him
  have herr := regularized_zeta_ten_term_error s h1 h2 him
  linarith [norm_sub_norm_le (DirichletCharacter.LFunctionTrivChar₁ 1 s)
    ((s-1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ)^s) + (10 : ℂ)^(1-s))]

end LeanLab.HelfgottMajor
