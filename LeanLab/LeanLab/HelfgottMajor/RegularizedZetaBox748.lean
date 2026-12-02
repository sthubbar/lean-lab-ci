import LeanLab.HelfgottMajor.Feed1122ZetaEM4

/-! Bounds for the regularized zeta function from Edwards chapter 6.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory

/-- The fourth Bernoulli remainder bounds the regularized zeta function in terms of
five distances. This is the case N = 1 of Edwards, page 114, equation 1. -/
theorem regularized_zeta_em4_error (s : ℂ) (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s - (s + 2) * (s + 3) / 12‖ ≤
      ‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 720 * (1 + ‖s + 3‖ / (s.re + 3)) := by
  let J := ∫ x in Ioi (1 : ℝ),
    ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
      (x : ℂ) ^ (-s - 4)
  have hJ : ‖J‖ ≤ 1 / 360 / (-(-s - 4).re - 1) :=
    Feed1122ZetaEM4.norm_weight_int_le (by fun_prop) Feed1122ZetaEM4.abs_B4_le (by simp; linarith)
  have hre : -(-s - 4).re - 1 = s.re + 3 := by simp; ring
  rw [hre] at hJ
  let A := (s + 2) * (s + 3) / 12
  let B := (s - 1) * s * (s + 1) * (s + 2)
  have hrepr : DirichletCharacter.LFunctionTrivChar₁ 1 s =
      A - B / 720 - B * (s + 3) / 2 * J := by
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    rw [Feed1122ZetaEM4.riemannZeta_eq_EM4 hσ hs]
    change (s - 1) * ((s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 -
      s * (s + 1) * (s + 2) * (s + 3) / 2 * J) = _
    dsimp only [A, B]
    field_simp [sub_ne_zero.mpr hs]
    <;> ring
  change ‖DirichletCharacter.LFunctionTrivChar₁ 1 s - A‖ ≤ _
  rw [hrepr, show A - B / 720 - B * (s + 3) / 2 * J - A =
    -(B / 720 + B * (s + 3) / 2 * J) by ring, norm_neg]
  calc
    _ ≤ ‖B / 720‖ + ‖B * (s + 3) / 2 * J‖ := norm_add_le _ _
    _ ≤ ‖B‖ / 720 + ‖B‖ * ‖s + 3‖ / 2 * (1 / 360 / (s.re + 3)) := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat]
      gcongr
    _ = _ := by
      dsimp only [B]
      simp only [norm_mul]
      ring

/-- On the full rectangle the fourth Bernoulli remainder and cubic correction
together move the regularized zeta function by at most one quarter. -/
theorem regularized_zeta_quadratic_error_on_box (s : ℂ) (hlo : 1 / 2 ≤ s.re)
    (hhi : s.re ≤ 7 / 4) (ht : |s.im| ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s - (s + 2) * (s + 3) / 12‖ ≤ 1 / 4 := by
  by_cases hs : s = 1
  · subst s
    norm_num [DirichletCharacter.LFunctionTrivChar₁]
  have hsquare (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have htim : s.im ^ 2 ≤ 4 := by
    have := sq_le_sq₀ (abs_nonneg s.im) (by norm_num : 0 ≤ (2 : ℝ))
    have h := this.mpr ht
    rw [sq_abs] at h
    linarith
  have dist_bound (z : ℂ) (X R : ℝ) (hz : |z.re| ≤ X) (him : z.im = s.im)
      (hR : 0 ≤ R) (hn : X ^ 2 + 4 ≤ R ^ 2) : ‖z‖ ≤ R := by
    have hxs := (sq_le_sq₀ (abs_nonneg z.re) ((abs_nonneg z.re).trans hz)).mpr hz
    rw [sq_abs] at hxs
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hsquare, him]
    linarith
  have hm : ‖s - 1‖ ≤ 2.14 := by
    apply dist_bound _ 0.75 _ _ _ (by norm_num) (by norm_num)
    · rw [sub_re, one_re, abs_le]; constructor <;> linarith
    · simp
  have h0 : ‖s‖ ≤ 2.66 := by
    apply dist_bound _ 1.75 _ _ rfl (by norm_num) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  have h1 : ‖s + 1‖ ≤ 3.41 := by
    apply dist_bound _ 2.75 _ _ _ (by norm_num) (by norm_num)
    · rw [add_re, one_re, abs_le]; constructor <;> linarith
    · simp
  have h2 : ‖s + 2‖ ≤ 4.25 := by
    apply dist_bound _ 3.75 _ _ _ (by norm_num) (by norm_num)
    · norm_num [add_re, abs_le]; constructor <;> linarith
    · simp
  have hden : 0 < s.re + 3 := by linarith
  have hratio : ‖s + 3‖ / (s.re + 3) ≤ 7 / 6 := by
    rw [div_le_iff₀ hden]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hsquare]
    norm_num [add_re, add_im]
    nlinarith [mul_nonneg (show 0 ≤ s.re - 1 / 2 by linarith)
      (show 0 ≤ s.re + 13 / 2 by linarith)]
  calc
    _ ≤ _ := regularized_zeta_em4_error s (by linarith) hs
    _ ≤ (2.14 * 2.66 * 3.41 * 4.25 / 720 : ℝ) * (1 + 7 / 6) := by gcongr
    _ ≤ _ := by norm_num

/-- Evaluate the quadratic part at the upper corner of a rectangle and add
one quarter for the error. The rectangle can cross the real axis. -/
theorem regularized_zeta_rectangle_norm_le {s : ℂ} {X Y B : ℝ} (hlo : 1 / 2 ≤ s.re)
    (hx : s.re ≤ X) (hX : X ≤ 7 / 4) (hy : |s.im| ≤ Y) (hY : Y ≤ 2)
    (hB : 1 / 4 ≤ B)
    (hcorner : ((X + 2)^2 + Y^2) * ((X + 3)^2 + Y^2) ≤ (12 * (B - 1 / 4))^2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ B := by
  have herr := regularized_zeta_quadratic_error_on_box s hlo (hx.trans hX) (hy.trans hY)
  have hsq (k : ℕ) : ‖s + k‖ ^ 2 ≤ (X + k)^2 + Y^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, natCast_re, add_im, natCast_im, add_zero, ← sq]
    have hre := (sq_le_sq₀ (show 0 ≤ s.re + k by positivity)
      (show 0 ≤ X + k by linarith [Nat.cast_nonneg (α := ℝ) k])).mpr
        (add_le_add_left hx _)
    have him := (sq_le_sq₀ (abs_nonneg s.im) ((abs_nonneg _).trans hy)).mpr hy
    rw [sq_abs] at him
    linarith
  have hA : ‖s + 2‖ * ‖s + 3‖ ≤ 12 * (B - 1 / 4) := by
    apply (sq_le_sq₀ (by positivity) (by linarith)).mp
    rw [mul_pow]
    refine le_trans ?_ hcorner
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · simpa using hsq 2
    · simpa using hsq 3
  set A := (s + 2) * (s + 3) / 12
  calc
    _ = ‖(DirichletCharacter.LFunctionTrivChar₁ 1 s - A) + A‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ B := by
      change ‖DirichletCharacter.LFunctionTrivChar₁ 1 s - A‖ + ‖(s + 2) * (s + 3) / 12‖ ≤ B
      have h : ‖DirichletCharacter.LFunctionTrivChar₁ 1 s - A‖ ≤ 1 / 4 := herr
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      linarith

/-- On the right part of the contour the quadratic approximation is bounded
away from zero. Cauchy's estimate on the half radius disk bounds the derivative. -/
theorem regularized_zeta_right_box_bounds (u : ℂ) (hu₁ : 1 ≤ u.re) (hu₂ : u.re ≤ 5 / 4)
    (ht : |u.im| ≤ 3 / 2) :
    3 / 4 ≤ ‖DirichletCharacter.LFunctionTrivChar₁ 1 u‖ ∧
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 21 / 5 ∧
    ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 28 / 5 := by
  let g := DirichletCharacter.LFunctionTrivChar₁ 1
  let A := (u + 2) * (u + 3) / 12
  have herr : ‖g u - A‖ ≤ 1 / 4 :=
    regularized_zeta_quadratic_error_on_box u (by linarith) (by linarith) (by linarith)
  have h2 : (3 : ℝ) ≤ ‖u + 2‖ := by
    have := Complex.re_le_norm (u + 2)
    norm_num at this
    linarith
  have h3 : (4 : ℝ) ≤ ‖u + 3‖ := by
    have := Complex.re_le_norm (u + 3)
    norm_num at this
    linarith
  have hA : (1 : ℝ) ≤ ‖A‖ := by
    dsimp only [A]
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    linarith [mul_le_mul h2 h3 (by norm_num) (norm_nonneg _)]
  have hlo : 3 / 4 ≤ ‖g u‖ := by
    have h := norm_sub_norm_le A (g u)
    rw [norm_sub_rev] at h
    linarith
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 2)
    (f := g) ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).diffContOnCl)
    (C := 21 / 10) (fun z hz => by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hx := Complex.abs_re_le_norm (z - u)
      have hy := Complex.abs_im_le_norm (z - u)
      rw [hz, sub_re, abs_le] at hx
      rw [hz, sub_im, abs_le] at hy
      obtain ⟨hu₃, hu₄⟩ := abs_le.mp ht
      exact regularized_zeta_rectangle_norm_le (X := 7 / 4) (Y := 2)
        (by linarith [hx.1]) (by linarith [hx.2]) le_rfl
        (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) le_rfl
        (by norm_num) (by norm_num))
  have hd : ‖deriv g u‖ ≤ 21 / 5 := by linarith
  refine ⟨hlo, hd, ?_⟩
  change ‖logDeriv g u‖ ≤ 28 / 5
  rw [logDeriv_apply, norm_div, div_le_iff₀ (by linarith : 0 < ‖g u‖)]
  linarith

end LeanLab.HelfgottMajor
