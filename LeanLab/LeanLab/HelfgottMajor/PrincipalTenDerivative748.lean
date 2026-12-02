import LeanLab.HelfgottMajor.PrincipalTenTerms748
import LeanLab.HelfgottMajor.RegularizedZetaDerivative748
import LeanLab.HelfgottMajor.SPLIT_norm_main_part_sub_le
import LeanLab.HelfgottMajor.SPLIT_norm_main_part_ge

/-! Derivative bounds for the ten term approximation. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set

/-- The Euler Maclaurin approximation at ten is within 0.41 throughout the upper rectangle. -/
theorem regularized_zeta_ten_term_error_upper_rectangle (s : ℂ) (h1 : 1/2 ≤ s.re) (h2 : s.re ≤ 17/10)
    (hl : 1 ≤ s.im) (hu : s.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 s -
      ((s-1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ)^s) + (10 : ℂ)^(1-s))‖ ≤ 0.41 := by
  have hs : s ≠ 1 := by intro h; subst s; norm_num at hl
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
  have hx : s.re ∈ Set.Icc 0.5 1.7 := ⟨by linarith, by linarith⟩
  have hy : s.im ∈ Set.Icc 1 2 := ⟨hl,hu⟩
  have hxx := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hyy := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2+s.im by linarith)
  have hsm : ‖s-1‖ ≤ 2.2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2.2)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re,one_re,sub_im,one_im,sub_zero]
    nlinarith only [hxx,hyy,h1,h2]
  have hs0 : ‖s‖ ≤ 2.7 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2.7)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [hxx,hyy,h1,h2]
  have hs1 : ‖s+1‖ ≤ 3.4 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3.4)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [add_re,one_re,add_im,one_im,add_zero]
    nlinarith only [hxx,hyy,h1,h2]
  have hp : (10:ℝ)^(-s.re) ≤ 0.32 := by
    calc _ ≤ (10:ℝ)^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ ≤ _ := by
           rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,← one_div]
           apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
           have hh : 3.15 ≤ Real.sqrt 10 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
           linarith
  have hp' : (10:ℝ)^(-s.re-1) ≤ 0.032 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    linarith
  have hres : ‖riemannZeta s - H‖ ≤ 2.7*3.4*(0.032)/(12*1.5) := by
    refine h.trans ?_
    gcongr
    linarith
  have ht : ‖(10 : ℂ)^(-s)‖ ≤ 0.32 := by
    change ‖((10 : ℝ) : ℂ)^(-s)‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    exact hp
  have ht' : ‖(10 : ℂ)^(-s-1)‖ ≤ 0.032 := by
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
    _ ≤ 2.2 * ((2.7*3.4*(0.032)/(12*1.5) + (0.32)/2) + 2.7*(0.032)/12) := by
      simp only [norm_div, norm_mul, Complex.norm_ofNat]
      gcongr
    _ ≤ _ := by norm_num

/-- Cauchy's derivative estimate at radius one half bounds the derivative of the
ten term main expression on the positive short side by 1.82. -/
theorem principal_ten_derivative_bound (s : ℂ) (hx : 1 ≤ s.re) (hx' : s.re ≤ 6/5)
    (hi : s.im = 3/2) :
    ‖(∑ n ∈ Finset.Icc (1:ℕ) 10, (1-(s-1)*Complex.log n)/(n:ℂ)^s) -
      (10:ℂ)^(1-s)*Complex.log 10‖ ≤ 1.82 := by
  let g := DirichletCharacter.LFunctionTrivChar₁ 1
  let M := fun u : ℂ => (u-1)*(∑ n ∈ Finset.Icc (1:ℕ) 10, 1/(n:ℂ)^u)+(10:ℂ)^(1-u)
  have hg : Differentiable ℂ g := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hM : Differentiable ℂ M := fun u => (B1129S3_sub.hasDerivAt_main_part u).differentiableAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ) < 1/2) (f := g-M) (hg.sub hM).diffContOnCl (C := 0.41)
    (fun z hz => by
      rw [Metric.mem_sphere,dist_eq_norm] at hz
      have hr := Complex.abs_re_le_norm (z-s)
      have ht := Complex.abs_im_le_norm (z-s)
      rw [hz,sub_re,abs_le] at hr
      rw [hz,sub_im,abs_le] at ht
      exact regularized_zeta_ten_term_error_upper_rectangle z (by linarith [hr.1])
        (by linarith [hr.2]) (by linarith [ht.1]) (by linarith [ht.2]))
  have hg' : ‖deriv g s‖ ≤ 1 := regularized_zeta_derivative_on_upper_box s
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [deriv_sub (hg s) (hM s)] at hc
  have hm := (B1129S3_sub.hasDerivAt_main_part s).deriv
  change deriv M s = _ at hm
  rw [← hm]
  calc ‖deriv M s‖ = ‖deriv g s-(deriv g s-deriv M s)‖ := by congr 1; abel
       _ ≤ ‖deriv g s‖+‖deriv g s-deriv M s‖ := norm_sub_le _ _
       _ ≤ _ := by linarith

/-- The ten term main expression is two Lipschitz on each of the two short sides. -/
theorem principal_ten_short_side_lipschitz : type_of% @SplitMainPartGrid.norm_main_part_sub_le := by
  intro a b ha1 ha2 hb1 hb2 him hy
  have hp (a b : ℂ) (ha1 : 1 ≤ a.re) (ha2 : a.re ≤ 6 / 5)
    (hb1 : 1 ≤ b.re) (hb2 : b.re ≤ 6 / 5) (ha : a.im = 3 / 2) (hb : b.im = 3 / 2) :
    ‖((a - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ a) + (10 : ℂ) ^ (1 - a)) -
      ((b - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ b) + (10 : ℂ) ^ (1 - b))‖ ≤
      2 * ‖a - b‖ := by
    set s : Set ℂ := {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 6 / 5 ∧ z.im = 3 / 2} with hs
    have hconv : Convex ℝ s := B1129S3_sub.convex_piece
    have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℂ => (u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u) +
          (10 : ℂ) ^ (1 - u))
      (f' := fun u : ℂ => (∑ n ∈ Finset.Icc (1 : ℕ) 10, (1 - (u - 1) * Complex.log n) /
          (n : ℂ) ^ u) - (10 : ℂ) ^ (1 - u) * Complex.log 10)
      (C := 2) (fun x _ => (B1129S3_sub.hasDerivAt_main_part x).hasDerivWithinAt)
      (fun x hx => (principal_ten_derivative_bound x hx.1 hx.2.1 hx.2.2).trans (by norm_num))
      (show b ∈ s from ⟨hb1, hb2, hb⟩) (show a ∈ s from ⟨ha1, ha2, ha⟩)
    exact hmv
  rcases hy with hy | hy
  · exact hp a b ha1 ha2 hb1 hb2 hy (him ▸ hy)
  · have key := hp (starRingEnd ℂ a) (starRingEnd ℂ b)
      (by simpa using ha1) (by simpa using ha2) (by simpa using hb1) (by simpa using hb2)
      (by simp [hy]) (by simp [← him, hy])
    have ea := B1129S3_sub.main_part_conj (starRingEnd ℂ a)
    have eb := B1129S3_sub.main_part_conj (starRingEnd ℂ b)
    simp only [Complex.conj_conj] at ea eb
    have hab : ‖starRingEnd ℂ a - starRingEnd ℂ b‖ = ‖a - b‖ := by
      rw [← map_sub (starRingEnd ℂ) a b, Complex.norm_conj]
    rw [ea, eb, ← map_sub (starRingEnd ℂ), Complex.norm_conj]
    linarith


end LeanLab.HelfgottMajor
