import LeanLab.HelfgottMajor.SPLIT_strip_count_at_one_le_explicit
import LeanLab.HelfgottMajor.ZetaRealSegment1123
import LeanLab.Routes.Decomp1551b

/-!
The argument principle for the entire xi function in Helfgott Part I pages 72 and 73.
Use the existing rectangle residue theorem and the existing xi zero and order identities.
Fold the rectangle above the real axis to the right hand path.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookContour756
open Complex Set Filter Topology MeasureTheory
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.Routes.Decomp1551b
open scoped ComplexConjugate

/-- The upper right path used in the change of argument on Helfgott Part I page 73. -/
private noncomputable abbrev rightPath (g : ℂ → ℂ) (T : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..T, g (2 + (t : ℂ) * I) * I) -
    ∫ σ in (1 / 2 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)

/-- With conjugation and reflection, the upper rectangle has twice the
imaginary integral of the upper right path. Helfgott Part I pages 72 and 73. -/
private theorem rect_im_eq_twice (g : ℂ → ℂ) (T : ℝ)
    (hconj : ∀ s : ℂ, g (conj s) = conj (g s))
    (hreflect : ∀ s : ℂ, g (1 - conj s) = -conj (g s))
    (hleft : IntervalIntegrable (fun σ : ℝ => g ((σ : ℂ) + (T : ℂ) * I)) volume (-1) (1 / 2))
    (hright : IntervalIntegrable (fun σ : ℝ => g ((σ : ℂ) + (T : ℂ) * I)) volume (1 / 2) 2) :
    ((∫ σ in (-1 : ℝ)..2, g (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, g (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, g (-1 + (t : ℂ) * I) * I).im =
      2 * (rightPath g T).im := by
  have hBottom : (∫ σ in (-1 : ℝ)..2, g (σ : ℂ)).im = 0 := by
    have heq : (∫ σ in (-1 : ℝ)..2, g (σ : ℂ)) =
        conj (∫ σ in (-1 : ℝ)..2, g (σ : ℂ)) := by
      rw [← intervalIntegral.intervalIntegral_conj]
      apply intervalIntegral.integral_congr
      intro σ _
      beta_reduce
      rw [← hconj, conj_ofReal]
    have him := congrArg Complex.im heq
    rw [conj_im] at him
    linarith
  have hLeft : (∫ t in (0 : ℝ)..T, g (-1 + (t : ℂ) * I) * I) =
      conj (∫ t in (0 : ℝ)..T, g (2 + (t : ℂ) * I) * I) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro t _
    have hp : (-1 + (t : ℂ) * I) = 1 - conj (2 + (t : ℂ) * I) := by
      apply Complex.ext <;> norm_num
    beta_reduce
    rw [hp, hreflect, map_mul, conj_I]
    ring
  have hHalf : (∫ σ in (-1 : ℝ)..(1 / 2), g ((σ : ℂ) + (T : ℂ) * I)) =
      -conj (∫ σ in (1 / 2 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)) := by
    calc
      _ = ∫ σ in (-1 : ℝ)..(1 / 2), -conj (g (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I)) := by
        apply intervalIntegral.integral_congr
        intro σ _
        have hp : (σ : ℂ) + (T : ℂ) * I =
            1 - conj (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I) := by
          apply Complex.ext <;> simp
        beta_reduce
        rw [hp, hreflect]
      _ = _ := by
        rw [intervalIntegral.integral_neg, intervalIntegral.intervalIntegral_conj,
          intervalIntegral.integral_comp_sub_left (fun x : ℝ => g ((x : ℂ) + (T : ℂ) * I)) 1]
        norm_num
  have hTop : (∫ σ in (-1 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)).im =
      2 * (∫ σ in (1 / 2 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)).im := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hHalf,
      Complex.add_im, Complex.neg_im, Complex.conj_im]
    ring
  rw [rightPath, Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.sub_im, hBottom, hLeft,
    Complex.conj_im, hTop]
  ring


private theorem xi_analyticAt (s : ℂ) : AnalyticAt ℂ xi s := by
  have ha := differentiable_completedZeta₀.analyticAt s
  unfold xi
  fun_prop

private theorem xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  have h₀ (z : ℂ) : completedRiemannZeta₀ z =
      completedRiemannZeta z + 1 / z + 1 / (1 - z) := by
    rw [completedRiemannZeta_eq]
    ring
  unfold xi
  simp only [h₀, completedRiemannZeta_conj, map_add, map_mul, map_sub, map_div₀, map_one, map_ofNat]

private theorem xi_logDeriv_conj (s : ℂ) : logDeriv xi (conj s) = conj (logDeriv xi s) := by
  have he : xi = conj ∘ xi ∘ conj := by
    funext z
    simp [Function.comp_def, xi_conj]
  have hd : deriv xi (conj s) = conj (deriv xi s) := by
    have h := congrFun (deriv_conj_conj (f := xi)) s
    rw [← he] at h
    simp only [Function.comp_apply] at h
    rw [h, conj_conj]
  rw [logDeriv_apply, logDeriv_apply, xi_conj, hd, map_div₀]

private theorem xi_logDeriv_reflect (s : ℂ) :
    logDeriv xi (1 - conj s) = -conj (logDeriv xi s) := by
  have hs (z : ℂ) : logDeriv xi (1 - z) = -logDeriv xi z := by
    have heq : (fun w => xi (1 - w)) = xi := funext xi_one_sub
    have hd := congrArg (fun f : ℂ → ℂ => deriv f z) heq
    change deriv (fun w => xi (1 - w)) z = deriv xi z at hd
    rw [deriv_comp_const_sub] at hd
    rw [logDeriv_apply, logDeriv_apply, xi_one_sub, ← hd]
    ring
  rw [hs, xi_logDeriv_conj]

private theorem xi_nonzero_on_real (s : ℂ) (h : s.im = 0) : xi s ≠ 0 := by
  intro he
  obtain ⟨hz, h0, h1⟩ := (xi_zero_iff.1 s).1 he
  have hs : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [h])
  rw [hs] at hz
  exact ZetaRealSegment1123.zeta_ne_zero_of_real h0 h1 hz

private theorem xi_logDeriv_eq_inline {s : ℂ} (hre : 0 < s.re) (hs : s ≠ 1) :
    logDeriv xi s = logDeriv (fun z : ℂ => z * (z - 1) / 2 * (Real.pi : ℂ) ^ (-z / 2) *
      Gamma (z / 2) * riemannZeta z) s := by
  have hset : {z : ℂ | 0 < z.re} ∈ 𝓝 s := (isOpen_lt continuous_const continuous_re).mem_nhds hre
  have he : xi =ᶠ[𝓝 s] fun z : ℂ => z * (z - 1) / 2 * (Real.pi : ℂ) ^ (-z / 2) *
      Gamma (z / 2) * riemannZeta z := by
    filter_upwards [hset, eventually_ne_nhds hs] with z hz hz1
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    rw [xi, riemannZeta_eq_completedRiemannZeta₀ hz0]
    have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hΓ : Gamma (z / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp only [div_ofNat_re]
      linarith)
    have hπ : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    field_simp
    ring
  rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, he.eq_of_nhds]

/-- At a positive height off ordinates the change of argument of xi on the
upper right path is pi times the book count. Helfgott Part I pages 72 and 73. -/
theorem xi_path_counts (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)).im =
      Real.pi * bookCount χ T := by
  classical
  let z : ℂ := -1
  let w : ℂ := 2 + (T : ℂ) * I
  let Z := (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im)
  have hzre : z.re = -1 := by norm_num [z]
  have hzim : z.im = 0 := by norm_num [z]
  have hwre : w.re = 2 := by norm_num [w]
  have hwim : w.im = T := by norm_num [w]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have him : z.im ≤ w.im := by rw [hzim, hwim]; exact hT.le
  have hZ (s : ℂ) : s ∈ Z ↔
      riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ 0 ≤ s.im ∧ s.im ≤ T := by
    simp only [Z, Finset.mem_filter, Set.Finite.mem_toFinset, stripZeros, Set.mem_ofPred_eq,
      DirichletCharacter.LFunction_modOne_eq]
    constructor
    · rintro ⟨⟨h0, h1, h2, ha⟩, h3⟩
      exact ⟨h0, h1, h2, h3, (le_abs_self _).trans ha⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩
      exact ⟨⟨h0, h1, h2, by rwa [abs_of_nonneg h3]⟩, h3⟩
  have hR : Complex.Rectangle z w ∩ {s | xi s = 0} = (Z : Set ℂ) := by
    ext s
    have hwidth : (-1 : ℝ) ≤ 2 := by norm_num
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, hZ, xi_zero_iff.1,
      Complex.Rectangle, Complex.mem_reProdIm, hzre, hzim, hwre, hwim,
      Set.uIcc_of_le hwidth, Set.uIcc_of_le hT.le, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, hTi⟩, h0, h1, h2⟩
      exact ⟨h0, h1, h2, hTi.1, hTi.2⟩
    · rintro ⟨h0, h1, h2, hi, ht⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hi, ht⟩, h0, h1, h2⟩
  have hfinite : (Complex.Rectangle z w ∩ {s | xi s = 0}).Finite := hR ▸ Z.finite_toSet
  have hntop (s : ℂ) : analyticOrderAt xi s ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
      (fun u _ => xi_analyticAt u) isPreconnected_univ
      (Set.mem_univ (1 : ℂ)) (Set.mem_univ s) ?_
    have h1 : xi 1 ≠ 0 := by rw [xi_at_zero_and_one.2]; norm_num
    rw [(xi_analyticAt 1).analyticOrderAt_eq_zero.mpr h1]
    exact ENat.zero_ne_top
  have hborder (s : ℂ) (hs : s ∈ RectangleBorder z w) : xi s ≠ 0 := by
    intro hx
    obtain ⟨hz, h0, h1⟩ := (xi_zero_iff.1 s).1 hx
    simp only [RectangleBorder, mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨-, hi⟩ | ⟨hr, -⟩) | ⟨-, hi⟩) | ⟨hr, -⟩
    · exact xi_nonzero_on_real s hi hx
    · linarith
    · exact hord s hz h0 h1 hi
    · linarith
  have hcount : ∑ ρ ∈ hfinite.toFinset, (analyticOrderNatAt xi ρ : ℂ) = (bookCount χ T : ℂ) := by
    have hfin : hfinite.toFinset = Z := by
      ext s
      rw [hfinite.mem_toFinset, hR, Finset.mem_coe]
    unfold bookCount
    rw [hfin, Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    obtain ⟨hz, h0, h1, hi, _⟩ := (hZ ρ).1 hρ
    have him0 : ρ.im ≠ 0 := fun he => xi_nonzero_on_real ρ he ((xi_zero_iff.1 ρ).2 ⟨hz, h0, h1⟩)
    simp only [halfWeight, him0, hord ρ hz h0 h1, or_self, ite_false, one_mul, mult,
      DirichletCharacter.LFunction_modOne_eq, xi_zero_iff.2 ρ hz h0 h1, Complex.ofReal_natCast]
  have hrect := SplitStripCount.rect_logDeriv_eq_sum_mult hre him
    (fun s _ => xi_analyticAt s) (fun s _ => hntop s) hborder hfinite
  rw [hcount] at hrect
  have hp : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hrect' : RectangleIntegral (logDeriv xi) z w = (2 * (Real.pi : ℂ) * I) * bookCount χ T := by
    rw [RectangleIntegral', smul_eq_mul, one_div, inv_mul_eq_iff_eq_mul₀ hp] at hrect
    exact hrect
  have hcont : ContinuousOn (fun σ : ℝ => logDeriv xi ((σ : ℂ) + (T : ℂ) * I)) (Set.Icc (-1) 2) := by
    intro σ hσ
    let s : ℂ := (σ : ℂ) + (T : ℂ) * I
    have hs : s ∈ RectangleBorder z w := by
      unfold RectangleBorder
      apply Set.mem_union_left
      apply Set.mem_union_right
      rw [Complex.mem_reProdIm]
      constructor
      · rw [Set.uIcc_of_le hre, hzre, hwre]
        simpa [s] using hσ
      · simp [s, w]
    have ha := xi_analyticAt s
    have hd : ContinuousAt (logDeriv xi) s :=
      ha.deriv.continuousAt.div ha.continuousAt (hborder s hs)
    exact (hd.comp (f := fun r : ℝ => (r : ℂ) + (T : ℂ) * I) (by fun_prop)).continuousWithinAt
  have hiL : IntervalIntegrable (fun σ : ℝ => logDeriv xi ((σ : ℂ) + (T : ℂ) * I)) volume (-1) (1 / 2) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable
  have hiR : IntervalIntegrable (fun σ : ℝ => logDeriv xi ((σ : ℂ) + (T : ℂ) * I)) volume (1 / 2) 2 :=
    (hcont.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable
  have hfold := rect_im_eq_twice (logDeriv xi) T xi_logDeriv_conj xi_logDeriv_reflect hiL hiR
  have himage := congrArg Complex.im hrect'
  simp only [RectangleIntegral, HIntegral, VIntegral, hzre, hzim, hwre, hwim,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul]
    at himage
  have hrew : (rightPath (logDeriv xi) T).im =
      ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)).im := by
    unfold rightPath
    congr 2
    · apply intervalIntegral.integral_congr
      intro t _
      beta_reduce
      rw [xi_logDeriv_eq_inline (by simp) (fun h => by
        have hr := congrArg Complex.re h
        norm_num at hr)]
    · apply intervalIntegral.integral_congr
      intro σ hσ
      rw [Set.uIcc_of_le (by norm_num)] at hσ
      beta_reduce
      rw [xi_logDeriv_eq_inline (by simpa using (show 0 < σ by linarith [hσ.1])) (fun h => by
        have hi := congrArg Complex.im h
        simpa using hT.ne' (by simpa using hi))]
  rw [← hrew]
  simp only [rightPath, Complex.sub_im, Complex.add_im, intervalIntegral.integral_mul_const,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero] at hfold ⊢
  norm_num [Complex.sub_im, Complex.add_im, Complex.mul_im] at himage
  linarith

end LeanLab.HelfgottMajor.BookContour756
