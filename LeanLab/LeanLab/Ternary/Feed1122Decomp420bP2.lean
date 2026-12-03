/-
Split of helfgott_theorem63_minor_inputs from Feed1122Decomp420b.
Helfgott https://arxiv.org/abs/1312.7748v2, proof of Theorem 6.3 on pages 50 to 52
and its application in section 7.3, pages 62, 63 and 69, equations 7.26, 7.27,
7.30, 7.47 and 7.48. The prime sum over primes above the square root of x is
split from the rest as on page 50; the weighted triangle inequality, the bound
for the small or non-prime part and the bound for the large prime part are
separate leaves. The book 1501.05438 page 274 correction turns 0.77671 into 0.77962.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp420b

set_option maxHeartbeats 1000000

namespace LeanLab.Ternary.Task420
open Finset MeasureTheory
open LeanLab.Ternary.MMS (e e_add)

/-- Conjugation of the additive character. -/
private theorem p2_conj_e (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  simp only [LeanLab.Ternary.MMS.e]
  rw [← Complex.exp_conj]
  congr 1
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- Absolute summability of a character series. -/
private theorem p2_summable_char_series (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖) (α : ℝ) :
    Summable fun n : ℕ => a n * e ((n : ℝ) * α) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, LeanLab.Ternary.MMS.norm_e, mul_one] using ha

/-- The conjugate of an absolutely summable character series. -/
private theorem p2_conj_charSeries (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖) (α : ℝ) :
    (starRingEnd ℂ) (charSeries a α) =
      ∑' n : ℕ, (starRingEnd ℂ) (a n) * e (((-(n : ℤ) : ℤ) : ℝ) * α) := by
  have hS := p2_summable_char_series a ha α
  unfold charSeries
  rw [Summable.map_tsum hS (starRingEnd ℂ) Complex.continuous_conj]
  apply tsum_congr
  intro n
  rw [map_mul, p2_conj_e]
  congr 2
  push_cast
  ring

/-- The squared modulus as a double series of integer frequencies. -/
private theorem p2_mul_conj_expansion (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖) (α : ℝ) :
    charSeries a α * (starRingEnd ℂ) (charSeries a α) =
      ∑' p : ℕ × ℕ, (a p.1 * (starRingEnd ℂ) (a p.2)) *
        e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * α) := by
  have hca : Summable fun n : ℕ => ‖(starRingEnd ℂ) (a n)‖ := by
    simpa only [Complex.norm_conj] using ha
  have hf : Summable fun n : ℕ => a n * e ((n : ℝ) * α) := p2_summable_char_series a ha α
  have hg : Summable fun n : ℕ =>
      (starRingEnd ℂ) (a n) * e (((-(n : ℤ) : ℤ) : ℝ) * α) := by
    refine Summable.of_norm ?_
    simpa only [norm_mul, LeanLab.Ternary.MMS.norm_e, mul_one] using hca
  have hgn : Summable fun n : ℕ =>
      ‖(starRingEnd ℂ) (a n) * e (((-(n : ℤ) : ℤ) : ℝ) * α)‖ := by
    simpa only [norm_mul, LeanLab.Ternary.MMS.norm_e, mul_one] using hca
  have hfn : Summable fun n : ℕ => ‖a n * e ((n : ℝ) * α)‖ := by
    simpa only [norm_mul, LeanLab.Ternary.MMS.norm_e, mul_one] using ha
  have hfg : Summable fun z : ℕ × ℕ =>
      (a z.1 * e ((z.1 : ℝ) * α)) *
        ((starRingEnd ℂ) (a z.2) * e (((-(z.2 : ℤ) : ℤ) : ℝ) * α)) :=
    Summable.of_norm (Summable.mul_norm (f := fun n : ℕ => a n * e ((n : ℝ) * α))
      (g := fun n : ℕ => (starRingEnd ℂ) (a n) * e (((-(n : ℤ) : ℤ) : ℝ) * α)) hfn hgn)
  calc charSeries a α * (starRingEnd ℂ) (charSeries a α)
      = (∑' n : ℕ, a n * e ((n : ℝ) * α)) *
          (∑' n : ℕ, (starRingEnd ℂ) (a n) * e (((-(n : ℤ) : ℤ) : ℝ) * α)) := by
        rw [p2_conj_charSeries a ha α]
        rfl
    _ = ∑' z : ℕ × ℕ, (a z.1 * e ((z.1 : ℝ) * α)) *
          ((starRingEnd ℂ) (a z.2) * e (((-(z.2 : ℤ) : ℤ) : ℝ) * α)) :=
        Summable.tsum_mul_tsum hf hg hfg
    _ = ∑' p : ℕ × ℕ, (a p.1 * (starRingEnd ℂ) (a p.2)) *
          e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * α) := by
        apply tsum_congr
        intro p
        have hX : ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ)) * α =
            (p.1 : ℝ) * α + (((-(p.2 : ℤ) : ℤ) : ℝ) * α) := by
          push_cast
          ring
        rw [hX, e_add]
        ring

/-- Plancherel on the period for an absolutely summable character series. -/
private theorem p2_parseval_charSeries (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖) :
    (∫ α in Set.Ioc (0 : ℝ) 1, ‖charSeries a α‖ ^ 2) = ∑' n : ℕ, ‖a n‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.reCLM (z * (starRingEnd ℂ) z) := by
    intro z
    rw [Complex.reCLM_apply, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hca : Summable fun n : ℕ => ‖(starRingEnd ℂ) (a n)‖ := by
    simpa only [Complex.norm_conj] using ha
  have hb : Summable fun p : ℕ × ℕ => ‖a p.1 * (starRingEnd ℂ) (a p.2)‖ :=
    Summable.mul_norm (f := a) (g := fun n : ℕ => (starRingEnd ℂ) (a n)) ha hca
  have hcont : Continuous fun α : ℝ => charSeries a α * (starRingEnd ℂ) (charSeries a α) := by
    apply (continuous_charSeries a ha).mul
    exact Complex.continuous_conj.comp (continuous_charSeries a ha)
  have hint : IntegrableOn (fun α : ℝ => charSeries a α * (starRingEnd ℂ) (charSeries a α))
      (Set.Ioc (0 : ℝ) 1) := hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcomplex : (∫ α in Set.Ioc (0 : ℝ) 1,
      charSeries a α * (starRingEnd ℂ) (charSeries a α)) =
      ∑' p : ℕ × ℕ, (if ((p.1 : ℤ) - (p.2 : ℤ)) = 0 then
        (a p.1 * (starRingEnd ℂ) (a p.2)) else 0) := by
    have hexp : (∫ α in Set.Ioc (0 : ℝ) 1,
        charSeries a α * (starRingEnd ℂ) (charSeries a α)) =
        ∫ α in Set.Ioc (0 : ℝ) 1, ∑' p : ℕ × ℕ,
          (a p.1 * (starRingEnd ℂ) (a p.2)) *
            e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * α) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro α _
      exact p2_mul_conj_expansion a ha α
    rw [hexp]
    exact integral_l1_characters (fun p : ℕ × ℕ => a p.1 * (starRingEnd ℂ) (a p.2))
      (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) hb
  have hreal : (∫ α in Set.Ioc (0 : ℝ) 1, ‖charSeries a α‖ ^ 2) =
      Complex.reCLM (∫ α in Set.Ioc (0 : ℝ) 1,
        charSeries a α * (starRingEnd ℂ) (charSeries a α)) := by
    have h1 : (∫ α in Set.Ioc (0 : ℝ) 1, ‖charSeries a α‖ ^ 2) =
        ∫ α in Set.Ioc (0 : ℝ) 1,
          Complex.reCLM (charSeries a α * (starRingEnd ℂ) (charSeries a α)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro α _
      exact hnorm (charSeries a α)
    rw [h1, ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  rw [hreal, hcomplex, Complex.reCLM_apply]
  have hsumdiag : Summable fun p : ℕ × ℕ =>
      (if ((p.1 : ℤ) - (p.2 : ℤ)) = 0 then (a p.1 * (starRingEnd ℂ) (a p.2)) else 0) := by
    refine Summable.of_norm_bounded hb ?_
    intro p
    split_ifs with h
    · exact le_rfl
    · simpa using norm_nonneg (a p.1 * (starRingEnd ℂ) (a p.2))
  rw [Complex.re_tsum hsumdiag]
  have hstep : (∑' p : ℕ × ℕ, (if ((p.1 : ℤ) - (p.2 : ℤ)) = 0 then
      (a p.1 * (starRingEnd ℂ) (a p.2)) else 0).re) =
      ∑' p : ℕ × ℕ, (if ((p.1 : ℤ) - (p.2 : ℤ)) = 0 then ‖a p.1‖ ^ 2 else 0) := by
    apply tsum_congr
    intro p
    by_cases h : ((p.1 : ℤ) - (p.2 : ℤ)) = 0
    · have hpq : p.1 = p.2 := by omega
      rw [hpq] at h ⊢
      rw [if_pos h, if_pos h, ← Complex.reCLM_apply, hnorm (a p.2)]
    · rw [if_neg h, if_neg h, Complex.zero_re]
  rw [hstep]
  have hdiag : Summable fun p : ℕ × ℕ =>
      (if ((p.1 : ℤ) - (p.2 : ℤ)) = 0 then ‖a p.1‖ ^ 2 else 0) := by
    refine Summable.of_norm_bounded hb ?_
    intro p
    split_ifs with h
    · have hpq : p.1 = p.2 := by omega
      rw [hpq]
      have hzz : ‖a p.2 * (starRingEnd ℂ) (a p.2)‖ = ‖a p.2‖ ^ 2 := by
        rw [norm_mul, Complex.norm_conj, ← sq]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hzz]
    · simpa using norm_nonneg (a p.1 * (starRingEnd ℂ) (a p.2))
  have hi_inj : Function.Injective
      (fun x : ↑(Function.support fun n : ℕ => ‖a n‖ ^ 2) =>
        (((x : ℕ), (x : ℕ)) : ℕ × ℕ)) := by
    intro x y hxy
    have h1 : (x : ℕ) = (y : ℕ) := by
      have h2 := congrArg Prod.fst hxy
      simpa using h2
    exact Subtype.ext h1
  have hsupp : Function.support
      (fun p : ℕ × ℕ => if ((p.1 : ℤ) - (p.2 : ℤ)) = 0 then ‖a p.1‖ ^ 2 else 0) ⊆
      Set.range (fun x : ↑(Function.support fun n : ℕ => ‖a n‖ ^ 2) =>
        (((x : ℕ), (x : ℕ)) : ℕ × ℕ)) := by
    rintro ⟨m, k⟩ hp
    have hk : ((m : ℤ) - (k : ℤ)) = 0 := by
      by_contra h
      rw [Function.mem_support, if_neg h] at hp
      exact hp rfl
    have hmk : m = k := by omega
    have hmem : ‖a m‖ ^ 2 ≠ 0 := by
      rw [Function.mem_support] at hp
      rwa [hk, if_pos rfl] at hp
    subst hmk
    refine ⟨⟨m, ?_⟩, ?_⟩
    · simpa [Function.mem_support] using hmem
    · rfl
  have hcomm : ∀ x : ↑(Function.support fun n : ℕ => ‖a n‖ ^ 2),
      (if ((((x : ℕ), (x : ℕ)) : ℕ × ℕ).1 : ℤ) -
          ((((x : ℕ), (x : ℕ)) : ℕ × ℕ).2 : ℤ) = 0 then
        ‖a (((x : ℕ), (x : ℕ)) : ℕ × ℕ).1‖ ^ 2 else 0) = ‖a (x : ℕ)‖ ^ 2 := by
    intro x
    have hk : (((x : ℕ) : ℤ) - ((x : ℕ) : ℤ)) = 0 := by ring
    simp [hk]
  exact (tsum_eq_tsum_of_ne_zero_bij
    (f := fun p : ℕ × ℕ => if ((p.1 : ℤ) - (p.2 : ℤ)) = 0 then ‖a p.1‖ ^ 2 else 0)
    (g := fun n : ℕ => ‖a n‖ ^ 2)
    (fun x : ↑(Function.support fun n : ℕ => ‖a n‖ ^ 2) =>
      (((x : ℕ), (x : ℕ)) : ℕ × ℕ))
    hi_inj hsupp hcomm)


/-- Weighted Young inequality for two complex summands with positive weights.
Pointwise form of the weighted L2 triangle step on Helfgott page 50. -/
private theorem weighted_norm_add_sq_aux (u v : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖u + v‖ ^ 2 ≤ (a + b) * (‖u‖ ^ 2 / a + ‖v‖ ^ 2 / b) := by
  have hn := norm_add_le u v
  have hs : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hy : (‖u‖ + ‖v‖) ^ 2 ≤ (a + b) * (‖u‖ ^ 2 / a + ‖v‖ ^ 2 / b) := by
    apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
    field_simp [ha.ne', hb.ne']
    nlinarith [sq_nonneg (b * ‖u‖ - a * ‖v‖)]
  exact hs.trans hy

/-- The weighted L2 triangle inequality in the square-root form of Helfgott page 50,
for a general nonnegative weight `w` on a general measure space. Only integrability of
the three weighted moments is assumed, not their positivity. -/
private theorem weighted_integral_add_sq_sqrt_aux {μ : Measure ℝ} {u v : ℝ → ℂ}
    {w : ℝ → ℝ} {A B : ℝ} (hw : ∀ t, 0 ≤ w t)
    (hi : Integrable (fun t => w t * ‖u t + v t‖ ^ 2) μ)
    (hu : Integrable (fun t => w t * ‖u t‖ ^ 2) μ)
    (hv : Integrable (fun t => w t * ‖v t‖ ^ 2) μ)
    (hA : (∫ t, w t * ‖u t‖ ^ 2 ∂μ) = A)
    (hB : (∫ t, w t * ‖v t‖ ^ 2 ∂μ) = B) :
    (∫ t, w t * ‖u t + v t‖ ^ 2 ∂μ) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
  have hA0 : 0 ≤ A := by
    rw [← hA]; exact integral_nonneg fun t => mul_nonneg (hw t) (sq_nonneg _)
  have hB0 : 0 ≤ B := by
    rw [← hB]; exact integral_nonneg fun t => mul_nonneg (hw t) (sq_nonneg _)
  have hsA : A = Real.sqrt A * Real.sqrt A := by rw [← sq, Real.sq_sqrt hA0]
  have hsB : B = Real.sqrt B * Real.sqrt B := by rw [← sq, Real.sq_sqrt hB0]
  have hsAn : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  have hsBn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hden : 0 < 2 * (Real.sqrt A + Real.sqrt B + 1) := by linarith
  set δ : ℝ := ε / (2 * (Real.sqrt A + Real.sqrt B + 1)) with hδ
  have hδ0 : 0 < δ := div_pos hε hden
  set aa : ℝ := Real.sqrt A + δ with haa
  set bb : ℝ := Real.sqrt B + δ with hbb
  have haa0 : 0 < aa := by positivity
  have hbb0 : 0 < bb := by positivity
  have haaA : Real.sqrt A ≤ aa := by rw [haa]; linarith
  have hbbB : Real.sqrt B ≤ bb := by rw [hbb]; linarith
  have hmono : (∫ t, w t * ‖u t + v t‖ ^ 2 ∂μ) ≤
      (aa + bb) * ((∫ t, w t * ‖u t‖ ^ 2 ∂μ) / aa +
        (∫ t, w t * ‖v t‖ ^ 2 ∂μ) / bb) := by
    have hpt : ∀ t, w t * ‖u t + v t‖ ^ 2 ≤
        (aa + bb) * ((w t * ‖u t‖ ^ 2) / aa + (w t * ‖v t‖ ^ 2) / bb) := by
      intro t
      refine (mul_le_mul_of_nonneg_left (weighted_norm_add_sq_aux (u t) (v t) haa0 hbb0)
        (hw t)).trans_eq ?_
      ring
    have hR : Integrable (fun t =>
        (aa + bb) * ((w t * ‖u t‖ ^ 2) / aa + (w t * ‖v t‖ ^ 2) / bb)) μ :=
      ((hu.div_const aa).add (hv.div_const bb)).const_mul (aa + bb)
    have h := integral_mono hi hR hpt
    rw [integral_const_mul, integral_add (hu.div_const aa) (hv.div_const bb),
      integral_div, integral_div] at h
    exact h
  have hAa : (∫ t, w t * ‖u t‖ ^ 2 ∂μ) / aa ≤ Real.sqrt A := by
    rw [hA, div_le_iff₀ haa0]
    calc A = Real.sqrt A * Real.sqrt A := hsA
      _ ≤ Real.sqrt A * aa := mul_le_mul_of_nonneg_left haaA hsAn
  have hBb : (∫ t, w t * ‖v t‖ ^ 2 ∂μ) / bb ≤ Real.sqrt B := by
    rw [hB, div_le_iff₀ hbb0]
    calc B = Real.sqrt B * Real.sqrt B := hsB
      _ ≤ Real.sqrt B * bb := mul_le_mul_of_nonneg_left hbbB hsBn
  have hsum : (∫ t, w t * ‖u t‖ ^ 2 ∂μ) / aa + (∫ t, w t * ‖v t‖ ^ 2 ∂μ) / bb ≤
      Real.sqrt A + Real.sqrt B := by linarith
  have hstep : (aa + bb) * ((∫ t, w t * ‖u t‖ ^ 2 ∂μ) / aa +
      (∫ t, w t * ‖v t‖ ^ 2 ∂μ) / bb) ≤
      (Real.sqrt A + Real.sqrt B) ^ 2 + ε := by
    have h2 : aa + bb = Real.sqrt A + Real.sqrt B + 2 * δ := by rw [haa, hbb]; ring
    have hs2 : 0 ≤ Real.sqrt A + Real.sqrt B + 2 * δ := by linarith
    have h1 : (aa + bb) * ((∫ t, w t * ‖u t‖ ^ 2 ∂μ) / aa +
        (∫ t, w t * ‖v t‖ ^ 2 ∂μ) / bb) ≤
        (Real.sqrt A + Real.sqrt B + 2 * δ) * (Real.sqrt A + Real.sqrt B) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left hsum hs2
    have h4 : 2 * δ * (Real.sqrt A + Real.sqrt B) ≤ ε := by
      have hs : 0 ≤ Real.sqrt A + Real.sqrt B := by linarith
      have hds : 2 * δ * (Real.sqrt A + Real.sqrt B) =
          ε * (Real.sqrt A + Real.sqrt B) / (Real.sqrt A + Real.sqrt B + 1) := by
        rw [hδ]
        field_simp
      rw [hds, div_le_iff₀ (by linarith : (0 : ℝ) < Real.sqrt A + Real.sqrt B + 1)]
      nlinarith [hε.le, hs]
    have h3 : (Real.sqrt A + Real.sqrt B + 2 * δ) * (Real.sqrt A + Real.sqrt B) =
        (Real.sqrt A + Real.sqrt B) ^ 2 + 2 * δ * (Real.sqrt A + Real.sqrt B) := by ring
    linarith [h1, h3, h4]
  exact hmono.trans hstep

/-- LEAF: Helfgott 1312.7748v2 page 50, the triangle inequality with weights
the absolute value of S eta star, after writing S eta plus as S one plus S two,
where S one is the sum over primes p above the square root of x, MEDIUM.
The minor arc integral of the Fourier norm is at most the square of the sum of the
square roots of the two weighted integrals of the squares of S one and S two. -/
theorem helfgott_minor_weighted_triangle (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
        ‖helfgottIntegrand N α‖) ≤
      (Real.sqrt (∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
          ‖LeanLab.HelfgottArcs.S
            (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
              LeanLab.HelfgottArcs.etaT2 (49 * t)) α (LeanLab.Helfgott2013.xOf N)‖ *
          ‖∑' n : ℕ, (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
                (LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) : ℂ)
            else 0)‖ ^ 2) +
        Real.sqrt (∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
          ‖LeanLab.HelfgottArcs.S
            (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
              LeanLab.HelfgottArcs.etaT2 (49 * t)) α (LeanLab.Helfgott2013.xOf N)‖ *
          ‖LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α (LeanLab.Helfgott2013.xOf N) -
            ∑' n : ℕ, (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
                (LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) : ℂ)
            else 0)‖ ^ 2)) ^ 2 := by
  let x := LeanLab.Helfgott2013.xOf N
  have hx : 0 < x := by
    have hn : (0 : ℝ) < N := by
      exact_mod_cast (show 0 < N by norm_num at hN; omega)
    dsimp [x, LeanLab.Helfgott2013.xOf, LeanLab.Helfgott2013.ratio]
    positivity
  -- the truncated large prime coefficient sequence
  let a : ℕ → ℂ := fun n =>
    if n.Prime ∧ Real.sqrt x < (n : ℝ) then
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)
    else 0
  have hle : ∀ n : ℕ, ‖a n‖ ≤ ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)‖ := by
    intro n
    dsimp [a]
    split_ifs with h
    · exact le_rfl
    · simp only [norm_zero]
      positivity
  have ha : Summable fun n : ℕ => ‖a n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg (a n)) hle
      (etaPlus_coefficients_summable hx)
  have hcont_a : Continuous (fun α : ℝ => charSeries a α) :=
    continuous_charSeries a ha
  have hcont_plus :
      Continuous (fun α => LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α x) := by
    simp_rw [S_eq_charSeries]
    exact continuous_charSeries _ (etaPlus_coefficients_summable hx)
  have hcont_star : Continuous
      (fun α => ‖LeanLab.HelfgottArcs.S
        (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
          LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖) := by
    apply Continuous.norm
    simp_rw [S_eq_charSeries]
    exact continuous_charSeries _ (etaStar_coefficients_summable hx)
  have hcont_diff : Continuous (fun α => LeanLab.HelfgottArcs.S
      LeanLab.HelfgottArcs.etaPlus α x - charSeries a α) := hcont_plus.sub hcont_a
  -- the truncated series is the character series of `a`
  have htsum : ∀ α : ℝ, (∑' n : ℕ,
      (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          LeanLab.HelfgottArcs.e (α * n) *
          (LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) : ℂ)
      else 0)) = charSeries a α := by
    intro α
    rw [charSeries]
    apply tsum_congr
    intro n
    dsimp [a, x]
    by_cases h : n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < (n : ℝ)
    · have he : LeanLab.HelfgottArcs.e (α * (n : ℝ)) =
          LeanLab.Ternary.MMS.e (α * (n : ℝ)) := rfl
      rw [he, mul_comm α (n : ℝ)]
      simp only [h, if_true, and_self]
      ring
    · simp only [h, if_false]
      ring
  have hint : ∀ f : ℝ → ℂ, Continuous f →
      IntegrableOn (fun α => ‖LeanLab.HelfgottArcs.S
          (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
            LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ * ‖f α‖ ^ 2)
        (Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N)) := by
    intro f hf
    exact (((hcont_star.mul (hf.norm.pow 2))).integrableOn_Icc).mono_set
      (Set.Subset.trans Set.sdiff_subset Set.Ioc_subset_Icc_self)
  have hmain := weighted_integral_add_sq_sqrt_aux
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs x))
    (u := fun α => charSeries a α)
    (v := fun α => LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α x -
      charSeries a α)
    (w := fun α => ‖LeanLab.HelfgottArcs.S
      (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖)
    (A := ∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs x,
      ‖LeanLab.HelfgottArcs.S
        (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
          LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ * ‖charSeries a α‖ ^ 2)
    (B := ∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs x,
      ‖LeanLab.HelfgottArcs.S
        (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
          LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ *
        ‖LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α x -
          charSeries a α‖ ^ 2)
    (fun t => norm_nonneg _)
    (hint (fun α => charSeries a α +
      (LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α x - charSeries a α))
      (hcont_a.add hcont_diff))
    (hint _ hcont_a) (hint _ hcont_diff)
    rfl rfl
  have hgoal : (fun α => ‖helfgottIntegrand N α‖) = fun α =>
      ‖LeanLab.HelfgottArcs.S
        (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
          LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ *
      ‖charSeries a α + (LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α x -
        charSeries a α)‖ ^ 2 := by
    funext α
    rw [norm_helfgottIntegrand N α]
    have hsub : charSeries a α + (LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α x -
        charSeries a α) = LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α x := by ring
    rw [hsub]
    ring
  simp only [htsum]
  rw [hgoal]
  exact hmain

/-- LEAF: Helfgott 1312.7748v2 page 50, the display after Clearly: the weighted
integral of the square of S two is at most the maximum of S eta star, which is
the sum of Lambda of n times eta star of n over x, times the integral of the square
of S two over the circle, which by Parseval is the sum of Lambda of n squared
times eta plus of n over x squared over n non-prime or n at most root x, MEDIUM. -/
theorem helfgott_minor_small_part_parseval (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
        ‖LeanLab.HelfgottArcs.S
          (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
            LeanLab.HelfgottArcs.etaT2 (49 * t)) α (LeanLab.Helfgott2013.xOf N)‖ *
        ‖LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α (LeanLab.Helfgott2013.xOf N) -
          ∑' n : ℕ, (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
              (LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) : ℂ)
          else 0)‖ ^ 2) ≤
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
          LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
            (49 * (n / LeanLab.Helfgott2013.xOf N))) *
        ∑' n : ℕ, (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then 0 else
          (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 *
            LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) ^ 2) := by
  let x := LeanLab.Helfgott2013.xOf N
  have hx : 0 < x := by
    have hn : (0 : ℝ) < N := by
      exact_mod_cast (show 0 < N by norm_num at hN; omega)
    dsimp [x, LeanLab.Helfgott2013.xOf, LeanLab.Helfgott2013.ratio]
    positivity
  set Sset : Set ℝ := Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs x with hSset
  have hnormE : ∀ u : ℝ, ‖LeanLab.HelfgottArcs.e u‖ = 1 :=
    fun u => LeanLab.Ternary.MMS.norm_e u
  have hnormE' : ∀ u : ℝ, ‖LeanLab.Ternary.MMS.e u‖ = 1 :=
    fun u => LeanLab.Ternary.MMS.norm_e u
  -- eta star is nonnegative at nonnegative arguments
  have hstar : ∀ w : ℝ, 0 ≤ w → 0 ≤ LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
      LeanLab.HelfgottArcs.etaT2 w := by
    intro w hw
    rw [etaStar_eq_mellin hw]
    exact (LeanLab.Helfgott2013.MellinSup.mellin_sup w).1
  have hηs : ∀ n : ℕ, 0 ≤ LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
      LeanLab.HelfgottArcs.etaT2 (49 * (n / x)) := fun n => hstar _ (by positivity)
  -- the eta star series is dominated by the sum of its coefficient norms
  have hsup : ∀ α : ℝ, ‖LeanLab.HelfgottArcs.S
      (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ ≤
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
          (49 * (n / x)) := by
    intro α
    have hs : Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        LeanLab.HelfgottArcs.e (α * n) *
        (LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
          (49 * (n / x)) : ℂ)‖ := by
      refine (etaStar_coefficients_summable hx).congr fun n => ?_
      simp only [norm_mul, hnormE, mul_one]
    refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
    apply tsum_congr
    intro n
    rw [norm_mul, norm_mul, hnormE, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hηs n)]
  -- the complementary coefficient sequence
  let b : ℕ → ℂ := fun n =>
    if n.Prime ∧ Real.sqrt x < (n : ℝ) then 0
    else ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)
  have hble : ∀ n : ℕ, ‖b n‖ ≤ ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)‖ := by
    intro n
    dsimp [b]
    split_ifs with h
    · simpa using norm_nonneg (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ))
    · exact le_rfl
  have hb : Summable fun n : ℕ => ‖b n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg (b n)) hble
      (etaPlus_coefficients_summable hx)
  have hcont_b : Continuous fun α : ℝ => charSeries b α := continuous_charSeries b hb
  -- the difference series is the character series of `b`
  have hv : ∀ α : ℝ, LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α x -
      (∑' n : ℕ, (if n.Prime ∧ Real.sqrt x < (n : ℝ) then
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) else 0)) = charSeries b α := by
    intro α
    have hec : ∀ n : ℕ, LeanLab.HelfgottArcs.e (α * (n : ℝ)) =
        LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
      intro n
      have h1 : LeanLab.HelfgottArcs.e (α * (n : ℝ)) =
          LeanLab.Ternary.MMS.e (α * (n : ℝ)) := rfl
      rw [h1, mul_comm α (n : ℝ)]
    have hfulln : Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)‖ := etaPlus_coefficients_summable hx
    have hfulln' : Summable fun n : ℕ =>
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) *
            LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ := by
      refine hfulln.congr fun n => ?_
      simp only [norm_mul, hnormE', mul_one]
    have htruncn : Summable fun n : ℕ =>
        ‖(if n.Prime ∧ Real.sqrt x < (n : ℝ) then
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) *
              LeanLab.Ternary.MMS.e ((n : ℝ) * α) else 0)‖ := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hfulln'
      split_ifs with h
      · exact le_rfl
      · simpa using norm_nonneg (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) * LeanLab.Ternary.MMS.e ((n : ℝ) * α))
    have hfull : Summable fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) * LeanLab.Ternary.MMS.e ((n : ℝ) * α) :=
      Summable.of_norm hfulln'
    have htrunc : Summable fun n : ℕ =>
        (if n.Prime ∧ Real.sqrt x < (n : ℝ) then
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) *
              LeanLab.Ternary.MMS.e ((n : ℝ) * α) else 0) :=
      Summable.of_norm htruncn
    rw [S_eq_charSeries, charSeries]
    have hT : (∑' n : ℕ, (if n.Prime ∧ Real.sqrt x < (n : ℝ) then
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) else 0))
        = ∑' n : ℕ, (if n.Prime ∧ Real.sqrt x < (n : ℝ) then
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) *
              LeanLab.Ternary.MMS.e ((n : ℝ) * α) else 0) := by
      apply tsum_congr
      intro n
      by_cases h : n.Prime ∧ Real.sqrt x < (n : ℝ)
      · rw [if_pos h, if_pos h, hec n]
        ring
      · rw [if_neg h, if_neg h]
    rw [hT, ← Summable.tsum_sub hfull htrunc]
    apply tsum_congr
    intro n
    by_cases h : n.Prime ∧ Real.sqrt x < (n : ℝ)
    · dsimp [b]
      simp [h]
    · dsimp [b]
      simp [h]
  -- the pointwise domination by the sup
  have hC0 : 0 ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
      LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
        (49 * (n / x)) :=
    tsum_nonneg fun n => mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (hηs n)
  have hcont_star : Continuous
      (fun α => ‖LeanLab.HelfgottArcs.S
        (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
          LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖) := by
    apply Continuous.norm
    simp_rw [S_eq_charSeries]
    exact continuous_charSeries _ (etaStar_coefficients_summable hx)
  have hSsub : Sset ⊆ Set.Ioc (0 : ℝ) 1 := fun _ h => h.1
  have hInt1 : IntegrableOn (fun α => ‖LeanLab.HelfgottArcs.S
      (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ * ‖charSeries b α‖ ^ 2) Sset :=
    (((hcont_star.mul (hcont_b.norm.pow 2))).integrableOn_Icc).mono_set
      (Set.Subset.trans hSsub Set.Ioc_subset_Icc_self)
  have hInt2 : IntegrableOn (fun α => (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
      LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
        (49 * (n / x))) * ‖charSeries b α‖ ^ 2) Sset :=
    (((continuous_const.mul (hcont_b.norm.pow 2))).integrableOn_Icc).mono_set
      (Set.Subset.trans hSsub Set.Ioc_subset_Icc_self)
  have hInt3 : IntegrableOn (fun α => ‖charSeries b α‖ ^ 2) (Set.Ioc (0 : ℝ) 1) :=
    (hcont_b.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hstep1 : (∫ α in Sset, ‖LeanLab.HelfgottArcs.S
        (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
          LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ * ‖charSeries b α‖ ^ 2) ≤
      ∫ α in Sset, (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
          (49 * (n / x))) * ‖charSeries b α‖ ^ 2 := by
    refine integral_mono hInt1 hInt2 (fun α => ?_)
    exact mul_le_mul_of_nonneg_right (hsup α) (sq_nonneg _)
  have hstep2 : (∫ α in Sset, (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
          (49 * (n / x))) * ‖charSeries b α‖ ^ 2) =
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
          (49 * (n / x))) * ∫ α in Sset, ‖charSeries b α‖ ^ 2 :=
    integral_const_mul _ _
  have hstep3 : (∫ α in Sset, ‖charSeries b α‖ ^ 2) ≤
      ∫ α in Set.Ioc (0 : ℝ) 1, ‖charSeries b α‖ ^ 2 :=
    setIntegral_mono_set hInt3 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hSsub h)
  have hstep4 : (∫ α in Set.Ioc (0 : ℝ) 1, ‖charSeries b α‖ ^ 2) =
      ∑' n : ℕ, ‖b n‖ ^ 2 := p2_parseval_charSeries b hb
  have hstep5 : (∑' n : ℕ, ‖b n‖ ^ 2) = ∑' n : ℕ,
      (if n.Prime ∧ Real.sqrt x < (n : ℝ) then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 *
          LeanLab.HelfgottArcs.etaPlus (n / x) ^ 2) := by
    apply tsum_congr
    intro n
    by_cases h : n.Prime ∧ Real.sqrt x < (n : ℝ)
    · dsimp [b]
      simp only [h, ite_true, norm_zero]
      norm_num
    · dsimp [b]
      simp only [h, ite_false, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)), mul_pow, sq_abs]
  calc (∫ α in Sset, ‖LeanLab.HelfgottArcs.S
        (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
          LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ *
        ‖LeanLab.HelfgottArcs.S LeanLab.HelfgottArcs.etaPlus α x -
          ∑' n : ℕ, (if n.Prime ∧ Real.sqrt x < (n : ℝ) then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
              (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) else 0)‖ ^ 2)
      = ∫ α in Sset, ‖LeanLab.HelfgottArcs.S
          (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
            LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ * ‖charSeries b α‖ ^ 2 := by
        apply setIntegral_congr_fun (measurableSet_Ioc.diff (measurableSet_helfgottMajorArcs x))
        intro α _
        beta_reduce
        rw [hv α]
    _ ≤ ∫ α in Sset, (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
          LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
            (49 * (n / x))) * ‖charSeries b α‖ ^ 2 := hstep1
    _ = (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
          LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
            (49 * (n / x))) * ∫ α in Sset, ‖charSeries b α‖ ^ 2 := hstep2
    _ ≤ (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
          LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
            (49 * (n / x))) * ∫ α in Set.Ioc (0 : ℝ) 1, ‖charSeries b α‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hstep3 hC0
    _ = (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
          LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
            (49 * (n / x))) * ∑' n : ℕ, ‖b n‖ ^ 2 := by rw [hstep4]
    _ = (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
          LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
            (49 * (n / x))) * ∑' n : ℕ, (if n.Prime ∧ Real.sqrt x < (n : ℝ) then 0 else
          (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 *
            LeanLab.HelfgottArcs.etaPlus (n / x) ^ 2) := by rw [hstep5]

/-- LEAF: Helfgott 1312.7748v2 page 51, the bounds from RS62 Theorems 12 and 13
giving the quantity E of 6.10, followed by page 63 equation 7.26 with x at least
4.9e26: the sum of Lambda of n squared times eta plus of n over x squared over n
non-prime or n at most root x is at most 8.4031e-12 x, MEDIUM. -/
theorem helfgott_E_bound (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∑' n : ℕ, (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 *
          LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) ^ 2)) ≤
      8.4031e-12 * LeanLab.Helfgott2013.xOf N := by
  sorry

/-- LEAF: Helfgott 1312.7748v2 page 63, the display before 7.27, from 7.16 and 7.20:
S eta star at zero is at most root pi over 2 plus 1.9075e-8, times x over kappa, MEDIUM. -/
theorem helfgott_Sstar_zero_upper (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
          (49 * (n / LeanLab.Helfgott2013.xOf N))) ≤
      (Real.sqrt (Real.pi / 2) + 1.9075e-8) * LeanLab.Helfgott2013.xOf N /
        LeanLab.Helfgott2013.κ := by
  sorry

/-- LEAF: Helfgott 1312.7748v2 pages 51 and 52, Proposition 6.2 applied with
Corollary 5.7 and the minor arc bound 6.16, giving 6.19, so that the weighted
integral of the square of S one is at most the L1 norm root pi over 2 of phi times
x over kappa times M plus T, with M at most 0.77962 x by the repaired 7.47, book
1501.05438 page 274, and T at most 3.5776e-4 x by page 63 equation 7.30, HARD. -/
theorem helfgott_minor_large_prime_part (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
        ‖LeanLab.HelfgottArcs.S
          (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
            LeanLab.HelfgottArcs.etaT2 (49 * t)) α (LeanLab.Helfgott2013.xOf N)‖ *
        ‖∑' n : ℕ, (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
              (LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) : ℂ)
          else 0)‖ ^ 2) ≤
      Real.sqrt (Real.pi / 2) * LeanLab.Helfgott2013.xOf N *
        (0.77962 * LeanLab.Helfgott2013.xOf N + 3.5776e-4 * LeanLab.Helfgott2013.xOf N) /
          LeanLab.Helfgott2013.κ := by
  sorry

/-- The product of the two page 63 bounds is the 7.27 bound 1.0532e-11 x squared
over kappa. Helfgott 1312.7748v2 page 63 equation 7.27. -/
theorem helfgott_727_arith {x A B : ℝ} (hx : 0 ≤ x) (hB0 : 0 ≤ B)
    (hA : A ≤ (Real.sqrt (Real.pi / 2) + 1.9075e-8) * x / LeanLab.Helfgott2013.κ)
    (hB : B ≤ 8.4031e-12 * x) :
    A * B ≤ 1.0532e-11 * x ^ 2 / LeanLab.Helfgott2013.κ := by
  have hs := LeanLab.Helfgott2013.sqrt_pi_half_lt
  have hs0 : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  have hk : LeanLab.Helfgott2013.κ = 49 := rfl
  rw [hk] at hA ⊢
  have hU0 : 0 ≤ (Real.sqrt (Real.pi / 2) + 1.9075e-8) * x / 49 := by positivity
  have h1 : A * B ≤ (Real.sqrt (Real.pi / 2) + 1.9075e-8) * x / 49 * (8.4031e-12 * x) :=
    mul_le_mul hA hB hB0 hU0
  refine h1.trans ?_
  have : (Real.sqrt (Real.pi / 2) + 1.9075e-8) * 8.4031e-12 ≤ (1.0532e-11 : ℝ) := by
    nlinarith
  have hx2 : 0 ≤ x ^ 2 / 49 := by positivity
  have e1 : (Real.sqrt (Real.pi / 2) + 1.9075e-8) * x / 49 * (8.4031e-12 * x) =
      ((Real.sqrt (Real.pi / 2) + 1.9075e-8) * 8.4031e-12) * (x ^ 2 / 49) := by ring
  have e2 : 1.0532e-11 * x ^ 2 / 49 = 1.0532e-11 * (x ^ 2 / 49) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right this hx2

/-- The leaf helfgott_theorem63_minor_inputs from the page 50 to 52 steps of the
proof of Theorem 6.3 and the section 7.3 inputs 7.26, 7.27, 7.30 and repaired 7.47.
Helfgott 1312.7748v2 page 69 equation 7.48. -/
theorem helfgott_theorem63_minor_inputs_of_leaves (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    ∃ M T P : ℝ, 0 ≤ M + T ∧ 0 ≤ P ∧
      M ≤ 0.77962 * LeanLab.Helfgott2013.xOf N ∧
      T ≤ 3.5776e-4 * LeanLab.Helfgott2013.xOf N ∧
      P ≤ 1.0532e-11 * LeanLab.Helfgott2013.xOf N ^ 2 / LeanLab.Helfgott2013.κ ∧
      (∫ α in Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
        ‖helfgottIntegrand N α‖) ≤
        (Real.sqrt (Real.sqrt (Real.pi / 2) * LeanLab.Helfgott2013.xOf N * (M + T) /
            LeanLab.Helfgott2013.κ) + Real.sqrt P) ^ 2 := by
  have hx : 0 ≤ LeanLab.Helfgott2013.xOf N := by
    unfold LeanLab.Helfgott2013.xOf LeanLab.Helfgott2013.ratio
    positivity
  have hk0 : (0 : ℝ) < LeanLab.Helfgott2013.κ := by
    unfold LeanLab.Helfgott2013.κ; norm_num
  have hTri := helfgott_minor_weighted_triangle N hN
  have hPar := helfgott_minor_small_part_parseval N hN
  have hE := helfgott_E_bound N hN
  have hS0 := helfgott_Sstar_zero_upper N hN
  have hLarge := helfgott_minor_large_prime_part N hN
  have hE0 : 0 ≤ (∑' n : ℕ, (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then 0 else
      (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 *
        LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) ^ 2)) := by
    apply tsum_nonneg
    intro n
    split_ifs
    · exact le_refl 0
    · positivity
  have hSmall := hPar.trans (helfgott_727_arith hx hE0 hS0 hE)
  refine ⟨0.77962 * LeanLab.Helfgott2013.xOf N, 3.5776e-4 * LeanLab.Helfgott2013.xOf N,
    1.0532e-11 * LeanLab.Helfgott2013.xOf N ^ 2 / LeanLab.Helfgott2013.κ,
    by positivity, by positivity, le_refl _, le_refl _, le_refl _, ?_⟩
  refine hTri.trans ?_
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add (Real.sqrt_le_sqrt hLarge) (Real.sqrt_le_sqrt hSmall)

end LeanLab.Ternary.Task420
