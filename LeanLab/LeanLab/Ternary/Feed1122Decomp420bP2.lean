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
import LeanLab.Ternary.SPLIT_Feed1122Decomp420bP2_leaves

set_option maxHeartbeats 1000000

namespace LeanLab.Ternary.Task420
open Finset MeasureTheory
open LeanLab.Ternary.MMS (e_add)

/-- The complex additive character in the Fourier sums. The PNT import also
defines a bounded continuous character. -/
private noncomputable abbrev e : ℝ → ℂ := LeanLab.Ternary.MMS.e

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
        simp only [e]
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



/-- The corrected book coefficient envelope has the stated uniform E budget.
Helfgott book 1501.05438 page 268 equation 14.28. (Transplanted from
Ternary/Decomp580d.book_E_bound; private here.) -/
private theorem p2_book_E_bound {x : ℝ} (hx : 4.9e26 ≤ x) :
    (2.94325 * Real.log x + 5.12426) * Real.sqrt x ≤ 8.4029e-12 * x := by
  have hx0 : 0 ≤ x := by linarith
  have hl := LeanLab.Helfgott2013.log_x_le hx
  have hu0 : (2.2135943e13 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0]
    linarith
  set u := Real.sqrt x with hu
  have hux : u * u = x := Real.mul_self_sqrt hx0
  have huPos : 0 < u := by linarith
  have key : 2.94325 * Real.log x + 5.12426 ≤ 8.4029e-12 * u := by
    have hdiv : u / 2.2135943e13 = u * (1 / 2.2135943e13) := by ring
    rw [hdiv] at hl
    have hc : (0 : ℝ) ≤ 8.4029e-12 - 2.94325 * 2 * (1 / 2.2135943e13) := by norm_num
    have hstep := mul_le_mul_of_nonneg_left hu0 hc
    have hbase : 2.94325 * (2 * (30.7282275 - 1)) + 5.12426 ≤
        (8.4029e-12 - 2.94325 * 2 * (1 / (2.2135943e13 : ℝ))) * 2.2135943e13 := by
      norm_num
    nlinarith
  calc
    (2.94325 * Real.log x + 5.12426) * u ≤ 8.4029e-12 * u * u :=
      mul_le_mul_of_nonneg_right key huPos.le
    _ = 8.4029e-12 * x := by rw [← hux]; ring


private theorem npe_coeff_norm (x : ℝ) (n : ℕ) :
    ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (LeanLab.HelfgottArcs.etaPlus ((n : ℝ) / x) : ℂ)‖ =
      (ArithmeticFunction.vonMangoldt n : ℝ) *
        |LeanLab.HelfgottArcs.etaPlus ((n : ℝ) / x)| := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]

/-- A nonprime prime power has its von Mangoldt square below half its log weight. -/
private theorem npe_mangoldt_sq (n : ℕ) (hnp : ¬ n.Prime) :
    (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 ≤
      (ArithmeticFunction.vonMangoldt n : ℝ) * Real.log n / 2 := by
  by_cases h0 : ArithmeticFunction.vonMangoldt n = 0
  · rw [h0]; ring_nf; positivity
  · obtain ⟨p, k, hp, hpk⟩ := (isPrimePow_iff_pow_succ n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h0)
    have hple : Nat.Prime p := Nat.prime_iff.mpr hp
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exfalso; apply hnp; rw [← hpk, h, pow_one]; exact hple
      · exact h
    have hL : ArithmeticFunction.vonMangoldt n = Real.log p := by
      rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime hple]
    have hlogn : Real.log n = ((k : ℝ) + 1) * Real.log p := by
      rw [← hpk, Nat.cast_pow, Real.log_pow]; push_cast; ring
    have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hple.one_lt)
    have hk2 : (2:ℝ) ≤ (k:ℝ) + 1 := by
      have : (1:ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    rw [hL, hlogn]
    nlinarith [hlogp, sq_nonneg (Real.log p)]

open Finset in
/-- The nonprime von Mangoldt mass is psi minus theta. -/
private theorem npe_mass_identity (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
        if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) =
      Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc (N : ℝ), Chebyshev.theta_eq_sum_Icc (N : ℝ)]
  simp only [Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero, sum_filter]
  have hpt : ∀ n : ℕ,
      (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) =
        (ArithmeticFunction.vonMangoldt n : ℝ) - (if n.Prime then Real.log n else 0) := by
    intro n
    by_cases hn : n.Prime
    · simp [hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
    · simp [hn]
  simp only [hpt, sum_sub_distrib]

open Finset in
/-- The nonprime von Mangoldt mass is at most 1.251 times the square root. -/
private theorem npe_mass_le (N : ℕ) (hN : (10:ℝ)^8 ≤ (N:ℝ)) :
    (∑ n ∈ Finset.range (N + 1),
        if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) ≤
      1.251 * Real.sqrt (N : ℝ) := by
  rw [npe_mass_identity]
  have h := LeanLab.Common.PsiTheta.psi_sub_theta_lt_125 hN
  have hs : (0:ℝ) ≤ Real.sqrt (N:ℝ) := Real.sqrt_nonneg _
  linarith

/-- The truncated log is at most the log of seven times the scale. -/
private theorem npe_log_le (x : ℝ) (hx : 1 ≤ x) {n : ℕ} (hn : n ≤ Nat.ceil (6*x)) :
    Real.log (n : ℝ) ≤ Real.log (7*x) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h]; norm_num
    exact (Real.log_pos (by linarith)).le
  · have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast h
    have h1 : (n:ℝ) ≤ (Nat.ceil (6*x) : ℝ) := by exact_mod_cast hn
    have h2 : (Nat.ceil (6*x) : ℝ) < 6*x + 1 := Nat.ceil_lt_add_one (by linarith)
    have : (n:ℝ) ≤ 7*x := by linarith
    exact Real.log_le_log hnpos this

/-- For arguments above two the cube times Gaussian is antitone. -/
private theorem npe_cube_exp_anti {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u^3 * Real.exp (-(u^2)) ≤ v^3 * Real.exp (-(v^2)) := by
  rcases eq_or_lt_of_le hvu with h | h
  · rw [← h]
  · have hv0 : (0:ℝ) < v := by linarith
    have hlog : Real.log (u/v) ≤ (u - v)/v := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hv0)
      rw [div_sub_one (ne_of_gt hv0)] at h1
      exact h1
    have h3 : 3 * Real.log (u/v) ≤ u^2 - v^2 := by
      have h2 : 3 * ((u - v)/v) ≤ u^2 - v^2 := by
        rw [show (3:ℝ) * ((u - v)/v) = 3*(u-v)/v by ring, div_le_iff₀ hv0]
        have hp1 : (0:ℝ) ≤ u - v := by linarith
        have hp2 : (0:ℝ) ≤ v*(u+v) - 3 := by nlinarith
        have hp3 : (0:ℝ) ≤ (u-v) * (v*(u+v) - 3) := mul_nonneg hp1 hp2
        nlinarith [hp3]
      nlinarith [hlog]
    have hexp : (u/v)^3 ≤ Real.exp (u^2 - v^2) := by
      have h4 := Real.exp_le_exp.mpr h3
      have h5 : Real.exp (3 * Real.log (u/v)) = (u/v)^3 := by
        rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
          Real.exp_log (div_pos (by linarith) hv0)]
      rwa [h5] at h4
    have hu3 : v^3 * (u/v)^3 = u^3 := by
      rw [div_pow]
      exact mul_div_cancel₀ _ (pow_ne_zero 3 (ne_of_gt hv0))
    have hfin : (u/v)^3 * Real.exp (-(u^2)) ≤ Real.exp (-(v^2)) := by
      have h6 : Real.exp (u^2 - v^2) * Real.exp (-(u^2)) = Real.exp (-(v^2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (u/v)^3 * Real.exp (-(u^2)) ≤ Real.exp (u^2 - v^2) * Real.exp (-(u^2)) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = Real.exp (-(v^2)) := h6
    calc u^3 * Real.exp (-(u^2)) = v^3 * ((u/v)^3 * Real.exp (-(u^2))) := by
          rw [← mul_assoc, hu3]
      _ ≤ v^3 * Real.exp (-(v^2)) := mul_le_mul_of_nonneg_left hfin (by positivity)

/-- The indices below six times the scale have the stated coefficient square budget. -/
private theorem npe_part1 (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∑ n ∈ Finset.range (Nat.ceil (6*x) + 1),
        (if ¬ n.Prime then
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0))
      ≤ 2 * Real.log (7*x) * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hlog7 : (0:ℝ) ≤ Real.log (7*x) := Real.log_nonneg (by linarith)
  have hM1e8 : (10:ℝ)^8 ≤ ((Nat.ceil (6*x) : ℕ) : ℝ) := by
    have h : (6*x : ℝ) ≤ (Nat.ceil (6*x) : ℝ) := Nat.le_ceil (6*x)
    nlinarith
  have hpt : ∀ n ∈ Finset.range (Nat.ceil (6*x) + 1),
      (if ¬ n.Prime then
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0) ≤
      (1.16631 * Real.log (7*x) / 2) *
        (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := by
    intro n hn
    have hnM : n ≤ Nat.ceil (6*x) := by
      have := Finset.mem_range.mp hn; omega
    by_cases hnp : n.Prime
    · simp [hnp]
    · rw [if_pos hnp, if_pos hnp]
      rw [npe_coeff_norm, mul_pow]
      have hη : |LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x)| ≤ 1.079955 :=
        EtaBound379.etaPlus_abs_le _
      have hη0 : (0:ℝ) ≤ |LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x)| := abs_nonneg _
      have hη2 : |LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x)|^2 ≤ 1.16631 := by
        nlinarith [hη, hη0]
      have hΛ : (0:ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
        ArithmeticFunction.vonMangoldt_nonneg
      have hsq : (ArithmeticFunction.vonMangoldt n : ℝ)^2 ≤
          (ArithmeticFunction.vonMangoldt n : ℝ) * Real.log (7*x) / 2 := by
        have h1 := npe_mangoldt_sq n hnp
        have h2 := npe_log_le x hx1 hnM
        nlinarith [hΛ, h1, h2]
      calc (ArithmeticFunction.vonMangoldt n : ℝ)^2 *
            |LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x)|^2
          ≤ ((ArithmeticFunction.vonMangoldt n : ℝ) * Real.log (7*x) / 2) * 1.16631 :=
            mul_le_mul hsq hη2 (by positivity) (by positivity)
        _ = 1.16631 * Real.log (7*x) / 2 * (ArithmeticFunction.vonMangoldt n : ℝ) := by ring
  have hmass := npe_mass_le (Nat.ceil (6*x)) hM1e8
  calc (∑ n ∈ Finset.range (Nat.ceil (6*x) + 1),
        (if ¬ n.Prime then
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0))
      ≤ ∑ n ∈ Finset.range (Nat.ceil (6*x) + 1),
          (1.16631 * Real.log (7*x) / 2) *
            (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) :=
        Finset.sum_le_sum hpt
    _ = (1.16631 * Real.log (7*x) / 2) *
          ∑ n ∈ Finset.range (Nat.ceil (6*x) + 1),
            (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ (1.16631 * Real.log (7*x) / 2) * (1.251 * Real.sqrt ((Nat.ceil (6*x):ℕ):ℝ)) := by
        apply mul_le_mul_of_nonneg_left hmass
        positivity
    _ ≤ 2 * Real.log (7*x) * Real.sqrt x := by
        have hMle : ((Nat.ceil (6*x) : ℕ) : ℝ) ≤ 7*x := by
          have h : (Nat.ceil (6*x) : ℝ) < 6*x + 1 := Nat.ceil_lt_add_one (by linarith)
          linarith
        have hsM : Real.sqrt ((Nat.ceil (6*x):ℕ):ℝ) ≤ Real.sqrt (7*x) := Real.sqrt_le_sqrt hMle
        have hsqrt7 : Real.sqrt 7 ≤ 2.7 := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        have hsx : Real.sqrt x * Real.sqrt 7 = Real.sqrt (7*x) := by
          rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 7)]; ring
        have hs0 : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
        have hL0 : (0:ℝ) ≤ Real.log (7*x) := hlog7
        have hsq7 : Real.sqrt (7*x) ≤ 2.7 * Real.sqrt x := by
          rw [← hsx]; nlinarith
        calc (1.16631 * Real.log (7*x) / 2) * (1.251 * Real.sqrt ((Nat.ceil (6*x):ℕ):ℝ))
            ≤ (1.16631 * Real.log (7*x) / 2) * (1.251 * (2.7 * Real.sqrt x)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left (hsM.trans hsq7) (by norm_num)
          _ ≤ 2 * Real.log (7*x) * Real.sqrt x := by
              nlinarith [hL0, hs0]

set_option maxHeartbeats 2000000 in
/-- The tail beyond six times the scale has a negligible coefficient square budget. -/
private theorem npe_tail (x : ℝ) (hx : 4.9e26 ≤ x) (N : ℕ) :
    (∑ n ∈ Finset.Ico (Nat.ceil (6*x) + 1) N,
        (if ¬ n.Prime then
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0))
      ≤ 0.0001 * Real.log x * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hlogx1 : (1:ℝ) ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he
  have hlogx0 : (0:ℝ) ≤ Real.log x := le_trans (by norm_num) hlogx1
  set K : ℕ := Nat.ceil (6*x) + 1 with hK
  have hKval : (K:ℝ) = (Nat.ceil (6*x) : ℝ) + 1 := by rw [hK]; push_cast; ring
  have hKgt : (6*x) < (K:ℝ) := by
    have h1 : (6*x : ℝ) ≤ (Nat.ceil (6*x) : ℝ) := Nat.le_ceil (6*x)
    linarith
  have hKle : (K:ℝ) ≤ 7*x := by
    have h1 : (Nat.ceil (6*x) : ℝ) < 6*x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hKn : (10:ℝ)^8 ≤ (K:ℝ) := by
    have h1 : (6*x : ℝ) ≤ (Nat.ceil (6*x) : ℝ) := Nat.le_ceil (6*x)
    linarith
  have ht2 : ∀ n : ℕ, K ≤ n → (2:ℝ) ≤ (n:ℝ)/x := by
    intro n hn
    have h1 : (K:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hx0]; linarith
  set C1 : ℝ := 32 * Real.exp (3/2) * (200/Real.pi) with hC1
  have hC1nn : (0:ℝ) ≤ C1 := by rw [hC1]; positivity
  have hC1le : C1 ≤ 11610 := by
    rw [hC1]
    have hhalf : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9, hsq]
    have he3 : Real.exp (3 / 2) ≤ 5.44 := by
      have hsplit : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      rw [hsplit]
      calc Real.exp 1 * Real.exp (1 / 2) ≤ 2.7182818286 * 2 := by
            exact mul_le_mul Real.exp_one_lt_d9.le hhalf.le (Real.exp_pos _).le (by norm_num)
        _ ≤ 5.44 := by norm_num
    rw [show 32 * Real.exp (3 / 2) * (200 / Real.pi) = 6400 * Real.exp (3 / 2) / Real.pi by ring]
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three, he3, Real.exp_pos (3 / 2)]
  have hC1sq : C1^2 ≤ 1.348e8 := by nlinarith [hC1nn, hC1le]
  set g : ℕ → ℝ := fun n =>
    Real.log x * C1^2 / 2 * (((n:ℝ)/x)^3 * Real.exp (-((n:ℝ)/x)^2)) with hg
  have hgnn : ∀ n, 0 ≤ g n := by
    intro n
    rw [hg]
    have := Real.exp_pos (-((n:ℝ)/x)^2)
    positivity
  have hganti : ∀ {m n : ℕ}, K ≤ m → m ≤ n → g n ≤ g m := by
    intro m n hm hmn
    have hm2 : (2:ℝ) ≤ (m:ℝ)/x := ht2 m hm
    have hle : (m:ℝ)/x ≤ (n:ℝ)/x := by
      apply div_le_div_of_nonneg_right _ hx0.le
      exact_mod_cast hmn
    have hkey := npe_cube_exp_anti hm2 hle
    rw [hg]
    exact mul_le_mul_of_nonneg_left hkey (by positivity)
  have hgdouble : ∀ m : ℕ, K ≤ m → g (2*m) ≤ g m / 4 := by
    intro m hm
    set t : ℝ := (m:ℝ)/x with ht
    have ht2m : (2:ℝ) ≤ t := by rw [ht]; exact ht2 m hm
    have h32 : 32 ≤ Real.exp (3*t^2) := by
      have h1 : 1 + t^2 ≤ Real.exp (t^2) := by linarith [Real.add_one_le_exp (t^2)]
      have h3 : Real.exp (3*t^2) = (Real.exp (t^2))^3 := by
        rw [show (3:ℝ)*t^2 = ((3:ℕ):ℝ)*t^2 by norm_num, Real.exp_nat_mul]
      rw [h3]
      have h5 : (5:ℝ) ≤ Real.exp (t^2) := by nlinarith [sq_nonneg t]
      have h125 : (125:ℝ) ≤ (Real.exp (t^2))^3 := by
        have h6 := pow_le_pow_left₀ (show (0:ℝ) ≤ 5 by norm_num) h5 3
        norm_num at h6 ⊢
        exact h6
      linarith
    have hstep : 8 * Real.exp (-((2*t)^2)) ≤ Real.exp (-(t^2)) / 4 := by
      have hE : (0:ℝ) < Real.exp (-((2*t)^2)) := Real.exp_pos _
      have h1 : Real.exp (-(t^2)) = Real.exp (3*t^2) * Real.exp (-((2*t)^2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      have hp : (0:ℝ) ≤ (Real.exp (3*t^2) - 32) * Real.exp (-((2*t)^2)) :=
        mul_nonneg (by linarith) hE.le
      nlinarith [hp]
    have hgm : g m = Real.log x * C1^2 / 2 * (t^3 * Real.exp (-(t^2))) := by
      rw [hg, ht]
    rw [hg]
    have hcast : (((2*m : ℕ)) : ℝ) = 2*(m:ℝ) := by push_cast; ring
    have ht2' : ((2*(m:ℝ))/x) = 2*t := by rw [ht]; ring
    calc Real.log x * C1^2/2 *
          (((((2*m:ℕ):ℝ)/x))^3 * Real.exp (-(((((2*m:ℕ):ℝ)/x)))^2))
        = Real.log x * C1^2/2 * (8 * (t^3 * Real.exp (-((2*t)^2)))) := by
            rw [hcast, ht2']; ring
      _ ≤ Real.log x * C1^2/2 * (t^3 * Real.exp (-(t^2)) / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have ht3 : (0:ℝ) ≤ t^3 := by positivity
            nlinarith [hstep, ht3]
      _ = (Real.log x * C1^2/2 * (t^3 * Real.exp (-(t^2)))) / 4 := by ring
      _ = g m / 4 := by rw [hgm]
  have hgiter : ∀ L : ℕ, g (K * 2^L) ≤ (1/4:ℝ)^L * g K := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
        have h1 : K * 2^(L+1) = 2 * (K * 2^L) := by ring
        have h2 : K ≤ K * 2^L := Nat.le_mul_of_pos_right K (pow_pos (by norm_num) L)
        rw [h1]
        calc g (2 * (K * 2^L)) ≤ g (K * 2^L) / 4 := hgdouble _ h2
          _ ≤ ((1/4:ℝ)^L * g K) / 4 := div_le_div_of_nonneg_right ih (by norm_num)
          _ = (1/4:ℝ)^(L+1) * g K := by ring
  have hgeom : ∀ L : ℕ, (∑ j ∈ Finset.range L, (1/2:ℝ)^j) ≤ 2 := by
    intro L
    have hmain : ∀ L : ℕ, (∑ j ∈ Finset.range L, (1/2:ℝ)^j) ≤ 2 - 2*(1/2:ℝ)^L := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
          rw [Finset.sum_range_succ]
          have h2 : 2*(1/2:ℝ)^(L+1) = (1/2:ℝ)^L := by rw [pow_succ]; ring
          have h3 : (0:ℝ) ≤ (1/2:ℝ)^L := pow_nonneg (by norm_num) L
          linarith
    have h4 : (0:ℝ) ≤ 2*(1/2:ℝ)^L := by positivity
    linarith [hmain L]
  have hnonneg : ∀ n : ℕ, (0:ℝ) ≤ (if ¬ n.Prime then
      ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0) := by
    intro n; split_ifs <;> positivity
  have hpt : ∀ n : ℕ, K ≤ n →
      (if ¬ n.Prime then
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0)
        ≤ g n * (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := by
    intro n hnK
    by_cases hnp : n.Prime
    · simp [hnp]
    · rw [if_pos hnp, if_pos hnp]
      rw [npe_coeff_norm, mul_pow]
      have ht0 : (0:ℝ) ≤ (n:ℝ)/x := by positivity
      have ht2n : (2:ℝ) ≤ (n:ℝ)/x := ht2 n hnK
      have hgn : (0:ℝ) ≤ (n:ℝ)/x := ht0
      have hΛ : (0:ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
        ArithmeticFunction.vonMangoldt_nonneg
      have hsq := npe_mangoldt_sq n hnp
      -- the log comparison
      have hlog : Real.log (n:ℝ) ≤ ((n:ℝ)/x) * Real.log x := by
        have hnpos : (0:ℝ) < (n:ℝ) := by
          have : (1:ℝ) ≤ (n:ℝ) := by
            have h1 : (K:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnK
            linarith
          linarith
        have hnge : x ≤ (n:ℝ) := by
          have h1 : (K:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnK
          linarith
        have ht1 : (1:ℝ) ≤ (n:ℝ)/x := le_trans (by norm_num) ht2n
        have ht0' : (0:ℝ) < (n:ℝ)/x := by linarith
        have hsplit : Real.log (n:ℝ) = Real.log x + Real.log ((n:ℝ)/x) := by
          nth_rewrite 1 [show (n:ℝ) = x * ((n:ℝ)/x) by field_simp]
          exact Real.log_mul (ne_of_gt hx0) (ne_of_gt ht0')
        have hlogt : Real.log ((n:ℝ)/x) ≤ (n:ℝ)/x - 1 := Real.log_le_sub_one_of_pos ht0'
        rw [hsplit]
        nlinarith [hlogt, hlogx1, ht1]
      -- the weight bound
      have hgauss := Task420.etaPlus_gaussian_bound ht0
      have hη0 : (0:ℝ) ≤ |LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x)| := abs_nonneg _
      have hX : (0:ℝ) ≤ C1 * ((n:ℝ)/x) * Real.exp (-(((n:ℝ)/x)^2)/2) := by positivity
      have hE2 : Real.exp (-(((n:ℝ)/x)^2)/2)^2 = Real.exp (-(((n:ℝ)/x)^2)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hηsq : |LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x)|^2
          ≤ C1^2 * ((n:ℝ)/x)^2 * Real.exp (-(((n:ℝ)/x)^2)) := by
        have h1 : |LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x)|^2
            ≤ (C1 * ((n:ℝ)/x) * Real.exp (-(((n:ℝ)/x)^2)/2))^2 := by
          nlinarith [hgauss, hη0, hX]
        rw [show (C1 * ((n:ℝ)/x) * Real.exp (-(((n:ℝ)/x)^2)/2))^2
            = C1^2 * ((n:ℝ)/x)^2 * Real.exp (-(((n:ℝ)/x)^2)) by
          rw [mul_pow, mul_pow, hE2]] at h1
        exact h1
      have hlogxnn : (0:ℝ) ≤ Real.log x := hlogx0
      calc (ArithmeticFunction.vonMangoldt n : ℝ)^2
              * |LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x)|^2
          ≤ ((ArithmeticFunction.vonMangoldt n : ℝ) * Real.log (n:ℝ) / 2)
              * (C1^2 * ((n:ℝ)/x)^2 * Real.exp (-(((n:ℝ)/x)^2))) :=
            mul_le_mul hsq hηsq (by positivity) (by positivity)
        _ ≤ ((ArithmeticFunction.vonMangoldt n : ℝ) * (((n:ℝ)/x) * Real.log x) / 2)
              * (C1^2 * ((n:ℝ)/x)^2 * Real.exp (-(((n:ℝ)/x)^2))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [hlog, hΛ, ht0, hlogxnn]
        _ = g n * (ArithmeticFunction.vonMangoldt n : ℝ) := by rw [hg]; ring
  have hband : ∀ L : ℕ, (∑ n ∈ Finset.Ico K (K * 2^L),
        (if ¬ n.Prime then
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0))
      ≤ 1.77 * (∑ j ∈ Finset.range L, (1/2:ℝ)^j) * Real.sqrt (K:ℝ) * g K := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
        have hpw : K * 2^(L+1) = 2 * (K * 2^L) := by ring
        have hM0 : K ≤ K * 2^L := Nat.le_mul_of_pos_right K (pow_pos (by norm_num) L)
        have hM1 : K * 2^L ≤ K * 2^(L+1) := by rw [hpw]; omega
        have hAB : Finset.Ico K (K * 2^(L+1))
            = Finset.Ico K (K * 2^L) ∪ Finset.Ico (K * 2^L) (K * 2^(L+1)) :=
          (Finset.Ico_union_Ico_eq_Ico hM0 hM1).symm
        have hnew : (∑ n ∈ Finset.Ico (K * 2^L) (K * 2^(L+1)),
            (if ¬ n.Prime then
              ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0))
            ≤ 1.77 * (1/2:ℝ)^L * Real.sqrt (K:ℝ) * g K := by
          have hstep1 : (∑ n ∈ Finset.Ico (K * 2^L) (K * 2^(L+1)),
              (if ¬ n.Prime then
                ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                  (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0))
              ≤ ∑ n ∈ Finset.Ico (K * 2^L) (K * 2^(L+1)),
                  g (K * 2^L) * (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro n hn
            have hmem := Finset.mem_Ico.mp hn
            have hnK : K ≤ n := le_trans hM0 hmem.1
            have h1 := hpt n hnK
            have h2 : g n ≤ g (K * 2^L) := hganti hM0 hmem.1
            have hX : (0:ℝ) ≤ (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) := by
              split_ifs <;> positivity
            exact h1.trans (mul_le_mul_of_nonneg_right h2 hX)
          have hstep2 : (∑ n ∈ Finset.Ico (K * 2^L) (K * 2^(L+1)),
                  g (K * 2^L) * (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℝ) else 0))
              ≤ g (K * 2^L) * (1.251 * Real.sqrt ((K * 2^(L+1) : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (hgnn _)
            have hsub : Finset.Ico (K * 2^L) (K * 2^(L+1)) ⊆ Finset.range (K * 2^(L+1) + 1) := by
              intro n hn
              rw [Finset.mem_Ico] at hn
              rw [Finset.mem_range]
              omega
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun i : ℕ => (if ¬ i.Prime then (ArithmeticFunction.vonMangoldt i : ℝ) else 0))
              hsub (fun i _ _ => by split_ifs <;> positivity)
            have h2 : (10:ℝ)^8 ≤ ((K * 2^(L+1) : ℕ) : ℝ) := by
              have h3 : (K:ℝ) ≤ ((K * 2^(L+1) : ℕ) : ℝ) := by
                push_cast
                have : (K:ℝ) * 1 ≤ (K:ℝ) * 2^(L+1) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact one_le_pow₀ (by norm_num)
                simpa using this
              linarith
            exact h1.trans (npe_mass_le (K * 2^(L+1)) h2)
          have hstep3 : g (K * 2^L) * (1.251 * Real.sqrt ((K * 2^(L+1) : ℕ) : ℝ))
              ≤ 1.77 * (1/2:ℝ)^L * Real.sqrt (K:ℝ) * g K := by
            have hit := hgiter L
            have hgnnK : (0:ℝ) ≤ g K := hgnn K
            have hsqrt : Real.sqrt ((K * 2^(L+1) : ℕ) : ℝ) ≤ Real.sqrt 2 * 2^L * Real.sqrt (K:ℝ) := by
              have hc : ((K * 2^(L+1) : ℕ) : ℝ) = 2 * (2:ℝ)^L * (K:ℝ) := by push_cast; ring
              rw [hc]
              have hsm : Real.sqrt (2 * (2:ℝ)^L * (K:ℝ))
                  = Real.sqrt (2 * (2:ℝ)^L) * Real.sqrt (K:ℝ) :=
                Real.sqrt_mul (by positivity) (K:ℝ)
              rw [hsm]
              have hle : Real.sqrt (2 * (2:ℝ)^L) ≤ Real.sqrt 2 * 2^L := by
                have hp : (2:ℝ) * 2^L ≤ (Real.sqrt 2 * 2^L)^2 := by
                  rw [mul_pow, Real.sq_sqrt (by norm_num)]
                  have h4 : (1:ℝ) ≤ (2:ℝ)^L := one_le_pow₀ (by norm_num)
                  nlinarith
                calc Real.sqrt (2 * (2:ℝ)^L) ≤ Real.sqrt ((Real.sqrt 2 * 2^L)^2) :=
                      Real.sqrt_le_sqrt hp
                  _ = Real.sqrt 2 * 2^L := Real.sqrt_sq (by positivity)
              have hs0 : (0:ℝ) ≤ Real.sqrt (K:ℝ) := Real.sqrt_nonneg _
              exact mul_le_mul_of_nonneg_right hle hs0
            have hs0 : (0:ℝ) ≤ Real.sqrt (K:ℝ) := Real.sqrt_nonneg _
            have hs2 : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
            have h4 : (0:ℝ) ≤ (1/4:ℝ)^L := by positivity
            have h5 : (0:ℝ) ≤ (2:ℝ)^L := by positivity
            have h3 : (1/4:ℝ)^L * (2:ℝ)^L = (1/2:ℝ)^L := by
              rw [← mul_pow]; norm_num
            have h6 : Real.sqrt 2 ≤ 1.4143 := by
              rw [Real.sqrt_le_iff]; constructor <;> norm_num
            have h7 : 1.251 * Real.sqrt 2 ≤ 1.77 := by nlinarith [h6]
            have hp1 : (0:ℝ) ≤ (1/2:ℝ)^L := by positivity
            calc g (K * 2^L) * (1.251 * Real.sqrt ((K * 2^(L+1) : ℕ) : ℝ))
                ≤ ((1/4:ℝ)^L * g K) * (1.251 * (Real.sqrt 2 * 2^L * Real.sqrt (K:ℝ))) := by
                  apply mul_le_mul hit _ (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
              _ = 1.251 * Real.sqrt 2 * ((1/4:ℝ)^L * 2^L) * Real.sqrt (K:ℝ) * g K := by ring
              _ = 1.251 * Real.sqrt 2 * (1/2:ℝ)^L * Real.sqrt (K:ℝ) * g K := by rw [h3]
              _ ≤ 1.77 * (1/2:ℝ)^L * Real.sqrt (K:ℝ) * g K := by
                  have hs0' : (0:ℝ) ≤ Real.sqrt (K:ℝ) := hs0
                  have hgnnK' : (0:ℝ) ≤ g K := hgnnK
                  apply mul_le_mul_of_nonneg_right _ hgnnK'
                  apply mul_le_mul_of_nonneg_right _ hs0'
                  exact mul_le_mul_of_nonneg_right h7 hp1
          exact hstep1.trans (hstep2.trans hstep3)
        rw [hAB, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive K (K * 2^L) (K * 2^(L+1)))]
        rw [Finset.sum_range_succ]
        nlinarith [ih, hnew]
  have hrN : (∑ n ∈ Finset.Ico K N,
        (if ¬ n.Prime then
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0))
      ≤ 1.77 * 2 * Real.sqrt (K:ℝ) * g K := by
    have hsub : Finset.Ico K N ⊆ Finset.Ico K (K * 2^N) := by
      intro n hn
      rw [Finset.mem_Ico] at hn ⊢
      refine ⟨hn.1, ?_⟩
      have h1 : N < 2^N := Nat.lt_two_pow_self
      have h2 : 2^N ≤ K * 2^N := Nat.le_mul_of_pos_left (2^N) (by omega)
      omega
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnonneg i)
    have hb := hband N
    have hg2 : (∑ j ∈ Finset.range N, (1/2:ℝ)^j) ≤ 2 := hgeom N
    have hs0 : (0:ℝ) ≤ Real.sqrt (K:ℝ) := Real.sqrt_nonneg _
    have hgnnK := hgnn K
    calc _ ≤ 1.77 * (∑ j ∈ Finset.range N, (1/2:ℝ)^j) * Real.sqrt (K:ℝ) * g K :=
          hmono.trans hb
      _ ≤ 1.77 * 2 * Real.sqrt (K:ℝ) * g K := by
          have hc : (0:ℝ) ≤ 1.77 * Real.sqrt (K:ℝ) * g K :=
            mul_nonneg (mul_nonneg (by norm_num) hs0) hgnnK
          calc 1.77 * (∑ j ∈ Finset.range N, (1/2:ℝ)^j) * Real.sqrt (K:ℝ) * g K
              = (1.77 * Real.sqrt (K:ℝ) * g K) * (∑ j ∈ Finset.range N, (1/2:ℝ)^j) := by ring
            _ ≤ (1.77 * Real.sqrt (K:ℝ) * g K) * 2 := mul_le_mul_of_nonneg_left hg2 hc
            _ = 1.77 * 2 * Real.sqrt (K:ℝ) * g K := by ring
  have hsqK : Real.sqrt (K:ℝ) ≤ 2.7 * Real.sqrt x := by
    have h1 : Real.sqrt (K:ℝ) ≤ Real.sqrt (7*x) := Real.sqrt_le_sqrt hKle
    have h2 : Real.sqrt (7*x) = Real.sqrt 7 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 7)]
    have h3 : Real.sqrt 7 ≤ 2.7 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    rw [h2] at h1
    nlinarith [Real.sqrt_nonneg x]
  have hgK : g K ≤ Real.log x * C1^2 / 2 * (216 * Real.exp (-36)) := by
    rw [hg]
    have h6 : (6:ℝ) ≤ (K:ℝ)/x := by rw [le_div_iff₀ hx0]; linarith
    have hcube := npe_cube_exp_anti (v := 6) (u := (K:ℝ)/x) (by norm_num) h6
    have hc : (6:ℝ)^3 * Real.exp (-((6:ℝ)^2)) = 216 * Real.exp (-36) := by norm_num
    rw [hc] at hcube
    exact mul_le_mul_of_nonneg_left hcube (by positivity)
  have he36 : Real.exp (-36) ≤ 3e-16 := by
    have h1 : Real.exp (36:ℝ) = (Real.exp 1)^36 := by
      rw [show (36:ℝ) = ((36:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h2 : (4.0e15:ℝ) ≤ Real.exp 36 := by
      rw [h1]
      have h3 : (4.0e15:ℝ) ≤ (2.7182818283:ℝ)^36 := by norm_num
      have h4 : (2.7182818283:ℝ)^36 ≤ (Real.exp 1)^36 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 36
      linarith
    have h5 : Real.exp (-36) = 1 / Real.exp 36 := by
      rw [eq_div_iff (ne_of_gt (Real.exp_pos 36)), ← Real.exp_add]
      norm_num
    rw [h5, div_le_iff₀ (Real.exp_pos 36)]
    nlinarith [h2]
  have hcomb : Real.log x * C1^2 / 2 * (216 * Real.exp (-36))
      ≤ Real.log x * 1.348e8 / 2 * (216 * 3e-16) := by
    have h1 : Real.log x * C1^2 / 2 ≤ Real.log x * 1.348e8 / 2 := by nlinarith [hC1sq, hlogx0]
    have h2 : (0:ℝ) ≤ Real.log x * 1.348e8 / 2 := by positivity
    have h3 : 216 * Real.exp (-36) ≤ 216 * 3e-16 := by nlinarith [he36]
    exact mul_le_mul h1 h3 (by positivity) h2
  have hsq0 : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  calc (∑ n ∈ Finset.Ico (Nat.ceil (6*x) + 1) N,
        (if ¬ n.Prime then
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0))
      = (∑ n ∈ Finset.Ico K N,
        (if ¬ n.Prime then
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0)) := by rw [hK]
    _ ≤ 1.77 * 2 * Real.sqrt (K:ℝ) * g K := hrN
    _ ≤ 3.6 * (2.7 * Real.sqrt x) *
          (Real.log x * 1.348e8 / 2 * (216 * 3e-16)) := by
        have hg' : g K ≤ Real.log x * 1.348e8 / 2 * (216 * 3e-16) := hgK.trans hcomb
        have h1 : 1.77 * 2 * Real.sqrt (K:ℝ) ≤ 3.6 * (2.7 * Real.sqrt x) := by
          nlinarith [hsqK, hsq0]
        exact mul_le_mul h1 hg' (hgnn K) (by positivity)
    _ ≤ 0.0001 * Real.log x * Real.sqrt x := by
        have hp : (0:ℝ) ≤ Real.log x * Real.sqrt x := mul_nonneg hlogx0 hsq0
        nlinarith [hp]

set_option maxHeartbeats 2000000 in
/-- LEAF. The nonprime indices have the stated coefficient square budget.
Helfgott v2 page 51 nonprime power estimate and book page 267 bounds for
C eta plus zero and one, combined on page 268 equation 14.28.
This excludes all prime indices and has no small prime contribution. -/
private theorem nonprime_coeff_square_upper (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∑' n : ℕ, if ¬n.Prime then
      ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)‖ ^ 2 else 0) ≤
      (2.33744 * (2 + Real.log x) + 0.44937) * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hlogx1 : (1:ℝ) ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he
  have hlogx0 : (0:ℝ) ≤ Real.log x := le_trans (by norm_num) hlogx1
  have hs0 : (0:ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlog7 : Real.log (7*x) ≤ Real.log x + 2 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hx0)]
    have he2 : (7:ℝ) ≤ Real.exp 2 := by
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
      rw [h1]
      nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
    have h2 : Real.log 7 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 7)).mpr he2
    linarith
  have hfin : 2 * Real.log (7*x) * Real.sqrt x + 0.0001 * Real.log x * Real.sqrt x
      ≤ (2.33744 * (2 + Real.log x) + 0.44937) * Real.sqrt x := by
    have h1 : 2 * Real.log (7*x) * Real.sqrt x ≤ 2 * (Real.log x + 2) * Real.sqrt x := by
      apply mul_le_mul_of_nonneg_right _ hs0
      linarith
    have hp : (0:ℝ) ≤ Real.log x * Real.sqrt x := mul_nonneg hlogx0 hs0
    nlinarith [h1, hp, hlogx0, hs0]
  have hkey : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      (if ¬ n.Prime then
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0)) ≤
      (2.33744 * (2 + Real.log x) + 0.44937) * Real.sqrt x := by
    intro N
    by_cases hNK : N ≤ Nat.ceil (6*x) + 1
    · have hsub : Finset.range N ⊆ Finset.range (Nat.ceil (6*x) + 1) :=
        Finset.range_subset_range.mpr hNK
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun n : ℕ => (if ¬ n.Prime then
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0))
        hsub (fun i _ _ => by split_ifs <;> positivity)
      have h2 := npe_part1 x hx
      have h3 : (0:ℝ) ≤ 0.0001 * Real.log x * Real.sqrt x := by positivity
      linarith [h1, h2, hfin, h3]
    · push_neg at hNK
      have h1 := npe_part1 x hx
      have h2 := npe_tail x hx N
      rw [← Finset.sum_range_add_sum_Ico (fun n : ℕ => (if ¬ n.Prime then
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus ((n:ℝ)/x) : ℂ)‖ ^ 2 else 0)) hNK.le]
      linarith [h1, h2, hfin]
  refine Real.tsum_le_of_sum_range_le ?_ ?_
  · intro n
    split_ifs <;> positivity
  · exact hkey


/-- LEAF. The indices at most sqrt x have the small coefficient square budget.
Helfgott v2 page 51 small index estimate, with the corrected coefficient
0.60581 from book page 268 before equation 14.28.
This contains no index above sqrt x and no eta star factor. -/
private theorem small_index_coeff_square_upper (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∑' n : ℕ, if (n : ℝ) ≤ Real.sqrt x then
      ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)‖ ^ 2 else 0) ≤
      0.60581 * Real.sqrt x * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  set S : ℝ := Real.sqrt x with hS
  have hS0 : 0 ≤ S := by rw [hS]; exact Real.sqrt_nonneg x
  have hS1 : 1 ≤ S := by
    rw [hS, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hx1
  have hSsq : S ^ 2 = x := by rw [hS]; exact Real.sq_sqrt hx0.le
  have hSe : (1e13 : ℝ) ≤ S := by
    rw [hS]
    have h2 : (1e13 : ℝ) ^ 2 ≤ x := by norm_num; linarith
    calc (1e13 : ℝ) = Real.sqrt ((1e13 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h2
  -- the smooth weight has a linear majorant with constant below 11610
  have hC : 32 * Real.exp (3 / 2) * (200 / Real.pi) ≤ 11610 := by
    have hhalf : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9, hsq]
    have he3 : Real.exp (3 / 2) ≤ 5.44 := by
      have hsplit : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      rw [hsplit]
      calc Real.exp 1 * Real.exp (1 / 2) ≤ 2.7182818286 * 2 := by
            exact mul_le_mul Real.exp_one_lt_d9.le hhalf.le (Real.exp_pos _).le (by norm_num)
        _ ≤ 5.44 := by norm_num
    rw [show 32 * Real.exp (3 / 2) * (200 / Real.pi) = 6400 * Real.exp (3 / 2) / Real.pi
      by ring]
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three, he3, Real.exp_pos (3 / 2)]
  have hC16 : 16 * (11610 : ℝ) ^ 2 ≤ 0.60581 * S := by
    have h2 : (16 : ℝ) * 11610 ^ 2 ≤ 2.2e9 := by norm_num
    nlinarith [hSe]
  have h8C : 8 * (11610 : ℝ) ^ 2 * Real.log x ≤ 0.60581 * x := by
    have hLx : Real.log x ≤ 2 * S := by
      have hlogS : Real.log S ≤ S - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hsplit : Real.log x = 2 * Real.log S := by
        rw [hS, Real.log_sqrt hx0.le]; ring
      rw [hsplit]; linarith
    have hstep : 8 * (11610 : ℝ) ^ 2 * Real.log x ≤ 8 * (11610 : ℝ) ^ 2 * (2 * S) :=
      mul_le_mul_of_nonneg_left hLx (by norm_num)
    have hfin : 16 * (11610 : ℝ) ^ 2 * S ≤ 0.60581 * x := by
      have hmono := mul_le_mul_of_nonneg_right hC16 hS0
      calc 16 * (11610 : ℝ) ^ 2 * S ≤ (0.60581 * S) * S := hmono
        _ = 0.60581 * S ^ 2 := by ring
        _ = 0.60581 * x := by rw [hSsq]
    nlinarith [hstep, hfin]
  -- pointwise coefficient bound
  have hterm : ∀ n : ℕ, (if (n : ℝ) ≤ S then
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)‖ ^ 2 else 0) ≤
      (if (n : ℝ) ≤ S then (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 * ((n : ℝ) ^ 2 / x ^ 2)
        else 0) := by
    intro n
    by_cases hn : (n : ℝ) ≤ S
    · rw [if_pos hn, if_pos hn]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have ht : (0 : ℝ) ≤ (n : ℝ) / x := by positivity
      have hplus : |LeanLab.HelfgottArcs.etaPlus ((n : ℝ) / x)| ≤ 11610 * ((n : ℝ) / x) := by
        refine (Task420.etaPlus_gaussian_bound ht).trans ?_
        have hexp : Real.exp (-((n : ℝ) / x) ^ 2 / 2) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((n : ℝ) / x)])
        calc (32 * Real.exp (3 / 2) * (200 / Real.pi)) * ((n : ℝ) / x) *
              Real.exp (-((n : ℝ) / x) ^ 2 / 2)
            ≤ 11610 * ((n : ℝ) / x) * 1 := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right hC ht) hexp (Real.exp_pos _).le
                (by positivity)
          _ = 11610 * ((n : ℝ) / x) := by ring
      have hlogn : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log x := by
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0; simpa using Real.log_nonneg hx1
        · have hp : (0 : ℝ) < n := by exact_mod_cast hpos
          have hle : (n : ℝ) ≤ x := hn.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx1))
          exact Real.log_le_log hp hle
      have hnorm : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus ((n : ℝ) / x) : ℂ)‖ ≤
          11610 * Real.log x * ((n : ℝ) / x) := by
        have h1 : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n : ℝ) / x) : ℂ)‖ =
            (ArithmeticFunction.vonMangoldt n : ℝ) *
              |LeanLab.HelfgottArcs.etaPlus ((n : ℝ) / x)| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
        rw [h1]
        calc (ArithmeticFunction.vonMangoldt n : ℝ) *
              |LeanLab.HelfgottArcs.etaPlus ((n : ℝ) / x)|
            ≤ Real.log x * (11610 * ((n : ℝ) / x)) :=
              mul_le_mul hlogn hplus (abs_nonneg _) hlx.le
          _ = 11610 * Real.log x * ((n : ℝ) / x) := by ring
      calc ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus ((n : ℝ) / x) : ℂ)‖ ^ 2
          ≤ (11610 * Real.log x * ((n : ℝ) / x)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 * ((n : ℝ) ^ 2 / x ^ 2) := by ring
    · rw [if_neg hn, if_neg hn]
  -- the summands vanish above sqrt x
  set N : ℕ := Nat.floor S + 1 with hN
  have hzero : ∀ n ∉ Finset.range N,
      (if (n : ℝ) ≤ S then
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)‖ ^ 2 else 0) = 0 := by
    intro n hn
    have hNn : N ≤ n := by
      simpa [Finset.mem_range, not_lt] using hn
    have hSN : ¬ (n : ℝ) ≤ S := by
      have h1 : S < (N : ℝ) := by
        rw [hN]; push_cast; exact Nat.lt_floor_add_one S
      have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
      intro hc; linarith
    simp [hSN]
  rw [tsum_eq_sum hzero]
  have hterm' : (Finset.range N).sum (fun n : ℕ => (if (n : ℝ) ≤ S then
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)‖ ^ 2 else 0)) ≤
      (Finset.range N).sum (fun n : ℕ =>
        (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 * ((n : ℝ) ^ 2 / x ^ 2)) := by
    apply Finset.sum_le_sum
    intro n _
    by_cases h : (n : ℝ) ≤ S
    · simpa [h] using hterm n
    · rw [if_neg h]; positivity
  refine hterm'.trans ?_
  have hfac : (Finset.range N).sum (fun n : ℕ =>
        (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 * ((n : ℝ) ^ 2 / x ^ 2)) =
      (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 / x ^ 2 *
        (Finset.range N).sum (fun n : ℕ => ((n : ℝ) ^ 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hfac]
  have hsum2 : (Finset.range N).sum (fun n : ℕ => ((n : ℝ) ^ 2)) ≤ (N : ℝ) ^ 3 := by
    have h1 : ∀ n ∈ Finset.range N, ((n : ℝ) ^ 2) ≤ (N : ℝ) ^ 2 := by
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hnN.le) 2
    calc (Finset.range N).sum (fun n : ℕ => ((n : ℝ) ^ 2))
        ≤ (Finset.range N).sum (fun _n : ℕ => ((N : ℝ) ^ 2)) := Finset.sum_le_sum h1
      _ = (N : ℝ) * (N : ℝ) ^ 2 := by simp
      _ = (N : ℝ) ^ 3 := by ring
  have hNle : (N : ℝ) ≤ 2 * S := by
    have h1 : ((Nat.floor S : ℕ) : ℝ) ≤ S := Nat.floor_le hS0
    have h2 : (N : ℝ) = ((Nat.floor S : ℕ) : ℝ) + 1 := by rw [hN]; push_cast; ring
    linarith
  have hN3 : (N : ℝ) ^ 3 ≤ 8 * S ^ 3 := by
    calc (N : ℝ) ^ 3 ≤ (2 * S) ^ 3 := pow_le_pow_left₀ (by positivity) hNle 3
      _ = 8 * S ^ 3 := by ring
  have hS3 : S ^ 3 = S * x := by
    calc S ^ 3 = S ^ 2 * S := by ring
      _ = x * S := by rw [hSsq]
      _ = S * x := by ring
  have hCnn : (0 : ℝ) ≤ (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 / x ^ 2 := by positivity
  have hfinal : (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 / x ^ 2 * (8 * S ^ 3) ≤
      0.60581 * S * Real.log x := by
    rw [hS3, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < x ^ 2)]
    calc (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 * (8 * (S * x))
        = (8 * (11610 : ℝ) ^ 2 * Real.log x) * (Real.log x * S * x) := by ring
      _ ≤ (0.60581 * x) * (Real.log x * S * x) :=
          mul_le_mul_of_nonneg_right h8C (by positivity)
      _ = 0.60581 * S * Real.log x * x ^ 2 := by ring
  calc (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 / x ^ 2 *
        (Finset.range N).sum (fun n : ℕ => ((n : ℝ) ^ 2))
      ≤ (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 / x ^ 2 * (N : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hsum2 hCnn
    _ ≤ (11610 : ℝ) ^ 2 * (Real.log x) ^ 2 / x ^ 2 * (8 * S ^ 3) :=
        mul_le_mul_of_nonneg_left hN3 hCnn
    _ ≤ 0.60581 * S * Real.log x := hfinal


/-- The squared coefficient, with the large prime part removed, is the norm square
of the complex coefficient. -/
private theorem p2_rem_sq (x : ℝ) (n : ℕ) :
    (if n.Prime ∧ Real.sqrt x < (n : ℝ) then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 *
          LeanLab.HelfgottArcs.etaPlus (n / x) ^ 2) =
      ‖(if n.Prime ∧ Real.sqrt x < (n : ℝ) then (0 : ℂ) else
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ))‖ ^ 2 := by
  split_ifs with h
  · simp
  · have h1 : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
    have h2 : ‖(LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)‖ =
        |LeanLab.HelfgottArcs.etaPlus (n / x)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, h1, h2, mul_pow, sq_abs]

/-- The removed coefficients have the E budget 8.4031e-12 x.
Helfgott book 1501.05438 page 268 equation 14.28. (Transplanted from
Ternary/Decomp580c.remainderCoeff_square_upper; private here.) -/
private theorem p2_rem_coeff_square_upper (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∑' n : ℕ, ‖(if n.Prime ∧ Real.sqrt x < (n : ℝ) then (0 : ℂ) else
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ))‖ ^ 2) ≤
      8.4031e-12 * x := by
  have hx0 : 0 < x := by linarith
  let c : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
    (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ)
  have hc : Summable fun n => ‖c n‖ := Task420.etaPlus_coefficients_summable hx0
  have hdiag : Function.Injective (fun n : ℕ => (n, n)) := by
    intro m n h
    exact (Prod.mk.inj h).1
  have hcsq : Summable fun n => ‖c n‖ ^ 2 := by
    simpa only [Function.comp_def, norm_mul, ← pow_two] using
      (hc.mul_norm hc).comp_injective hdiag
  have hnp : Summable fun n => if ¬n.Prime then ‖c n‖ ^ 2 else 0 := by
    apply Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) _ hcsq
    intro n
    split_ifs <;> simp <;> positivity
  have hsmall : Summable fun n : ℕ => if (n : ℝ) ≤ Real.sqrt x then ‖c n‖ ^ 2 else 0 := by
    apply Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) _ hcsq
    intro n
    split_ifs <;> simp <;> positivity
  have hrem : Summable fun n : ℕ => ‖(if n.Prime ∧ Real.sqrt x < (n : ℝ) then (0 : ℂ) else c n)‖ ^ 2 := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hcsq
    intro n
    split_ifs <;> simp [c] <;> positivity
  have hpoint (n : ℕ) : ‖(if n.Prime ∧ Real.sqrt x < (n : ℝ) then (0 : ℂ) else c n)‖ ^ 2 ≤
      (if ¬n.Prime then ‖c n‖ ^ 2 else 0) +
        (if (n : ℝ) ≤ Real.sqrt x then ‖c n‖ ^ 2 else 0) := by
    by_cases hp : n.Prime
    · by_cases hs : (n : ℝ) ≤ Real.sqrt x
      · simp [hp, hs, not_lt.mpr hs]
      · simp [hp, hs, lt_of_not_ge hs]
    · by_cases hs : (n : ℝ) ≤ Real.sqrt x
      · simp [c, hp, hs]
        positivity
      · simp [c, hp, hs]
  have hsum := hrem.tsum_le_tsum hpoint (hnp.add hsmall)
  rw [hnp.tsum_add hsmall] at hsum
  have harith := add_le_add (nonprime_coeff_square_upper x hx)
    (small_index_coeff_square_upper x hx)
  calc
    _ ≤ (∑' n : ℕ, if ¬n.Prime then ‖c n‖ ^ 2 else 0) +
        (∑' n : ℕ, if (n : ℝ) ≤ Real.sqrt x then ‖c n‖ ^ 2 else 0) := hsum
    _ ≤ (2.33744 * (2 + Real.log x) + 0.44937) * Real.sqrt x +
        0.60581 * Real.sqrt x * Real.log x := harith
    _ = (2.94325 * Real.log x + 5.12425) * Real.sqrt x := by ring
    _ ≤ (2.94325 * Real.log x + 5.12426) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x)
    _ ≤ 8.4029e-12 * x := p2_book_E_bound hx
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hx0.le


/-- LEAF: Helfgott 1312.7748v2 page 51, the bounds from RS62 Theorems 12 and 13
giving the quantity E of 6.10, followed by page 63 equation 7.26 with x at least
4.9e26: the sum of Lambda of n squared times eta plus of n over x squared over n
non-prime or n at most root x is at most 8.4031e-12 x, MEDIUM. -/
theorem helfgott_E_bound (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∑' n : ℕ, (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 *
          LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) ^ 2)) ≤
      8.4031e-12 * LeanLab.Helfgott2013.xOf N := by
  have hxb := LeanLab.Helfgott2013.x_bounds (by convert hN using 1 <;> norm_num)
  have hx : 4.9e26 ≤ LeanLab.Helfgott2013.xOf N := hxb.1
  have hx0 : 0 < LeanLab.Helfgott2013.xOf N := by linarith
  have hmain := p2_rem_coeff_square_upper (LeanLab.Helfgott2013.xOf N) hx
  calc (∑' n : ℕ, (if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < n then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 *
          LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) ^ 2))
      = (∑' n : ℕ, ‖(if n.Prime ∧ Real.sqrt (LeanLab.Helfgott2013.xOf N) < (n : ℝ) then
          (0 : ℂ) else ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (LeanLab.HelfgottArcs.etaPlus (n / LeanLab.Helfgott2013.xOf N) : ℂ))‖ ^ 2) := by
        apply tsum_congr
        intro n
        exact p2_rem_sq _ n
    _ ≤ 8.4031e-12 * LeanLab.Helfgott2013.xOf N := hmain

/-- LEAF: Helfgott 1312.7748v2 page 63, the display before 7.27, from 7.16 and 7.20:
S eta star at zero is at most root pi over 2 plus 1.9075e-8, times x over kappa, MEDIUM.
CONDITIONAL ON Feed1122Decomp580b.psi_explicit_bklnw. -/
theorem helfgott_Sstar_zero_upper (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
          (49 * (n / LeanLab.Helfgott2013.xOf N))) ≤
      (Real.sqrt (Real.pi / 2) + 1.9075e-8) * LeanLab.Helfgott2013.xOf N /
        LeanLab.Helfgott2013.κ := by
  exact helfgott_Sstar_zero_upper_of_psi N hN Feed1122Decomp580b.psi_explicit_bklnw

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
  let x := LeanLab.Helfgott2013.xOf N
  have hx : 4.9e26 ≤ x :=
    (LeanLab.Helfgott2013.x_bounds (by convert hN using 1 <;> norm_num)).1
  have h := Task573.prime_moment_upper x hx
  have hbound (q : ℕ) : (q : ℝ) ≤ (Nat.gcd q 2 : ℝ) * 150000 ↔ q ≤ Nat.gcd q 2 * 150000 := by
    norm_cast
  have harcs : Task580.majorArcs x 8 150000 = helfgottMajorArcs x := by
    ext α
    simp only [Task580.majorArcs, helfgottMajorArcs, Set.mem_iUnion, hbound]
  have hdom : Task573.minorDomain x = Set.Ioc (0 : ℝ) 1 \ helfgottMajorArcs x := by
    rw [show Task573.minorDomain x = Task580.minorDomain x from rfl,
      Task580.minorDomain_eq_majorArcs_complement, harcs]
  rw [hdom] at h
  have hseries : Task573.primeSeries x = fun α => ∑' n : ℕ,
      (if n.Prime ∧ Real.sqrt x < (n : ℝ) then
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * LeanLab.HelfgottArcs.e (α * n) *
          (LeanLab.HelfgottArcs.etaPlus (n / x) : ℂ) else 0) := by
    funext α
    unfold Task573.primeSeries Task420.charSeries
    apply tsum_congr
    intro n
    by_cases hn : n.Prime ∧ Real.sqrt x < (n : ℝ)
    · simp only [hn, and_self, ite_true]
      have he : LeanLab.Ternary.MMS.e ((n : ℝ) * α) = LeanLab.HelfgottArcs.e (α * n) := by
        unfold LeanLab.Ternary.MMS.e LeanLab.HelfgottArcs.e
        congr 1
        push_cast
        ring
      rw [he]
      ring_nf
    · simp [hn]
  have hstar : Task573.starNorm x = fun α =>
      ‖LeanLab.HelfgottArcs.S
        (fun t => LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
          LeanLab.HelfgottArcs.etaT2 (49 * t)) α x‖ := rfl
  rw [hseries, hstar] at h
  have hrhs : (Real.sqrt (Real.pi / 2) * (0.77962 + 3.5776e-4)) *
        (x ^ 2 / LeanLab.Helfgott2013.κ) =
      Real.sqrt (Real.pi / 2) * x *
        (0.77962 * x + 3.5776e-4 * x) / LeanLab.Helfgott2013.κ := by
    have hk : LeanLab.Helfgott2013.κ ≠ 0 := by
      unfold LeanLab.Helfgott2013.κ
      norm_num
    field_simp [hk]
  rw [hrhs] at h
  exact h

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
