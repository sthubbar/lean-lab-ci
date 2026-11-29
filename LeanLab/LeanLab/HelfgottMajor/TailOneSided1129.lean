import LeanLab.HelfgottMajor.Prep1121TailRepair
import LeanLab.HelfgottMajor.Decomp511a

/-!
burst fable-20261129, session S3, step tailonesided. P0014, Helfgott, Major arcs for Goldbach's
problem, arXiv 1305.2897v4, Lemma 4.5, pages 40 to 42, with Theorem 3.1, pages 9 and 10,
display 3.3, and the one sided zero count of page 38, display 4.26.

`Prep1121TailRepair.tail_mass_bound_repaired` bounds the tail Mellin mass for every primitive χ
with constants 2 · 4.226 and 4 · 4.226, because it uses Corollary 3.2 at every zero of both
half lines. `Prep1121TailReal.tail_mass_bound_repaired_real` halves both constants for real χ
by the pairing of display 4.33. Here the halved constants are reached for EVERY primitive χ and
nonzero shift, with no pairing: of the two half lines Im ρ > T and Im ρ < -T, the one with
sgn Im ρ = sgn δ carries only the bound of display 3.3, rate π/4, which the scalar chain of
pages 27 and 28 puts below 1.3e-11 times exp(-0.1598 |τ|). The other half line carries the
envelope of Corollary 3.2 and the one sided count N(T, χ), which is exactly the cited count.

Status. Every lemma in this file is PROVED, with no open step. `tail_mass_bound_one_sided` is
CONDITIONAL ON its hypotheses hB, hcor and hsame, in the same sense as the repaired theorems are
conditional on hB and hcor. hsame is exactly the statement of `Decomp511a.same_sign_contour` at
the fixed shift, and `tail_mass_bound_one_sided_of_book` discharges it with that lemma, so it
has exactly the hypotheses of the repaired theorem plus a nonzero shift. At zero shift there is
no same sign half line.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.TailOneSided1129
open Real MeasureTheory Filter Topology LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.Prep1121TailRepair
open scoped ComplexConjugate

/-- PROVED. P0014 page 10, display 3.3, with pages 27 and 28, displays 3.71 to 3.73 at k equal
to 0: on the strip, at height t at least 100 and at least 4 π² |δ|, the same sign bound of
Theorem 3.1 is below 1.3e-11 times the exponential branch of the envelope of Corollary 3.2. -/
theorem same_sign_scalar (σ t d : ℝ) (hσ1 : σ ≤ 1) (ht : 100 ≤ t)
    (htd : 4 * π ^ 2 * |d| ≤ t) :
    Decomp511a.sameCoefficient σ t d * exp (-(π / 4) * t) ≤
      0.000000000013 * exp (-0.1598 * t) := by
  have ht0 : 0 ≤ t := by linarith
  have hs := Decomp511a.sameCoefficient_le σ t d hσ1 ht htd
  have hs0 : 0 ≤ Decomp511a.sameCoefficient σ t d := by
    unfold Decomp511a.sameCoefficient; positivity
  have hdec : exp (-(π / 4) * t) ≤ exp (-0.3 * t) * exp (-0.4798 * t) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr pi_gt_d2.le) ht0]
  have hp := Decomp511a.polynomial_error_absorption t ht
  have hl := Decomp503a.linear_remainder_bound t ht
  have hX : 0 ≤ sqrt t * exp (-0.4798 * t) := by positivity
  calc Decomp511a.sameCoefficient σ t d * exp (-(π / 4) * t)
      ≤ (9 * t * sqrt t) * (exp (-0.3 * t) * exp (-0.4798 * t)) :=
        mul_le_mul hs hdec (exp_nonneg _) (by positivity)
    _ = (9 * t * exp (-0.3 * t)) * (sqrt t * exp (-0.4798 * t)) := by ring
    _ ≤ 0.0008 * (sqrt t * exp (-0.4798 * t)) := mul_le_mul_of_nonneg_right hp hX
    _ ≤ 1.025 * sqrt t * exp (-0.4798 * t) := by nlinarith [hX]
    _ ≤ _ := hl

/-- PROVED. P0014 page 38, the first display of the proof of Lemma 4.3, the Stieltjes rewriting
of a sum over zeros above y as an integral of - f' against a count, here with a nonnegative
weight c on the zeros, so that a one sided count can be used. The count enters through its
finite pieces, bounded by U. -/
theorem weighted_layer_cake {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (c : TailIdx χ T → ℝ) (hc : ∀ ρ, 0 ≤ c ρ)
    (g U : ℝ → ℝ) (hg : ∀ t, T < t → 0 ≤ g t) (hgint : IntegrableOn g (Set.Ioi T))
    (hU : ∀ (S : Finset (TailIdx χ T)) (t : ℝ), T < t →
      ∑ ρ ∈ S, (if |ρ.val.im| < t then c ρ else 0) ≤ U t)
    (hgU : IntegrableOn (fun t => g t * U t) (Set.Ioi T)) :
    Summable (fun ρ : TailIdx χ T => c ρ * ∫ t in Set.Ioi |ρ.val.im|, g t) ∧
      (∑' ρ : TailIdx χ T, c ρ * ∫ t in Set.Ioi |ρ.val.im|, g t) ≤
        ∫ t in Set.Ioi T, g t * U t := by
  classical
  have hnn : 0 ≤ fun ρ : TailIdx χ T => c ρ * ∫ t in Set.Ioi |ρ.val.im|, g t := by
    intro ρ
    apply mul_nonneg (hc ρ)
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact hg t (ρ.property.2.2.2.trans ht)
  have hterm : ∀ ρ : TailIdx χ T, (fun t => g t * (if |ρ.val.im| < t then c ρ else 0)) =
      fun t => c ρ * (Set.Ioi |ρ.val.im|).indicator g t := by
    intro ρ; funext t
    by_cases h : |ρ.val.im| < t
    · simp [h]; ring
    · simp [h]
  have hswap : ∀ S : Finset (TailIdx χ T),
      ∑ ρ ∈ S, c ρ * (∫ t in Set.Ioi |ρ.val.im|, g t) =
        ∫ t in Set.Ioi T, g t * ∑ ρ ∈ S, (if |ρ.val.im| < t then c ρ else 0) := by
    intro S
    have hint : ∀ ρ ∈ S, Integrable (fun t => g t * (if |ρ.val.im| < t then c ρ else 0))
        (volume.restrict (Set.Ioi T)) := by
      intro ρ _
      rw [hterm ρ]
      exact (hgint.indicator measurableSet_Ioi).const_mul _
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum S hint]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [hterm ρ, integral_const_mul, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ρ.property.2.2.2.le)]
  have hfin : ∀ S : Finset (TailIdx χ T),
      ∑ ρ ∈ S, c ρ * (∫ t in Set.Ioi |ρ.val.im|, g t) ≤ ∫ t in Set.Ioi T, g t * U t := by
    intro S
    rw [hswap S]
    apply integral_mono_of_nonneg
    · refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
      apply mul_nonneg (hg t ht)
      apply Finset.sum_nonneg; intro ρ _; split_ifs
      · exact hc ρ
      · exact le_rfl
    · exact hgU
    · refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
      exact mul_le_mul_of_nonneg_left (hU S t ht) (hg t ht)
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

/-- PROVED. P0014 page 38, displays 4.27 and 4.28, one sided and with the boundary term kept:
- f' integrated against the one sided count bound M(t) - M(T) + g(t) + g(T) is the integral of
f against the density plus twice the boundary term f(T) g(T). -/
theorem ibp_one_sided (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t => tailEnvDeriv δ t *
      ((ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) (Set.Ioi T) ∧
    ∫ t in Set.Ioi T, tailEnvDeriv δ t *
      ((ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T)) =
      (∫ t in Set.Ioi T, tailEnv δ t * mainDensity q t) +
        (∫ t in Set.Ioi T, tailEnv δ t * (0.15 / t)) +
          2 * (tailEnv δ T * ZeroCount1623.bookError q T) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  obtain ⟨hgint, hGT⟩ := tailEnv_eq_integral δ hT0
  obtain ⟨hI1, hI2⟩ := ibp_integrable q δ hT
  have hC : IntegrableOn (fun t => ZeroCount1623.bookError q T * tailEnvDeriv δ t)
      (Set.Ioi T) := hgint.const_mul _
  have heq : (fun t => tailEnvDeriv δ t *
      ((ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) =
      fun t => (tailEnvDeriv δ t * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        tailEnvDeriv δ t * ZeroCount1623.bookError q t) +
          ZeroCount1623.bookError q T * tailEnvDeriv δ t := by
    funext t; ring
  rw [heq]
  have hAB : IntegrableOn (fun t => tailEnvDeriv δ t *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        tailEnvDeriv δ t * ZeroCount1623.bookError q t) (Set.Ioi T) := hI1.add hI2
  have hABC : IntegrableOn (fun t => (tailEnvDeriv δ t *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        tailEnvDeriv δ t * ZeroCount1623.bookError q t) +
          ZeroCount1623.bookError q T * tailEnvDeriv δ t) (Set.Ioi T) := hAB.add hC
  refine ⟨hABC, ?_⟩
  rw [integral_add hAB hC, integral_add hI1 hI2, integral_const_mul, ← hGT,
    ibp_main q δ hT, ibp_error q δ hT]
  ring

/-- PROVED. P0014 page 38, display 4.26, the one sided count N(T, χ) of zeros with ordinate in
[0, T], in the book form with half weights at the two end heights. Finite combinatorics:
the zeros of a finite set S of tail zeros with ordinate in the open interval from T to t, with
multiplicity, are at most the increment of the book count, since each such zero has weight 1
in the count at t and weight 0 in the count at T, and every other zero has weight at t at least
its weight at T. -/
theorem upper_count_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T t : ℝ}
    (hT : 0 ≤ T) (ht : T < t) (S : Finset (TailIdx χ T)) :
    ∑ ρ ∈ S, (if |ρ.val.im| < t then
        (if 0 < ρ.val.im then (ZeroCount1623.mult χ ρ.val : ℝ) else 0) else 0) ≤
      ZeroCount1623.bookCount χ t - ZeroCount1623.bookCount χ T := by
  classical
  set A := (ZeroCount1623.stripZeros_finite χ t).toFinset.filter (fun ρ => 0 ≤ ρ.im) with hA
  set B := (ZeroCount1623.stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) with hB
  set d : ℂ → ℝ := fun z => ZeroCount1623.halfWeight t z.im * (ZeroCount1623.mult χ z : ℝ) -
    (if z.im ≤ T then ZeroCount1623.halfWeight T z.im * (ZeroCount1623.mult χ z : ℝ) else 0)
    with hd
  have hBsum : ∑ z ∈ B, ZeroCount1623.halfWeight T z.im * (ZeroCount1623.mult χ z : ℝ) =
      ∑ z ∈ A, (if z.im ≤ T then
        ZeroCount1623.halfWeight T z.im * (ZeroCount1623.mult χ z : ℝ) else 0) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [hA, hB, Finset.mem_filter, Set.Finite.mem_toFinset, ZeroCount1623.stripZeros,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨⟨⟨h1, h2, h3, h4.trans ht.le⟩, h5⟩, by rwa [abs_of_nonneg h5] at h4⟩
    · rintro ⟨⟨⟨h1, h2, h3, _⟩, h5⟩, h6⟩
      exact ⟨⟨h1, h2, h3, by rwa [abs_of_nonneg h5]⟩, h5⟩
  have hdiff : ZeroCount1623.bookCount χ t - ZeroCount1623.bookCount χ T = ∑ z ∈ A, d z := by
    unfold ZeroCount1623.bookCount
    rw [hBsum, ← Finset.sum_sub_distrib]
  have hmem : ∀ z ∈ A, 0 ≤ z.im ∧ z.im ≤ t := by
    intro z hz
    simp only [hA, Finset.mem_filter, Set.Finite.mem_toFinset, ZeroCount1623.stripZeros,
      Set.mem_ofPred_eq] at hz
    exact ⟨hz.2, (le_abs_self _).trans hz.1.2.2.2⟩
  have hd0 : ∀ z ∈ A, 0 ≤ d z := by
    intro z hz
    obtain ⟨h0, _⟩ := hmem z hz
    have hm : (0 : ℝ) ≤ (ZeroCount1623.mult χ z : ℝ) := Nat.cast_nonneg _
    simp only [hd]
    by_cases hzT : z.im ≤ T
    · rw [if_pos hzT, ← sub_mul]
      apply mul_nonneg _ hm
      have hne : z.im ≠ t := by linarith
      unfold ZeroCount1623.halfWeight
      by_cases hz0 : z.im = 0
      · simp [hz0]
      · rw [if_neg (by tauto)]
        split_ifs <;> norm_num
    · rw [if_neg hzT, sub_zero]
      apply mul_nonneg _ hm
      unfold ZeroCount1623.halfWeight
      split_ifs <;> norm_num
  rw [hdiff, ← Finset.sum_filter]
  have hinj : Set.InjOn (fun ρ : TailIdx χ T => ρ.val)
      ↑(S.filter fun ρ => |ρ.val.im| < t) := fun a _ b _ h => Subtype.ext h
  have hstep : ∑ ρ ∈ S.filter (fun ρ => |ρ.val.im| < t),
      (if 0 < ρ.val.im then (ZeroCount1623.mult χ ρ.val : ℝ) else 0) =
      ∑ z ∈ (S.filter fun ρ => |ρ.val.im| < t).image (fun ρ : TailIdx χ T => ρ.val),
        (if 0 < z.im then (ZeroCount1623.mult χ z : ℝ) else 0) := by
    rw [Finset.sum_image hinj]
  rw [hstep, ← Finset.sum_filter]
  calc ∑ z ∈ ((S.filter fun ρ => |ρ.val.im| < t).image
          (fun ρ : TailIdx χ T => ρ.val)).filter (fun z => 0 < z.im),
        (ZeroCount1623.mult χ z : ℝ)
      = ∑ z ∈ ((S.filter fun ρ => |ρ.val.im| < t).image
          (fun ρ : TailIdx χ T => ρ.val)).filter (fun z => 0 < z.im), d z := by
        apply Finset.sum_congr rfl
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_image] at hz
        obtain ⟨⟨ρ, ⟨_, hρt⟩, rfl⟩, hpos⟩ := hz
        have hγ : T < |ρ.val.im| := ρ.property.2.2.2
        rw [abs_of_pos hpos] at hγ hρt
        simp only [hd]
        rw [if_neg (not_le.mpr hγ), sub_zero]
        unfold ZeroCount1623.halfWeight
        rw [if_neg (by
          intro h; rcases h with h | h <;> linarith), one_mul]
    _ ≤ ∑ z ∈ A, d z := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_image] at hz
          obtain ⟨⟨ρ, ⟨_, hρt⟩, rfl⟩, hpos⟩ := hz
          simp only [hA, Finset.mem_filter, Set.Finite.mem_toFinset, ZeroCount1623.stripZeros,
            Set.mem_ofPred_eq]
          exact ⟨⟨ρ.property.1, ρ.property.2.1, ρ.property.2.2.1, hρt.le⟩, hpos.le⟩
        · intro z hz _; exact hd0 z hz

/-- PROVED. P0014 page 38, display 4.26, the one sided count applied to the conjugate character,
as in `ZeroCount1623.bookCount_inv`: the zeros of χ with negative ordinate are the conjugates
of the zeros of χ⁻¹ with positive ordinate, with the same multiplicity. The zeros of a
finite set S of tail zeros of χ with ordinate in the open interval from -t to -T, with
multiplicity, are at most the increment of the book count of χ⁻¹. -/
theorem lower_count_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T t : ℝ}
    (hT : 0 ≤ T) (ht : T < t) (S : Finset (TailIdx χ T)) :
    ∑ ρ ∈ S, (if |ρ.val.im| < t then
        (if ρ.val.im < 0 then (ZeroCount1623.mult χ ρ.val : ℝ) else 0) else 0) ≤
      ZeroCount1623.bookCount χ⁻¹ t - ZeroCount1623.bookCount χ⁻¹ T := by
  classical
  have hne1 : ∀ ρ : TailIdx χ T, ρ.val ≠ 1 := by
    intro ρ h; have := ρ.property.2.2.1; rw [h] at this; simp at this
  let f : TailIdx χ T → TailIdx χ⁻¹ T := fun ρ =>
    ⟨conj ρ.val, by
      rw [ZeroCount1623.LFunction_inv_conj χ (hne1 ρ), ρ.property.1, map_zero], by
      simpa using ρ.property.2.1, by simpa using ρ.property.2.2.1, by
      simpa using ρ.property.2.2.2⟩
  have hf : Function.Injective f := by
    intro a b h
    have h' : conj a.val = conj b.val := congrArg Subtype.val h
    exact Subtype.ext ((starRingEnd ℂ).injective h')
  have h := upper_count_le χ⁻¹ hT ht (S.image f)
  rw [Finset.sum_image (fun a _ b _ hab => hf hab)] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro ρ _
  have e1 : (f ρ).val.im = -ρ.val.im := by simp [f]
  have e2 : ZeroCount1623.mult χ⁻¹ (f ρ).val = ZeroCount1623.mult χ ρ.val :=
    ZeroCount1623.mult_inv_conj χ (hne1 ρ)
  rw [e1, e2, abs_neg]
  simp only [neg_pos]

/-- PROVED, CONDITIONAL ON hB, the cited one sided count
of display 4.26, page 38; on hcor, Corollary 3.2 at k equal to 0, page 10; on hsame, display
3.3 of Theorem 3.1, page 10, in exactly the form of `Decomp511a.same_sign_contour` at the
shift δ. P0014 Lemma 4.5, page 41, displays 4.33
to 4.35, REPAIRED and ONE SIDED: for every primitive χ and nonzero shift the tail Mellin mass
has the constants of the real case, plus the same sign half line, which costs the factor
1.3e-11 on the same quantities. The boundary term of display 4.28 stays, so this is NOT the
sealed `MainTail123.tail_mass_bound_leaf`. -/
theorem tail_mass_bound_one_sided (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im)
    (hsame : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → 100 ≤ |s.im| → 0 < δ * s.im →
      ‖gaussianMellin δ s‖ ≤
        Decomp511a.sameCoefficient s.re |s.im| δ * exp (-(π / 4) * |s.im|)) :
    Summable (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) +
      2 * 4.226 * tailEnv δ T * ZeroCount1623.bookError q T +
      0.000000000013 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T +
          2 * tailEnv δ T * ZeroCount1623.bookError q T) := by
  have hT100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hTd : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hχi : χ⁻¹.IsPrimitive := by
    simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
  set U : ℝ → ℝ := fun t => (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
    (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) with hUdef
  obtain ⟨hgU, hint⟩ := ibp_one_sided q δ hT1
  obtain ⟨hgint, -⟩ := tailEnv_eq_integral δ hT0
  set cU : TailIdx χ T → ℝ :=
    fun ρ => if 0 < ρ.val.im then (ZeroCount1623.mult χ ρ.val : ℝ) else 0 with hcU
  set cL : TailIdx χ T → ℝ :=
    fun ρ => if ρ.val.im < 0 then (ZeroCount1623.mult χ ρ.val : ℝ) else 0 with hcL
  have hcU0 : ∀ ρ, 0 ≤ cU ρ := by
    intro ρ; simp only [hcU]; split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have hcL0 : ∀ ρ, 0 ≤ cL ρ := by
    intro ρ; simp only [hcL]; split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have hUup : ∀ (S : Finset (TailIdx χ T)) (t : ℝ), T < t →
      ∑ ρ ∈ S, (if |ρ.val.im| < t then cU ρ else 0) ≤ U t := by
    intro S t ht
    have h0 := upper_count_le χ hT0 ht S
    have h1 := abs_le.mp (hB q χ hχ (hT1.trans ht.le))
    have h2 := abs_le.mp (hB q χ hχ hT1)
    simp only [hcU, hUdef]
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hUlo : ∀ (S : Finset (TailIdx χ T)) (t : ℝ), T < t →
      ∑ ρ ∈ S, (if |ρ.val.im| < t then cL ρ else 0) ≤ U t := by
    intro S t ht
    have h0 := lower_count_le χ hT0 ht S
    have h1 := abs_le.mp (hB q χ⁻¹ hχi (hT1.trans ht.le))
    have h2 := abs_le.mp (hB q χ⁻¹ hχi hT1)
    simp only [hcL, hUdef]
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hg0 : ∀ t, T < t → 0 ≤ tailEnvDeriv δ t :=
    fun t ht => tailEnvDeriv_nonneg δ (hT0.trans ht.le)
  obtain ⟨hsumU, hleU⟩ := weighted_layer_cake χ T cU hcU0 (tailEnvDeriv δ) U hg0 hgint hUup hgU
  obtain ⟨hsumL, hleL⟩ := weighted_layer_cake χ T cL hcL0 (tailEnvDeriv δ) U hg0 hgint hUlo hgU
  set J : ℝ := ∫ t in Set.Ioi T, tailEnvDeriv δ t * U t with hJ
  set wU : ℝ := if 0 < δ then 0.000000000013 else 4.226 with hwU
  set wL : ℝ := if 0 < δ then 4.226 else 0.000000000013 with hwL
  have hwU0 : 0 ≤ wU := by simp only [hwU]; split_ifs <;> norm_num
  have hwL0 : 0 ≤ wL := by simp only [hwL]; split_ifs <;> norm_num
  have hww : wU + wL = 4.226 + 0.000000000013 := by
    simp only [hwU, hwL]; split_ifs <;> ring
  -- the two pointwise bounds
  have hopp : ∀ ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val ≤
      4.226 * ((ZeroCount1623.mult χ ρ.val : ℝ) * tailEnv δ |ρ.val.im|) :=
    fun ρ => mass_le_tailEnv χ δ T hT hcor ρ
  have hsm : ∀ ρ : TailIdx χ T, 0 < δ * ρ.val.im → mellinMassTerm χ δ ρ.val ≤
      0.000000000013 * ((ZeroCount1623.mult χ ρ.val : ℝ) * tailEnv δ |ρ.val.im|) := by
    intro ρ hsign
    have hγ : T < |ρ.val.im| := ρ.property.2.2.2
    have h1 := hsame ρ.val ρ.property.2.1.le ρ.property.2.2.1.le (hT100.trans hγ.le) hsign
    have h2 := same_sign_scalar ρ.val.re |ρ.val.im| δ ρ.property.2.2.1.le
      (hT100.trans hγ.le) (hTd.trans hγ.le)
    have h3 : exp (-0.1598 * |ρ.val.im|) ≤ tailEnv δ |ρ.val.im| := by
      unfold tailEnv
      have : (0 : ℝ) ≤ if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2) := by
        split_ifs
        · exact le_rfl
        · exact (exp_pos _).le
      linarith
    have hm : (0 : ℝ) ≤ (ZeroCount1623.mult χ ρ.val : ℝ) := Nat.cast_nonneg _
    have h4 : ‖gaussianMellin δ ρ.val‖ ≤ 0.000000000013 * tailEnv δ |ρ.val.im| := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hm
    have e : mellinMassTerm χ δ ρ.val =
        (ZeroCount1623.mult χ ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ := rfl
    rw [e]
    linarith
  have hpt : ∀ ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val ≤
      wU * (cU ρ * ∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv δ t) +
        wL * (cL ρ * ∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv δ t) := by
    intro ρ
    rw [← (tailEnv_eq_integral δ (abs_nonneg ρ.val.im)).2]
    have hγ : T < |ρ.val.im| := ρ.property.2.2.2
    have hne : ρ.val.im ≠ 0 := by
      intro h; rw [h, abs_zero] at hγ; linarith
    have hE : 0 ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * tailEnv δ |ρ.val.im| :=
      mul_nonneg (Nat.cast_nonneg _) (tailEnv_nonneg δ _)
    rcases lt_or_gt_of_ne hne with him | him
    · -- lower half line
      have e1 : cU ρ = 0 := if_neg (not_lt.mpr him.le)
      have e2 : cL ρ = (ZeroCount1623.mult χ ρ.val : ℝ) := if_pos him
      rw [e1, e2, zero_mul, mul_zero, zero_add]
      by_cases hd : 0 < δ
      · have e3 : wL = 4.226 := if_pos hd
        rw [e3]; exact hopp ρ
      · have e3 : wL = 0.000000000013 := if_neg hd
        have hd' : δ < 0 := lt_of_le_of_ne (not_lt.mp hd) hδ
        rw [e3]; exact hsm ρ (mul_pos_of_neg_of_neg hd' him)
    · -- upper half line
      have e1 : cU ρ = (ZeroCount1623.mult χ ρ.val : ℝ) := if_pos him
      have e2 : cL ρ = 0 := if_neg (not_lt.mpr him.le)
      rw [e1, e2, zero_mul, mul_zero, add_zero]
      by_cases hd : 0 < δ
      · have e3 : wU = 0.000000000013 := if_pos hd
        rw [e3]; exact hsm ρ (mul_pos hd him)
      · have e3 : wU = 4.226 := if_neg hd
        rw [e3]; exact hopp ρ
  have hsumM : Summable (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) :=
    MainTail123.tail_mass_summable_of_book hB q χ hχ δ T hT hcor
  refine ⟨hsumM, ?_⟩
  have hdens := density_integral_le q δ hT1
  rw [tailEnv_integral_split q δ hT1] at hdens
  have hJle : J ≤ TailIntegral123.expTailIntegral q T +
      TailIntegral123.gaussianTailIntegral q δ T +
        2 * tailEnv δ T * ZeroCount1623.bookError q T := by
    rw [hint]; linarith
  have hsumR := (hsumU.mul_left wU).add (hsumL.mul_left wL)
  calc (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val)
      ≤ ∑' ρ : TailIdx χ T,
          (wU * (cU ρ * ∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv δ t) +
            wL * (cL ρ * ∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv δ t)) :=
        hsumM.tsum_le_tsum hpt hsumR
    _ = wU * (∑' ρ : TailIdx χ T, cU ρ * ∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv δ t) +
          wL * (∑' ρ : TailIdx χ T, cL ρ * ∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv δ t) := by
        rw [(hsumU.mul_left wU).tsum_add (hsumL.mul_left wL), tsum_mul_left, tsum_mul_left]
    _ ≤ wU * J + wL * J :=
        add_le_add (mul_le_mul_of_nonneg_left hleU hwU0) (mul_le_mul_of_nonneg_left hleL hwL0)
    _ = (4.226 + 0.000000000013) * J := by rw [← add_mul, hww]
    _ ≤ (4.226 + 0.000000000013) * (TailIntegral123.expTailIntegral q T +
          TailIntegral123.gaussianTailIntegral q δ T +
            2 * tailEnv δ T * ZeroCount1623.bookError q T) :=
        mul_le_mul_of_nonneg_left hJle (by norm_num)
    _ = _ := by ring

/-- PROVED, CONDITIONAL ON hB and hcor only, exactly the hypotheses of
`Prep1121TailRepair.tail_mass_bound_repaired`. The same sign hypothesis of
`tail_mass_bound_one_sided` is discharged by `Decomp511a.same_sign_contour`, display 3.3 of
Theorem 3.1, page 10, which is proved in the lab. P0014 Lemma 4.5, page 41, displays 4.33 to
4.35, REPAIRED and ONE SIDED, for every primitive χ and nonzero shift. -/
theorem tail_mass_bound_one_sided_of_book (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im) :
    Summable (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) +
      2 * 4.226 * tailEnv δ T * ZeroCount1623.bookError q T +
      0.000000000013 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T +
          2 * tailEnv δ T * ZeroCount1623.bookError q T) :=
  tail_mass_bound_one_sided hB q χ hχ δ T hδ hT hcor
    (fun s h0 h1 ht hs => Decomp511a.same_sign_contour δ s h0 h1 ht hs)

end LeanLab.HelfgottMajor.TailOneSided1129

#print axioms LeanLab.HelfgottMajor.TailOneSided1129.same_sign_scalar
#print axioms LeanLab.HelfgottMajor.TailOneSided1129.weighted_layer_cake
#print axioms LeanLab.HelfgottMajor.TailOneSided1129.ibp_one_sided
#print axioms LeanLab.HelfgottMajor.TailOneSided1129.upper_count_le
#print axioms LeanLab.HelfgottMajor.TailOneSided1129.lower_count_le
#print axioms LeanLab.HelfgottMajor.TailOneSided1129.tail_mass_bound_one_sided
#print axioms LeanLab.HelfgottMajor.TailOneSided1129.tail_mass_bound_one_sided_of_book
#print axioms LeanLab.HelfgottMajor.Decomp511a.same_sign_contour
