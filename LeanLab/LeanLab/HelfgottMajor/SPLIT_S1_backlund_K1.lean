import LeanLab.HelfgottMajor.SPLIT_S1_backlund_362

/-!
# Split of `SplitS1Backlund362.backlund_K1`, the argument principle for xi

burst-20261129, session S1, unit S1-04, step backlund362-split-p3.

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, display 3.62;
classical form in Titchmarsh, The theory of the Riemann zeta function, section 9.3, and
Davenport, Multiplicative number theory, chapter 15. WAITING COPY: the book page and the two
classical sources were not rechecked against a copy in papers/ in this step.

xi of s = s times s - 1 over 2 times pi to the -s/2 times Gamma of s/2 times zeta of s, written
inline. R is the rectangle with vertices -1, 2, 2 + iT, -1 + iT, run counterclockwise, and the
integral around R is written edge by edge in the style of `zetaS`.

LEAFs:
* `backlund_K1_rect`, HARD: the argument principle on R, 2 pi times the count is the imaginary
  part of the integral of logDeriv xi around R.
* `backlund_K1_sym`, formerly MEDIUM, PROVED in step backlund362-K1sym-p4 from
  `riemannZeta_conj`, `Gammaℝ_conj` and `completedRiemannZeta_one_sub`: the bottom edge gives
  no imaginary part since xi is real on the real line, and the reflection s to 1 - conj s,
  from xi of 1 - s = xi of s and xi of conj s = conj xi of s, maps the left half of R onto L,
  so the imaginary part around R is twice that along L.
`backlund_K1_of` is PROVED from them, the parent statement character for character.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitS1BacklundK1
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.BookZeroS1127b LeanLab.HelfgottMajor.SplitS1Backlund362
open Complex
open scoped ComplexConjugate

/-! ### Private transplant of the rectangle argument principle
The lemmas below are the argument-principle development, moved in as private helpers because
the files that prove them (`SPLIT_S1_backlund_K1_rect`, `XiRect746`, `BacklundCount746`,
`ZetaRealSegment1123`) all import this module and so cannot be imported here. -/

section Transplant
open Set Filter Topology

/-- One difference of the alternating series, bounded by the mean value theorem:
for x at least 1 and Re s above 0, the norm of x^(-s) - (x+1)^(-s) is at most
the norm of s times x^(-Re s - 1). -/
private theorem cpow_neg_sub_le {s : ℂ} {x : ℝ} (hx : 1 ≤ x) (hs : 0 < s.re) :
    ‖((x + 1 : ℝ) : ℂ) ^ (-s) - ((x : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  have hx0 : 0 < x := by linarith
  have hd : ∀ y ∈ Icc x (x + 1), HasDerivWithinAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-s))
      (-s * ((y : ℝ) : ℂ) ^ (-s - 1)) (Icc x (x + 1)) y := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hslit : ((y : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy0
    exact ((Complex.hasStrictDerivAt_cpow_const (c := -s) hslit).hasDerivAt.comp_ofReal
      ).hasDerivWithinAt
  have hb : ∀ y ∈ Ico x (x + 1), ‖-s * ((y : ℝ) : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hx0 hy.1 (by linarith)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (x + 1)
    ⟨by linarith, le_rfl⟩
  simpa using this

/-- The k-th term of the alternating series, as `(2k+1)^(-s) - (2k+2)^(-s)` in the shape
`f (2k) - f (2k+1)` with `f n = (n+1)^(-s)`. -/
private lemma term_eq (s : ℂ) (k : ℕ) :
    (((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s) =
      -((((2 * k + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((2 * k + 1 : ℝ) : ℝ) : ℂ) ^ (-s)) := by
  push_cast
  ring_nf

/-- Bound on the k-th term, summable in k for Re s above 0. -/
private theorem term_norm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖(((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)‖ ≤
      ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := by
  rw [term_eq, norm_neg]
  have h1 : (1 : ℝ) ≤ 2 * k + 1 := by have := k.cast_nonneg (α := ℝ); linarith
  refine (cpow_neg_sub_le h1 hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  have := k.cast_nonneg (α := ℝ); linarith

private lemma summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  simpa using h

/-- The alternating series is differentiable on the half plane Re s above 0. -/
private theorem differentiableOn_eta :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ,
      ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)))
      {s | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  set δ := s.re / 2 with hδ
  set R := ‖s‖ + 1 with hR
  let U : Set ℂ := {w | δ < w.re} ∩ {w | ‖w‖ < R}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨show δ < s.re by rw [hδ]; linarith, show ‖s‖ < R by rw [hR]; linarith⟩
  have hdiff : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ,
      ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_shift_rpow (p := -δ - 1) (by linarith)).mul_left R) ?_ hU ?_
    · intro k w _
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_add_one_ne_zero _))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_add_one_ne_zero _))
    · intro k w hw
      have hw1 : δ < w.re := hw.1
      have hw2 : ‖w‖ < R := hw.2
      refine (term_norm_le (by linarith) k).trans ?_
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := k.cast_nonneg (α := ℝ); linarith
      have hpow : ((k : ℝ) + 1) ^ (-w.re - 1) ≤ ((k : ℝ) + 1) ^ (-δ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hk (by linarith)
      exact mul_le_mul hw2.le hpow (by positivity) (by linarith [norm_nonneg s])
  exact (hdiff.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

/-- For Re s above 1 the alternating series is (1 - 2 * 2^(-s)) zeta of s. -/
private theorem eta_eq_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    (∑' k : ℕ, ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))) =
      (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  set f : ℕ → ℂ := fun n => ((n : ℂ) + 1) ^ (-s) with hf
  have hnorm : ∀ n : ℕ, ‖f n‖ = ((n : ℝ) + 1) ^ (-s.re) := by
    intro n
    have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hf]; dsimp only; rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  have hsum : Summable f := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]
    exact summable_shift_rpow (by linarith)
  have he : Summable (fun k => f (2 * k)) :=
    hsum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun k => f (2 * k + 1)) :=
    hsum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hz : riemannZeta s = ∑' n, f n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    congr 1; ext n
    rw [hf]; dsimp only; rw [cpow_neg, one_div]
  have hodd : (∑' k, f (2 * k + 1)) = (2 : ℂ) ^ (-s) * ∑' n, f n := by
    rw [← tsum_mul_left]
    congr 1; ext k
    rw [hf]; dsimp only
    have h2 : ((((2 * k + 1 : ℕ) : ℂ)) + 1) = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
    push_cast
    ring_nf
  have hsplit := tsum_even_add_odd he ho
  have hterm : (∑' k : ℕ, ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))) =
      (∑' k, f (2 * k)) - ∑' k, f (2 * k + 1) := by
    rw [← he.tsum_sub ho]
  rw [hterm, hz]
  have : (∑' k, f (2 * k)) = (∑' n, f n) - ∑' k, f (2 * k + 1) := by
    rw [← hsplit]; ring
  rw [this, hodd]
  ring

/-- The domain Re s above 0 minus the ray from 1 to the right. -/
private lemma starConvex_dom :
    StarConvex ℝ (1 / 2 : ℂ) ({s : ℂ | 0 < s.re} \ {s : ℂ | 1 ≤ s.re ∧ s.im = 0}) := by
  intro y hy a b ha hb hab
  obtain ⟨hy1, hy2⟩ := hy
  have hy1' : 0 < y.re := hy1
  simp only [Set.mem_ofPred_eq, not_and] at hy2
  refine ⟨?_, ?_⟩
  · show 0 < (a • (1 / 2 : ℂ) + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    norm_num
    rcases eq_or_lt_of_le hb with h | h
    · rw [← h]; simp; linarith
    · nlinarith
  · simp only [Set.mem_ofPred_eq, not_and]
    intro h1 h2
    simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, Complex.add_re,
      Complex.re_ofReal_mul] at h1 h2
    norm_num at h1 h2
    rcases eq_or_lt_of_le hb with h | h
    · rw [← h] at h1; simp at h1; linarith
    · have hyim : y.im = 0 := by
        rcases h2 with h' | h'
        · linarith
        · exact h'
      by_cases hr : 1 ≤ y.re
      · exact absurd hyim (hy2 hr)
      · push Not at hr
        nlinarith

/-- Zeta has no zero at a real point of the open interval from 0 to 1. PROVED, no input. -/
private theorem zeta_ne_zero_of_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta σ ≠ 0 := by
  set D : Set ℂ := {s : ℂ | 0 < s.re} \ {s : ℂ | 1 ≤ s.re ∧ s.im = 0} with hD
  have hDo : IsOpen D := by
    refine (isOpen_lt continuous_const Complex.continuous_re).sdiff ?_
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hDc : IsPreconnected D :=
    (starConvex_dom.isPathConnected (by simp; norm_num)).isConnected.isPreconnected
  have h1D : ∀ s ∈ D, s ≠ 1 := by
    intro s hs h; apply hs.2; rw [h]; simp
  have hG : AnalyticOnNhd ℂ (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) D := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hDo
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul
    · apply DifferentiableAt.sub (differentiableAt_const _)
      exact (differentiableAt_id.neg.const_cpow (Or.inl two_ne_zero)).const_mul _
    · exact differentiableAt_riemannZeta (h1D s hs)
  have hE : AnalyticOnNhd ℂ (fun s : ℂ => ∑' k : ℕ,
      ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))) D :=
    (differentiableOn_eta.mono sdiff_subset).analyticOnNhd hDo
  have hz0 : (2 + I : ℂ) ∈ D := by
    refine ⟨by simp, ?_⟩
    simp
  have heq : EqOn (fun s : ℂ => ∑' k : ℕ,
      ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)))
      (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) D := by
    refine hE.eqOn_of_preconnected_of_eventuallyEq hG hDc hz0 ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 + I : ℂ).re by simp)] with z hz
    exact eta_eq_of_one_lt hz
  have hσD : (σ : ℂ) ∈ D := by
    refine ⟨by simpa using h0, ?_⟩
    simp only [Set.mem_ofPred_eq, ofReal_re, not_and]
    intro h; linarith
  intro hz
  have hval := heq hσD
  simp only [hz, mul_zero] at hval
  -- every term is a positive real
  have hterm : ∀ k : ℕ, (((2 * k : ℕ) : ℂ) + 1) ^ (-(σ : ℂ)) -
      (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-(σ : ℂ)) =
      (((2 * k + 1 : ℝ) ^ (-σ) - (2 * k + 2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro k
    have ha : (((2 * k : ℕ) : ℂ) + 1) = (((2 * k + 1 : ℝ)) : ℂ) := by push_cast; ring
    have hb : (((2 * k + 1 : ℕ) : ℂ) + 1) = (((2 * k + 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [ha, hb, ← ofReal_neg, ← ofReal_cpow (by positivity), ← ofReal_cpow (by positivity)]
    push_cast
    ring
  have hpos : ∀ k : ℕ, 0 < (2 * k + 1 : ℝ) ^ (-σ) - (2 * k + 2 : ℝ) ^ (-σ) := by
    intro k
    have : (2 * k + 2 : ℝ) ^ (-σ) < (2 * k + 1 : ℝ) ^ (-σ) :=
      Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    linarith
  have hsr : Summable (fun k : ℕ => (2 * k + 1 : ℝ) ^ (-σ) - (2 * k + 2 : ℝ) ^ (-σ)) := by
    refine Summable.of_nonneg_of_le (fun k => (hpos k).le) (fun k => ?_)
      ((summable_shift_rpow (p := -σ - 1) (by linarith)).mul_left ‖(σ : ℂ)‖)
    have h := term_norm_le (s := (σ : ℂ)) (by simpa using h0) k
    rw [hterm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos k)] at h
    simpa using h
  simp_rw [hterm] at hval
  rw [← ofReal_tsum] at hval
  have := hsr.tsum_pos (fun k => (hpos k).le) 0 (hpos 0)
  have h0' := ofReal_eq_zero.mp hval
  linarith



/-- Helfgott book Part I, page 73, display 3.62, the argument principle step, Ahlfors chapter 5
section 3.2: from xi = product of s - rho to the m of rho times h near s, logDeriv xi at s is the
sum of m of rho over s - rho plus logDeriv h at s, for s in U off 0, 1 and the zeros. PROVED. -/
private lemma xi_logDeriv_factor (Z : Finset ℂ) (m : ℂ → ℕ) (U : Set ℂ) (hU : IsOpen U) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h U) (hh0 : ∀ s ∈ U, h s ≠ 0)
    (hfac : ∀ s ∈ U, s ≠ 0 → s ≠ 1 → (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) s = (∏ ρ ∈ Z, (s - ρ) ^ m ρ) * h s)
    (s : ℂ) (hs : s ∈ U) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsZ : s ∉ Z) :
    logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) s = ∑ ρ ∈ Z, (m ρ : ℂ) * (1 / (s - ρ)) + logDeriv h s := by
  have hev : (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) =ᶠ[nhds s] ((∏ ρ ∈ Z, fun z : ℂ => (z - ρ) ^ m ρ) * h) := by
    have hopen : IsOpen (U ∩ {0}ᶜ ∩ {1}ᶜ) :=
      (hU.inter isOpen_compl_singleton).inter isOpen_compl_singleton
    filter_upwards [hopen.mem_nhds ⟨⟨hs, hs0⟩, hs1⟩] with z hz
    rw [Pi.mul_apply, Finset.prod_apply]
    exact hfac z hz.1.1 hz.1.2 hz.2
  have hne : ∀ ρ ∈ Z, s - ρ ≠ 0 := fun ρ hρ h0 => hsZ (by rw [sub_eq_zero] at h0; rwa [h0])
  have hdi : ∀ ρ ∈ Z, DifferentiableAt ℂ (fun z : ℂ => (z - ρ) ^ m ρ) s := fun ρ _ => by
    fun_prop
  have hP : DifferentiableAt ℂ (∏ ρ ∈ Z, fun z : ℂ => (z - ρ) ^ m ρ) s := by
    exact DifferentiableAt.finset_prod hdi
  have hP0 : (∏ ρ ∈ Z, fun z : ℂ => (z - ρ) ^ m ρ) s ≠ 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hne ρ hρ)
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_mul s hP0 (hh0 s hs) hP
    ((hh s hs).differentiableAt (hU.mem_nhds hs)),
    logDeriv_prod (f := fun ρ (z : ℂ) => (z - ρ) ^ m ρ) (x := s)
      (fun ρ hρ => pow_ne_zero _ (hne ρ hρ)) hdi]
  congr 1
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have := logDeriv_fun_pow (f := fun z : ℂ => z - ρ) (x := s) (by fun_prop) (m ρ)
  rw [this, logDeriv_apply]
  simp

/-- One edge of the integration step: along a continuous path gamma on a to b inside U and off
Z, an a.e. identity F = sum of m of rho over s - rho plus logDeriv h integrates term by term.
Proved, no input. -/
private lemma edge_split (γ : ℝ → ℂ) (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b) (c : ℂ)
    (Z : Finset ℂ) (m : ℂ → ℕ) (U : Set ℂ) (hU : IsOpen U) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h U) (hh0 : ∀ s ∈ U, h s ≠ 0) (F : ℂ → ℂ)
    (hγU : ∀ t ∈ Set.Icc a b, γ t ∈ U) (hγZ : ∀ t ∈ Set.Icc a b, ∀ ρ ∈ Z, γ t ≠ ρ)
    (hpt : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc a b →
      F (γ t) = ∑ ρ ∈ Z, (m ρ : ℂ) * (1 / (γ t - ρ)) + logDeriv h (γ t)) :
    ∫ t in a..b, F (γ t) * c =
      (∑ ρ ∈ Z, (m ρ : ℂ) * ∫ t in a..b, (fun s : ℂ => 1 / (s - ρ)) (γ t) * c) +
        ∫ t in a..b, logDeriv h (γ t) * c := by
  have hch : ContinuousOn (logDeriv h) U :=
    ((hh.analyticOnNhd hU).deriv.differentiableOn.continuousOn).div hh.continuousOn hh0
  have hi_h : IntervalIntegrable (fun t => logDeriv h (γ t) * c) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact (hch.comp hγ.continuousOn fun t ht => hγU t ht).mul continuousOn_const
  have hi_ρ : ∀ ρ ∈ Z, IntervalIntegrable
      (fun t => (m ρ : ℂ) * ((fun s : ℂ => 1 / (s - ρ)) (γ t) * c)) MeasureTheory.volume a b := by
    intro ρ hρ
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.mul (ContinuousOn.mul ?_ continuousOn_const)
    refine ContinuousOn.div continuousOn_const (hγ.continuousOn.sub continuousOn_const) ?_
    intro t ht
    exact sub_ne_zero.mpr (hγZ t ht ρ hρ)
  have hsum := IntervalIntegrable.sum Z hi_ρ
  rw [Finset.sum_fn] at hsum
  calc ∫ t in a..b, F (γ t) * c =
      ∫ t in a..b, ((∑ ρ ∈ Z, (m ρ : ℂ) * ((fun s : ℂ => 1 / (s - ρ)) (γ t) * c)) +
        logDeriv h (γ t) * c) := by
        apply intervalIntegral.integral_congr_ae
        rw [Set.uIoc_of_le hab]
        filter_upwards [hpt] with t ht hmem
        rw [ht hmem, add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun ρ _ => ?_
        ring
    _ = _ := by
        rw [intervalIntegral.integral_add hsum hi_h, intervalIntegral.integral_finsetSum hi_ρ]
        simp only [intervalIntegral.integral_const_mul]

/-- Helfgott book Part I, page 73, display 3.62, the argument principle step, Ahlfors chapter 5
section 3.2, integrating the logarithmic derivative of the factorization: with logDeriv xi equal
to the sum of m of rho over s - rho plus logDeriv h on U off 0, 1 and the zeros, the zeros inside
R, the integral of logDeriv xi around R is the sum of m of rho times the integral of 1 over
s - rho plus the integral of logDeriv h. PROVED by `edge_split` on each edge, the bottom edge up
to the null set of the two points 0 and 1. -/
private theorem rect_integral_split {T : ℝ} (hT : 14 ≤ T) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, -1 < ρ.re ∧ ρ.re < 2 ∧ 0 < ρ.im ∧ ρ.im < T)
    (U : Set ℂ) (hU : IsOpen U)
    (hRU : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h U) (hh0 : ∀ s ∈ U, h s ≠ 0)
    (hpt : ∀ s ∈ U, s ≠ 0 → s ≠ 1 → s ∉ Z →
      logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) s = ∑ ρ ∈ Z, (m ρ : ℂ) * (1 / (s - ρ)) + logDeriv h s) :
    ((∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (-1 + (t : ℂ) * I) * I) =
      ∑ ρ ∈ Z, (m ρ : ℂ) * ((∫ σ in (-1 : ℝ)..2, (fun s : ℂ => 1 / (s - ρ)) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, (fun s : ℂ => 1 / (s - ρ)) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, (fun s : ℂ => 1 / (s - ρ)) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, (fun s : ℂ => 1 / (s - ρ)) (-1 + (t : ℂ) * I) * I) + ((∫ σ in (-1 : ℝ)..2, logDeriv h (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv h (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv h ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv h (-1 + (t : ℂ) * I) * I) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have eb := edge_split (fun σ : ℝ => (σ : ℂ)) continuous_ofReal (by norm_num : (-1 : ℝ) ≤ 2) 1
    Z m U hU h hh hh0 (logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s))
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      exact hRU _ (by simp <;> linarith) (by simp <;> linarith) (by simp) (by simp <;> linarith))
    (fun t ht ρ hρ he => by
      obtain ⟨a1, a2, a3, a4⟩ := hZ ρ hρ
      have hi := congrArg Complex.im he
      simp at hi <;> linarith)
    (by
      have hc : ({0, 1} : Set ℝ).Countable := (Set.toFinite _).countable
      filter_upwards [hc.ae_notMem MeasureTheory.volume] with t ht hmem
      obtain ⟨h1, h2⟩ := hmem
      have ht0 : t ≠ 0 := fun h0 => ht (by simp [h0])
      have ht1 : t ≠ 1 := fun h1 => ht (by simp [h1])
      refine hpt _ (hRU _ (by simp <;> linarith) (by simp <;> linarith) (by simp)
        (by simp <;> linarith)) (by exact_mod_cast ht0) (by exact_mod_cast ht1) ?_
      intro hz
      obtain ⟨a1, a2, a3, a4⟩ := hZ _ hz
      simp at a3)
  have er := edge_split (fun t : ℝ => 2 + (t : ℂ) * I)
    (continuous_const.add (continuous_ofReal.mul continuous_const)) hT0 I
    Z m U hU h hh hh0 (logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s))
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      exact hRU _ (by simp <;> norm_num) (by simp) (by simp <;> linarith) (by simp <;> linarith))
    (fun t ht ρ hρ he => by
      obtain ⟨a1, a2, a3, a4⟩ := hZ ρ hρ
      have hr := congrArg Complex.re he
      simp at hr <;> linarith)
    (Filter.Eventually.of_forall fun t hmem => by
      obtain ⟨h1, h2⟩ := hmem
      refine hpt _ (hRU _ (by simp <;> norm_num) (by simp) (by simp <;> linarith)
        (by simp <;> linarith))
        (fun he => by have := congrArg Complex.re he; simp at this)
        (fun he => by have := congrArg Complex.re he; simp at this <;> norm_num at this) ?_
      intro hz
      obtain ⟨a1, a2, a3, a4⟩ := hZ _ hz
      simp at a2)
  have et := edge_split (fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I)
    (continuous_ofReal.add continuous_const) (by norm_num : (-1 : ℝ) ≤ 2) 1
    Z m U hU h hh hh0 (logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s))
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      exact hRU _ (by simp <;> linarith) (by simp <;> linarith) (by simp <;> linarith)
        (by simp))
    (fun t ht ρ hρ he => by
      obtain ⟨a1, a2, a3, a4⟩ := hZ ρ hρ
      have hi := congrArg Complex.im he
      simp at hi <;> linarith)
    (Filter.Eventually.of_forall fun t hmem => by
      obtain ⟨h1, h2⟩ := hmem
      refine hpt _ (hRU _ (by simp <;> linarith) (by simp <;> linarith) (by simp <;> linarith)
        (by simp)) (fun he => by have := congrArg Complex.im he; simp at this <;> linarith)
        (fun he => by have := congrArg Complex.im he; simp at this <;> linarith) ?_
      intro hz
      obtain ⟨a1, a2, a3, a4⟩ := hZ _ hz
      simp at a4)
  have el := edge_split (fun t : ℝ => -1 + (t : ℂ) * I)
    (continuous_const.add (continuous_ofReal.mul continuous_const)) hT0 I
    Z m U hU h hh hh0 (logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s))
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      exact hRU _ (by simp) (by simp <;> norm_num) (by simp <;> linarith) (by simp <;> linarith))
    (fun t ht ρ hρ he => by
      obtain ⟨a1, a2, a3, a4⟩ := hZ ρ hρ
      have hr := congrArg Complex.re he
      simp at hr <;> linarith)
    (Filter.Eventually.of_forall fun t hmem => by
      obtain ⟨h1, h2⟩ := hmem
      refine hpt _ (hRU _ (by simp) (by simp <;> norm_num) (by simp <;> linarith)
        (by simp <;> linarith))
        (fun he => by have := congrArg Complex.re he; simp at this)
        (fun he => by have := congrArg Complex.re he; simp at this <;> norm_num at this) ?_
      intro hz
      obtain ⟨a1, a2, a3, a4⟩ := hZ _ hz
      simp at a1)
  simp only [mul_one] at eb et
  beta_reduce at er el
  beta_reduce
  rw [eb, er, et, el]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Helfgott book Part I, page 73, display 3.62, the argument principle step, Ahlfors chapter 5
section 3.2: from xi = product of s - rho to the m of rho times h on U, the integral of logDeriv
xi around R is the sum of m of rho times the integral of 1 over s - rho plus the integral of
logDeriv h. PROVED from `xi_logDeriv_factor` and `rect_integral_split`. -/
private theorem xi_rect_logDeriv_split {T : ℝ} (hT : 14 ≤ T) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, -1 < ρ.re ∧ ρ.re < 2 ∧ 0 < ρ.im ∧ ρ.im < T)
    (U : Set ℂ) (hU : IsOpen U)
    (hRU : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h U) (hh0 : ∀ s ∈ U, h s ≠ 0)
    (hfac : ∀ s ∈ U, s ≠ 0 → s ≠ 1 → (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) s = (∏ ρ ∈ Z, (s - ρ) ^ m ρ) * h s) :
    ((∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (-1 + (t : ℂ) * I) * I) =
      ∑ ρ ∈ Z, (m ρ : ℂ) * ((∫ σ in (-1 : ℝ)..2, (fun s : ℂ => 1 / (s - ρ)) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, (fun s : ℂ => 1 / (s - ρ)) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, (fun s : ℂ => 1 / (s - ρ)) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, (fun s : ℂ => 1 / (s - ρ)) (-1 + (t : ℂ) * I) * I) + ((∫ σ in (-1 : ℝ)..2, logDeriv h (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv h (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv h ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv h (-1 + (t : ℂ) * I) * I) :=
  rect_integral_split hT Z m hZ U hU hRU h hh hh0
    (xi_logDeriv_factor Z m U hU h hh hh0 hfac)

/-- Helfgott book Part I, page 73, display 3.62, the argument principle step, Ahlfors
chapter 5 section 3.2: Cauchy's theorem for the rectangle R, the integral of logDeriv h around R
vanishes when h is holomorphic and zero free on an open set containing R, since h'/h is then
holomorphic there. PROVED, by Mathlib `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
applied to deriv h / h, after rewriting the edges. -/
private theorem rect_cauchy_logDeriv (T : ℝ) (hT : 0 ≤ T) (U : Set ℂ) (hU : IsOpen U)
    (hRU : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h U) (hh0 : ∀ s ∈ U, h s ≠ 0) :
    ((∫ σ in (-1 : ℝ)..2, logDeriv h (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv h (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv h ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv h (-1 + (t : ℂ) * I) * I) = 0 := by
  have hd : DifferentiableOn ℂ (logDeriv h) U :=
    ((hh.analyticOnNhd hU).deriv.differentiableOn).div hh hh0
  have hz1 : (-1 : ℂ).re = -1 := by simp
  have hz2 : (-1 : ℂ).im = 0 := by simp
  have hw1 : (2 + (T : ℂ) * I).re = 2 := by simp
  have hw2 : (2 + (T : ℂ) * I).im = T := by simp
  have hsub : Set.uIcc (-1 : ℂ).re (2 + (T : ℂ) * I).re ×ℂ
      Set.uIcc (-1 : ℂ).im (2 + (T : ℂ) * I).im ⊆ U := by
    intro s hs
    rw [hz1, hz2, hw1, hw2, Complex.mem_reProdIm, Set.uIcc_of_le (by norm_num),
      Set.uIcc_of_le hT] at hs
    exact hRU s hs.1.1 hs.1.2 hs.2.1 hs.2.2
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (logDeriv h) (-1)
    (2 + (T : ℂ) * I) (hd.mono hsub)
  rw [hz1, hz2, hw1, hw2] at H
  simp only [ofReal_zero, zero_mul, add_zero, smul_eq_mul, ofReal_neg, ofReal_one,
    ofReal_ofNat] at H
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  linear_combination H

/-- Fundamental theorem of calculus for the principal logarithm along the segment c + t d,
t from a to b, when the segment stays in the slit plane. Proved, no input. -/
private lemma integral_div_eq_log_sub (c d : ℂ) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ t ∈ Set.Icc a b, c + (t : ℂ) * d ∈ slitPlane) :
    ∫ t in a..b, d / (c + (t : ℂ) * d) = log (c + (b : ℂ) * d) - log (c + (a : ℂ) * d) := by
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c + (t : ℂ) * d) d t := by
    intro t
    have := (((hasDerivAt_id t).ofReal_comp).mul_const d).const_add c
    simpa using this
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact (hder t).clog_real (hs t ht)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.div continuousOn_const
    · exact Continuous.continuousOn (by fun_prop)
    · intro t ht
      exact slitPlane_ne_zero (hs t ht)

/-- The same with the branch log of minus the segment, when minus the segment stays in the slit
plane. Proved, no input. -/
private lemma integral_div_eq_log_neg_sub (c d : ℂ) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ t ∈ Set.Icc a b, -(c + (t : ℂ) * d) ∈ slitPlane) :
    ∫ t in a..b, d / (c + (t : ℂ) * d) =
      log (-(c + (b : ℂ) * d)) - log (-(c + (a : ℂ) * d)) := by
  have h := integral_div_eq_log_sub (-c) (-d) hab (fun t ht => by
    have := hs t ht
    rwa [show -c + (t : ℂ) * -d = -(c + (t : ℂ) * d) by ring])
  rw [show -c + (b : ℂ) * -d = -(c + (b : ℂ) * d) by ring,
    show -c + (a : ℂ) * -d = -(c + (a : ℂ) * d) by ring] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show -c + (t : ℂ) * -d = -(c + (t : ℂ) * d) by ring, neg_div_neg_eq]

/-- log A - log of -A is pi i in the upper half plane. Proved, no input. -/
private lemma log_sub_log_neg_of_im_pos (A : ℂ) (h : 0 < A.im) :
    log A - log (-A) = (Real.pi : ℂ) * I := by
  rw [Complex.ext_iff, sub_re, sub_im, log_re, log_re, log_im, log_im, norm_neg,
    arg_neg_eq_arg_sub_pi_of_im_pos h]
  simp

/-- log A - log of -A is - pi i in the lower half plane. Proved, no input. -/
private lemma log_sub_log_neg_of_im_neg (A : ℂ) (h : A.im < 0) :
    log A - log (-A) = -((Real.pi : ℂ) * I) := by
  rw [Complex.ext_iff, sub_re, sub_im, log_re, log_re, log_im, log_im, norm_neg,
    arg_neg_eq_arg_add_pi_of_im_neg h]
  simp

/-- Helfgott book Part I, page 73, display 3.62, the argument principle step, Ahlfors
chapter 4 section 2.1 and chapter 5 section 3.2: the winding number of the boundary of R about a
point rho inside R is 1, that is the integral of 1 over s - rho counterclockwise around R is
2 pi i. PROVED: each edge by the fundamental theorem of calculus for a branch of the logarithm,
the principal one on the bottom, right and top edges, log of rho - s on the left edge; the sum
telescopes to log A - log of -A minus log B - log of -B with A = -1 - rho + iT in the upper and
B = -1 - rho in the lower half plane, which is pi i plus pi i. -/
private theorem rect_inv_sub (T : ℝ) (ρ : ℂ) (h1 : -1 < ρ.re) (h2 : ρ.re < 2) (h3 : 0 < ρ.im)
    (h4 : ρ.im < T) :
    ((∫ σ in (-1 : ℝ)..2, (fun s : ℂ => 1 / (s - ρ)) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, (fun s : ℂ => 1 / (s - ρ)) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, (fun s : ℂ => 1 / (s - ρ)) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, (fun s : ℂ => 1 / (s - ρ)) (-1 + (t : ℂ) * I) * I) = 2 * Real.pi * I := by
  have hT : 0 ≤ T := by linarith
  have hb : ∫ σ in (-1 : ℝ)..2, 1 / ((σ : ℂ) - ρ) =
      log (-ρ + ((2 : ℝ) : ℂ) * 1) - log (-ρ + ((-1 : ℝ) : ℂ) * 1) := by
    refine (intervalIntegral.integral_congr fun σ _ => ?_).trans
      (integral_div_eq_log_sub (-ρ) 1 (by norm_num) fun t _ => ?_)
    · ring
    · rw [Complex.mem_slitPlane_iff]; right; simp; linarith
  have hr : ∫ t in (0 : ℝ)..T, 1 / (2 + (t : ℂ) * I - ρ) * I =
      log ((2 - ρ) + ((T : ℝ) : ℂ) * I) - log ((2 - ρ) + ((0 : ℝ) : ℂ) * I) := by
    refine (intervalIntegral.integral_congr fun σ _ => ?_).trans
      (integral_div_eq_log_sub (2 - ρ) I hT fun t _ => ?_)
    · ring
    · rw [Complex.mem_slitPlane_iff]; left; simp; linarith
  have ht : ∫ σ in (-1 : ℝ)..2, 1 / ((σ : ℂ) + (T : ℂ) * I - ρ) =
      log (((T : ℂ) * I - ρ) + ((2 : ℝ) : ℂ) * 1) -
        log (((T : ℂ) * I - ρ) + ((-1 : ℝ) : ℂ) * 1) := by
    refine (intervalIntegral.integral_congr fun σ _ => ?_).trans
      (integral_div_eq_log_sub ((T : ℂ) * I - ρ) 1 (by norm_num) fun t _ => ?_)
    · ring
    · rw [Complex.mem_slitPlane_iff]; right; simp; linarith
  have hl : ∫ t in (0 : ℝ)..T, 1 / (-1 + (t : ℂ) * I - ρ) * I =
      log (-((-1 - ρ) + ((T : ℝ) : ℂ) * I)) - log (-((-1 - ρ) + ((0 : ℝ) : ℂ) * I)) := by
    refine (intervalIntegral.integral_congr fun σ _ => ?_).trans
      (integral_div_eq_log_neg_sub (-1 - ρ) I hT fun t _ => ?_)
    · ring
    · rw [Complex.mem_slitPlane_iff]; left; simp; linarith
  have hA := log_sub_log_neg_of_im_pos ((-1 - ρ) + (T : ℂ) * I) (by simp; linarith)
  have hB := log_sub_log_neg_of_im_neg (-1 - ρ) (by simp; linarith)
  push_cast at hb hr ht hl
  beta_reduce
  rw [hb, hr, ht, hl]
  linear_combination (norm := ring_nf) hA - hB


/-- Helfgott book Part I, page 73, display 3.62, the count of zeros inside the rectangle,
Titchmarsh section 9.3: for chi mod 1, L of s and chi is zeta, the strip zeros with height from 0
to T counted by bookCount have no member at height 0, by `zeta_ne_zero_of_real`, and none at
height T by hypothesis, so every weight is 1 and bookCount is the sum of the orders of zeta over
the zeros with 0 < Im rho < T. PROVED from the LEAF `zeta_ne_zero_of_real`. -/
private theorem rect_count (χ : DirichletCharacter ℂ 1) {T : ℝ}
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) (Z : Finset ℂ)
    (hZ : ∀ ρ : ℂ, ρ ∈ Z ↔ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) :
    ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) = bookCount χ T := by
  have hreal : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ 0 := by
    intro ρ hz h0 h1 him
    apply zeta_ne_zero_of_real h0 h1
    have : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [← this]
    exact hz
  have hset : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) = Z := by
    ext ρ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, hZ]
    simp only [stripZeros, Set.mem_setOf_eq, DirichletCharacter.LFunction_modOne_eq]
    constructor
    · rintro ⟨⟨hz, h0, h1, habs⟩, him⟩
      have hne := hreal ρ hz h0 h1
      have hneT := hord ρ hz h0 h1
      have hle : ρ.im ≤ T := (le_abs_self _).trans habs
      exact ⟨hz, h0, h1, lt_of_le_of_ne him (Ne.symm hne), lt_of_le_of_ne hle hneT⟩
    · rintro ⟨hz, h0, h1, him, hTl⟩
      exact ⟨⟨hz, h0, h1, by rw [abs_of_pos him]; exact hTl.le⟩, him.le⟩
  unfold bookCount
  rw [hset]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨hz, h0, h1, him, hTl⟩ := (hZ ρ).1 hρ
  have hw : halfWeight T ρ.im = 1 := by
    unfold halfWeight
    rw [if_neg]
    rintro (h | h) <;> linarith
  rw [hw, one_mul]
  simp only [mult, DirichletCharacter.LFunction_modOne_eq]



/-- Extract the finitely many analytic zeros using the Mathlib divisor. -/
private theorem analytic_factor_finset {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z)
    (hfiniteOrder : ∀ z, analyticOrderAt F z ≠ ⊤) (Z : Finset ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hZU : (Z : Set ℂ) ⊆ U) (hzeros : ∀ z ∈ U, F z = 0 ↔ z ∈ Z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U, F z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt F ρ) * g z := by
  classical
  have hFU : AnalyticOnNhd ℂ F U := fun z _ => hF z
  let D := MeromorphicOn.divisor F U
  have hD z (hz : z ∈ U) : D z = (analyticOrderNatAt F z : ℤ) := by
    rw [show D z = MeromorphicOn.divisor F U z by rfl, MeromorphicOn.AnalyticOnNhd.divisor_apply hFU hz,
      ← Nat.cast_analyticOrderNatAt (hfiniteOrder z)]
    rfl
  have hDout z (hz : z ∉ Z) : D z = 0 := by
    by_cases hzU : z ∈ U
    · have hne : F z ≠ 0 := fun h => hz ((hzeros z hzU).mp h)
      have ho := (hF z).analyticOrderAt_eq_zero.mpr hne
      rw [hD z hzU, analyticOrderNatAt, ho]
      rfl
    · simp [D, hzU]
  have hDs : D.support ⊆ (Z : Set ℂ) := by
    intro z hz
    by_contra hn
    exact hz (hDout z hn)
  obtain ⟨g, hg, hgn, heq⟩ := hFU.meromorphicOn.extract_zeros_poles
    (fun z => by
      rw [(hF z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (hfiniteOrder z)]
      simp)
    (Z.finite_toSet.subset hDs)
  let P (z : ℂ) := ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt F ρ
  have hP : AnalyticOnNhd ℂ P U :=
    Z.analyticOnNhd_fun_prod (fun ρ _ => fun z _ => ((analyticAt_id.sub analyticAt_const).pow _))
  have hrewrite : (∏ᶠ ρ, (· - ρ) ^ D ρ : ℂ → ℂ) = P := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := Z) (by
      intro z hz
      by_contra hn
      exact hz (by simp [hDout z hn]))]
    ext z
    rw [Finset.prod_apply]
    refine Finset.prod_congr rfl fun ρ hρ => ?_
    simp [hD ρ (hZU hρ)]
  change F =ᶠ[codiscreteWithin U] (∏ᶠ ρ, (· - ρ) ^ D ρ) • g at heq
  rw [hrewrite] at heq
  refine ⟨g, hg.differentiableOn, fun z hz => hgn ⟨z, hz⟩, fun z hz => ?_⟩
  have H := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp heq z hz
  have hnear : F =ᶠ[𝓝[≠] z] P • g := by
    filter_upwards [H, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with w hw hwU
    exact hw hwU
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hF z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hP.mul hg) z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hnear

/-- The completed xi function extends to an entire function. -/
private theorem xi_analytic (s : ℂ) : AnalyticAt ℂ (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s := by
  have : AnalyticAt ℂ completedRiemannZeta₀ s := (differentiable_completedZeta₀.analyticAt s)
  fun_prop

/-- The entire extension agrees with the displayed formula away from its two punctures in the rectangle neighborhood. -/
private theorem xi_eq_inline {s : ℂ} (hre : -2 < s.re) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    ((s) * ((s) - 1) * completedRiemannZeta₀ (s) + 1) / 2 = (s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) := by
  have hΓ : Gamma (s / 2) ≠ 0 := by
    refine Gamma_ne_zero fun n hn => ?_
    cases n with
    | zero =>
      have hh : s / 2 = 0 := by simpa using hn
      exact h0 ((div_eq_zero_iff.mp hh).resolve_right (by norm_num))
    | succ n =>
      have hh := congrArg Complex.re hn
      simp only [div_ofNat_re, neg_re, add_re, natCast_re, Nat.cast_succ, one_re] at hh
      have hn0 := Nat.cast_nonneg (α := ℝ) n
      linarith
  have hπ : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  rw [riemannZeta_eq_completedRiemannZeta₀ h0]
  have h' : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  ring

/-- The entire extension satisfies the xi reflection symmetry. -/
private theorem xi_reflection (s : ℂ) : ((1 - s) * ((1 - s) - 1) * completedRiemannZeta₀ (1 - s) + 1) / 2 = ((s) * ((s) - 1) * completedRiemannZeta₀ (s) + 1) / 2 := by
  simp only [completedRiemannZeta₀_one_sub]
  ring

/-- The zeros of the entire extension are exactly the nontrivial zeta zeros. -/
private theorem xi_zero_iff (s : ℂ) : ((s) * ((s) - 1) * completedRiemannZeta₀ (s) + 1) / 2 = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have nonzeroRight (w : ℂ) (hw : 1 ≤ w.re) : ((w) * ((w) - 1) * completedRiemannZeta₀ (w) + 1) / 2 ≠ 0 := by
    by_cases h1 : w = 1
    · subst w
      norm_num
    have hw0 : w ≠ 0 := by intro h; norm_num [h] at hw
    rw [xi_eq_inline (by linarith) hw0 h1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hw0 (sub_ne_zero.mpr h1)) (by norm_num))
        (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))))
        (Gamma_ne_zero_of_re_pos (by simp only [div_ofNat_re]; linarith)))
      (riemannZeta_ne_zero_of_one_le_re hw)
  by_cases hs0 : 0 < s.re
  · by_cases hs1 : s.re < 1
    · have h0 : s ≠ 0 := by intro h; simp [h] at hs0
      have h1 : s ≠ 1 := by intro h; simp [h] at hs1
      rw [xi_eq_inline (by linarith) h0 h1]
      have hfac : s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (by norm_num))
          (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))))
          (Gamma_ne_zero_of_re_pos (by simp only [div_ofNat_re]; linarith))
      simp [hfac, hs0, hs1]
    · simp [hs1, nonzeroRight s (le_of_not_gt hs1)]
  · have hs' : 1 ≤ (1 - s).re := by simp; linarith
    have hh : ((s) * ((s) - 1) * completedRiemannZeta₀ (s) + 1) / 2 ≠ 0 := by rw [← xi_reflection]; exact nonzeroRight (1 - s) hs'
    simp [hs0, hh]

/-- The entire extension and zeta have equal analytic orders in the open strip. -/
private theorem xi_order_eq {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    analyticOrderNatAt (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s = analyticOrderNatAt riemannZeta s := by
  let A (w : ℂ) := w * (w - 1) / 2 * (Real.pi : ℂ) ^ (-w / 2) * Gamma (w / 2)
  have h0 : s ≠ 0 := by intro h; simp [h] at hs0
  have h1 : s ≠ 1 := by intro h; simp [h] at hs1
  have hpio : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hga : AnalyticAt ℂ (fun w : ℂ => Gamma (w / 2)) s := by
    have hdiff : DifferentiableOn ℂ Gamma {w | 0 < w.re} := by
      intro w hw
      apply (differentiableAt_Gamma w _).differentiableWithinAt
      intro n hn
      have hwr := congrArg Complex.re hn
      simp only [neg_re, natCast_re] at hwr
      have hn0 := Nat.cast_nonneg (α := ℝ) n
      change 0 < w.re at hw
      linarith
    exact ((hdiff.analyticOnNhd (isOpen_lt continuous_const continuous_re)) _
      (by simp only [Set.mem_ofPred_eq, div_ofNat_re]; positivity)).comp (by fun_prop)
  have hpow : AnalyticAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) s := by
    have hpow' : (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) =
        fun w => Complex.exp (Complex.log (Real.pi : ℂ) * (-w / 2)) := by
      funext w
      rw [cpow_def_of_ne_zero hpio]
    rw [hpow']
    fun_prop
  have hA : AnalyticAt ℂ A s := by dsimp [A]; fun_prop
  have hA0 : A s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (by norm_num))
      (cpow_ne_zero_iff.mpr (Or.inl hpio)))
      (Gamma_ne_zero_of_re_pos (by simp only [div_ofNat_re]; linarith))
  have heq : (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) =ᶠ[𝓝 s] A * riemannZeta := by
    have hh : ∀ᶠ w : ℂ in 𝓝 s, -2 < w.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (show -2 < s.re by linarith)
    filter_upwards [hh, eventually_ne_nhds h0, eventually_ne_nhds h1] with w hw hw0 hw1
    exact xi_eq_inline hw hw0 hw1
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hA (analyticOn_riemannZeta s h1),
    hA.analyticOrderAt_eq_zero.mpr hA0, zero_add]

/-- Zeta is nonzero on the open real segment of the critical strip.
This supplies the bottom edge condition in Helfgott Part I pages 72 and 73. -/
private theorem zeta_ne_zero_of_real_wired {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 :=
  zeta_ne_zero_of_real h0 h1


/-- The entire xi function factors near the counting rectangle into its finite zero factors
and a nonvanishing holomorphic factor. See Helfgott Part I pages 72 and 73. -/
private theorem xi_rect_factor_wired {T : ℝ} (_hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) ∧
      ∃ U : Set ℂ, IsOpen U ∧
        (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) ∧
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ s ∈ U, h s ≠ 0) ∧
          ∀ s ∈ U, s ≠ 0 → s ≠ 1 →
            (s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) * h s := by
  classical
  let S : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T}
  have hS : S.Finite := (stripZeros_finite (1 : DirichletCharacter ℂ 1) T).subset (by
    intro ρ hρ
    obtain ⟨hz, h0, h1, hi, ht⟩ := hρ
    exact ⟨by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz,
      h0, h1, by rw [abs_of_pos hi]; exact ht.le⟩)
  let Z := hS.toFinset
  have hZ ρ : ρ ∈ Z ↔
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T := hS.mem_toFinset
  have hXi0 : ((0) * ((0) - 1) * completedRiemannZeta₀ (0) + 1) / 2 ≠ 0 := by norm_num
  have hfiniteOrder (s : ℂ) : analyticOrderAt (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s ≠ ⊤ :=
    (show AnalyticOnNhd ℂ (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) univ from fun z _ => xi_analytic z).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ 0) (mem_univ s)
      (by rw [(xi_analytic 0).analyticOrderAt_eq_zero.mpr hXi0]; simp)
  let V : Set ℂ := {s | ((s) * ((s) - 1) * completedRiemannZeta₀ (s) + 1) / 2 ≠ 0 ∨ s ∈ Z}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    rcases hs with hn | hz
    · have hnear := (xi_analytic s).continuousAt.tendsto.eventually_ne hn
      filter_upwards [hnear] with w hw using Or.inl hw
    · have hnear := (xi_analytic s).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (fun he => hfiniteOrder s (analyticOrderAt_eq_top.mpr he))
      filter_upwards [eventually_nhdsWithin_iff.mp hnear] with w hw
      by_cases he : w = s
      · exact Or.inr (he ▸ hz)
      · exact Or.inl (hw he)
  let U := V ∩ {s : ℂ | -2 < s.re}
  have hU : IsOpen U := hV.inter (isOpen_lt continuous_const continuous_re)
  have hZU : (Z : Set ℂ) ⊆ U := by
    intro s hs
    exact ⟨Or.inr hs, by have := ((hZ s).mp hs).2.1; change -2 < s.re; linarith⟩
  have hzeros (s : ℂ) (hs : s ∈ U) : ((s) * ((s) - 1) * completedRiemannZeta₀ (s) + 1) / 2 = 0 ↔ s ∈ Z := by
    constructor
    · intro h
      exact hs.1.resolve_left (not_not_intro h)
    · intro h
      obtain ⟨hz, h0, h1, _, _⟩ := (hZ s).mp h
      exact (xi_zero_iff s).mpr ⟨hz, h0, h1⟩
  obtain ⟨g, hg, hg0, hfac⟩ := analytic_factor_finset xi_analytic hfiniteOrder Z U hU hZU hzeros
  refine ⟨Z, hZ, U, hU, ?_, g, hg, hg0, ?_⟩
  · intro s hs0 _ hs2 hs3
    refine ⟨?_, by change -2 < s.re; linarith⟩
    by_cases hn : ((s) * ((s) - 1) * completedRiemannZeta₀ (s) + 1) / 2 ≠ 0
    · exact Or.inl hn
    · obtain ⟨hz, h0, h1⟩ := (xi_zero_iff s).mp (not_ne_iff.mp hn)
      have him : 0 < s.im := by
        apply lt_of_le_of_ne hs2
        intro he
        have hall : s = (s.re : ℂ) := Complex.ext (by simp) (by simpa using he.symm)
        exact zeta_ne_zero_of_real_wired h0 h1 (hall ▸ hz)
      exact Or.inr ((hZ s).mpr ⟨hz, h0, h1, him, lt_of_le_of_ne hs3 (hord s hz h0 h1)⟩)
  · intro s hs hs0 hs1
    rw [← xi_eq_inline hs.2 hs0 hs1]
    rw [hfac s hs]
    congr 1
    exact Finset.prod_congr rfl fun ρ hρ => by
      obtain ⟨_, h0, h1, _, _⟩ := (hZ ρ).mp hρ
      rw [xi_order_eq h0 h1]



private theorem bk1_rect_assembled (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    2 * Real.pi * bookCount χ T =
      ((∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (-1 + (t : ℂ) * I) * I).im := by
  obtain ⟨Z, hZ, U, hU, hRU, h, hh, hh0, hfac⟩ := xi_rect_factor_wired hT hord
  have hZ' : ∀ ρ ∈ Z, -1 < ρ.re ∧ ρ.re < 2 ∧ 0 < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    obtain ⟨-, a, b, c, d⟩ := (hZ ρ).1 hρ
    exact ⟨by linarith, by linarith, c, d⟩
  rw [xi_rect_logDeriv_split hT Z (fun ρ => analyticOrderNatAt riemannZeta ρ) hZ' U hU hRU h hh
    hh0 hfac, rect_cauchy_logDeriv T (by linarith) U hU hRU h hh hh0, add_zero]
  have hsum : ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      ((∫ σ in (-1 : ℝ)..2, 1 / ((σ : ℂ) - ρ)) +
        (∫ t in (0 : ℝ)..T, (1 / (2 + (t : ℂ) * I - ρ)) * I) -
        (∫ σ in (-1 : ℝ)..2, 1 / ((σ : ℂ) + (T : ℂ) * I - ρ)) -
        ∫ t in (0 : ℝ)..T, (1 / (-1 + (t : ℂ) * I - ρ)) * I) =
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * (2 * Real.pi * I) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨a, b, c, d⟩ := hZ' ρ hρ
    rw [rect_inv_sub T ρ a b c d]
  rw [hsum, ← Finset.sum_mul, ← rect_count χ hord Z hZ, ← Nat.cast_sum, ← Nat.cast_sum]
  simp [Complex.mul_im]
  ring

end Transplant

/-- LEAF: Helfgott book Part I, page 73, display 3.62, the argument principle, Titchmarsh section
9.3 and Davenport chapter 15: off ordinates, 2 pi N of T is the change of argument of xi around
the rectangle with vertices -1, 2, 2 + iT, -1 + iT, whose zeros inside are the zeros of zeta in
the strip with height in 0 to T, with multiplicity. Class HARD: the argument principle for a
rectangle, not in Mathlib. -/
theorem backlund_K1_rect (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    2 * Real.pi * bookCount χ T =
      ((∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (-1 + (t : ℂ) * I) * I).im := by
  exact bk1_rect_assembled χ hT hord

/-- Helper for `backlund_K1_sym`: if F of conj s = conj F of s for all s, the logarithmic
derivative commutes with conjugation as well, from `deriv_conj_conj`. -/
theorem k1sym_logDeriv_conj {F : ℂ → ℂ} (hF : ∀ s, F (conj s) = conj (F s)) (z : ℂ) :
    logDeriv F (conj z) = conj (logDeriv F z) := by
  have hFe : F = conj ∘ F ∘ conj := by
    funext s; simp [Function.comp_def, hF]
  have hd : deriv F (conj z) = conj (deriv F z) := by
    have h := congrFun (deriv_conj_conj (f := F)) z
    rw [← hFe] at h
    simp only [Function.comp_apply] at h
    rw [h, conj_conj]
  rw [logDeriv_apply, logDeriv_apply, hF, hd, map_div₀]

/-- Helper for `backlund_K1_sym`: if F of 1 - w = F of w on an open set U, then logDeriv F of
1 - s = - logDeriv F of s for s in U, from `deriv_comp_const_sub`. -/
theorem k1sym_logDeriv_one_sub {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hFU : ∀ w ∈ U, F (1 - w) = F w) {s : ℂ} (hs : s ∈ U) :
    logDeriv F (1 - s) = -logDeriv F s := by
  have hev : (fun w => F (1 - w)) =ᶠ[nhds s] F :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hs) hFU
  have hd : deriv (fun w => F (1 - w)) s = deriv F s := hev.deriv_eq
  rw [deriv_comp_const_sub] at hd
  rw [logDeriv_apply, logDeriv_apply, hFU s hs, ← hd]
  ring

/-- Helper for `backlund_K1_sym`: the two symmetries together, Titchmarsh section 9.3,
logDeriv F of 1 - conj s = - conj logDeriv F of s on U. -/
theorem k1sym_logDeriv_one_sub_conj {F : ℂ → ℂ} (hF : ∀ s, F (conj s) = conj (F s))
    {U : Set ℂ} (hU : IsOpen U) (hFU : ∀ w ∈ U, F (1 - w) = F w) {s : ℂ} (hs : s ∈ U) :
    logDeriv F (1 - conj s) = -conj (logDeriv F s) := by
  have h1 := k1sym_logDeriv_conj hF (1 - s)
  rw [map_sub, map_one, k1sym_logDeriv_one_sub hU hFU hs, map_neg] at h1
  exact h1

/-- Helper for `backlund_K1_sym`: xi of conj s = conj xi of s, from `riemannZeta_conj` and
`Gammaℝ_conj`; this holds at every s, junk values included. -/
theorem k1sym_xi_conj {F : ℂ → ℂ}
    (hF : ∀ s, F s = s * (s - 1) / 2 * Gammaℝ s * riemannZeta s) (s : ℂ) :
    F (conj s) = conj (F s) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  rw [hF, hF]
  simp only [map_mul, map_div₀, map_sub, map_one, Gammaℝ_conj, riemannZeta_conj, h2]

/-- Helper for `backlund_K1_sym`: the functional equation xi of 1 - w = xi of w, from
`completedRiemannZeta_one_sub`, wherever w and 1 - w avoid 0 and the poles of Gammaℝ. -/
theorem k1sym_xi_one_sub {F : ℂ → ℂ}
    (hF : ∀ s, F s = s * (s - 1) / 2 * Gammaℝ s * riemannZeta s) {w : ℂ}
    (h0 : w ≠ 0) (hG : Gammaℝ w ≠ 0) (h0' : 1 - w ≠ 0) (hG' : Gammaℝ (1 - w) ≠ 0) :
    F (1 - w) = F w := by
  have key : ∀ z : ℂ, z ≠ 0 → Gammaℝ z ≠ 0 →
      F z = z * (z - 1) / 2 * completedRiemannZeta z := by
    intro z hz hGz
    rw [hF, riemannZeta_def_of_ne_zero hz, mul_assoc, mul_div_cancel₀ _ hGz]
  rw [key _ h0' hG', key _ h0 hG, completedRiemannZeta_one_sub]
  ring

/-- Helper for `backlund_K1_sym`: Gammaℝ has no zero off the real line. -/
theorem k1sym_Gammaℝ_ne_zero_of_im {w : ℂ} (h : w.im ≠ 0) : Gammaℝ w ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨n, rfl⟩
  simp at h

/-- Helper for `backlund_K1_sym`: xi of 1 - w = xi of w in the upper half plane. -/
theorem k1sym_xi_one_sub_upper {F : ℂ → ℂ}
    (hF : ∀ s, F s = s * (s - 1) / 2 * Gammaℝ s * riemannZeta s) {w : ℂ} (hw : 0 < w.im) :
    F (1 - w) = F w := by
  have h1 : w.im ≠ 0 := hw.ne'
  have h2 : (1 - w).im ≠ 0 := by simpa using hw.ne'
  refine k1sym_xi_one_sub hF ?_ (k1sym_Gammaℝ_ne_zero_of_im h1) ?_ (k1sym_Gammaℝ_ne_zero_of_im h2)
  · intro h; rw [h] at h1; simp at h1
  · intro h; rw [h] at h2; simp at h2

/-- Helper for `backlund_K1_sym`: xi of 1 - w = xi of w in the strip 3/2 < re w < 5/2. -/
theorem k1sym_xi_one_sub_strip {F : ℂ → ℂ}
    (hF : ∀ s, F s = s * (s - 1) / 2 * Gammaℝ s * riemannZeta s) {w : ℂ}
    (hw1 : 3 / 2 < w.re) (hw2 : w.re < 5 / 2) : F (1 - w) = F w := by
  refine k1sym_xi_one_sub hF ?_ (Gammaℝ_ne_zero_of_re_pos (by linarith)) ?_ ?_
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at this; linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      linarith

/-- Helper for `backlund_K1_sym`, the symmetry step for any F equal to the inline xi written
with Gammaℝ: bottom edge real, left edge the conjugate of the right edge, left half of the top
edge minus the conjugate of the right half. -/
theorem k1sym_rect_im {F : ℂ → ℂ}
    (hF : ∀ s, F s = s * (s - 1) / 2 * Gammaℝ s * riemannZeta s) {T : ℝ} (hT0 : 0 < T) :
    ((∫ σ in (-1 : ℝ)..2, logDeriv F (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv F (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv F ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv F (-1 + (t : ℂ) * I) * I).im =
      2 * ((∫ t in (0 : ℝ)..T, logDeriv F (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv F ((σ : ℂ) + (T : ℂ) * I)).im := by
  have hconj : ∀ s, F (conj s) = conj (F s) := k1sym_xi_conj hF
  have hgc : ∀ z, logDeriv F (conj z) = conj (logDeriv F z) := k1sym_logDeriv_conj hconj
  -- reflection on the top edge, Im s = T > 0
  have hU1 : ∀ σ : ℝ, logDeriv F (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I) =
      -conj (logDeriv F ((σ : ℂ) + (T : ℂ) * I)) := by
    intro σ
    have hmem : ((σ : ℂ) + (T : ℂ) * I) ∈ {w : ℂ | 0 < w.im} := by
      show 0 < ((σ : ℂ) + (T : ℂ) * I).im
      simpa using hT0
    have := k1sym_logDeriv_one_sub_conj hconj (isOpen_lt continuous_const continuous_im)
      (fun w hw => k1sym_xi_one_sub_upper hF hw) hmem
    have e : ((1 - σ : ℝ) : ℂ) + (T : ℂ) * I = 1 - conj ((σ : ℂ) + (T : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e]; exact this
  -- reflection between the right edge Re s = 2 and the left edge Re s = -1
  have hU2 : ∀ t : ℝ, logDeriv F (-1 + (t : ℂ) * I) =
      -conj (logDeriv F (2 + (t : ℂ) * I)) := by
    intro t
    have hmem : (2 + (t : ℂ) * I) ∈ {w : ℂ | 3 / 2 < w.re} ∩ {w : ℂ | w.re < 5 / 2} := by
      constructor
      · show 3 / 2 < (2 + (t : ℂ) * I).re
        norm_num
      · show (2 + (t : ℂ) * I).re < 5 / 2
        norm_num
    have := k1sym_logDeriv_one_sub_conj hconj
      ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))
      (fun w hw => k1sym_xi_one_sub_strip hF hw.1 hw.2) hmem
    have e : (-1 + (t : ℂ) * I) = 1 - conj (2 + (t : ℂ) * I) := by
      apply Complex.ext <;> norm_num
    rw [e]; exact this
  -- bottom edge: logDeriv xi is real on the real line
  have hB : (∫ σ in (-1 : ℝ)..2, logDeriv F (σ : ℂ)).im = 0 := by
    have h1 : (∫ σ in (-1 : ℝ)..2, logDeriv F (σ : ℂ)) =
        conj (∫ σ in (-1 : ℝ)..2, logDeriv F (σ : ℂ)) := by
      rw [← intervalIntegral.intervalIntegral_conj]
      congr 1; funext σ
      rw [← hgc, conj_ofReal]
    have h2 := congrArg Complex.im h1
    rw [conj_im] at h2
    linarith
  -- left edge is the conjugate of the right edge
  have hL : (∫ t in (0 : ℝ)..T, logDeriv F (-1 + (t : ℂ) * I) * I) =
      conj (∫ t in (0 : ℝ)..T, logDeriv F (2 + (t : ℂ) * I) * I) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    congr 1; funext t
    rw [hU2, map_mul, conj_I]; ring
  -- top edge: the left half mirrors the right half
  have hTop : (∫ σ in (-1 : ℝ)..2, logDeriv F ((σ : ℂ) + (T : ℂ) * I)).im =
      2 * (∫ σ in (1 / 2 : ℝ)..2, logDeriv F ((σ : ℂ) + (T : ℂ) * I)).im := by
    have hr : ∀ σ : ℝ, logDeriv F ((σ : ℂ) + (T : ℂ) * I) =
        -conj (logDeriv F (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I)) := by
      intro σ
      have := hU1 (1 - σ)
      rw [show (1 - (1 - σ) : ℝ) = σ by ring] at this
      exact this
    have hhalf : (∫ σ in (-1 : ℝ)..(1 / 2), logDeriv F ((σ : ℂ) + (T : ℂ) * I)) =
        -conj (∫ σ in (1 / 2 : ℝ)..2, logDeriv F ((σ : ℂ) + (T : ℂ) * I)) := by
      rw [intervalIntegral.integral_congr
          (g := fun σ : ℝ => -conj (logDeriv F (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I)))
          (fun σ _ => hr σ),
        intervalIntegral.integral_neg, intervalIntegral.intervalIntegral_conj,
        intervalIntegral.integral_comp_sub_left
          (fun x : ℝ => logDeriv F ((x : ℂ) + (T : ℂ) * I)) 1,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - -1 = 2 by norm_num]
    by_cases hint : IntervalIntegrable (fun σ : ℝ => logDeriv F ((σ : ℂ) + (T : ℂ) * I))
        MeasureTheory.volume (1 / 2) 2
    · have hint2 : IntervalIntegrable (fun σ : ℝ => logDeriv F ((σ : ℂ) + (T : ℂ) * I))
          MeasureTheory.volume (-1) (1 / 2) := by
        have h1 := hint.comp_sub_left 1
        have h2 : IntervalIntegrable
            (fun σ : ℝ => conj (logDeriv F (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I)))
            MeasureTheory.volume (1 - 1 / 2) (1 - 2) := by
          have := intervalIntegrable_iff.2
            ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h1.def')
          simpa using this
        have h3 := h2.neg
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num] at h3
        have hfun : (fun σ : ℝ => logDeriv F ((σ : ℂ) + (T : ℂ) * I)) =
            fun σ : ℝ => -conj (logDeriv F (((1 - σ : ℝ) : ℂ) + (T : ℂ) * I)) := funext hr
        rw [hfun]
        exact h3.symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hint2 hint, add_im, hhalf, neg_im,
        conj_im]
      ring
    · have hnot : ¬ IntervalIntegrable (fun σ : ℝ => logDeriv F ((σ : ℂ) + (T : ℂ) * I))
          MeasureTheory.volume (-1) 2 := by
        intro h
        apply hint
        refine h.mono_set ?_
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by norm_num) le_rfl
      rw [intervalIntegral.integral_undef hnot, intervalIntegral.integral_undef hint]
      simp
  rw [Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.sub_im, hB, hL, conj_im, hTop]
  ring

/-- PROVED in step backlund362-K1sym-p4, formerly LEAF: Helfgott book Part I, page 73,
display 3.62, the symmetry step, Titchmarsh section 9.3:
the imaginary part of the integral of logDeriv xi around the rectangle is twice that along L.
Class MEDIUM: xi is real on the real line, so the bottom edge has no imaginary part; with
g = logDeriv xi, xi of 1 - s = xi of s and xi of conj s = conj xi of s give g of 1 - conj s =
- conj g of s, so the left half of the rectangle gives the imaginary part along L once more. -/
theorem backlund_K1_sym {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
      ((∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (-1 + (t : ℂ) * I) * I).im =
      2 * ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)
            ((σ : ℂ) + (T : ℂ) * I)).im := by
  have hF : ∀ s : ℂ, (fun s : ℂ => s * (s - 1) / 2 *
      (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) s =
      s * (s - 1) / 2 * Gammaℝ s * riemannZeta s := fun s => by
    simp only [Gammaℝ_def]; ring
  exact k1sym_rect_im (F := fun s : ℂ => s * (s - 1) / 2 *
      (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) hF (by linarith)

/-- Twin of `SplitS1Backlund362.backlund_K1`, PROVED from `backlund_K1_rect` and
`backlund_K1_sym`. -/
theorem backlund_K1_of (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    Real.pi * bookCount χ T =
      ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
          Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)
            ((σ : ℂ) + (T : ℂ) * I)).im := by
  have h1 := backlund_K1_rect χ hT hord
  have h2 := backlund_K1_sym hT hord
  linarith

example : type_of% @backlund_K1_of =
    type_of% @LeanLab.HelfgottMajor.SplitS1Backlund362.backlund_K1 := rfl

end LeanLab.HelfgottMajor.SplitS1BacklundK1
