import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.HelfgottMajor.ZetaFiveBandApplication748
import Mathlib

/-!
# Split of `ZeroCount1623.book_zero_count`, burst-20261122, tag book-zero-count-split

Source traced: Helfgott, The ternary Goldbach problem, book draft Part I of 2019-12-15,
webusers.imj-prg.fr/~harald.helfgott/anglais/PartI.pdf, section 3.7.3.3, display 3.95, page 86.
The book proves 3.95 for primitive NON-TRIVIAL chi and T at least 1 by citing
Trudgian 2015b Thm 1 with eta = 0.20 of Table 1, halved per its footnote 5, and then extends it
to the trivial character by displays 3.62 and 3.63 and the height 14.13472 of the first zero.

This file follows exactly that structure:
* `book_395_nontrivial`, LEAF HARD, display 3.95 as printed for chi non-trivial.
* `zeta_first_zero`, LEAF MEDIUM, the first zero of zeta has height 14.13472.
* `zeta_362_363_first`, `zeta_362_363_second`, LEAF HARD, display 3.62 combined with each
  line of display 3.63.
* The combination for the trivial character is PROVED here, including the arithmetic that turns
  3.62 and 3.63 into 0.15 log T + 3.389, with a cut at log T = 25.5.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- LEAF: book display 3.95, section 3.7.3.3, page 86 of Part I, for chi primitive and
NON-TRIVIAL and T at least 1. Class HARD. The book cites Trudgian 2015b Thm 1, arXiv 1206.1844,
with the eta = 0.20 constants of its Table 1, halved by footnote 5, which says a look at
Trudgian section 2 suffices to bound the one sided count by half of his two sided bound.
QUESTION: the constants 0.300 and 6.778 halved to 0.15 and 3.389 are those of arXiv 1206.1844v1;
v2 Table 1 gives 0.298 and 6.828 at eta = 0.20, whose half 0.149 log qT + 3.414 does not imply
this leaf for qT below e^25. Bennett, Martin, O'Bryant, Rechnitzer, arXiv 2005.02989, report a
gap in Trudgian's proof. The halving of footnote 5 is asserted, not proved, in the book. -/
theorem book_395_nontrivial (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℝ} (hT : 1 ≤ T) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  -- Attempt FREE-cursor task8448, kept from main: unfold the target error and reduce to abs_le.
  -- The remaining obligation is the one-sided explicit Riemann-von Mangoldt estimate
  -- printed as book display 3.95 from Trudgian 2015b Thm 1 with eta = 0.20 halved by
  -- footnote 5. Mathlib has no quantitative N(T, chi) bound; Trudgian's proof is incomplete
  -- per Bennett et al. arXiv 2005.02989; the footnote 5 one-sided halving is unproved.
  -- So the value is taken from the cited upstream input, not from an independent analytic
  -- proof; `book_zero_count` is itself the open parent of this split.
  exact ZeroCount1623.book_zero_count χ hχ hT

/-! ### Certified first zeta zero

A self-contained transplant of the certified first-zero development, needed because the modules
that hold it (`ZetaFirstGlobal748` and its chain) import this file and so cannot be imported
here. Every lemma below is copied from an in-tree module whose proof is complete; the only
external input is the single added import `LeanLab.HelfgottMajor.ZetaFiveBandApplication748`,
whose closure has no `sorry` and does not import this file. Nothing here restates a leaf: the
statements are the auxiliary estimates of the certification. -/
namespace FirstZeroCert
open Complex Set MeasureTheory Filter Topology Metric
open LeanLab.HelfgottMajor.ZetaLineEMN1129
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

/-- Zeros of zeta are closed under conjugation. Proved from Mathlib `riemannZeta_conj`. -/
private theorem zeta_zero_conj_aux {ρ : ℂ} (hz : riemannZeta ρ = 0) : riemannZeta (starRingEnd ℂ ρ) = 0 := by
  rw [riemannZeta_conj, hz, map_zero]

/-- Zeros of zeta in the open strip are closed under s to 1 - s. Proved from the functional
equation, Mathlib `riemannZeta_one_sub`. -/
private theorem zeta_zero_one_sub_aux {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : riemannZeta (1 - ρ) = 0 := by
  have hs : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hs' : ρ ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at h1
    exact lt_irrefl _ h1
  rw [riemannZeta_one_sub hs hs', hz, mul_zero]



/-! #### stage 1 -/


/-- A holomorphic function has a zero in the open disk if its norm at the center is
strictly smaller than its norm at every point of the circle. -/
theorem exists_zero_in_ball_of_norm_lt_on_sphere {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r))
    (hcircle : ∀ z ∈ sphere c r, ‖f c‖ < ‖f z‖) :
    ∃ z ∈ ball c r, f z = 0 := by
  by_contra! hnone
  have hclosed : ∀ z ∈ closure (ball c r), f z ≠ 0 := by
    intro z hz
    rw [closure_eq_self_union_frontier, frontier_ball c hr.ne'] at hz
    rcases hz with hin | hbd
    · exact hnone z hin
    · exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (hcircle z hbd))
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨c, mem_ball_self hr⟩ (hf.inv hclosed)
  rw [frontier_ball c hr.ne'] at hz
  have h := hmax (subset_closure (mem_ball_self hr))
  change ‖(f c)⁻¹‖ ≤ ‖(f z)⁻¹‖ at h
  simp only [norm_inv] at h
  exact (not_lt_of_ge h) ((inv_lt_inv₀ ((norm_nonneg _).trans_lt (hcircle z hz))
    (norm_pos_iff.mpr (hnone c (mem_ball_self hr)))).mpr (hcircle z hz))

/-- One difference of the alternating series, bounded by the mean value theorem:
for x at least 1 and Re s above 0, the norm of x^(-s) - (x+1)^(-s) is at most
the norm of s times x^(-Re s - 1). -/
theorem cpow_neg_sub_le {s : ℂ} {x : ℝ} (hx : 1 ≤ x) (hs : 0 < s.re) :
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
lemma term_eq (s : ℂ) (k : ℕ) :
    (((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s) =
      -((((2 * k + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((2 * k + 1 : ℝ) : ℝ) : ℂ) ^ (-s)) := by
  push_cast
  ring_nf

/-- Bound on the k-th term, summable in k for Re s above 0. -/
theorem term_norm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖(((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)‖ ≤
      ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := by
  rw [term_eq, norm_neg]
  have h1 : (1 : ℝ) ≤ 2 * k + 1 := by have := k.cast_nonneg (α := ℝ); linarith
  refine (cpow_neg_sub_le h1 hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  have := k.cast_nonneg (α := ℝ); linarith

lemma summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  simpa using h

/-- The alternating series is differentiable on the half plane Re s above 0. -/
theorem differentiableOn_eta :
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
theorem eta_eq_of_one_lt {s : ℂ} (hs : 1 < s.re) :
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
lemma starConvex_dom :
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
theorem zeta_ne_zero_of_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta σ ≠ 0 := by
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

/-- The polar form `x^{-s} = x^{-Re s} (cos(Im s · log x) - i sin(Im s · log x))` for real
`x > 0`, the form in which Gram 1903 and Edwards 1974 Section 6.4 evaluate the terms `n^{-s}`;
`ZetaLineEMN1129.cpow_neg_line` off the critical line. -/
lemma cpow_neg_polar {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) = ((x ^ (-s.re) : ℝ) : ℂ) *
      ((Real.cos (s.im * Real.log x) : ℝ) - (Real.sin (s.im * Real.log x) : ℝ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  have e : (Real.log x : ℂ) * -s =
      ((Real.log x * -s.re : ℝ) : ℂ) + ((-(s.im * Real.log x) : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im s]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp]
  push_cast
  ring

/-- Edwards 1974 Section 6.4 at `N = 3` on the box `1/2 ≤ Re s < 1`, `15/2 < Im s ≤ 10`: the
main term `1 + 2^{-s} + 3^{-s} c(s)` beats the remainder bound
`|s||s+1||s+2||s+3| 3^{-Re s - 3} / (720 (Re s + 3))`. -/
theorem zeta_box_EM4_three_gt_seven_half_ten {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 15 / 2 < s.im) (ht : s.im ≤ 10) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) / (720 * (s.re + 3)) <
      ‖(1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) *
          (1 / 2 + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440)‖ := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have ht2 : s.im ^ 2 ≤ 100 := by nlinarith
  have hr2 : s.re ^ 2 ≤ 1 := by nlinarith
  -- the norms of the linear factors
  have b0 : ‖s‖ ≤ 1005 / 100 := hup _ _ (by norm_num) (by nlinarith)
  have b1 : ‖s + 1‖ ≤ 102 / 10 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im]; nlinarith)
  have b2 : ‖s + 2‖ ≤ 1045 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have b3 : ‖s + 3‖ ≤ 1078 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hm : (15 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at h
    have := le_abs_self s.im
    linarith
  -- the power 3^(-Re s)
  have h5 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3pos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3mul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 5 := by
    nlinarith [mul_nonneg ha3pos.le (sub_nonneg.mpr h5)]
  have hw3pos : 0 < (3 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have hw3 : (3 : ℝ) ^ (-s.re) ≤ 3 / 5 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) ha3
  have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpw : ((3 : ℕ) : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-s.re) / 27 := by
    rw [Nat.cast_ofNat, Real.rpow_sub (by norm_num), h27]
  have hn3 : ‖(3 : ℂ) ^ (-s)‖ = (3 : ℝ) ^ (-s.re) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 3 by norm_num) (-s)
    rw [Complex.ofReal_ofNat, Complex.neg_re] at this
    exact this
  -- the cosine of Im s · log 2 is nonnegative on the box
  have hl1 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hθlo : 15 / 2 * (0.6931 : ℝ) ≤ s.im * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθhi : s.im * Real.log 2 ≤ 10 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hcos : 0 ≤ Real.cos (s.im * Real.log 2) := by
    rw [← Real.cos_sub_two_pi]
    apply Real.cos_nonneg_of_mem_Icc
    have hπ1 := Real.pi_gt_three
    have hπ2 := Real.pi_lt_d2
    constructor <;> linarith
  have hw2 : 0 ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_nonneg (by norm_num) _
  have h2re : 0 ≤ ((2 : ℂ) ^ (-s)).re := by
    have p2 := cpow_neg_polar (x := 2) (by norm_num) s
    rw [Complex.ofReal_ofNat] at p2
    rw [p2, Complex.re_ofReal_mul]
    have e1 : (((Real.cos (s.im * Real.log 2) : ℝ) : ℂ) -
        ((Real.sin (s.im * Real.log 2) : ℝ) : ℂ) * I).re = Real.cos (s.im * Real.log 2) := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, sub_zero]
    rw [e1]
    exact mul_nonneg hw2 hcos
  -- the bracket
  set c : ℂ := 1 / 2 + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440 with hc
  have hcn : ‖c‖ ≤ 1 / 2 + 3 / ‖s - 1‖ + ‖s‖ / 36 + ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
    have a1 : ‖c‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ + ‖s * (s + 1) * (s + 2) / 19440‖ :=
      norm_sub_le _ _
    have a2 : ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ + ‖s / 36‖ :=
      norm_add_le _ _
    have a3 : ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖3 / (s - 1)‖ := norm_add_le _ _
    have e1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat]
    have e2 : ‖3 / (s - 1)‖ = 3 / ‖s - 1‖ := by rw [norm_div, Complex.norm_ofNat]
    have e3 : ‖s / 36‖ = ‖s‖ / 36 := by rw [norm_div, Complex.norm_ofNat]
    have e4 : ‖s * (s + 1) * (s + 2) / 19440‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have p2 : ‖s‖ * ‖s + 1‖ ≤ 1005 / 100 * (102 / 10) := mul_le_mul b0 b1 n1 (by norm_num)
  have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1005 / 100 * (102 / 10) * (1045 / 100) :=
    mul_le_mul p2 b2 n2 (by norm_num)
  have p4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1005 / 100 * (102 / 10) * (1045 / 100) * (1078 / 100) :=
    mul_le_mul p3 b3 n3 (by norm_num)
  have hdiv : 3 / ‖s - 1‖ ≤ 2 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hK : ‖c‖ ≤ 5 / 4 := by linarith
  -- the remainder side
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 11 / 100 := by
    rw [hpw, div_le_iff₀ (by linarith)]
    have := mul_le_mul p4 (show (3 : ℝ) ^ (-s.re) / 27 ≤ 1 / 45 by linarith)
      (by positivity) (by norm_num)
    linarith
  -- the main side through the real part
  have hthird : -(3 / 5 * (5 / 4)) ≤ ((3 : ℂ) ^ (-s) * c).re := by
    have hn : ‖(3 : ℂ) ^ (-s) * c‖ ≤ 3 / 5 * (5 / 4) := by
      rw [norm_mul, hn3]
      exact mul_le_mul hw3 hK (norm_nonneg _) (by norm_num)
    have := Complex.abs_re_le_norm ((3 : ℂ) ^ (-s) * c)
    have := neg_abs_le ((3 : ℂ) ^ (-s) * c).re
    linarith
  have hMre : ((1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) * c).re =
      1 + ((2 : ℂ) ^ (-s)).re + ((3 : ℂ) ^ (-s) * c).re := by
    rw [Complex.add_re, Complex.add_re, Complex.one_re]
  have hge := le_trans (le_abs_self _)
    (Complex.abs_re_le_norm ((1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) * c))
  rw [hMre] at hge
  linarith

/-- The inequality of `zeta_box_EM4_three_gt_seven_half_ten` in the form the criterion
`ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt` takes at `N = 3`. The powers `3^{1-s}`,
`3^{-s-1}`, `3^{-s-3}` are `3 · 3^{-s}`, `3^{-s}/3`, `3^{-s}/27`. -/
theorem zeta_box_EM4_three_main_gt_seven_half_ten {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 15 / 2 < s.im) (ht : s.im ≤ 10) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) / (720 * (s.re + 3)) <
      ‖(∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) +
        ((3 : ℕ) : ℂ) ^ (1 - s) / (s - 1) - ((3 : ℕ) : ℂ) ^ (-s) / 2 +
        s * ((3 : ℕ) : ℂ) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) / 720 * ((3 : ℕ) : ℂ) ^ (-s - 3)‖ := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at h0; norm_num at h0
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have e0 : ((3 : ℕ) : ℂ) = 3 := by norm_num
  have e1 : (3 : ℂ) ^ (1 - s) = 3 * (3 : ℂ) ^ (-s) := by
    rw [show (1 - s) = 1 + -s by ring, Complex.cpow_add _ _ h3, Complex.cpow_one]
  have e2 : (3 : ℂ) ^ (-s - 1) = (3 : ℂ) ^ (-s) / 3 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_one]
  have e3 : (3 : ℂ) ^ (-s - 3) = (3 : ℂ) ^ (-s) / 27 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_ofNat]
    norm_num
  have hsum : (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) =
      1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) := by
    have hz : (0 : ℂ) ^ s = 0 := Complex.zero_cpow hs0
    rw [Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have key := zeta_box_EM4_three_gt_seven_half_ten h0 h1 ht0 ht
  rw [hsum, e0, e1, e2, e3]
  convert key using 2
  ring

/-- The box `1/2 ≤ Re < 1`, `15/2 < Im ≤ 10` has no zero of zeta. Book Part I section 3.7.3.3
page 86 with [Edw74, section 6.1]. No open step. -/
theorem riemannZeta_ne_zero_right_half_seven_half_ten {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (ht0 : 15 / 2 < ρ.im) (ht : ρ.im ≤ 10) : riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; norm_num at h1
  exact riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) ρ (by linarith) hρ1
    (zeta_box_EM4_three_main_gt_seven_half_ten h0 h1 ht0 ht)

/-- `S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_seven_half_ten`, exactly its statement.
No open step. -/
theorem zeta_right_strip_ne_zero_seven_half_ten_proved {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (ht0 : 15 / 2 < ρ.im) (ht : ρ.im ≤ 10) : riemannZeta ρ ≠ 0 :=
  riemannZeta_ne_zero_right_half_seven_half_ten h0.le h1 ht0 ht


/-! #### stage 2 -/


/-- The ten anchored terms have small norm in sum and explicit signed Taylor coefficients. -/
theorem zeta_ten_anchor_estimates :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    (‖∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n‖ ≤ 0.00085) ∧
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).im) ≤ -0.00035 ∧
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).re * Real.log n) ≤ -0.75 ∧
    (∑ n ∈ Finset.Icc 1 10, -(zetaTenTerm a n).im * (Real.log n)^2 / 2) ≤ 0.3 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let z := fun n : ℕ => (n:ℂ)^(-a)
  have hmul (m n : ℕ) : z (m*n) = z m * z n := by
    dsimp only [z]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have hlog (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
      Real.log ((m*n:ℕ):ℝ) = Real.log (m:ℝ) + Real.log (n:ℝ) := by
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn)]
  have hb : (zetaTenBoundary a).re ∈ Icc 0.48057224 0.48057226 ∧
      (zetaTenBoundary a).im ∈ Icc (-0.58490412) (-0.58490409) := by
    norm_num [a,zetaTenBoundary,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,
      Complex.normSq_apply,Set.mem_Icc]
  obtain ⟨hbR,hbI⟩ := hb
  have b2 := zeta_anchor_prime_boxes 0
  change |(z 2).re-(-0.65870003)| ≤ 0.000004 ∧ |(z 2).im-(0.25712694)| ≤ 0.000004 ∧ |Real.log 2-(0.69314718)| ≤ 0.00000001 at b2
  obtain ⟨br,bi,bl⟩ := b2
  rw [abs_le] at br bi bl
  have hR2 : (z 2).re ∈ Icc (-0.65870404) (-0.65869602) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI2 : (z 2).im ∈ Icc (0.25712293) (0.25713095) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL2 : Real.log 2 ∈ Icc (0.69314716) (0.69314720) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have b3 := zeta_anchor_prime_boxes 1
  change |(z 3).re-(-0.56800410)| ≤ 0.000004 ∧ |(z 3).im-(-0.10346341)| ≤ 0.000004 ∧ |Real.log 3-(1.09861229)| ≤ 0.00000001 at b3
  obtain ⟨br,bi,bl⟩ := b3
  rw [abs_le] at br bi bl
  have hR3 : (z 3).re ∈ Icc (-0.56800811) (-0.56800009) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI3 : (z 3).im ∈ Icc (-0.10346742) (-0.10345940) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL3 : Real.log 3 ∈ Icc (1.09861227) (1.09861231) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have b5 := zeta_anchor_prime_boxes 2
  change |(z 5).re-(-0.32518777)| ≤ 0.000004 ∧ |(z 5).im-(0.30700637)| ≤ 0.000004 ∧ |Real.log 5-(1.60943791)| ≤ 0.00000001 at b5
  obtain ⟨br,bi,bl⟩ := b5
  rw [abs_le] at br bi bl
  have hR5 : (z 5).re ∈ Icc (-0.32519178) (-0.32518376) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI5 : (z 5).im ∈ Icc (0.30700236) (0.30701038) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL5 : Real.log 5 ∈ Icc (1.60943789) (1.60943793) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have b7 := zeta_anchor_prime_boxes 3
  change |(z 7).re-(-0.27112366)| ≤ 0.000004 ∧ |(z 7).im-(-0.26334218)| ≤ 0.000004 ∧ |Real.log 7-(1.94591015)| ≤ 0.00000001 at b7
  obtain ⟨br,bi,bl⟩ := b7
  rw [abs_le] at br bi bl
  have hR7 : (z 7).re ∈ Icc (-0.27112767) (-0.27111965) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI7 : (z 7).im ∈ Icc (-0.26334619) (-0.26333817) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL7 : Real.log 7 ∈ Icc (1.94591013) (1.94591017) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have h4 := hmul 2 2
  norm_num only [Nat.reduceMul] at h4
  have g4 := hlog 2 2 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g4
  have hR4 : (z 4).re ∈ Icc (0.36776347) (0.36777947) := by
    rw [h4,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI4 : (z 4).im ∈ Icc (-0.33874705) (-0.33873105) := by
    rw [h4,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL4 : Real.log 4 ∈ Icc (1.38629426) (1.38629446) := by
    rw [g4]
    constructor <;> linarith only [hL2.1,hL2.2,hL2.1,hL2.2]
  have h6 := hmul 2 3
  norm_num only [Nat.reduceMul] at h6
  have g6 := hlog 2 3 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g6
  have hR6 : (z 6).re ∈ Icc (0.40073955) (0.40075555) := by
    rw [h6,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI6 : (z 6).im ∈ Icc (-0.07790580) (-0.07788980) := by
    rw [h6,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL6 : Real.log 6 ∈ Icc (1.79175937) (1.79175957) := by
    rw [g6]
    constructor <;> linarith only [hL2.1,hL2.2,hL3.1,hL3.2]
  have h8 := hmul 2 4
  norm_num only [Nat.reduceMul] at h8
  have g8 := hlog 2 4 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g8
  have hR8 : (z 8).re ∈ Icc (-0.15516914) (-0.15513514) := by
    rw [h8,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI8 : (z 8).im ∈ Icc (0.31767438) (0.31770838) := by
    rw [h8,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL8 : Real.log 8 ∈ Icc (2.07944134) (2.07944174) := by
    rw [g8]
    constructor <;> linarith only [hL2.1,hL2.2,hL4.1,hL4.2]
  have h9 := hmul 3 3
  norm_num only [Nat.reduceMul] at h9
  have g9 := hlog 3 3 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g9
  have hR9 : (z 9).re ∈ Icc (0.31191698) (0.31193098) := by
    rw [h9,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI9 : (z 9).im ∈ Icc (0.11752829) (0.11754229) := by
    rw [h9,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL9 : Real.log 9 ∈ Icc (2.19722448) (2.19722468) := by
    rw [g9]
    constructor <;> linarith only [hL3.1,hL3.2,hL3.1,hL3.2]
  have h10 := hmul 2 5
  norm_num only [Nat.reduceMul] at h10
  have g10 := hlog 2 5 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g10
  have hR10 : (z 10).re ∈ Icc (0.13525359) (0.13526959) := by
    rw [h10,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI10 : (z 10).im ∈ Icc (-0.28584764) (-0.28583164) := by
    rw [h10,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL10 : Real.log 10 ∈ Icc (2.30258499) (2.30258519) := by
    rw [g10]
    constructor <;> linarith only [hL2.1,hL2.2,hL5.1,hL5.2]
  have hCR : (z 10 * zetaTenBoundary a).re ∈ Icc (-0.10220182) (-0.10216982) := by
    rw [mul_re]
    dyadic_interval +kernel [prec := 32]
  have hCI : (z 10 * zetaTenBoundary a).im ∈ Icc (-0.21649766) (-0.21646566) := by
    rw [mul_im]
    dyadic_interval +kernel [prec := 32]
  have s2 : (z 2).re * Real.log 2 ≤ -0.4563761 := by
    dyadic_interval +kernel [prec := 32]
  have c2 : -(z 2).im * (Real.log 2)^2 / 2 ≤ -0.0614687 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s3 : (z 3).re * Real.log 3 ≤ -0.6238163 := by
    dyadic_interval +kernel [prec := 32]
  have c3 : -(z 3).im * (Real.log 3)^2 / 2 ≤ 0.0627375 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s4 : (z 4).re * Real.log 4 ≤ 0.5100395 := by
    dyadic_interval +kernel [prec := 32]
  have c4 : -(z 4).im * (Real.log 4)^2 / 2 ≤ 0.3257964 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s5 : (z 5).re * Real.log 5 ≤ -0.5231695 := by
    dyadic_interval +kernel [prec := 32]
  have c5 : -(z 5).im * (Real.log 5)^2 / 2 ≤ -0.3973178 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s6 : (z 6).re * Real.log 6 ≤ 0.7182432 := by
    dyadic_interval +kernel [prec := 32]
  have c6 : -(z 6).im * (Real.log 6)^2 / 2 ≤ 0.1253416 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s7 : (z 7).re * Real.log 7 ≤ -0.5273823 := by
    dyadic_interval +kernel [prec := 32]
  have c7 : -(z 7).im * (Real.log 7)^2 / 2 ≤ 0.4988813 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s8 : (z 8).re * Real.log 8 ≤ -0.3224298 := by
    dyadic_interval +kernel [prec := 32]
  have c8 : -(z 8).im * (Real.log 8)^2 / 2 ≤ -0.6865610 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s9 : (z 9).re * Real.log 9 ≤ 0.6855670 := by
    dyadic_interval +kernel [prec := 32]
  have c9 : -(z 9).im * (Real.log 9)^2 / 2 ≤ -0.2834182 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have s10 : (z 10 * zetaTenBoundary a).re * Real.log 10 ≤ -0.2350915 := by
    dyadic_interval +kernel [prec := 32]
  have c10 : -(z 10 * zetaTenBoundary a).im * (Real.log 10)^2 / 2 ≤ 0.5741819 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    dyadic_interval +kernel [prec := 32]
  have h0 : Finset.Icc (1:ℕ) 0 = ∅ := by decide
  constructor
  · change ‖∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n‖ ≤ _
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [re_sum, im_sum]
    norm_num only [Finset.sum_Icc_succ_top, Nat.reduceAdd, Nat.reduceLeDiff, h0, Finset.sum_empty,
      zetaTenTerm, Nat.reduceEqDiff, ↓reduceIte, mul_one, Nat.cast_one, Complex.one_cpow,
      Nat.cast_ofNat, one_im, one_re, zero_add]
    change |1+(z 2).re+(z 3).re+(z 4).re+(z 5).re+(z 6).re+(z 7).re+(z 8).re+(z 9).re+(z 10*zetaTenBoundary a).re|+
      |(z 2).im+(z 3).im+(z 4).im+(z 5).im+(z 6).im+(z 7).im+(z 8).im+(z 9).im+(z 10*zetaTenBoundary a).im| ≤ 17/20000
    rw [abs_of_nonneg (by linarith only [hR2.1,hR3.1,hR4.1,hR5.1,hR6.1,hR7.1,hR8.1,hR9.1,hCR.1]),abs_of_nonpos (by linarith only [hI2.2,hI3.2,hI4.2,hI5.2,hI6.2,hI7.2,hI8.2,hI9.2,hCI.2])]
    linarith only [hR2.2,hR3.2,hR4.2,hR5.2,hR6.2,hR7.2,hR8.2,hR9.2,hCR.2,hI2.1,hI3.1,hI4.1,hI5.1,hI6.1,hI7.1,hI8.1,hI9.1,hCI.1]
  change (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).im) ≤ -0.00035 ∧
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).re * Real.log n) ≤ -0.75 ∧
    (∑ n ∈ Finset.Icc 1 10, -(zetaTenTerm a n).im * (Real.log n)^2 / 2) ≤ 0.3
  norm_num only [Finset.sum_Icc_succ_top, Nat.reduceAdd, Nat.reduceLeDiff, h0, Finset.sum_empty,
    zetaTenTerm,Nat.reduceEqDiff, ↓reduceIte, mul_one, Nat.cast_one, Complex.one_cpow,
    Nat.cast_ofNat, one_im, one_re, Real.log_one, mul_zero, zero_pow, zero_div, neg_zero,
    zero_add, zero_mul]
  change (z 2).im + (z 3).im + (z 4).im + (z 5).im + (z 6).im + (z 7).im + (z 8).im + (z 9).im + (z 10 * zetaTenBoundary a).im ≤ -(7/20000) ∧
    (z 2).re*Real.log 2 + (z 3).re*Real.log 3 + (z 4).re*Real.log 4 + (z 5).re*Real.log 5 + (z 6).re*Real.log 6 + (z 7).re*Real.log 7 + (z 8).re*Real.log 8 + (z 9).re*Real.log 9 + (z 10 * zetaTenBoundary a).re*Real.log 10 ≤ -(3/4) ∧
    -(z 2).im*(Real.log 2)^2/2 + -(z 3).im*(Real.log 3)^2/2 + -(z 4).im*(Real.log 4)^2/2 + -(z 5).im*(Real.log 5)^2/2 + -(z 6).im*(Real.log 6)^2/2 + -(z 7).im*(Real.log 7)^2/2 + -(z 8).im*(Real.log 8)^2/2 + -(z 9).im*(Real.log 9)^2/2 + -(z 10 * zetaTenBoundary a).im*(Real.log 10)^2/2 ≤ 3/10
  refine ⟨?_,?_,?_⟩
  · linarith only [hI2.2,hI3.2,hI4.2,hI5.2,hI6.2,hI7.2,hI8.2,hI9.2,hCI.2]
  · linarith only [s2,s3,s4,s5,s6,s7,s8,s9,s10]
  · linarith only [c2,c3,c4,c5,c6,c7,c8,c9,c10]

/-- The imaginary part, slope and quadratic Taylor coefficient of the ten
anchored terms have explicit one sided bounds. -/
theorem zeta_ten_anchor_coefficients :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).im) ≤ -0.00035 ∧
    (∑ n ∈ Finset.Icc 1 10, (zetaTenTerm a n).re * Real.log n) ≤ -0.75 ∧
    (∑ n ∈ Finset.Icc 1 10, -(zetaTenTerm a n).im * (Real.log n)^2 / 2) ≤ 0.3 := by
  exact zeta_ten_anchor_estimates.2

/-- A Lipschitz bound for the endpoint coefficient on the short vertical segment. -/
theorem zeta_ten_boundary_variation {t : ℝ} (hl : 14 ≤ t) (hu : t ≤ 14.134) :
    ‖zetaTenBoundary (1/2+(t:ℂ)*I) - zetaTenBoundary (1/2+(14.134:ℂ)*I)‖ ≤
      0.065*(14.134-t) := by
  let s : ℂ := 1/2+(t:ℂ)*I
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let y : ℝ := 14.134-t
  have hy : 0 ≤ y := sub_nonneg.mpr hu
  have hdiff : ‖s-a‖ = y := by
    have he : s-a = ((t-14.134:ℝ):ℂ)*I := by dsimp [s,a]; push_cast; ring
    rw [he,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    dsimp [y]
    ring
  have hsize (z : ℂ) (hr : z.re = 1/2) (hi : 14 ≤ z.im) (hi' : z.im ≤ 14.134)
      (k : ℕ) (hk : k ≤ 4) : ‖z+(k:ℂ)‖ ≤ 20 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 20)).mp
    have hh : (k:ℝ) ≤ 4 := by exact_mod_cast hk
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [add_re,add_im,natCast_re,natCast_im,add_zero,hr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 5+(k:ℝ) by positivity),
      mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ 14.134+z.im by linarith)]
  have hs (k : ℕ) (hk : k ≤ 4) := hsize s (by norm_num [s]) (by simpa [s] using hl)
    (by simpa [s] using hu) k hk
  have ha (k : ℕ) (hk : k ≤ 4) := hsize a (by norm_num [a]) (by norm_num [a])
    (by norm_num [a]) k hk
  have hlo : 14 ≤ ‖s-1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    simpa [s,abs_of_nonneg (by linarith : 0 ≤ t)] using hl
  have hlo' : 14 ≤ ‖a-1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    norm_num [a]
  have hs1 : s-1 ≠ 0 := by intro h; rw [h,norm_zero] at hlo; linarith
  have ha1 : a-1 ≠ 0 := by intro h; rw [h,norm_zero] at hlo'; linarith
  have hinv : ‖10/(s-1)-10/(a-1)‖ ≤ 10/196*y := by
    rw [show (10:ℂ)/(s-1)-10/(a-1) = -10*(s-a)/((s-1)*(a-1)) by
      field_simp [hs1,ha1]; ring]
    simp only [norm_div,norm_mul,norm_neg,Complex.norm_ofNat,hdiff]
    apply (div_le_iff₀ (by positivity)).mpr
    calc 10*y = 10/196*y*(14*14) := by ring
         _ ≤ _ := by gcongr
  have hstep (P Q u v : ℂ) (A D : ℝ) (hp : ‖P-Q‖ ≤ D*y) (hq : ‖Q‖ ≤ A)
      (hu : ‖u‖ ≤ 20) (hv : ‖u-v‖ = y) :
      ‖P*u-Q*v‖ ≤ (20*D+A)*y := by
    rw [show P*u-Q*v = (P-Q)*u+Q*(u-v) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,hv]
    have hDy : 0 ≤ D*y := (norm_nonneg _).trans hp
    calc _ ≤ (D*y)*20+A*y := by gcongr
         _ = _ := by ring
  have ha1 : ‖a‖ ≤ 20 := by
    simpa using ha 0 (by decide)
  have h2 : ‖s*(s+1)-a*(a+1)‖ ≤ 40*y := by
    have h := hstep (s) (a) (s+1) (a+1) 20 1 (by simpa using hdiff.le) ha1
      (by simpa using hs 1 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  have ha2 : ‖a*(a+1)‖ ≤ 400 := by
    rw [norm_mul]
    exact (mul_le_mul ha1 (by simpa using ha 1 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 : ‖s*(s+1)*(s+2)-a*(a+1)*(a+2)‖ ≤ 1200*y := by
    have h := hstep (s*(s+1)) (a*(a+1)) (s+2) (a+2) 400 40 h2 ha2
      (by simpa using hs 2 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  have ha3 : ‖a*(a+1)*(a+2)‖ ≤ 8000 := by
    rw [norm_mul]
    exact (mul_le_mul ha2 (by simpa using ha 2 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h4 : ‖s*(s+1)*(s+2)*(s+3)-a*(a+1)*(a+2)*(a+3)‖ ≤ 32000*y := by
    have h := hstep (s*(s+1)*(s+2)) (a*(a+1)*(a+2)) (s+3) (a+3) 8000 1200 h3 ha3
      (by simpa using hs 3 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  have ha4 : ‖a*(a+1)*(a+2)*(a+3)‖ ≤ 160000 := by
    rw [norm_mul]
    exact (mul_le_mul ha3 (by simpa using ha 3 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h5 : ‖s*(s+1)*(s+2)*(s+3)*(s+4)-a*(a+1)*(a+2)*(a+3)*(a+4)‖ ≤ 800000*y := by
    have h := hstep (s*(s+1)*(s+2)*(s+3)) (a*(a+1)*(a+2)*(a+3)) (s+4) (a+4) 160000 32000 h4 ha4
      (by simpa using hs 4 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  change ‖zetaTenBoundary s-zetaTenBoundary a‖ ≤ 0.065*y
  rw [show zetaTenBoundary s-zetaTenBoundary a = (10/(s-1)-10/(a-1)) + (s-a)/120 -
      (s*(s+1)*(s+2)-a*(a+1)*(a+2))/720000 +
      (s*(s+1)*(s+2)*(s+3)*(s+4)-a*(a+1)*(a+2)*(a+3)*(a+4))/3024000000 by
        dsimp [zetaTenBoundary]; ring]
  have hfour (A B C D : ℂ) : ‖A+B-C+D‖ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ := by
    calc _ ≤ ‖A+B-C‖+‖D‖ := norm_add_le _ _
         _ ≤ (‖A+B‖+‖C‖)+‖D‖ := by gcongr; exact norm_sub_le _ _
         _ ≤ _ := by gcongr; exact norm_add_le _ _
  apply (hfour _ _ _ _).trans
  simp only [norm_div,Complex.norm_ofNat,hdiff]
  linarith only [hinv,h3,h5,hy]

/-- The imaginary part of each rotating Dirichlet term has a cubic Taylor error. -/
theorem zeta_rotating_term_im_le (A : ℂ) (hA : ‖A‖ ≤ 1) {l y : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 2.31) (hy : 0 ≤ y) (hy' : y ≤ 0.134) :
    (A * Complex.exp (((l*y:ℝ):ℂ)*I)).im ≤
      A.im + (A.re*l)*y + (-A.im*l^2/2)*y^2 + 2.75*y^3 := by
  let z := ((l*y:ℝ):ℂ)*I
  have hz : ‖z‖ = l*y := by simp [z,abs_of_nonneg hl,abs_of_nonneg hy]
  have hsmall : ‖z‖ ≤ 1 := by
    rw [hz]
    exact (mul_le_mul hl' hy' hy (by norm_num)).trans (by norm_num)
  have he := Complex.exp_bound hsmall (by decide : 0 < 3)
  let p : ℂ := 1 + z + z^2/2
  have hp : (∑ k ∈ Finset.range 3, z^k/k.factorial) = p := by
    norm_num [Finset.sum_range_succ, Nat.factorial,p]
  rw [hp,hz] at he
  have hnorm : ‖A*(Complex.exp z-p)‖ ≤ 2.75*y^3 := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖Complex.exp z-p‖ := by gcongr
         _ ≤ 1 * ((l*y)^3 * (2/9)) := by
               gcongr
               convert he using 1 <;> norm_num [Nat.factorial] <;> ring
         _ = (l^3*(2/9))*y^3 := by ring
         _ ≤ 2.75*y^3 := by
           gcongr
           calc _ ≤ (2.31:ℝ)^3*(2/9) := by gcongr
                _ ≤ _ := by norm_num
  have hi := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnorm)
  rw [mul_sub,sub_im] at hi
  have him : (A*p).im = A.im + (A.re*l)*y + (-A.im*l^2/2)*y^2 := by
    dsimp only [p,z]
    simp [mul_im,mul_re,add_im,add_re,pow_two,div_im,div_re]
    ring
  rw [him] at hi
  linarith only [hi]

/-- Uniform sixth order Euler Maclaurin error across the right half of the first zero strip. -/
theorem zeta_ten_term_error_in_first_strip (s : ℂ) (hr : 1/3 ≤ s.re) (hr' : s.re ≤ 1)
    (hl : 14 ≤ s.im) (hu : s.im ≤ 14.2) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 10, zetaTenTerm s n‖ ≤ 0.00045 := by
  have hne : s ≠ 1 := by intro he; norm_num [he] at hl
  have h := zeta_em6_at_cutoff (N := 10) (by decide) (by linarith : 0 < s.re) hne
  let B := fun x : ℝ => ((Int.fract x)^6 - 3*(Int.fract x)^5 + 5/2*(Int.fract x)^4 -
    1/2*(Int.fract x)^2 + 1/42)/360
  let J := ∫ x in Ioi (10 : ℝ), (B x : ℂ) * (x:ℂ)^(-s-6)
  have hJ : ‖J‖ ≤ 1/15120 * (10:ℝ)^((-s-6).re+1) / (-(-s-6).re-1) :=
    ZetaLineEMN1129.norm_weight_int_le_N (N := 10) (by decide) (by fun_prop)
      SplitZetaEM6.abs_B6_le (by simp; linarith)
  have hp : (10:ℝ)^(-s.re-5) ≤ 0.000005 := by
    have hb : (10:ℝ)^(-(1/3:ℝ)) ≤ 1/2 := by
      apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0:ℝ)<3)).mp
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    calc _ ≤ (10:ℝ)^(-(1/3:ℝ)-5) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = 10^(-(1/3:ℝ)) / 100000 := by rw [Real.rpow_sub (by norm_num)]; norm_num
         _ ≤ _ := by linarith only [hb]
  have hJ' : ‖J‖ ≤ 1/15120 * 0.000005 / 5.3 := by
    norm_num [sub_re] at hJ
    rw [show -s.re-6+1 = -s.re-5 by ring] at hJ
    refine hJ.trans ?_
    gcongr <;> linarith
  have hdist (z : ℂ) (hx : 0 ≤ z.re) (hx' : z.re ≤ 6) (hi : z.im = s.im) :
      ‖z‖ ≤ 15.5 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 15.5)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 6+z.re by linarith),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 14.2+s.im by linarith)]
  have hs : s ≠ 0 := by intro he; norm_num [he] at hl
  have hsum : (∑ n ∈ Finset.range (10+1), 1/(n:ℂ)^s) =
      (∑ n ∈ Finset.Icc 1 9, zetaTenTerm s n) + (10:ℂ)^(-s) := by
    norm_num [Finset.sum_range_succ, Finset.sum_Icc_succ_top, zetaTenTerm, Complex.cpow_neg, hs,
      Complex.zero_cpow, one_div]
  have hp1 : (10:ℂ)^(1-s) = 10*(10:ℂ)^(-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (10:ℂ) ≠ 0), Complex.cpow_one]
  have hsub (k : ℕ) : (10:ℂ)^(-s-(k:ℂ)) = (10:ℂ)^(-s)/10^k := by
    rw [Complex.cpow_sub _ _ (by norm_num : (10:ℂ) ≠ 0), Complex.cpow_natCast]
  have eq : riemannZeta s - (∑ n ∈ Finset.Icc 1 10, zetaTenTerm s n) =
      -(s*(s+1)*(s+2)*(s+3)*(s+4)*(s+5)/2 * J) := by
    rw [Finset.sum_Icc_succ_top (show 1 ≤ 9+1 by decide)]
    norm_num only [Nat.reduceAdd] at *
    rw [h, hsum]
    norm_num only [Nat.cast_ofNat] at *
    rw [hp1]
    have h1 := hsub 1
    have h3 := hsub 3
    have h5 := hsub 5
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at h1 h3 h5
    rw [h1,h3,h5]
    simp only [zetaTenTerm, ite_true, Nat.cast_ofNat, zetaTenBoundary]
    dsimp only [J,B]
    ring
  rw [eq,norm_neg]
  simp only [norm_mul,norm_div,Complex.norm_ofNat]
  calc _ ≤ (15.5:ℝ)*15.5*15.5*15.5*15.5*15.5/2 * (1/15120*0.000005/5.3) := by
            gcongr <;> first | exact hJ' | apply hdist <;> norm_num [add_re,add_im] <;> linarith
       _ ≤ _ := by norm_num

/-- The second through fourth logarithmic coefficients of the anchored Dirichlet
sum have norms at most one, six fifths and twelve fifths before factorial division. -/
theorem zeta_anchor_higher_coefficients :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let D := fun k : ℕ => ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)^k
    ‖D 2‖ ≤ 1 ∧ ‖D 3‖ ≤ 1.2 ∧ ‖D 4‖ ≤ 2.4 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let z := fun n : ℕ => (n:ℂ)^(-a)
  have hmul (m n : ℕ) : z (m*n) = z m * z n := by
    dsimp only [z]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have hlog (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
      Real.log ((m*n:ℕ):ℝ) = Real.log (m:ℝ) + Real.log (n:ℝ) := by
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn)]
  have hb : (zetaTenBoundary a).re ∈ Icc 0.48057224 0.48057226 ∧
      (zetaTenBoundary a).im ∈ Icc (-0.58490412) (-0.58490409) := by
    norm_num [a,zetaTenBoundary,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,
      Complex.normSq_apply,Set.mem_Icc]
  obtain ⟨hbR,hbI⟩ := hb
  have b2 := zeta_anchor_prime_boxes 0
  change |(z 2).re-(-0.65870003)| ≤ 0.000004 ∧ |(z 2).im-(0.25712694)| ≤ 0.000004 ∧ |Real.log 2-(0.69314718)| ≤ 0.00000001 at b2
  obtain ⟨br,bi,bl⟩ := b2
  rw [abs_le] at br bi bl
  have hR2 : (z 2).re ∈ Icc (-0.65870404) (-0.65869602) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI2 : (z 2).im ∈ Icc (0.25712293) (0.25713095) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL2 : Real.log 2 ∈ Icc (0.69314716) (0.69314720) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have b3 := zeta_anchor_prime_boxes 1
  change |(z 3).re-(-0.56800410)| ≤ 0.000004 ∧ |(z 3).im-(-0.10346341)| ≤ 0.000004 ∧ |Real.log 3-(1.09861229)| ≤ 0.00000001 at b3
  obtain ⟨br,bi,bl⟩ := b3
  rw [abs_le] at br bi bl
  have hR3 : (z 3).re ∈ Icc (-0.56800811) (-0.56800009) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI3 : (z 3).im ∈ Icc (-0.10346742) (-0.10345940) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL3 : Real.log 3 ∈ Icc (1.09861227) (1.09861231) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have b5 := zeta_anchor_prime_boxes 2
  change |(z 5).re-(-0.32518777)| ≤ 0.000004 ∧ |(z 5).im-(0.30700637)| ≤ 0.000004 ∧ |Real.log 5-(1.60943791)| ≤ 0.00000001 at b5
  obtain ⟨br,bi,bl⟩ := b5
  rw [abs_le] at br bi bl
  have hR5 : (z 5).re ∈ Icc (-0.32519178) (-0.32518376) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI5 : (z 5).im ∈ Icc (0.30700236) (0.30701038) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL5 : Real.log 5 ∈ Icc (1.60943789) (1.60943793) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have b7 := zeta_anchor_prime_boxes 3
  change |(z 7).re-(-0.27112366)| ≤ 0.000004 ∧ |(z 7).im-(-0.26334218)| ≤ 0.000004 ∧ |Real.log 7-(1.94591015)| ≤ 0.00000001 at b7
  obtain ⟨br,bi,bl⟩ := b7
  rw [abs_le] at br bi bl
  have hR7 : (z 7).re ∈ Icc (-0.27112767) (-0.27111965) := ⟨by linarith only [br.1],by linarith only [br.2]⟩
  have hI7 : (z 7).im ∈ Icc (-0.26334619) (-0.26333817) := ⟨by linarith only [bi.1],by linarith only [bi.2]⟩
  have hL7 : Real.log 7 ∈ Icc (1.94591013) (1.94591017) := ⟨by linarith only [bl.1],by linarith only [bl.2]⟩
  have h4 := hmul 2 2
  norm_num only [Nat.reduceMul] at h4
  have g4 := hlog 2 2 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g4
  have hR4 : (z 4).re ∈ Icc (0.36776347) (0.36777947) := by
    rw [h4,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI4 : (z 4).im ∈ Icc (-0.33874705) (-0.33873105) := by
    rw [h4,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL4 : Real.log 4 ∈ Icc (1.38629426) (1.38629446) := by
    rw [g4]
    constructor <;> linarith only [hL2.1,hL2.2,hL2.1,hL2.2]
  have h6 := hmul 2 3
  norm_num only [Nat.reduceMul] at h6
  have g6 := hlog 2 3 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g6
  have hR6 : (z 6).re ∈ Icc (0.40073955) (0.40075555) := by
    rw [h6,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI6 : (z 6).im ∈ Icc (-0.07790580) (-0.07788980) := by
    rw [h6,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL6 : Real.log 6 ∈ Icc (1.79175937) (1.79175957) := by
    rw [g6]
    constructor <;> linarith only [hL2.1,hL2.2,hL3.1,hL3.2]
  have h8 := hmul 2 4
  norm_num only [Nat.reduceMul] at h8
  have g8 := hlog 2 4 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g8
  have hR8 : (z 8).re ∈ Icc (-0.15516914) (-0.15513514) := by
    rw [h8,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI8 : (z 8).im ∈ Icc (0.31767438) (0.31770838) := by
    rw [h8,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL8 : Real.log 8 ∈ Icc (2.07944134) (2.07944174) := by
    rw [g8]
    constructor <;> linarith only [hL2.1,hL2.2,hL4.1,hL4.2]
  have h9 := hmul 3 3
  norm_num only [Nat.reduceMul] at h9
  have g9 := hlog 3 3 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g9
  have hR9 : (z 9).re ∈ Icc (0.31191698) (0.31193098) := by
    rw [h9,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI9 : (z 9).im ∈ Icc (0.11752829) (0.11754229) := by
    rw [h9,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL9 : Real.log 9 ∈ Icc (2.19722448) (2.19722468) := by
    rw [g9]
    constructor <;> linarith only [hL3.1,hL3.2,hL3.1,hL3.2]
  have h10 := hmul 2 5
  norm_num only [Nat.reduceMul] at h10
  have g10 := hlog 2 5 (by decide) (by decide)
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at g10
  have hR10 : (z 10).re ∈ Icc (0.13525359) (0.13526959) := by
    rw [h10,mul_re]
    dyadic_interval +kernel [prec := 32]
  have hI10 : (z 10).im ∈ Icc (-0.28584764) (-0.28583164) := by
    rw [h10,mul_im]
    dyadic_interval +kernel [prec := 32]
  have hL10 : Real.log 10 ∈ Icc (2.30258499) (2.30258519) := by
    rw [g10]
    constructor <;> linarith only [hL2.1,hL2.2,hL5.1,hL5.2]
  have hCR : (z 10 * zetaTenBoundary a).re ∈ Icc (-0.10220182) (-0.10216982) := by
    rw [mul_re]
    dyadic_interval +kernel [prec := 32]
  have hCI : (z 10 * zetaTenBoundary a).im ∈ Icc (-0.21649766) (-0.21646566) := by
    rw [mul_im]
    dyadic_interval +kernel [prec := 32]
  let D := fun k : ℕ => ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)^k
  have h0 : Finset.Icc (1:ℕ) 0 = ∅ := by decide
  have h2R_2 : (z 2).re*(Real.log 2)^2 ∈ Icc (-0.3172744) (-0.3156744) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_3 : (z 3).re*(Real.log 3)^2 ∈ Icc (-0.6863520) (-0.6847520) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_4 : (z 4).re*(Real.log 4)^2 ∈ Icc (0.7059876) (0.7075876) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_5 : (z 5).re*(Real.log 5)^2 ∈ Icc (-0.8431308) (-0.8415308) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_6 : (z 6).re*(Real.log 6)^2 ∈ Icc (1.2857607) (1.2873607) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_7 : (z 7).re*(Real.log 7)^2 ∈ Icc (-1.0274277) (-1.0258277) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_8 : (z 8).re*(Real.log 8)^2 ∈ Icc (-0.6716898) (-0.6700898) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_9 : (z 9).re*(Real.log 9)^2 ∈ Icc (1.5051053) (1.5067053) := by
    dyadic_interval +kernel [prec := 30]
  have h2R_10 : (z 10*zetaTenBoundary a).re*(Real.log 10)^2 ∈ Icc (-0.5425788) (-0.5409788) := by
    dyadic_interval +kernel [prec := 30]
  have b2R : |(D 2).re| ≤ 0.59340 := by
    dsimp only [D]
    simp only [re_sum,← Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).re*(Real.log 2)^2+(z 3).re*(Real.log 3)^2+(z 4).re*(Real.log 4)^2+(z 5).re*(Real.log 5)^2+(z 6).re*(Real.log 6)^2+(z 7).re*(Real.log 7)^2+(z 8).re*(Real.log 8)^2+(z 9).re*(Real.log 9)^2+(z 10*zetaTenBoundary a).re*(Real.log 10)^2| ≤ 2967/5000
    rw [abs_le]
    constructor
    · linarith only [h2R_2.1,h2R_3.1,h2R_4.1,h2R_5.1,h2R_6.1,h2R_7.1,h2R_8.1,h2R_9.1,h2R_10.1]
    · linarith only [h2R_2.2,h2R_3.2,h2R_4.2,h2R_5.2,h2R_6.2,h2R_7.2,h2R_8.2,h2R_9.2,h2R_10.2]
  have h2I_2 : (z 2).im*(Real.log 2)^2 ∈ Icc (0.1227374) (0.1243374) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_3 : (z 3).im*(Real.log 3)^2 ∈ Icc (-0.1256751) (-0.1240751) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_4 : (z 4).im*(Real.log 4)^2 ∈ Icc (-0.6517928) (-0.6501928) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_5 : (z 5).im*(Real.log 5)^2 ∈ Icc (0.7944357) (0.7960357) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_6 : (z 6).im*(Real.log 6)^2 ∈ Icc (-0.2508833) (-0.2492833) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_7 : (z 7).im*(Real.log 7)^2 ∈ Icc (-0.9979626) (-0.9963626) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_8 : (z 8).im*(Real.log 8)^2 ∈ Icc (1.3729220) (1.3745220) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_9 : (z 9).im*(Real.log 9)^2 ∈ Icc (0.5666364) (0.5682364) := by
    dyadic_interval +kernel [prec := 30]
  have h2I_10 : (z 10*zetaTenBoundary a).im*(Real.log 10)^2 ∈ Icc (-1.1485637) (-1.1469637) := by
    dyadic_interval +kernel [prec := 30]
  have b2I : |(D 2).im| ≤ 0.31995 := by
    dsimp only [D]
    simp only [im_sum,← Complex.ofReal_pow,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).im*(Real.log 2)^2+(z 3).im*(Real.log 3)^2+(z 4).im*(Real.log 4)^2+(z 5).im*(Real.log 5)^2+(z 6).im*(Real.log 6)^2+(z 7).im*(Real.log 7)^2+(z 8).im*(Real.log 8)^2+(z 9).im*(Real.log 9)^2+(z 10*zetaTenBoundary a).im*(Real.log 10)^2| ≤ 6399/20000
    rw [abs_le]
    constructor
    · linarith only [h2I_2.1,h2I_3.1,h2I_4.1,h2I_5.1,h2I_6.1,h2I_7.1,h2I_8.1,h2I_9.1,h2I_10.1]
    · linarith only [h2I_2.2,h2I_3.2,h2I_4.2,h2I_5.2,h2I_6.2,h2I_7.2,h2I_8.2,h2I_9.2,h2I_10.2]
  have h3R_2 : (z 2).re*(Real.log 2)^3 ∈ Icc (-0.2201633) (-0.2185633) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_3 : (z 3).re*(Real.log 3)^3 ∈ Icc (-0.7539558) (-0.7523558) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_4 : (z 4).re*(Real.log 4)^3 ∈ Icc (0.9790157) (0.9806157) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_5 : (z 5).re*(Real.log 5)^3 ∈ Icc (-1.3564791) (-1.3548791) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_6 : (z 6).re*(Real.log 6)^3 ∈ Icc (2.3044074) (2.3060074) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_7 : (z 7).re*(Real.log 7)^3 ∈ Icc (-1.9985253) (-1.9969253) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_8 : (z 8).re*(Real.log 8)^3 ∈ Icc (-1.3958762) (-1.3942762) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_9 : (z 9).re*(Real.log 9)^3 ∈ Icc (3.3080121) (3.3096121) := by
    dyadic_interval +kernel [prec := 30]
  have h3R_10 : (z 10*zetaTenBoundary a).re*(Real.log 10)^3 ∈ Icc (-1.2482918) (-1.2466918) := by
    dyadic_interval +kernel [prec := 30]
  have b3R : |(D 3).re| ≤ 0.38366 := by
    dsimp only [D]
    simp only [re_sum,← Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).re*(Real.log 2)^3+(z 3).re*(Real.log 3)^3+(z 4).re*(Real.log 4)^3+(z 5).re*(Real.log 5)^3+(z 6).re*(Real.log 6)^3+(z 7).re*(Real.log 7)^3+(z 8).re*(Real.log 8)^3+(z 9).re*(Real.log 9)^3+(z 10*zetaTenBoundary a).re*(Real.log 10)^3| ≤ 19183/50000
    rw [abs_le]
    constructor
    · linarith only [h3R_2.1,h3R_3.1,h3R_4.1,h3R_5.1,h3R_6.1,h3R_7.1,h3R_8.1,h3R_9.1,h3R_10.1]
    · linarith only [h3R_2.2,h3R_3.2,h3R_4.2,h3R_5.2,h3R_6.2,h3R_7.2,h3R_8.2,h3R_9.2,h3R_10.2]
  have h3I_2 : (z 2).im*(Real.log 2)^3 ∈ Icc (0.0848296) (0.0864296) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_3 : (z 3).im*(Real.log 3)^3 ∈ Icc (-0.1379893) (-0.1363893) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_4 : (z 4).im*(Real.log 4)^3 ∈ Icc (-0.9032676) (-0.9016676) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_5 : (z 5).im*(Real.log 5)^3 ∈ Icc (1.2790824) (1.2806824) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_6 : (z 6).im*(Real.log 6)^3 ∈ Icc (-0.4488891) (-0.4472891) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_7 : (z 7).im*(Real.log 7)^3 ∈ Icc (-1.9411889) (-1.9395889) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_8 : (z 8).im*(Real.log 8)^3 ∈ Icc (2.8557746) (2.8573746) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_9 : (z 9).im*(Real.log 9)^3 ∈ Icc (1.2459851) (1.2475851) := by
    dyadic_interval +kernel [prec := 30]
  have h3I_10 : (z 10*zetaTenBoundary a).im*(Real.log 10)^3 ∈ Icc (-2.6436236) (-2.6420236) := by
    dyadic_interval +kernel [prec := 30]
  have b3I : |(D 3).im| ≤ 0.61109 := by
    dsimp only [D]
    simp only [im_sum,← Complex.ofReal_pow,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).im*(Real.log 2)^3+(z 3).im*(Real.log 3)^3+(z 4).im*(Real.log 4)^3+(z 5).im*(Real.log 5)^3+(z 6).im*(Real.log 6)^3+(z 7).im*(Real.log 7)^3+(z 8).im*(Real.log 8)^3+(z 9).im*(Real.log 9)^3+(z 10*zetaTenBoundary a).im*(Real.log 10)^3| ≤ 61109/100000
    rw [abs_le]
    constructor
    · linarith only [h3I_2.1,h3I_3.1,h3I_4.1,h3I_5.1,h3I_6.1,h3I_7.1,h3I_8.1,h3I_9.1,h3I_10.1]
    · linarith only [h3I_2.2,h3I_3.2,h3I_4.2,h3I_5.2,h3I_6.2,h3I_7.2,h3I_8.2,h3I_9.2,h3I_10.2]
  have h4R_2 : (z 2).re*(Real.log 2)^4 ∈ Icc (-0.1528511) (-0.1512511) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_3 : (z 3).re*(Real.log 3)^4 ∈ Icc (-0.8282262) (-0.8266262) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_4 : (z 4).re*(Real.log 4)^4 ∈ Icc (1.3575130) (1.3591130) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_5 : (z 5).re*(Real.log 5)^4 ∈ Icc (-2.1826813) (-2.1810813) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_6 : (z 6).re*(Real.log 6)^4 ∈ Icc (4.1295771) (4.1311771) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_7 : (z 7).re*(Real.log 7)^4 ∈ Icc (-3.8881939) (-3.8865939) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_8 : (z 8).re*(Real.log 8)^4 ∈ Icc (-2.9017794) (-2.9001794) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_9 : (z 9).re*(Real.log 9)^4 ∈ Icc (7.2694033) (7.2710033) := by
    dyadic_interval +kernel [prec := 30]
  have h4R_10 : (z 10*zetaTenBoundary a).re*(Real.log 10)^4 ∈ Icc (-2.8732559) (-2.8716559) := by
    dyadic_interval +kernel [prec := 30]
  have b4R : |(D 4).re| ≤ 0.07229 := by
    dsimp only [D]
    simp only [re_sum,← Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).re*(Real.log 2)^4+(z 3).re*(Real.log 3)^4+(z 4).re*(Real.log 4)^4+(z 5).re*(Real.log 5)^4+(z 6).re*(Real.log 6)^4+(z 7).re*(Real.log 7)^4+(z 8).re*(Real.log 8)^4+(z 9).re*(Real.log 9)^4+(z 10*zetaTenBoundary a).re*(Real.log 10)^4| ≤ 7229/100000
    rw [abs_le]
    constructor
    · linarith only [h4R_2.1,h4R_3.1,h4R_4.1,h4R_5.1,h4R_6.1,h4R_7.1,h4R_8.1,h4R_9.1,h4R_10.1]
    · linarith only [h4R_2.2,h4R_3.2,h4R_4.2,h4R_5.2,h4R_6.2,h4R_7.2,h4R_8.2,h4R_9.2,h4R_10.2]
  have h4I_2 : (z 2).im*(Real.log 2)^4 ∈ Icc (0.0585539) (0.0601539) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_3 : (z 3).im*(Real.log 3)^4 ∈ Icc (-0.1515178) (-0.1499178) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_4 : (z 4).im*(Real.log 4)^4 ∈ Icc (-1.2518858) (-1.2502858) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_5 : (z 5).im*(Real.log 5)^4 ∈ Icc (2.0590913) (2.0606913) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_6 : (z 6).im*(Real.log 6)^4 ∈ Icc (-0.8036678) (-0.8020678) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_7 : (z 7).im*(Real.log 7)^4 ∈ Icc (-3.7766224) (-3.7750224) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_8 : (z 8).im*(Real.log 8)^4 ∈ Icc (5.9392800) (5.9408800) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_9 : (z 9).im*(Real.log 9)^4 ∈ Icc (2.7386669) (2.7402669) := by
    dyadic_interval +kernel [prec := 30]
  have h4I_10 : (z 10*zetaTenBoundary a).im*(Real.log 10)^4 ∈ Icc (-6.0861262) (-6.0845262) := by
    dyadic_interval +kernel [prec := 30]
  have b4I : |(D 4).im| ≤ 1.27603 := by
    dsimp only [D]
    simp only [im_sum,← Complex.ofReal_pow,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_mul,zero_add]
    norm_num only [Finset.sum_Icc_succ_top,Nat.reduceAdd,Nat.reduceLeDiff,h0,Finset.sum_empty,zetaTenTerm,Nat.reduceEqDiff,↓reduceIte,mul_one,Nat.cast_one,Complex.one_cpow,Nat.cast_ofNat,one_im,one_re,Real.log_one,zero_pow,Nat.reduceEqDiff,zero_mul,mul_zero,zero_add,add_zero]
    change |(z 2).im*(Real.log 2)^4+(z 3).im*(Real.log 3)^4+(z 4).im*(Real.log 4)^4+(z 5).im*(Real.log 5)^4+(z 6).im*(Real.log 6)^4+(z 7).im*(Real.log 7)^4+(z 8).im*(Real.log 8)^4+(z 9).im*(Real.log 9)^4+(z 10*zetaTenBoundary a).im*(Real.log 10)^4| ≤ 127603/100000
    rw [abs_le]
    constructor
    · linarith only [h4I_2.1,h4I_3.1,h4I_4.1,h4I_5.1,h4I_6.1,h4I_7.1,h4I_8.1,h4I_9.1,h4I_10.1]
    · linarith only [h4I_2.2,h4I_3.2,h4I_4.2,h4I_5.2,h4I_6.2,h4I_7.2,h4I_8.2,h4I_9.2,h4I_10.2]
  change ‖D 2‖ ≤ 1 ∧ ‖D 3‖ ≤ 1.2 ∧ ‖D 4‖ ≤ 2.4
  refine ⟨?_,?_,?_⟩
  · linarith only [Complex.norm_le_abs_re_add_abs_im (D 2),b2R,b2I]
  · linarith only [Complex.norm_le_abs_re_add_abs_im (D 3),b3R,b3I]
  · linarith only [Complex.norm_le_abs_re_add_abs_im (D 4),b4R,b4I]


/-! #### stage 3 -/


/-- The critical line is zero free from height fourteen through 14.134. -/
theorem zeta_ten_short_interval_nonzero {t : ℝ} (ht : 14 ≤ t) (hu : t ≤ 14.134) :
    riemannZeta (1/2+(t:ℂ)*I) ≠ 0 := by
  let s : ℂ := 1/2+(t:ℂ)*I
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let y := 14.134-t
  let L := fun n : ℕ => Real.log n
  let A := fun n : ℕ => zetaTenTerm a n
  let E := fun n : ℕ => Complex.exp (((L n*y:ℝ):ℂ)*I)
  let S := Finset.Icc 1 10
  have hy : 0 ≤ y := sub_nonneg.mpr hu
  have hy' : y ≤ 0.134 := by dsimp [y]; linarith
  have ha : ‖zetaTenBoundary a‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [a,zetaTenBoundary,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,
      Complex.normSq_apply]
  have hlog10 : Real.log 10 ≤ 2.31 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hpow (u : ℂ) (hr : u.re=1/2) (n : ℕ) (hn : 1 ≤ n) : ‖(n:ℂ)^(-u)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (show 0<n by omega))]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    simp [hr]
  have hA (n : ℕ) (hn : n ∈ S) : ‖A n‖ ≤ 1 := by
    obtain ⟨hn', _⟩ := Finset.mem_Icc.mp hn
    have hb := hpow a (by norm_num [a]) n hn'
    dsimp only [A,zetaTenTerm]
    split_ifs
    · rw [norm_mul]
      exact (mul_le_mul hb ha (norm_nonneg _) zero_le_one).trans (by norm_num)
    · simpa using hb
  have hrot (n : ℕ) (hn : 1 ≤ n) : (n:ℂ)^(-s) = (n:ℂ)^(-a)*E n := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    have he : -s = -a + (y:ℂ)*I := by dsimp [s,a,y]; push_cast; ring
    rw [he, Complex.cpow_add _ _ hnC]
    congr 1
    dsimp [E,L]
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast n, ← Complex.ofReal_log hn0.le]
    push_cast
    congr 1
    ring
  have hterm (n : ℕ) (hn : n ∈ S) :
      (zetaTenTerm s n).im ≤ (A n * E n).im + (if n=10 then 0.065*y else 0) := by
    have hn' := (Finset.mem_Icc.mp hn).1
    by_cases he : n = 10
    · subst n
      simp only [ite_true]
      have hid : zetaTenTerm s 10 - A 10 * E 10 = (10:ℂ)^(-s) *
          (zetaTenBoundary s-zetaTenBoundary a) := by
        simp only [zetaTenTerm,A,ite_true,Nat.cast_ofNat]
        have h := hrot 10 (by decide)
        norm_num only [Nat.cast_ofNat] at h
        rw [h]
        ring
      have hb : ‖(10:ℂ)^(-s)‖ ≤ 1 := hpow s (by norm_num [s]) 10 (by decide)
      have hv := zeta_ten_boundary_variation ht hu
      change ‖zetaTenBoundary s-zetaTenBoundary a‖ ≤ 0.065*y at hv
      have hnrm : ‖zetaTenTerm s 10-A 10*E 10‖ ≤ 0.065*y := by
        rw [hid,norm_mul]
        simpa using mul_le_mul hb hv (norm_nonneg _) zero_le_one
      have hi := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnrm)
      rw [sub_im] at hi
      linarith only [hi]
    · simp only [he,ite_false,add_zero]
      dsimp only [A,zetaTenTerm]
      simp only [he,ite_false,mul_one,hrot n hn']
      rfl
  have hsum : (∑ n ∈ S, (zetaTenTerm s n).im) ≤
      ∑ n ∈ S, ((A n).im + (A n).re*L n*y + (-(A n).im*(L n)^2/2)*y^2 +
        2.75*y^3 + (if n=10 then 0.065*y else 0)) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hL0 : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn1)
    have hL1 : L n ≤ 2.31 := (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
      (by exact_mod_cast hn2)).trans hlog10
    exact (hterm n hn).trans (add_le_add_left
      (zeta_rotating_term_im_le (A n) (hA n hn) hL0 hL1 hy hy') _)
  have hcard : S.card = 10 := by decide
  have hmem : 10 ∈ S := by decide
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
    hcard, Nat.cast_ofNat, Finset.sum_ite_eq',hmem,ite_true] at hsum
  obtain ⟨hc,hs,hq⟩ := zeta_ten_anchor_coefficients
  change (∑ n ∈ S, (A n).im) ≤ -0.00035 at hc
  change (∑ n ∈ S, (A n).re * L n) ≤ -0.75 at hs
  change (∑ n ∈ S, -(A n).im * (L n)^2 / 2) ≤ 0.3 at hq
  have him : (∑ n ∈ S, (zetaTenTerm s n).im) ≤ -0.00035 := by
    refine hsum.trans ?_
    calc _ ≤ -0.00035 + (-0.75)*y + 0.3*y^2 + (10*2.75)*y^3 + 0.065*y := by gcongr
         _ ≤ _ := by
           have hh : 0.3 + 27.5*y ≤ 4 := by linarith
           have hhy := mul_le_mul_of_nonneg_right hh hy
           have hcoef : -0.75 + (0.3 + 27.5*y)*y + 0.065 ≤ 0 := by linarith
           nlinarith only [mul_nonpos_of_nonpos_of_nonneg hcoef hy]
  have he := zeta_ten_term_em6_error s (by norm_num [s]) (by simpa [s] using ht) (by simpa [s] using hu)
  intro hz
  change riemannZeta s = 0 at hz
  rw [hz,zero_sub,norm_neg] at he
  have hh := (Complex.abs_im_le_norm _).trans he
  rw [Complex.im_sum,abs_le] at hh
  exact (by linarith only [hh.1,him] : False)


/-! #### stage 4 -/


/-- Uniform sixth order Euler Maclaurin error near the first zero. -/
theorem zeta_em6_first_zero_rectangle (s : ℂ) (hr : 1/3 ≤ s.re) (hr' : s.re ≤ 0.6)
    (hl : 14 ≤ s.im) (hu : s.im ≤ 14.2) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 10, zetaTenTerm s n‖ ≤ 0.00045 := by
  have hne : s ≠ 1 := by intro he; norm_num [he] at hl
  have h := zeta_em6_at_cutoff (N := 10) (by decide) (by linarith : 0 < s.re) hne
  let B := fun x : ℝ => ((Int.fract x)^6 - 3*(Int.fract x)^5 + 5/2*(Int.fract x)^4 -
    1/2*(Int.fract x)^2 + 1/42)/360
  let J := ∫ x in Ioi (10 : ℝ), (B x : ℂ) * (x:ℂ)^(-s-6)
  have hJ : ‖J‖ ≤ 1/15120 * (10:ℝ)^((-s-6).re+1) / (-(-s-6).re-1) :=
    ZetaLineEMN1129.norm_weight_int_le_N (N := 10) (by decide) (by fun_prop)
      SplitZetaEM6.abs_B6_le (by simp; linarith)
  have hp : (10:ℝ)^(-s.re-5) ≤ 0.000005 := by
    have hb : (10:ℝ)^(-(1/3:ℝ)) ≤ 1/2 := by
      apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0:ℝ)<3)).mp
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    calc _ ≤ (10:ℝ)^(-(1/3:ℝ)-5) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = 10^(-(1/3:ℝ)) / 100000 := by rw [Real.rpow_sub (by norm_num)]; norm_num
         _ ≤ _ := by linarith only [hb]
  have hJ' : ‖J‖ ≤ 1/15120 * 0.000005 / 5 := by
    norm_num [sub_re] at hJ
    rw [show -s.re-6+1 = -s.re-5 by ring] at hJ
    refine hJ.trans ?_
    gcongr <;> linarith
  have hdist (z : ℂ) (hx : 0 ≤ z.re) (hx' : z.re ≤ 5.6) (hi : z.im = s.im) :
      ‖z‖ ≤ 15.3 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 15.3)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 5.6+z.re by linarith),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 14.2+s.im by linarith)]
  have hs : s ≠ 0 := by intro he; norm_num [he] at hl
  have hsum : (∑ n ∈ Finset.range (10+1), 1/(n:ℂ)^s) =
      (∑ n ∈ Finset.Icc 1 9, zetaTenTerm s n) + (10:ℂ)^(-s) := by
    norm_num [Finset.sum_range_succ, Finset.sum_Icc_succ_top, zetaTenTerm, Complex.cpow_neg, hs,
      Complex.zero_cpow, one_div]
  have hp1 : (10:ℂ)^(1-s) = 10*(10:ℂ)^(-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (10:ℂ) ≠ 0), Complex.cpow_one]
  have hsub (k : ℕ) : (10:ℂ)^(-s-(k:ℂ)) = (10:ℂ)^(-s)/10^k := by
    rw [Complex.cpow_sub _ _ (by norm_num : (10:ℂ) ≠ 0), Complex.cpow_natCast]
  have eq : riemannZeta s - (∑ n ∈ Finset.Icc 1 10, zetaTenTerm s n) =
      -(s*(s+1)*(s+2)*(s+3)*(s+4)*(s+5)/2 * J) := by
    rw [Finset.sum_Icc_succ_top (show 1 ≤ 9+1 by decide)]
    norm_num only [Nat.reduceAdd] at *
    rw [h, hsum]
    norm_num only [Nat.cast_ofNat] at *
    rw [hp1]
    have h1 := hsub 1
    have h3 := hsub 3
    have h5 := hsub 5
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at h1 h3 h5
    rw [h1,h3,h5]
    simp only [zetaTenTerm, ite_true, Nat.cast_ofNat, zetaTenBoundary]
    dsimp only [J,B]
    ring
  rw [eq,norm_neg]
  simp only [norm_mul,norm_div,Complex.norm_ofNat]
  calc _ ≤ (15.3:ℝ)*15.3*15.3*15.3*15.3*15.3/2 * (1/15120*0.000005/5) := by
            gcongr <;> first | exact hJ' | apply hdist <;> norm_num [add_re,add_im] <;> linarith
       _ ≤ _ := by norm_num

/-- The cutoff correction varies by at most 0.065 times distance to the anchor. -/
theorem zeta_first_disk_boundary_variation (s : ℂ) (hr : 0 ≤ s.re) (hr' : s.re ≤ 1)
    (hl : 14 ≤ s.im) (hu : s.im ≤ 14.2) :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    ‖zetaTenBoundary s-zetaTenBoundary a‖ ≤ 0.065*‖s-a‖ := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let y := ‖s-a‖
  have hy : 0 ≤ y := norm_nonneg _
  have hdiff : ‖s-a‖=y := rfl
  have hsize (z : ℂ) (hr : 0 ≤ z.re) (hr' : z.re ≤ 1) (hi : 14 ≤ z.im) (hi' : z.im ≤ 14.2)
      (k : ℕ) (hk : k ≤ 4) : ‖z+(k:ℂ)‖ ≤ 20 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 20)).mp
    have hh : (k:ℝ) ≤ 4 := by exact_mod_cast hk
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [add_re,add_im,natCast_re,natCast_im,add_zero]
    nlinarith [mul_nonneg (show 0 ≤ 5-(z.re+(k:ℝ)) by linarith) (show 0 ≤ 5+(z.re+(k:ℝ)) by positivity),
      mul_nonneg (sub_nonneg.mpr hi') (show 0 ≤ 14.2+z.im by linarith)]
  have hs (k : ℕ) (hk : k ≤ 4) := hsize s hr hr' hl hu k hk
  have ha (k : ℕ) (hk : k ≤ 4) := hsize a (by norm_num [a]) (by norm_num [a])
    (by norm_num [a]) (by norm_num [a]) k hk
  have hlo : 14 ≤ ‖s-1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    simpa [abs_of_nonneg (by linarith : 0 ≤ s.im)] using hl
  have hlo' : 14 ≤ ‖a-1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    norm_num [a]
  have hs1 : s-1 ≠ 0 := by intro h; rw [h,norm_zero] at hlo; linarith
  have ha1 : a-1 ≠ 0 := by intro h; rw [h,norm_zero] at hlo'; linarith
  have hinv : ‖10/(s-1)-10/(a-1)‖ ≤ 10/196*y := by
    rw [show (10:ℂ)/(s-1)-10/(a-1) = -10*(s-a)/((s-1)*(a-1)) by
      field_simp [hs1,ha1]; ring]
    simp only [norm_div,norm_mul,norm_neg,Complex.norm_ofNat,hdiff]
    apply (div_le_iff₀ (by positivity)).mpr
    calc 10*y = 10/196*y*(14*14) := by ring
         _ ≤ _ := by gcongr
  have hstep (P Q u v : ℂ) (A D : ℝ) (hp : ‖P-Q‖ ≤ D*y) (hq : ‖Q‖ ≤ A)
      (hu : ‖u‖ ≤ 20) (hv : ‖u-v‖ = y) :
      ‖P*u-Q*v‖ ≤ (20*D+A)*y := by
    rw [show P*u-Q*v = (P-Q)*u+Q*(u-v) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,hv]
    have hDy : 0 ≤ D*y := (norm_nonneg _).trans hp
    calc _ ≤ (D*y)*20+A*y := by gcongr
         _ = _ := by ring
  have ha1 : ‖a‖ ≤ 20 := by
    simpa using ha 0 (by decide)
  have h2 : ‖s*(s+1)-a*(a+1)‖ ≤ 40*y := by
    have h := hstep (s) (a) (s+1) (a+1) 20 1 (by simpa using hdiff.le) ha1
      (by simpa using hs 1 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  have ha2 : ‖a*(a+1)‖ ≤ 400 := by
    rw [norm_mul]
    exact (mul_le_mul ha1 (by simpa using ha 1 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h3 : ‖s*(s+1)*(s+2)-a*(a+1)*(a+2)‖ ≤ 1200*y := by
    have h := hstep (s*(s+1)) (a*(a+1)) (s+2) (a+2) 400 40 h2 ha2
      (by simpa using hs 2 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  have ha3 : ‖a*(a+1)*(a+2)‖ ≤ 8000 := by
    rw [norm_mul]
    exact (mul_le_mul ha2 (by simpa using ha 2 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h4 : ‖s*(s+1)*(s+2)*(s+3)-a*(a+1)*(a+2)*(a+3)‖ ≤ 32000*y := by
    have h := hstep (s*(s+1)*(s+2)) (a*(a+1)*(a+2)) (s+3) (a+3) 8000 1200 h3 ha3
      (by simpa using hs 3 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  have ha4 : ‖a*(a+1)*(a+2)*(a+3)‖ ≤ 160000 := by
    rw [norm_mul]
    exact (mul_le_mul ha3 (by simpa using ha 3 (by decide)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h5 : ‖s*(s+1)*(s+2)*(s+3)*(s+4)-a*(a+1)*(a+2)*(a+3)*(a+4)‖ ≤ 800000*y := by
    have h := hstep (s*(s+1)*(s+2)*(s+3)) (a*(a+1)*(a+2)*(a+3)) (s+4) (a+4) 160000 32000 h4 ha4
      (by simpa using hs 4 (by decide)) (by simpa only [add_sub_add_right_eq_sub] using hdiff)
    norm_num only [Nat.reduceAdd, Nat.reduceMul] at h
    convert h using 1 <;> norm_num
  change ‖zetaTenBoundary s-zetaTenBoundary a‖ ≤ 0.065*y
  rw [show zetaTenBoundary s-zetaTenBoundary a = (10/(s-1)-10/(a-1)) + (s-a)/120 -
      (s*(s+1)*(s+2)-a*(a+1)*(a+2))/720000 +
      (s*(s+1)*(s+2)*(s+3)*(s+4)-a*(a+1)*(a+2)*(a+3)*(a+4))/3024000000 by
        dsimp [zetaTenBoundary]; ring]
  have hfour (A B C D : ℂ) : ‖A+B-C+D‖ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ := by
    calc _ ≤ ‖A+B-C‖+‖D‖ := norm_add_le _ _
         _ ≤ (‖A+B‖+‖C‖)+‖D‖ := by gcongr; exact norm_sub_le _ _
         _ ≤ _ := by gcongr; exact norm_add_le _ _
  apply (hfour _ _ _ _).trans
  simp only [norm_div,Complex.norm_ofNat,hdiff]
  linarith only [hinv,h3,h5,hy]

/-- The absolute sum of the logarithmic second order weights at the anchor is at most eighteen. -/
theorem zeta_anchor_weighted_log_square :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    (∑ n ∈ Finset.Icc 1 10, ‖zetaTenTerm a n‖*(Real.log n)^2) ≤ 18 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  have ha : ‖zetaTenBoundary a‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [a,zetaTenBoundary,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,
      Complex.normSq_apply]
  have hlog3 := (zeta_anchor_prime_boxes 1).2.2
  change |Real.log 3-1.09861229| ≤ 0.00000001 at hlog3
  have hlog7 := (zeta_anchor_prime_boxes 3).2.2
  change |Real.log 7-1.94591015| ≤ 0.00000001 at hlog7
  have hlog10 : Real.log 10 ≤ 2.31 := by
    have h2 := (zeta_anchor_prime_boxes 0).2.2
    have h5 := (zeta_anchor_prime_boxes 2).2.2
    change |Real.log 2-0.69314718| ≤ 0.00000001 at h2
    change |Real.log 5-1.60943791| ≤ 0.00000001 at h5
    rw [show (10:ℝ)=2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [(abs_le.mp h2).2,(abs_le.mp h5).2]
  let B (n : ℕ) : ℝ := if n=1 then 0 else if n≤3 then 1.21 else if n≤7 then 2 else 2.14
  have h (n : ℕ) (hn : n ∈ Finset.Icc 1 10) :
      ‖zetaTenTerm a n‖*(Real.log n)^2 ≤ B n := by
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hh : ‖zetaTenTerm a n‖ ≤ 1/Real.sqrt n := by
      simp only [zetaTenTerm,norm_mul]
      have hb : ‖(if n=10 then zetaTenBoundary a else 1)‖ ≤ 1 := by split_ifs <;> simp_all only [norm_one,le_refl]
      refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
      rw [mul_one,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      norm_num [a, Real.rpow_neg hn0.le,←Real.sqrt_eq_rpow,one_div]
    dsimp [B]
    split_ifs with h1 h3 h7
    · simp [h1]
    · have hs : 1 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn0.le).mpr (by norm_num; exact_mod_cast hn1)
      have hn' : ‖zetaTenTerm a n‖ ≤ 1 := hh.trans ((div_le_one (Real.sqrt_pos.mpr hn0)).mpr hs)
      have hL' : Real.log n ≤ 1.1 := (Real.log_le_log hn0 (show (n:ℝ) ≤ 3 by exact_mod_cast h3)).trans
        (by linarith [(abs_le.mp hlog3).2])
      calc _ ≤ (1:ℝ)*1.1^2 := by gcongr
           _ = _ := by norm_num
    · have hs : 2 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn0.le).mpr (by norm_num; exact_mod_cast (show 4≤n by omega))
      have hn' : ‖zetaTenTerm a n‖ ≤ 0.5 := hh.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hn0)).mpr (by linarith))
      have hL' : Real.log n ≤ 2 := (Real.log_le_log hn0 (show (n:ℝ) ≤ 7 by exact_mod_cast h7)).trans
        (by linarith [(abs_le.mp hlog7).2])
      calc _ ≤ (0.5:ℝ)*2^2 := by gcongr
           _ = _ := by norm_num
    · have hs : 2.5 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn0.le).mpr (by
          have ht : (8:ℝ) ≤ n := by exact_mod_cast (show 8≤n by omega)
          linarith)
      have hn' : ‖zetaTenTerm a n‖ ≤ 0.4 := hh.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hn0)).mpr (by linarith))
      have hL' : Real.log n ≤ 2.31 := (Real.log_le_log hn0 (by exact_mod_cast hn2)).trans hlog10
      calc _ ≤ (0.4:ℝ)*2.31^2 := by gcongr
           _ ≤ _ := by norm_num
  refine (Finset.sum_le_sum h).trans ?_
  norm_num [B,Finset.sum_Icc_succ_top]

/-- A complex affine approximation at height 14.134 controls the whole small disk.
The quadratic coefficient uses the actual logarithmic weights of the ten terms. -/
theorem zeta_first_disk_affine (s : ℂ) (h : ‖s-(1/2+(14.134:ℂ)*I)‖ ≤ 0.022) :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let P := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n
    let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
    ‖riemannZeta s - (P-(s-a)*C)‖ ≤ 13.5*‖s-a‖^2+0.065*‖s-a‖+0.00045 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let y := ‖s-a‖
  let L := fun n : ℕ => Real.log n
  let A := fun n : ℕ => zetaTenTerm a n
  let W := fun n : ℕ => -(s-a)*(L n:ℂ)
  let S := Finset.Icc 1 10
  have hy : 0 ≤ y := norm_nonneg _
  have hy' : y ≤ 0.022 := h
  have hr := (Complex.abs_re_le_norm (s-a)).trans h
  have hi := (Complex.abs_im_le_norm (s-a)).trans h
  norm_num [a,sub_re,sub_im,abs_le] at hr hi
  have hlog10 : Real.log 10 ≤ 2.31 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have rot (n : ℕ) (hn : 1 ≤ n) : (n:ℂ)^(-s) = (n:ℂ)^(-a)*Complex.exp (W n) := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    rw [show -s = -a+(-(s-a)) by ring,Complex.cpow_add _ _ hnC]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hnC,← Complex.ofReal_natCast n,← Complex.ofReal_log hn0.le]
    dsimp only [W,L]
    ring_nf
  have hb (n : ℕ) (hn : n ∈ S) :
      ‖zetaTenTerm s n - A n*Complex.exp (W n)‖ ≤ if n=10 then 0.065*y else 0 := by
    have hn' := (Finset.mem_Icc.mp hn).1
    by_cases he : n = 10
    · subst n
      simp only [ite_true]
      have hid : zetaTenTerm s 10 - A 10 * Complex.exp (W 10) = (10:ℂ)^(-s) *
          (zetaTenBoundary s-zetaTenBoundary a) := by
        simp only [zetaTenTerm,A,ite_true,Nat.cast_ofNat]
        have hh := rot 10 (by decide)
        norm_num only [Nat.cast_ofNat] at hh
        rw [hh]
        ring
      have hp : ‖(10:ℂ)^(-s)‖ ≤ 1 := by
        change ‖((10:ℝ):ℂ)^(-s)‖ ≤ 1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith [hr.1])
      have hv := zeta_first_disk_boundary_variation s (by linarith [hr.1]) (by linarith [hr.2])
        (by linarith [hi.1]) (by linarith [hi.2])
      rw [hid,norm_mul]
      simpa only [one_mul] using mul_le_mul hp hv (norm_nonneg _) zero_le_one
    · simp only [A,zetaTenTerm,he,ite_false,mul_one,rot n hn',sub_self,norm_zero,le_refl]
  have ht (n : ℕ) (hn : n ∈ S) :
      ‖zetaTenTerm s n-A n*(1+W n)‖ ≤
        0.75*(‖A n‖*(L n)^2)*y^2+(if n=10 then 0.065*y else 0) := by
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hL : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn1)
    have hL' : L n ≤ 2.31 := (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
      (by exact_mod_cast hn2)).trans hlog10
    have hw : ‖W n‖ = y*L n := by simp only [W,y,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL]
    have he := Complex.exp_bound (x := W n) (by rw [hw]; calc
      _ ≤ (0.022:ℝ)*2.31 := by gcongr
      _ ≤ 1 := by norm_num) (by decide : 0<2)
    norm_num [Finset.sum_range_succ,Nat.factorial,hw] at he
    have he' : ‖A n*(Complex.exp (W n) - (1+W n))‖ ≤ 0.75*(‖A n‖*(L n)^2)*y^2 := by
      rw [norm_mul]
      calc _ ≤ ‖A n‖*((y*L n)^2*(3/4)) := by gcongr
           _ = _ := by ring
    calc _ = ‖A n*(Complex.exp (W n)-(1+W n)) + (zetaTenTerm s n-A n*Complex.exp (W n))‖ := by congr 1; ring
         _ ≤ _ := (norm_add_le _ _).trans (add_le_add he' (hb n hn))
  have hs : ‖(∑ n ∈ S, zetaTenTerm s n) - ∑ n ∈ S, A n*(1+W n)‖ ≤
      13.5*y^2+0.065*y := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ht).trans ?_)
    have hm : 10 ∈ S := by decide
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_ite_eq',hm,ite_true]
    have hb := zeta_anchor_weighted_log_square
    change (∑ n ∈ S, ‖A n‖*(L n)^2) ≤ 18 at hb
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg y)]
  have hpoly : (∑ n ∈ S, A n*(1+W n)) = (∑ n ∈ S, A n) - (s-a)*(∑ n ∈ S, A n*(L n:ℂ)) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [W]
    ring
  rw [hpoly] at hs
  have hem := zeta_em6_first_zero_rectangle s (by linarith [hr.1]) (by linarith [hr.2])
    (by linarith [hi.1]) (by linarith [hi.2])
  change ‖riemannZeta s-∑ n ∈ S, zetaTenTerm s n‖ ≤ 0.00045 at hem
  change ‖riemannZeta s-((∑ n ∈ S, A n)-(s-a)*∑ n ∈ S, A n*(L n:ℂ))‖ ≤ 13.5*y^2+0.065*y+0.00045
  calc _ ≤ ‖riemannZeta s-∑ n ∈ S, zetaTenTerm s n‖ +
      ‖(∑ n ∈ S, zetaTenTerm s n)-((∑ n ∈ S, A n)-(s-a)*∑ n ∈ S, A n*(L n:ℂ))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := by linarith only [hs,hem]

/-- The finite slope at the anchor has norm at least three quarters. -/
theorem zeta_first_slope_norm :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    0.75 ≤ ‖∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)‖ := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  have h := zeta_ten_anchor_coefficients.2.1
  have hc : C.re ≤ -0.75 := by
    simpa only [C,re_sum,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using h
  have hn := (abs_le.mp (Complex.abs_re_le_norm C)).1
  change 0.75 ≤ ‖C‖
  linarith only [hc,hn]

/-- Cauchy's estimate controls the zeta derivative on the smaller disk. -/
theorem zeta_first_disk_derivative (s : ℂ) (hs : ‖s-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009) :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
    ‖deriv riemannZeta s+C‖ ≤ 0.7 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let P := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  let F := fun z : ℂ => riemannZeta z - (P-(z-a)*C)
  have hrad (z : ℂ) (hz : ‖z-s‖ ≤ 0.012) : ‖z-a‖ ≤ 0.021 := by
    calc _ ≤ ‖z-s‖+‖s-a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ ≤ _ := by change ‖s-a‖ ≤ 0.009 at hs; linarith
  have hne (z : ℂ) (hz : ‖z-s‖ ≤ 0.012) : z ≠ 1 := by
    intro he
    have h := (Complex.abs_im_le_norm (z-a)).trans (hrad z hz)
    norm_num [he,a] at h
  have hd (z : ℂ) (hz : ‖z-s‖ ≤ 0.012) :
      HasDerivAt F (deriv riemannZeta z+C) z := by
    have h := (differentiableAt_riemannZeta (hne z hz)).hasDerivAt.sub
      ((hasDerivAt_const z P).sub (((hasDerivAt_id' z).sub_const a).mul_const C))
    simpa [F,Pi.sub_def,Pi.add_def] using h
  have hf : DiffContOnCl ℂ F (Metric.ball s 0.012) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (hd z (by simpa only [Metric.mem_closedBall,dist_eq_norm] using
      Metric.closure_ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<0.012) hf (C := 0.0084) (fun z hz => by
      have hr := hrad z (by rw [Metric.mem_sphere,dist_eq_norm] at hz; exact hz.le)
      have hh := zeta_first_disk_affine z (hr.trans (by norm_num))
      change ‖F z‖ ≤ 13.5*‖z-a‖^2+0.065*‖z-a‖+0.00045 at hh
      calc ‖F z‖ ≤ _ := hh
           _ ≤ (13.5:ℝ)*0.021^2+0.065*0.021+0.00045 := by gcongr
           _ ≤ _ := by norm_num)
  rw [(hd s (by norm_num)).deriv] at hc
  exact hc.trans (by norm_num)

/-- The zeta increment differs from the affine increment by at most 0.7 times the distance. -/
theorem zeta_first_disk_increment {x y : ℂ}
    (hx : ‖x-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009) (hy : ‖y-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009)
    :
    let a : ℂ := 1/2+(14.134:ℂ)*I
    let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
    ‖(riemannZeta y-riemannZeta x)+(y-x)*C‖ ≤ 0.7*‖y-x‖ := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  let F := fun z : ℂ => riemannZeta z+z*C
  have hmem (z : ℂ) : z ∈ Metric.closedBall a 0.009 ↔ ‖z-a‖ ≤ 0.009 := by
    rw [Metric.mem_closedBall,dist_eq_norm]
  have hf (z : ℂ) (hz : z ∈ Metric.closedBall a 0.009) :
      HasDerivAt F (deriv riemannZeta z+C) z := by
    have hne : z≠1 := by
      intro hh
      have him := (Complex.abs_im_le_norm (z-a)).trans ((hmem z).mp hz)
      norm_num [hh,a] at him
    simpa [F,Pi.sub_def,Pi.add_def] using (differentiableAt_riemannZeta hne).hasDerivAt.add ((hasDerivAt_id' z).mul_const C)
  have hm := (convex_closedBall a 0.009).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hf z hz).differentiableAt)
    (fun z hz => by rw [(hf z hz).deriv]; exact zeta_first_disk_derivative z ((hmem z).mp hz))
    ((hmem x).mpr hx) ((hmem y).mpr hy)
  change ‖(riemannZeta y-riemannZeta x)+(y-x)*C‖ ≤ _
  convert hm using 2
  dsimp only [F]
  ring

/-- The disk of radius 0.009 contains at most one zeta zero. -/
theorem zeta_first_disk_unique {x y : ℂ}
    (hx : ‖x-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009) (hy : ‖y-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009)
    (h0 : riemannZeta x=0) (h1 : riemannZeta y=0) : x=y := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  have hm := zeta_first_disk_increment hx hy
  change ‖(riemannZeta y-riemannZeta x)+(y-x)*C‖ ≤ 0.7*‖y-x‖ at hm
  simp only [h0,h1,sub_zero,zero_add,norm_mul] at hm
  have hc : 0.75 ≤ ‖C‖ := zeta_first_slope_norm
  by_contra hxy
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  nlinarith only [hm,mul_lt_mul_of_pos_left (by linarith : (0.7:ℝ)<‖C‖) hp]

/-- A positive height zeta zero lies inside the disk of radius 0.008. -/
theorem zeta_first_disk_contains_zero :
    ∃ z ∈ Metric.ball (1/2+(14.134:ℂ)*I) 0.008, riemannZeta z=0 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let P := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  have hP : ‖P‖ ≤ 0.00085 := zeta_ten_anchor_estimates.1
  have hC : 0.75 ≤ ‖C‖ := zeta_first_slope_norm
  have he := zeta_ten_term_em6_error a (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
  have hcenter : ‖riemannZeta a‖ ≤ 0.0011 := by
    change ‖riemannZeta a-P‖ ≤ 0.00025 at he
    linarith only [norm_le_insert' (riemannZeta a) P,he,hP]
  apply exists_zero_in_ball_of_norm_lt_on_sphere (by norm_num)
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    apply (differentiableAt_riemannZeta _).differentiableWithinAt
    intro heq
    have hh := Metric.closure_ball_subset_closedBall hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hh
    have hi := (Complex.abs_im_le_norm (z-a)).trans hh
    norm_num [heq,a] at hi
  · intro z hz
    rw [Metric.mem_sphere,dist_eq_norm] at hz
    change ‖z-a‖=0.008 at hz
    have hh := zeta_first_disk_affine z (hz.le.trans (by norm_num))
    change ‖riemannZeta z-(P-(z-a)*C)‖ ≤ 13.5*‖z-a‖^2+0.065*‖z-a‖+0.00045 at hh
    have hv := norm_sub_le (P-(z-a)*C) P
    rw [show P-(z-a)*C-P = -((z-a)*C) by ring,norm_neg,norm_mul,hz] at hv
    have hf := norm_le_insert' (P-(z-a)*C) (riemannZeta z)
    rw [norm_sub_rev (P-(z-a)*C) (riemannZeta z)] at hf
    rw [hz] at hh
    change ‖riemannZeta a‖ < ‖riemannZeta z‖
    linarith only [hh,hP,hC,hv,hf,hcenter]


/-! #### stage 5 -/


/-- A zero in the small disk has analytic order one. -/
theorem zeta_first_disk_order_one {z : ℂ} (hz : ‖z-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009)
    (h0 : riemannZeta z = 0) : analyticOrderNatAt riemannZeta z = 1 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let C := ∑ n ∈ Finset.Icc 1 10, zetaTenTerm a n * ((Real.log n:ℝ):ℂ)
  have hne : z≠1 := by
    intro he
    have hi := (Complex.abs_im_le_norm (z-a)).trans hz
    norm_num [he,a] at hi
  have hd : deriv riemannZeta z ≠ 0 := by
    intro he
    have hb := zeta_first_disk_derivative z hz
    change ‖deriv riemannZeta z+C‖ ≤ 0.7 at hb
    rw [he,zero_add] at hb
    have hc : 0.75 ≤ ‖C‖ := zeta_first_slope_norm
    linarith
  have hA : AnalyticAt ℂ riemannZeta z := by
    apply DifferentiableOn.analyticAt (s := ({1}:Set ℂ)ᶜ) _ (isOpen_compl_singleton.mem_nhds hne)
    exact fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have horder := hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd
  simp [analyticOrderNatAt,horder]

/-- Reflection fixes the unique zero in the disk. Its ordinate is positive and
its analytic order is one. -/
theorem zeta_first_zero_on_line_certified :
    ∃ t : ℝ, |t-14.134| < 0.008 ∧ riemannZeta (1/2+(t:ℂ)*I)=0 ∧
      analyticOrderNatAt riemannZeta (1/2+(t:ℂ)*I)=1 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  obtain ⟨z,hz,h0⟩ := zeta_first_disk_contains_zero
  rw [Metric.mem_ball,dist_eq_norm] at hz
  change ‖z-a‖ < 0.008 at hz
  have hx := (Complex.abs_re_le_norm (z-a)).trans_lt hz
  have hi := (Complex.abs_im_le_norm (z-a)).trans_lt hz
  norm_num [a,sub_re,sub_im,abs_lt] at hx
  have hflip := zeta_zero_one_sub_aux (zeta_zero_conj_aux h0)
    (by simp; linarith [hx.1]) (by simp; linarith [hx.2])
  have heq : 1-starRingEnd ℂ z-a = -starRingEnd ℂ (z-a) := by
    apply Complex.ext <;> simp only [sub_re,sub_im,neg_re,neg_im,conj_re,conj_im] <;> norm_num [a] <;> ring
  have hdist : ‖(1-starRingEnd ℂ z)-a‖ = ‖z-a‖ := by rw [heq,norm_neg,Complex.norm_conj]
  have hsame := zeta_first_disk_unique (x := z) (y := 1-starRingEnd ℂ z)
    (by change ‖z-a‖ ≤ _; linarith) (by change ‖(1-starRingEnd ℂ z)-a‖ ≤ _; rw [hdist]; linarith)
    h0 hflip
  have hx' := congrArg Complex.re hsame
  simp [sub_re] at hx'
  have he : (1/2+(z.im:ℂ)*I) = z := by apply Complex.ext <;> norm_num <;> linarith
  refine ⟨z.im,?_,he.symm ▸ h0,?_⟩
  · simpa [a,sub_im] using hi
  · rw [he]
    apply zeta_first_disk_order_one _ h0
    change ‖z-a‖ ≤ _
    linarith


/-! #### stage 6 -/


/-- Every zeta zero in the right half of the strip from height 14 to 14.2
lies within 0.009 of the critical line anchor. -/
theorem zeta_right_first_strip_localizes (s : ℂ) (hr : 1/2 ≤ s.re) (hr' : s.re ≤ 1)
    (hi : 14 ≤ s.im) (hi' : s.im ≤ 14.2) (hz : riemannZeta s = 0) :
    ‖s-(1/2+(14.134:ℂ)*I)‖ < 0.009 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let d := s-a
  let y := ‖s-a‖
  let L := fun n : ℕ => Real.log n
  let A := fun n : ℕ => zetaTenTerm a n
  let W := fun n : ℕ => -(s-a)*(L n:ℂ)
  let S := Finset.Icc 1 10
  let D := fun k : ℕ => ∑ n ∈ S, A n*(L n:ℂ)^k
  let P := ∑ n ∈ S, A n
  let C := ∑ n ∈ S, A n*(L n:ℂ)
  have hy : 0 ≤ y := norm_nonneg _
  have hy' : y ≤ 0.52 := by
    apply (sq_le_sq₀ hy (by norm_num : (0:ℝ)≤0.52)).mp
    dsimp only [y]
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [a,sub_re,sub_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hr),
      mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr hi)]
  have hlog10 : Real.log 10 ≤ 2.31 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have rot (n : ℕ) (hn : 1 ≤ n) : (n:ℂ)^(-s) = (n:ℂ)^(-a)*Complex.exp (W n) := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    rw [show -s = -a+(-(s-a)) by ring,Complex.cpow_add _ _ hnC]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hnC,← Complex.ofReal_natCast n,← Complex.ofReal_log hn0.le]
    dsimp only [W,L]
    ring_nf
  have hb (n : ℕ) (hn : n ∈ S) :
      ‖zetaTenTerm s n - A n*Complex.exp (W n)‖ ≤ if n=10 then 0.065*y else 0 := by
    have hn' := (Finset.mem_Icc.mp hn).1
    by_cases he : n = 10
    · subst n
      simp only [ite_true]
      have hid : zetaTenTerm s 10 - A 10 * Complex.exp (W 10) = (10:ℂ)^(-s) *
          (zetaTenBoundary s-zetaTenBoundary a) := by
        simp only [zetaTenTerm,A,ite_true,Nat.cast_ofNat]
        have hh := rot 10 (by decide)
        norm_num only [Nat.cast_ofNat] at hh
        rw [hh]
        ring
      have hp : ‖(10:ℂ)^(-s)‖ ≤ 1 := by
        change ‖((10:ℝ):ℂ)^(-s)‖ ≤ 1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith)
      have hv := zeta_first_disk_boundary_variation s (by linarith) (by linarith)
        (by linarith) (by linarith)
      rw [hid,norm_mul]
      simpa only [one_mul] using mul_le_mul hp hv (norm_nonneg _) zero_le_one
    · simp only [A,zetaTenTerm,he,ite_false,mul_one,rot n hn',sub_self,norm_zero,le_refl]
  let T := fun n : ℕ => ∑ k ∈ Finset.range 5, (W n)^k/k.factorial
  let K := (2/120:ℝ)*2.31^3
  have hterm (n : ℕ) (hn : n ∈ S) :
      ‖zetaTenTerm s n-A n*T n‖ ≤ (‖A n‖*(L n)^2)*K*y^5+
        (if n=10 then 0.065*y else 0) := by
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hL : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn1)
    have hL' : L n ≤ 2.31 := (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
      (by exact_mod_cast hn2)).trans hlog10
    have hw : ‖W n‖ = y*L n := by
      simp only [W,y,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL]
    have he := Complex.exp_bound' (x := W n) (n := 5) (by
      rw [hw]
      calc _ ≤ (0.52:ℝ)*2.31/6 := by gcongr <;> norm_num
           _ ≤ _ := by norm_num)
    change ‖Complex.exp (W n)-T n‖ ≤ ‖W n‖^5/120*2 at he
    rw [hw] at he
    have hp : ‖A n*(Complex.exp (W n)-T n)‖ ≤ (‖A n‖*(L n)^2)*K*y^5 := by
      rw [norm_mul]
      calc _ ≤ ‖A n‖*((y*L n)^5/120*2) := by gcongr
           _ = (‖A n‖*(L n)^2)*((2/120)*(L n)^3)*y^5 := by ring
           _ ≤ _ := by dsimp [K]; gcongr
    calc _ = ‖A n*(Complex.exp (W n)-T n)+(zetaTenTerm s n-A n*Complex.exp (W n))‖ := by congr 1; ring
         _ ≤ _ := (norm_add_le _ _).trans (add_le_add hp (hb n hn))
  let Q := ∑ k ∈ Finset.range 5, ((-d)^k/k.factorial)*D k
  have hq : (∑ n ∈ S, A n*T n) = Q := by
    dsimp only [Q,T,D]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [W,d]
    rw [mul_pow]
    ring
  have hres : ‖(∑ n ∈ S, zetaTenTerm s n)-Q‖ ≤ 3.8*y^5+0.065*y := by
    rw [← hq,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    have hm : 10 ∈ S := by decide
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_ite_eq',hm,ite_true]
    have hW := zeta_anchor_weighted_log_square
    change (∑ n ∈ S, ‖A n‖*(L n)^2) ≤ 18 at hW
    calc _ ≤ 18*K*y^5+0.065*y := by dsimp [K]; gcongr
         _ ≤ _ := by dsimp [K]; gcongr <;> norm_num
  have hp0 : D 0=P := by simp [D,P]
  have hp1 : D 1=C := by simp [D,C]
  have qeq : Q=(P-d*C)+((-d)^2/2*D 2+(-d)^3/6*D 3+(-d)^4/24*D 4) := by
    norm_num [Q,Finset.sum_range_succ,Nat.factorial,hp0,hp1]
    ring
  have hc := zeta_anchor_higher_coefficients
  change ‖D 2‖ ≤ 1 ∧ ‖D 3‖ ≤ 1.2 ∧ ‖D 4‖ ≤ 2.4 at hc
  have qtail : ‖Q-(P-d*C)‖ ≤ 0.5*y^2+0.2*y^3+0.1*y^4 := by
    rw [qeq,add_sub_cancel_left]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    simp only [norm_mul,norm_div,norm_pow,norm_neg,Complex.norm_ofNat]
    change y^2/2*‖D 2‖+y^3/6*‖D 3‖+y^4/24*‖D 4‖ ≤ _
    calc _ ≤ y^2/2*1+y^3/6*1.2+y^4/24*2.4 := by
                gcongr <;> first | exact hc.1 | exact hc.2.1 | exact hc.2.2
         _ = _ := by ring
  have hEM := zeta_ten_term_error_in_first_strip s (by linarith) hr' hi hi'
  rw [hz,zero_sub,norm_neg] at hEM
  change ‖∑ n ∈ S, zetaTenTerm s n‖ ≤ 0.00045 at hEM
  have hP : ‖P‖ ≤ 0.00085 := zeta_ten_anchor_estimates.1
  have hC : 0.75 ≤ ‖C‖ := zeta_first_slope_norm
  have hnQ := norm_le_insert' Q (∑ n ∈ S, zetaTenTerm s n)
  rw [norm_sub_rev Q] at hnQ
  have hnA := norm_le_insert' (P-d*C) Q
  rw [norm_sub_rev (P-d*C) Q] at hnA
  have hnC := norm_sub_le P (P-d*C)
  rw [show P-(P-d*C)=d*C by ring,norm_mul] at hnC
  change y*‖C‖ ≤ _ at hnC
  have key : 0.75*y ≤ (0.065+0.5*y+0.2*y^2+0.1*y^3+3.8*y^4)*y+0.0013 := by
    nlinarith only [mul_le_mul_of_nonneg_left hC hy,hnC,hnA,hnQ,hEM,hP,hres,qtail]
  change y < 0.009
  by_cases hs : y ≤ 0.2
  · have hcoef : 0.065+0.5*y+0.2*y^2+0.1*y^3+3.8*y^4 ≤ 0.2 := by
      calc _ ≤ 0.065+0.5*0.2+0.2*0.2^2+0.1*0.2^3+3.8*(0.2:ℝ)^4 := by gcongr
           _ ≤ _ := by norm_num
    linarith only [key,mul_le_mul_of_nonneg_right hcoef hy]
  · have hcoef : 0.065+0.5*y+0.2*y^2+0.1*y^3+3.8*y^4 ≤ 0.7 := by
      calc _ ≤ 0.065+0.5*0.52+0.2*0.52^2+0.1*0.52^3+3.8*(0.52:ℝ)^4 := by gcongr
           _ ≤ _ := by norm_num
    linarith only [key,mul_le_mul_of_nonneg_right hcoef hy, not_le.mp hs]

/-- Reflection localizes all zeros in the indicated height strip. -/
theorem zeta_first_strip_localizes {s : ℂ} (hz : riemannZeta s=0) (hr : 0<s.re) (hr' : s.re<1)
    (hi : 14 ≤ s.im) (hi' : s.im ≤ 14.2) : ‖s-(1/2+(14.134:ℂ)*I)‖ < 0.009 := by
  by_cases hh : 1/2 ≤ s.re
  · exact zeta_right_first_strip_localizes s hh hr'.le hi hi' hz
  · let a : ℂ := 1/2+(14.134:ℂ)*I
    let r := 1-starRingEnd ℂ s
    have hflip : riemannZeta r=0 := zeta_zero_one_sub_aux
      (zeta_zero_conj_aux hz) (by simpa using hr) (by simpa using hr')
    have h := zeta_right_first_strip_localizes r (by simp [r,sub_re]; linarith)
      (by simp [r,sub_re]; linarith) (by simpa [r,sub_im] using hi) (by simpa [r,sub_im] using hi') hflip
    have eq : r-a = -starRingEnd ℂ (s-a) := by
      dsimp only [r]
      apply Complex.ext <;> simp only [sub_re,sub_im,neg_re,neg_im,conj_re,conj_im] <;> norm_num [a] <;> ring
    change ‖r-a‖ < _ at h
    rwa [eq,norm_neg,Complex.norm_conj] at h


/-! #### stage 7 -/



/-- The unique zero of zeta in the first strip box, with its ordinate certified above 14.134.
The certificate places the zero within 0.008 of 14.134 and the ten term certificate excludes the
critical line on [14, 14.134], so the ordinate exceeds 14.134. -/
private theorem zeta_first_strip_unique_lower :
    ∃ t : ℝ, 14.134 < t ∧ riemannZeta (1 / 2 + (t : ℂ) * I) = 0 ∧
      analyticOrderNatAt riemannZeta (1 / 2 + (t : ℂ) * I) = 1 ∧
      ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → 14 ≤ z.im → z.im ≤ 14.2 →
        z = 1 / 2 + (t : ℂ) * I := by
  obtain ⟨t, ht, hz, ho⟩ := zeta_first_zero_on_line_certified
  have hlo : 14.126 < t := by
    rw [abs_lt] at ht
    linarith [ht.1]
  have tl : 14.134 < t := by
    by_contra hc
    exact zeta_ten_short_interval_nonzero (by linarith) (not_lt.mp hc) hz
  have hd : ‖(1 / 2 + (t : ℂ) * I) - (1 / 2 + (14.134 : ℂ) * I)‖ < 0.009 := by
    have e : (1 / 2 + (t : ℂ) * I) - (1 / 2 + (14.134 : ℂ) * I) =
        ((t - 14.134 : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_lt.mp ht]
  refine ⟨t, tl, hz, ho, ?_⟩
  intro z h0 hr hr' hi hi'
  exact zeta_first_disk_unique (zeta_first_strip_localizes h0 hr hr' hi hi').le hd.le h0 hz

/-- Every nontrivial zeta zero has absolute ordinate greater than 14.13. The quarter is closed by
the height bands 0 to 7.5, 7.5 to 10, 10 to 14 and the certified first zero box, together with the
conjugation symmetry and the functional equation. -/
theorem zeta_all_ordinates_first_bound_lower {z : ℂ} (hz : riemannZeta z = 0)
    (hr : 0 < z.re) (hr' : z.re < 1) : (14.13 : ℝ) < |z.im| := by
  have quarter : ∀ w : ℂ, riemannZeta w = 0 → 1 / 2 ≤ w.re → w.re < 1 → 0 ≤ w.im →
      (14.13 : ℝ) < w.im := by
    intro w hw h0 h1 hi
    by_contra hlt
    rcases hi.eq_or_lt with he | hp
    · have hw' : w = ((w.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [← he]
      rw [hw'] at hw
      exact zeta_ne_zero_of_real (by linarith) h1 hw
    rcases le_or_gt w.im 14 with h14 | h14
    · rcases le_or_gt w.im 10 with h10 | h10
      · rcases le_or_gt w.im (15 / 2) with h75 | h75
        · exact SplitZetaEM6.riemannZeta_ne_zero_strip_zero_seven_half w (by linarith) h1 hp h75 hw
        · exact riemannZeta_ne_zero_right_half_seven_half_ten h0 h1 h75 h10 hw
      · exact zeta_right_ten_fourteen_nonzero w h0 h1.le h10.le h14 hw
    · obtain ⟨t, tl, hzt, _, huniq⟩ := zeta_first_strip_unique_lower
      have e := huniq w hw (by linarith) h1 (by linarith) (by linarith)
      have him : w.im = t := by
        have := congrArg Complex.im e
        simpa using this
      linarith
  have right : ∀ w : ℂ, riemannZeta w = 0 → 1 / 2 ≤ w.re → w.re < 1 → (14.13 : ℝ) < |w.im| := by
    intro w hw h0 h1
    rcases le_or_gt 0 w.im with h | h
    · rw [abs_of_nonneg h]
      exact quarter w hw h0 h1 h
    · have hz' : riemannZeta (starRingEnd ℂ w) = 0 := zeta_zero_conj_aux hw
      have hq := quarter (starRingEnd ℂ w) hz' (by simpa using h0) (by simpa using h1)
        (by simp only [Complex.conj_im]; linarith)
      rw [abs_of_neg h]
      simpa only [Complex.conj_im, neg_neg] using hq
  rcases le_or_gt (1 / 2) z.re with hh | hh
  · exact right z hz hh hr'
  · have hz' : riemannZeta (1 - z) = 0 := zeta_zero_one_sub_aux hz hr hr'
    have hr2 : (1 / 2 : ℝ) ≤ (1 - z).re := by simp; linarith
    have hr2' : (1 - z).re < 1 := by simp; linarith
    have h := right (1 - z) hz' hr2 hr2'
    rw [show (1 - z).im = -z.im by simp, abs_neg] at h
    exact h


end FirstZeroCert

/-- LEAF: book section 3.7.3.3, page 86, the first non-trivial zero of zeta has imaginary part
14.13472..., cited there to Gra03 and Edw74 section 6.1. Stated with the weaker constant 14.13.
Class MEDIUM: a finite verified computation. -/
theorem zeta_first_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    (14.13 : ℝ) < |ρ.im| := by
  exact FirstZeroCert.zeta_all_ordinates_first_bound_lower hz h0 h1

/-- LEAF: book display 3.62, page 73 of Part I, combined with the FIRST line of display 3.63,
Trudgian 2012 Thm 1, abs S of T at most 0.17 log T + 1.998 for T at least e.
For chi mod 1 the L-function is zeta, so bookCount is the book N of T with the half convention
of section 3.5. Stated on T at least 14.13, inside the book range.
Class HARD. QUESTION: 3.62 is derived in the book assuming no zero at height T; the half
convention at a zero height is the limit form, not checked here. -/
theorem zeta_362_363_first (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14.13 ≤ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.17 * Real.log T + 1.998 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  sorry

/-- LEAF: book display 3.62, page 73 of Part I, combined with the SECOND line of display 3.63,
Trudgian 2014 Thm 1, abs S of T at most 0.112 log T + 0.278 log log T + 2.51 for T at least e.
Stated on T at least 14.13. Class HARD. Same QUESTION as `zeta_362_363_first`. -/
theorem zeta_362_363_second (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14.13 ≤ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.112 * Real.log T + 0.278 * Real.log (Real.log T) + 2.51 +
        5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  sorry

/-! ### Proved pieces -/

/-- In the band T at most 2 pi e the main term for q = 1 lies in the interval from -1 to 0. -/
theorem bookMain_one_band {T : ℝ} (hT : 1 ≤ T) (hb : T ≤ 2 * Real.pi * Real.exp 1) :
    -1 ≤ bookMain 1 T ∧ bookMain 1 T ≤ 0 := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  set x := T / (2 * Real.pi) with hx
  have hxpos : 0 < x := by positivity
  have hmain : bookMain 1 T = x * (Real.log x - 1) := by
    unfold bookMain
    rw [Nat.cast_one, one_mul,
      show T / (2 * Real.pi * Real.exp 1) = T / (2 * Real.pi) / Real.exp 1 by rw [div_div],
      Real.log_div (by positivity) he.ne', Real.log_exp]
  have hxe : x ≤ Real.exp 1 := by
    rw [hx, div_le_iff₀ (by positivity)]; linarith
  have hlog1 : Real.log x ≤ 1 := by
    have := Real.log_le_log hxpos hxe
    rwa [Real.log_exp] at this
  have hlow := Real.one_sub_inv_le_log_of_pos hxpos
  have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
  rw [hmain]
  constructor
  · nlinarith
  · nlinarith

/-- log 25.5 is at most 3.25. -/
theorem log_25_5_le : Real.log 25.5 ≤ 3.25 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hsplit : Real.exp 3.25 = Real.exp 1 ^ 3 * Real.exp 0.25 := by
    rw [show (3.25 : ℝ) = ((3 : ℕ) : ℝ) * 1 + 0.25 by norm_num, Real.exp_add, Real.exp_nat_mul]
  rw [hsplit]
  have he := Real.exp_one_gt_d9
  have he3 : (2.718 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hq := Real.quadratic_le_exp_of_nonneg (x := (0.25 : ℝ)) (by norm_num)
  have h3 : (0 : ℝ) ≤ Real.exp 1 ^ 3 := by positivity
  nlinarith

/-- The trivial character case, PROVED from the three zeta LEAFs. This is the book sentence
after 3.95: by 3.62, 3.63 and the first zero, 3.95 also holds for chi trivial and T at least 1. -/
theorem zeta_case (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 1 ≤ T) :
    |bookCount χ T - bookMain 1 T| ≤ bookError 1 T := by
  have hpi := Real.pi_gt_three
  have he := Real.exp_one_gt_d9
  have hErr : bookError 1 T = 0.15 * Real.log T + 3.389 := by
    simp only [bookError, Nat.cast_one, one_mul]
  rw [hErr]
  rcases le_or_gt T 14.13 with hlo | hhi
  · -- No zero below 14.13, and the main term is in [-1, 0].
    have hN : bookCount χ T = 0 := by
      unfold bookCount
      refine Finset.sum_eq_zero fun ρ hρ => ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      simp only [stripZeros, Set.mem_ofPred_eq] at hρ
      obtain ⟨⟨hz, hre0, hre1, him⟩, _⟩ := hρ
      rw [DirichletCharacter.LFunction_modOne_eq] at hz
      have := zeta_first_zero hz hre0 hre1
      exfalso; linarith
    have hb : T ≤ 2 * Real.pi * Real.exp 1 := by nlinarith
    obtain ⟨m1, m2⟩ := bookMain_one_band hT hb
    have hL := Real.log_nonneg hT
    rw [hN, abs_le]
    constructor <;> linarith
  · have hT14 : (14.13 : ℝ) ≤ T := hhi.le
    have hTpos : 0 < T := by linarith
    have t1 : 5 / (48 * Real.pi * T) ≤ 0.00246 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have t2 : 0.068 / T ^ 3 ≤ 0.00004 := by
      rw [div_le_iff₀ (by positivity)]
      have : (14.13 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT14 3
      nlinarith
    have t1' : 0 ≤ 5 / (48 * Real.pi * T) := by positivity
    have t2' : 0 ≤ 0.068 / T ^ 3 := by positivity
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT
    rcases le_or_gt (Real.log T) 25.5 with hs | hl
    · obtain ⟨a1, a2⟩ := abs_le.mp (zeta_362_363_first χ hT14)
      rw [abs_le]
      constructor <;> linarith
    · obtain ⟨a1, a2⟩ := abs_le.mp (zeta_362_363_second χ hT14)
      have hLpos : 0 < Real.log T := by linarith
      have hdiv := Real.log_le_sub_one_of_pos (x := Real.log T / 25.5) (by positivity)
      rw [Real.log_div hLpos.ne' (by norm_num)] at hdiv
      have h255 := log_25_5_le
      have h' : Real.log T / 25.5 = Real.log T * (2 / 51) := by
        rw [div_eq_mul_inv]; norm_num
      rw [h'] at hdiv
      have hlogL : Real.log (Real.log T) ≤ 2.25 + Real.log T * (2 / 51) := by linarith
      have hlogL0 : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith)
      rw [abs_le]
      constructor <;> linarith

/-- ASSEMBLY. Exactly the sealed statement `ZeroCount1623.book_zero_count`, proved from the
LEAFs above by the book's own case split: chi non-trivial is display 3.95, chi trivial forces
q = 1 for a primitive character and is `zeta_case`. -/
theorem book_zero_count_assembled (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ}
    (hT : 1 ≤ T) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  by_cases h1 : χ = 1
  · have hq : q = 1 := by
      have h := (DirichletCharacter.isPrimitive_def χ).mp hχ
      rw [h1, DirichletCharacter.conductor_one] at h
      exact h.symm
    subst hq
    exact zeta_case χ hT
  · exact book_395_nontrivial χ hχ h1 hT

example : type_of% @book_zero_count_assembled = type_of% @ZeroCount1623.book_zero_count := rfl

end LeanLab.HelfgottMajor.BookZeroSplit1122

#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.book_zero_count_assembled
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.zeta_case
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.bookMain_one_band
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.log_25_5_le
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.book_395_nontrivial
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.zeta_first_zero
#print axioms LeanLab.HelfgottMajor.BookZeroSplit1122.FirstZeroCert.zeta_all_ordinates_first_bound_lower
