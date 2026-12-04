import LeanLab.HelfgottMajor.BookZeroS1127b
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles

/-!
# Split of `BookZeroS1127b.backlund_362`, the argument principle step of book display 3.62

burst-20261129, session S1, unit S1-04, step backlund362-split.

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, the derivation of
display 3.62. Classical sources for each piece: Titchmarsh, The theory of the Riemann zeta
function, second edition, section 9.3; Davenport, Multiplicative number theory, chapter 15;
Backlund 1914. WAITING COPY: the book Part I page 73 is cited from the parent file
`BookZeroS1127b`, no copy of the book page was rechecked in this step.

Write xi of s = s times s minus 1 over 2 times pi to the minus s over 2 times Gamma of s over 2
times zeta of s, and let L be the path 2 to 2 + iT to 1/2 + iT. Every integral along L is written
exactly as in `zetaS`: the integral over t from 0 to T of f of 2 + it times i, minus the integral
over sigma from 1/2 to 2 of f of sigma + iT.

LEAF:
* `backlund_K1`, HARD: argument principle with the symmetries of xi, pi times the count is the
  imaginary part of the integral of the logarithmic derivative of xi along L.
PROVED: `backlund_K2`, the logarithmic derivative of xi as a sum of five terms; `backlund_K3`,
the polynomial factor contributes pi; `backlund_K4`, the constant term; `backlund_K5`, the Gamma
factor contributes the integral in `rsTheta`, by Cauchy on a rectangle; the integrability of each
piece along L; and the assembly `backlund_362_of`, the parent statement character for character.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitS1Backlund362
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.BookZeroS1127b
open Complex

/-! ### Integrability along L. Proved, no input. -/

lemma ii_vert {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) (T : ℝ)
    (hS : ∀ t : ℝ, (2 + (t : ℂ) * I) ∈ S) :
    IntervalIntegrable (fun t : ℝ => f (2 + (t : ℂ) * I) * I) MeasureTheory.volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul _ continuousOn_const
  exact hf.comp (Continuous.continuousOn (by fun_prop)) (by intro t _; exact hS t)

lemma ii_horiz {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) (T : ℝ)
    (hS : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2, ((σ : ℂ) + (T : ℂ) * I) ∈ S) :
    IntervalIntegrable (fun σ : ℝ => f ((σ : ℂ) + (T : ℂ) * I)) MeasureTheory.volume (1 / 2) 2 := by
  apply ContinuousOn.intervalIntegrable
  exact hf.comp (Continuous.continuousOn (by fun_prop)) (by intro σ hσ; exact hS σ hσ)

/-! ### Proof of `backlund_K1`

The argument principle on the rectangle from `-1` to `2 + iT`, the count of the zeros of
`xi s = s (s - 1) / 2 * pi ^ (-s / 2) * Gamma (s / 2) * zeta s` with `Z + 1 = -1 + 2i`
folded onto the upper right path by `xi (conj s) = conj (xi s)` and `xi (1 - s) = xi s`.
Everything below is a private helper for the leaf; the leaf itself is stated last. -/

section BacklundK1Proof

/- scratch development of backlund_K1 -/
open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate Interval Topology

/-! ### The residue of `f'/f` at a zero -/

/-- `(s - ρ) f'/f(s) → m` at a zero of order `m`. -/
private theorem k1_tendsto_mul_logDeriv {f : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hf : AnalyticAt ℂ f ρ)
    (hord : analyticOrderAt f ρ = m) :
    Tendsto (fun s => (s - ρ) * (deriv f s / f s)) (𝓝[≠] ρ) (𝓝 (m : ℂ)) := by
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast).mp hord
  simp only [smul_eq_mul] at hfg
  have hfg' : ∀ᶠ s in 𝓝 ρ, ∀ᶠ u in 𝓝 s, f u = (u - ρ) ^ m * g u := hfg.eventually_nhds
  have hgev : ∀ᶠ s in 𝓝 ρ, AnalyticAt ℂ g s := hg.eventually_analyticAt
  have hg0ev : ∀ᶠ s in 𝓝 ρ, g s ≠ 0 := hg.continuousAt.eventually_ne hg0
  have key : ∀ᶠ s in 𝓝[≠] ρ, (s - ρ) * (deriv f s / f s) = m + (s - ρ) * (deriv g s / g s) := by
    filter_upwards [nhdsWithin_le_nhds hfg', nhdsWithin_le_nhds hgev, nhdsWithin_le_nhds hg0ev,
      self_mem_nhdsWithin] with s hs hgs hg0s hsρ
    have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
    have hd : HasDerivAt (fun u => (u - ρ) ^ m * g u)
        ((m : ℂ) * (s - ρ) ^ (m - 1) * 1 * g s + (s - ρ) ^ m * deriv g s) s :=
      (((hasDerivAt_id s).sub_const ρ).pow m).mul hgs.differentiableAt.hasDerivAt
    have hderiv : deriv f s = (m : ℂ) * (s - ρ) ^ (m - 1) * g s + (s - ρ) ^ m * deriv g s := by
      rw [(hd.congr_of_eventuallyEq hs).deriv]; ring
    have hfs : f s = (s - ρ) ^ m * g s := hs.self_of_nhds
    rw [hderiv, hfs]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp
    · have hpow : (s - ρ) ^ m = (s - ρ) ^ (m - 1) * (s - ρ) := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow]
      field_simp
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have hcont : ContinuousAt (fun s => (s - ρ) * (deriv g s / g s)) ρ := by
    apply ContinuousAt.mul (by fun_prop)
    exact (hg.deriv.continuousAt).div hg.continuousAt hg0
  have h0 : (fun s => (s - ρ) * (deriv g s / g s)) ρ = 0 := by simp
  have ht : Tendsto (fun s => (s - ρ) * (deriv g s / g s)) (𝓝[≠] ρ) (𝓝 0) := by
    have := hcont.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (tendsto_const_nhds (x := (m : ℂ)) (f := 𝓝[≠] ρ)).add ht
  rw [add_zero] at h2
  exact h2

/-- The residue of `f'/f` at a point of analyticity of `f` is the multiplicity. -/
private theorem k1_residue_logDeriv_eq {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u)
    (htop : analyticOrderAt f u ≠ ⊤) :
    residue (logDeriv f) u = (analyticOrderNatAt f u : ℂ) := by
  refine residue_eq_of_tendsto ?_
  have h := k1_tendsto_mul_logDeriv hf (Nat.cast_analyticOrderNatAt htop).symm
  simpa [logDeriv] using h

/-- At a zero of an analytic function the logarithmic derivative has a simple pole. -/
private theorem k1_ord_logDeriv_zero {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u)
    (htop : analyticOrderAt f u ≠ ⊤) (h : f u = 0) :
    meromorphicOrderAt (logDeriv f) u = -1 := by
  have hm : analyticOrderAt f u = ((analyticOrderNatAt f u : ℕ) : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt htop).symm
  have hpos : analyticOrderNatAt f u ≠ 0 := by
    intro hc
    exact (hf.analyticOrderAt_ne_zero.mpr h) (by rw [hm, hc]; simp)
  have h1 : meromorphicOrderAt f u ≠ 0 := by
    rw [hf.meromorphicOrderAt_eq, hm]
    simp only [ENat.map_natCast]
    intro hc
    exact hpos (by exact_mod_cast hc)
  have h2 : meromorphicOrderAt f u ≠ ⊤ := by
    rw [hf.meromorphicOrderAt_eq, hm]; simp
  exact meromorphicOrderAt_logDeriv_eq_neg_one hf.meromorphicAt h1 h2

/-- Away from the zeros of an analytic function the logarithmic derivative has
nonnegative order. -/
private theorem k1_ord_logDeriv_nonneg {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u)
    (h : f u ≠ 0) : 0 ≤ meromorphicOrderAt (logDeriv f) u := by
  have haz : analyticOrderAt f u = 0 := hf.analyticOrderAt_eq_zero.mpr h
  refine meromorphicOrderAt_logDeriv_nonneg hf.meromorphicAt ?_
  rw [hf.meromorphicOrderAt_eq, haz]; simp

/-- **Argument principle on a rectangle, residue form.** -/
private theorem k1_rect_logDeriv_eq_sum_mult {f : ℂ → ℂ} {z w : ℂ} (hzw : z.re ≤ w.re)
    (hzw' : z.im ≤ w.im)
    (hf : ∀ u ∈ Complex.Rectangle z w, AnalyticAt ℂ f u)
    (hntop : ∀ u ∈ Complex.Rectangle z w, analyticOrderAt f u ≠ ⊤)
    (hb : ∀ u ∈ RectangleBorder z w, f u ≠ 0)
    (hfin : (Complex.Rectangle z w ∩ {u | f u = 0}).Finite) :
    RectangleIntegral' (logDeriv f) z w
      = ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt f ρ : ℂ) := by
  classical
  have hbz : RectangleBorder z w ⊆ Complex.Rectangle z w := rectangleBorder_subset_rectangle z w
  have hzeros : (Complex.Rectangle z w ∩ {u | meromorphicOrderAt (logDeriv f) u < 0})
      = (Complex.Rectangle z w ∩ {u | f u = 0}) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨huR, hlt⟩
      refine ⟨huR, ?_⟩
      by_contra hne
      exact absurd hlt (not_lt.mpr (k1_ord_logDeriv_nonneg (hf u huR) hne))
    · rintro ⟨huR, h0⟩
      refine ⟨huR, ?_⟩
      rw [k1_ord_logDeriv_zero (hf u huR) (hntop u huR) h0]
      decide
  have hmero : MeromorphicOn (logDeriv f) (Complex.Rectangle z w) :=
    fun u hu => (hf u hu).meromorphicAt.logDeriv
  have hdisj : Disjoint (RectangleBorder z w) {u | meromorphicOrderAt (logDeriv f) u < 0} := by
    rw [Set.disjoint_left]
    intro u hub hlt
    have h0 := k1_ord_logDeriv_nonneg (hf u (hbz hub)) (hb u hub)
    exact absurd hlt (not_lt.mpr h0)
  have hsimple : HasSimplePolesOn (logDeriv f) (Complex.Rectangle z w) := by
    intro u hu
    by_cases h : f u = 0
    · rw [k1_ord_logDeriv_zero (hf u hu) (hntop u hu) h]
      exact le_rfl
    · exact le_trans (by decide) (k1_ord_logDeriv_nonneg (hf u hu) h)
  have hpol : (Complex.Rectangle z w ∩ {u | meromorphicOrderAt (logDeriv f) u < 0}).Finite := by
    rw [hzeros]; exact hfin
  rw [RectangleIntegral'_eq_sumResiduesIn hzw hzw' hmero hdisj hpol hsimple, hzeros,
    sumResiduesIn, tsum_subtype, tsum_eq_sum (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hx),
      k1_residue_logDeriv_eq (hf x (hfin.mem_toFinset.mp hx).1)
        (hntop x (hfin.mem_toFinset.mp hx).1)]
  · intro x hx
    rw [Set.indicator_of_notMem]
    intro hmem
    exact hx (hfin.mem_toFinset.mpr hmem)

/-- One difference of the alternating series, bounded by the mean value theorem:
for x at least 1 and Re s above 0, the norm of x^(-s) - (x+1)^(-s) is at most
the norm of s times x^(-Re s - 1). -/
private theorem k1_cpow_neg_sub_le {s : ℂ} {x : ℝ} (hx : 1 ≤ x) (hs : 0 < s.re) :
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
private lemma k1_term_eq (s : ℂ) (k : ℕ) :
    (((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s) =
      -((((2 * k + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((2 * k + 1 : ℝ) : ℝ) : ℂ) ^ (-s)) := by
  push_cast
  ring_nf

/-- Bound on the k-th term, summable in k for Re s above 0. -/
private theorem k1_term_norm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖(((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)‖ ≤
      ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := by
  rw [k1_term_eq, norm_neg]
  have h1 : (1 : ℝ) ≤ 2 * k + 1 := by have := k.cast_nonneg (α := ℝ); linarith
  refine (k1_cpow_neg_sub_le h1 hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  have := k.cast_nonneg (α := ℝ); linarith

private lemma k1_summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)
  simpa using h

/-- The alternating series is differentiable on the half plane Re s above 0. -/
private theorem k1_differentiableOn_eta :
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
      ((k1_summable_shift_rpow (p := -δ - 1) (by linarith)).mul_left R) ?_ hU ?_
    · intro k w _
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_add_one_ne_zero _))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (Nat.cast_add_one_ne_zero _))
    · intro k w hw
      have hw1 : δ < w.re := hw.1
      have hw2 : ‖w‖ < R := hw.2
      refine (k1_term_norm_le (by linarith) k).trans ?_
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := k.cast_nonneg (α := ℝ); linarith
      have hpow : ((k : ℝ) + 1) ^ (-w.re - 1) ≤ ((k : ℝ) + 1) ^ (-δ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hk (by linarith)
      exact mul_le_mul hw2.le hpow (by positivity) (by linarith [norm_nonneg s])
  exact (hdiff.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

/-- For Re s above 1 the alternating series is (1 - 2 * 2^(-s)) zeta of s. -/
private theorem k1_eta_eq_of_one_lt {s : ℂ} (hs : 1 < s.re) :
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
    exact k1_summable_shift_rpow (by linarith)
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
private lemma k1_starConvex_dom :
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
private theorem k1_zeta_ne_zero_of_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta σ ≠ 0 := by
  set D : Set ℂ := {s : ℂ | 0 < s.re} \ {s : ℂ | 1 ≤ s.re ∧ s.im = 0} with hD
  have hDo : IsOpen D := by
    refine (isOpen_lt continuous_const Complex.continuous_re).sdiff ?_
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have hDc : IsPreconnected D :=
    (k1_starConvex_dom.isPathConnected (by simp; norm_num)).isConnected.isPreconnected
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
    (k1_differentiableOn_eta.mono sdiff_subset).analyticOnNhd hDo
  have hz0 : (2 + I : ℂ) ∈ D := by
    refine ⟨by simp, ?_⟩
    simp
  have heq : EqOn (fun s : ℂ => ∑' k : ℕ,
      ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s)))
      (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) D := by
    refine hE.eqOn_of_preconnected_of_eventuallyEq hG hDc hz0 ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 + I : ℂ).re by simp)] with z hz
    exact k1_eta_eq_of_one_lt hz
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
      ((k1_summable_shift_rpow (p := -σ - 1) (by linarith)).mul_left ‖(σ : ℂ)‖)
    have h := k1_term_norm_le (s := (σ : ℂ)) (by simpa using h0) k
    rw [hterm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos k)] at h
    simpa using h
  simp_rw [hterm] at hval
  rw [← ofReal_tsum] at hval
  have := hsr.tsum_pos (fun k => (hpos k).le) 0 (hpos 0)
  have h0' := ofReal_eq_zero.mp hval
  linarith


/-! ### The entire xi function, written out -/

private theorem k1_G_analyticAt (u : ℂ) :
    AnalyticAt ℂ (fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) u := by
  have h0 : AnalyticAt ℂ completedRiemannZeta₀ u := differentiable_completedZeta₀.analyticAt u
  have hid : AnalyticAt ℂ (fun s : ℂ => s) u := analyticAt_id
  have hone : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) u := analyticAt_const
  have h1 : AnalyticAt ℂ (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) u :=
    ((hid.mul (hid.sub hone)).mul h0).add hone
  exact h1.div_const (c := 2)

private theorem k1_G_one_sub (s : ℂ) :
    ((1 - s) * ((1 - s) - 1) * completedRiemannZeta₀ (1 - s) + 1) / 2
      = (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 := by
  rw [completedRiemannZeta₀_one_sub]
  ring

private theorem k1_G_conj (s : ℂ) :
    ((conj s) * ((conj s) - 1) * completedRiemannZeta₀ (conj s) + 1) / 2
      = conj ((s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) := by
  have h₀ (z : ℂ) : completedRiemannZeta₀ z =
      completedRiemannZeta z + 1 / z + 1 / (1 - z) := by
    rw [completedRiemannZeta_eq]
    ring
  simp only [h₀, completedRiemannZeta_conj, map_add, map_mul, map_sub, map_div₀, map_one, map_ofNat]

private theorem k1_G_logDeriv_conj (s : ℂ) :
    logDeriv (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (conj s)
      = conj (logDeriv (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s) := by
  have he : (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      = conj ∘ (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ∘ conj := by
    funext z
    simp [Function.comp_def, k1_G_conj]
  have hd : deriv (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (conj s)
      = conj (deriv (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s) := by
    have h := congrFun (deriv_conj_conj
      (f := fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) s
    rw [← he] at h
    simp only [Function.comp_apply] at h
    rw [h, conj_conj]
  rw [logDeriv_apply, logDeriv_apply, k1_G_conj, hd, map_div₀]
  simp

private theorem k1_G_logDeriv_reflect (s : ℂ) :
    logDeriv (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (1 - conj s)
      = -conj (logDeriv (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s) := by
  have hs (z : ℂ) :
      logDeriv (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) (1 - z)
        = -logDeriv (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) z := by
    set G : ℂ → ℂ := fun w => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2 with hGdef
    have heq : (fun w : ℂ => G (1 - w)) = G := by
      funext w
      exact k1_G_one_sub w
    have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
    have hGd : DifferentiableAt ℂ G (1 - z) := (k1_G_analyticAt (1 - z)).differentiableAt
    have hcomp := logDeriv_comp (f := G) (g := fun w : ℂ => 1 - w) hGd h1
    simp only [Function.comp_def] at hcomp
    have hderiv : deriv (fun w : ℂ => 1 - w) z = -1 := by
      simpa using ((hasDerivAt_const (x := z) (c := (1 : ℂ))).sub (hasDerivAt_id z)).deriv
    rw [heq, hderiv] at hcomp
    rw [hcomp]
    ring
  rw [hs, k1_G_logDeriv_conj]

private theorem k1_xi_zero_iff :
    (∀ ρ : ℂ, (ρ * (ρ - 1) * completedRiemannZeta₀ ρ + 1) / 2 = 0 ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1)) ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      analyticOrderNatAt (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) ρ
        = analyticOrderNatAt riemannZeta ρ) := by
  have heq : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
      (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2 =
      (z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) / 2) * riemannZeta z := by
    intro z hz hz1
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hG : Gamma (z / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [riemannZeta_eq_completedRiemannZeta₀ hz0]
    field_simp
    ring
  have hfac : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
      z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) / 2 ≠ 0 := by
    intro z hz hz1
    apply div_ne_zero _ (by norm_num)
    apply mul_ne_zero _ (Gamma_ne_zero_of_re_pos (by simp; linarith))
    apply mul_ne_zero _
      ((Complex.cpow_ne_zero_iff).mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
    exact mul_ne_zero (by intro h; norm_num [h] at hz) (sub_ne_zero.mpr hz1)
  have hp : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
      ((z * (z - 1) * completedRiemannZeta₀ z + 1) / 2 = 0 ↔ riemannZeta z = 0) := by
    intro z hz hz1
    rw [heq z hz hz1, mul_eq_zero, or_iff_right (hfac z hz hz1)]
  constructor
  · intro z
    constructor
    · intro hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      have hz1 : z ≠ 1 := by rintro rfl; simp at hz
      have hre : 0 < z.re := by
        by_contra hn
        have hwr : 1 ≤ (1 - z).re := by simp; linarith
        have hw1 : 1 - z ≠ 1 := by intro h; apply hz0; linear_combination -h
        have hw0 := riemannZeta_ne_zero_of_one_le_re hwr
        have hsym : ((1 - z) * ((1 - z) - 1) * completedRiemannZeta₀ (1 - z) + 1) / 2
            = (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2 := k1_G_one_sub z
        exact hw0 ((hp (1 - z) (by linarith) hw1).mp (hsym.trans hz))
      have hzero := (hp z hre hz1).mp hz
      refine ⟨hzero, hre, ?_⟩
      by_contra hn
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hn) hzero
    · rintro ⟨hz, h0, h1⟩
      exact (hp z h0 (by intro h; norm_num [h] at h1)).mpr hz
  · intro z hz h0 h1
    let a : ℂ → ℂ := fun w => w * (w - 1) * (Real.pi : ℂ) ^ (-w / 2) * Gamma (w / 2) / 2
    have hza : z ≠ 1 := by intro h; norm_num [h] at h1
    have ha0 : a z ≠ 0 := hfac z h0 hza
    have ha : AnalyticAt ℂ a z := by
      apply DifferentiableOn.analyticAt _
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0)
      intro w hw
      change 0 < w.re at hw
      apply DifferentiableAt.differentiableWithinAt
      have hdG : DifferentiableAt ℂ (fun v : ℂ => Gamma (v / 2)) w := by
        refine (Complex.differentiableAt_Gamma (w / 2) (fun m hm => ?_)).comp w (by fun_prop)
        have h2 : 0 < (w / 2).re := by simp only [Complex.div_ofNat_re]; linarith
        rw [hm] at h2
        simp at h2
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have hdpi : DifferentiableAt ℂ (fun v : ℂ => (Real.pi : ℂ) ^ (-v / 2)) w :=
        (show DifferentiableAt ℂ (fun v : ℂ => -v / 2) w by fun_prop).const_cpow
          (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hid : DifferentiableAt ℂ (fun v : ℂ => v) w := differentiableAt_id
      exact (((hid.mul (hid.sub_const 1)).mul hdpi).mul hdG).div_const 2
    have he : (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2)
        =ᶠ[𝓝 z] a * riemannZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0,
        isOpen_ne.mem_nhds hza] with w hw hw1
      exact heq w hw hw1
    have hζ : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hza
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hζ,
      analyticOrderAt_eq_zero.mpr (Or.inr ha0), zero_add]

private theorem k1_G_nonzero_on_real (s : ℂ) (h : s.im = 0) :
    (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 ≠ 0 := by
  intro he
  obtain ⟨hz, h0, h1⟩ := (k1_xi_zero_iff.1 s).1 he
  have hs : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [h])
  rw [hs] at hz
  exact k1_zeta_ne_zero_of_real h0 h1 hz

private theorem k1_G_logDeriv_eq_inline {s : ℂ} (hre : 0 < s.re) (hs : s ≠ 1) :
    logDeriv (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s =
      logDeriv (fun z : ℂ => z * (z - 1) / 2 * (Real.pi : ℂ) ^ (-z / 2) *
        Gamma (z / 2) * riemannZeta z) s := by
  have hset : {z : ℂ | 0 < z.re} ∈ 𝓝 s := (isOpen_lt continuous_const continuous_re).mem_nhds hre
  have he : (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      =ᶠ[𝓝 s] fun z : ℂ => z * (z - 1) / 2 * (Real.pi : ℂ) ^ (-z / 2) *
        Gamma (z / 2) * riemannZeta z := by
    filter_upwards [hset, eventually_ne_nhds hs] with z hz hz1
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    rw [riemannZeta_eq_completedRiemannZeta₀ hz0]
    have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hΓ : Gamma (z / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp only [div_ofNat_re]
      linarith)
    have hπ : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    field_simp
    ring
  rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, he.eq_of_nhds]


/-! ### The fold: the rectangle has twice the imaginary part of the right path -/

private theorem k1_rect_im_eq_twice (g : ℂ → ℂ) (T : ℝ)
    (hconj : ∀ s : ℂ, g (conj s) = conj (g s))
    (hreflect : ∀ s : ℂ, g (1 - conj s) = -conj (g s))
    (hleft : IntervalIntegrable (fun σ : ℝ => g ((σ : ℂ) + (T : ℂ) * I)) volume (-1) (1 / 2))
    (hright : IntervalIntegrable (fun σ : ℝ => g ((σ : ℂ) + (T : ℂ) * I)) volume (1 / 2) 2) :
    ((∫ σ in (-1 : ℝ)..2, g (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, g (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, g (-1 + (t : ℂ) * I) * I).im =
      2 * ((∫ t in (0 : ℝ)..T, g (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)).im := by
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
  rw [Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.sub_im, hBottom, hLeft,
    Complex.conj_im, hTop]
  ring


/-- The change of argument of xi along the upper right path is `π` times the book count. -/
theorem k1_main (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    Real.pi * bookCount χ T =
      ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
          Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)
            ((σ : ℂ) + (T : ℂ) * I)).im := by
  classical
  have hT0 : 0 < T := by linarith
  set G : ℂ → ℂ := fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 with hGdef
  have hGan : ∀ u, AnalyticAt ℂ G u := fun u => by
    rw [hGdef]; exact k1_G_analyticAt u
  have hzeroiff : ∀ ρ, G ρ = 0 ↔ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) := fun ρ => by
    rw [hGdef]; exact k1_xi_zero_iff.1 ρ
  have horder : ∀ ρ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      analyticOrderNatAt G ρ = analyticOrderNatAt riemannZeta ρ := fun ρ a b c => by
    rw [hGdef]; exact k1_xi_zero_iff.2 ρ a b c
  have hGzeror : ∀ s, s.im = 0 → G s ≠ 0 := fun s h => by
    rw [hGdef]; exact k1_G_nonzero_on_real s h
  have hGldconj : ∀ s, logDeriv G (conj s) = conj (logDeriv G s) := fun s => by
    rw [hGdef]; exact k1_G_logDeriv_conj s
  have hGldreflect : ∀ s, logDeriv G (1 - conj s) = -conj (logDeriv G s) := fun s => by
    rw [hGdef]; exact k1_G_logDeriv_reflect s
  let z : ℂ := -1
  let w : ℂ := 2 + (T : ℂ) * I
  let Z := (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im)
  have hzre : z.re = -1 := by norm_num [z]
  have hzim : z.im = 0 := by norm_num [z]
  have hwre : w.re = 2 := by simp [w]
  have hwim : w.im = T := by simp [w]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have him : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  have hZ (s : ℂ) : s ∈ Z ↔
      riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ 0 ≤ s.im ∧ s.im ≤ T := by
    simp only [Z, Finset.mem_filter, Set.Finite.mem_toFinset, stripZeros, Set.mem_ofPred_eq,
      DirichletCharacter.LFunction_modOne_eq]
    constructor
    · rintro ⟨⟨h0, h1, h2, ha⟩, h3⟩
      exact ⟨h0, h1, h2, h3, (le_abs_self _).trans ha⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩
      exact ⟨⟨h0, h1, h2, by rwa [abs_of_nonneg h3]⟩, h3⟩
  have hR : Complex.Rectangle z w ∩ {s | G s = 0} = (Z : Set ℂ) := by
    ext s
    have hwidth : (-1 : ℝ) ≤ 2 := by norm_num
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, hZ, hzeroiff,
      Complex.Rectangle, Complex.mem_reProdIm, hzre, hzim, hwre, hwim,
      Set.uIcc_of_le hwidth, Set.uIcc_of_le (by linarith : (0:ℝ) ≤ T), Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, hTi⟩, h0, h1, h2⟩
      exact ⟨h0, h1, h2, hTi.1, hTi.2⟩
    · rintro ⟨h0, h1, h2, hi, ht⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hi, ht⟩, h0, h1, h2⟩
  have hfinite : (Complex.Rectangle z w ∩ {s | G s = 0}).Finite := hR ▸ Z.finite_toSet
  have hntop (s : ℂ) : analyticOrderAt G s ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
      (fun u _ => hGan u) isPreconnected_univ
      (Set.mem_univ (1 : ℂ)) (Set.mem_univ s) ?_
    have h1 : G 1 ≠ 0 := by
      simp only [hGdef]
      norm_num
    rw [(hGan 1).analyticOrderAt_eq_zero.mpr h1]
    exact ENat.zero_ne_top
  have hborder (s : ℂ) (hs : s ∈ RectangleBorder z w) : G s ≠ 0 := by
    intro hx
    obtain ⟨hz, h0, h1⟩ := (hzeroiff s).1 hx
    simp only [RectangleBorder, mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
      hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨-, hi⟩ | ⟨hr, -⟩) | ⟨-, hi⟩) | ⟨hr, -⟩
    · exact hGzeror s hi hx
    · linarith
    · exact hord s hz h0 h1 hi
    · linarith
  have hcount : ∑ ρ ∈ hfinite.toFinset, (analyticOrderNatAt G ρ : ℂ) = (bookCount χ T : ℂ) := by
    have hfin : hfinite.toFinset = Z := by
      ext s
      rw [hfinite.mem_toFinset, hR, Finset.mem_coe]
    unfold bookCount
    rw [hfin, Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro ρ hρ
    obtain ⟨hz, h0, h1, hi, _⟩ := (hZ ρ).1 hρ
    have him0 : ρ.im ≠ 0 := fun he => hGzeror ρ he ((hzeroiff ρ).2 ⟨hz, h0, h1⟩)
    simp only [halfWeight, him0, hord ρ hz h0 h1, or_self, ite_false, one_mul, mult,
      DirichletCharacter.LFunction_modOne_eq, hzeroiff ρ, horder ρ hz h0 h1, Complex.ofReal_natCast]
  have hrect := k1_rect_logDeriv_eq_sum_mult hre him
    (fun s _ => hGan s) (fun s _ => hntop s) hborder hfinite
  rw [hcount] at hrect
  have hp : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hrect' : RectangleIntegral (logDeriv G) z w =
      (2 * (Real.pi : ℂ) * I) * bookCount χ T := by
    rw [RectangleIntegral', smul_eq_mul, one_div, inv_mul_eq_iff_eq_mul₀ hp] at hrect
    exact hrect
  have hcont : ContinuousOn (fun σ : ℝ => logDeriv G ((σ : ℂ) + (T : ℂ) * I))
      (Set.Icc (-1) 2) := by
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
    have ha := hGan s
    have hd : ContinuousAt (logDeriv G) s :=
      ha.deriv.continuousAt.div ha.continuousAt (hborder s hs)
    exact (hd.comp (f := fun r : ℝ => (r : ℂ) + (T : ℂ) * I) (by fun_prop)).continuousWithinAt
  have hiL : IntervalIntegrable (fun σ : ℝ => logDeriv G ((σ : ℂ) + (T : ℂ) * I))
      volume (-1) (1 / 2) :=
    (hcont.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable
  have hiR : IntervalIntegrable (fun σ : ℝ => logDeriv G ((σ : ℂ) + (T : ℂ) * I))
      volume (1 / 2) 2 :=
    (hcont.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable
  have hfold := k1_rect_im_eq_twice (logDeriv G) T hGldconj hGldreflect hiL hiR
  have himage := congrArg Complex.im hrect'
  simp only [RectangleIntegral, HIntegral, VIntegral, hzre, hzim, hwre, hwim,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul]
    at himage
  have hrew : ((∫ t in (0 : ℝ)..T, logDeriv G (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv G ((σ : ℂ) + (T : ℂ) * I)).im =
      ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)
            ((σ : ℂ) + (T : ℂ) * I)).im := by
    congr 2
    · apply intervalIntegral.integral_congr
      intro t _
      beta_reduce
      rw [k1_G_logDeriv_eq_inline (by simp) (fun h => by
        have hr := congrArg Complex.re h
        norm_num at hr)]
    · apply intervalIntegral.integral_congr
      intro σ hσ
      rw [Set.uIcc_of_le (by norm_num)] at hσ
      beta_reduce
      rw [k1_G_logDeriv_eq_inline (by simpa using (show 0 < σ by linarith [hσ.1]))
        (fun h => by
          have hi := congrArg Complex.im h
          simpa using hT0.ne' (by simpa using hi))]
  rw [← hrew]
  simp only [Complex.sub_im, Complex.add_im, intervalIntegral.integral_mul_const,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero] at hfold ⊢
  norm_num [Complex.sub_im, Complex.add_im, Complex.mul_im] at himage
  linarith


end BacklundK1Proof

/-- LEAF: Helfgott book Part I, page 73, the argument principle step of display 3.62, as in
Titchmarsh section 9.3 and Davenport chapter 15: off ordinates, pi times N of T is the change of
argument of xi of s = s times s - 1 over 2 times pi to the -s/2 times Gamma of s/2 times zeta of s
along 2 to 2 + iT to 1/2 + iT. Class HARD: the argument principle on the rectangle with vertices
2, 2 + iT, -1 + iT, -1, then xi of s = xi of 1 - s and xi of conj s = conj xi of s, which make
the change along L half of the change around the rectangle. -/
theorem backlund_K1 (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    Real.pi * bookCount χ T =
      ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
          Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)
            ((σ : ℂ) + (T : ℂ) * I)).im := by
  exact k1_main χ hT hord

/-- Helfgott book Part I, page 73, the splitting of the change of argument of display 3.62
into its four factors, Davenport chapter 12 and chapter 15: at a point s of real part positive,
s not 1, zeta of s not 0, the logarithmic derivative of xi of s is 1/s + 1/(s - 1) - log pi / 2
+ 1/2 times the logarithmic derivative of Gamma at s/2 + the logarithmic derivative of zeta at s.
PROVED, the product rule for derivatives, each factor being nonzero and differentiable at s. -/
theorem backlund_K2 {s : ℂ} (hre : 0 < s.re) (h1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
        Gamma (s / 2) * riemannZeta s) s =
      1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 + 1 / 2 * logDeriv Gamma (s / 2) +
        logDeriv riemannZeta s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hre
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcp : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi0]
    exact Complex.exp_ne_zero _
  have hre2 : 0 < (s / 2).re := by
    simp only [Complex.div_ofNat_re]
    linarith
  have hG0 : Gamma (s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hre2
  have hGd : DifferentiableAt ℂ Gamma (s / 2) := by
    refine differentiableAt_Gamma _ (fun m hm => ?_)
    have h0 := hre2
    rw [hm] at h0
    simp at h0
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hZd : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta h1
  have d1 : HasDerivAt (fun s : ℂ => s * (s - 1) / 2) ((1 * (s - 1) + s * 1) / 2) s :=
    ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const 1)).div_const 2
  have d2 : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) s :=
    ((hasDerivAt_id' s).neg.div_const 2).const_cpow (Or.inl hpi0)
  have d3 : HasDerivAt (fun s : ℂ => Gamma (s / 2)) (deriv Gamma (s / 2) * (1 / 2)) s :=
    hGd.hasDerivAt.comp s ((hasDerivAt_id' s).div_const 2)
  have hF : HasDerivAt (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
      Gamma (s / 2) * riemannZeta s) _ s := ((d1.mul d2).mul d3).mul hZd.hasDerivAt
  simp only [logDeriv_apply]
  rw [hF.deriv, Complex.ofReal_log Real.pi_pos.le]
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- Helfgott book Part I, page 73, display 3.62, the change of argument of s times s - 1
along L, Titchmarsh section 9.3: it is pi, half of the 2 pi of the book's symmetric contour.
PROVED: along L the principal logarithms of s and of s - 1 are primitives, since s stays
in the right half plane and s - 1 runs from 1 to 1 + iT and then in the upper half plane, so the
value is arg of 1/2 + iT + arg of -1/2 + iT = pi. -/
theorem backlund_K3 {T : ℝ} (hT : 0 < T) :
    ((∫ t in (0 : ℝ)..T, (1 / (2 + (t : ℂ) * I) + 1 / (2 + (t : ℂ) * I - 1)) * I) -
      ∫ σ in (1 / 2 : ℝ)..2,
        (1 / ((σ : ℂ) + (T : ℂ) * I) + 1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im = Real.pi := by
  have cA' : ContinuousOn (fun s : ℂ => 1 / s + 1 / (s - 1)) {s : ℂ | s ≠ 0 ∧ s ≠ 1} :=
    (continuousOn_const.div continuousOn_id (fun s hs => hs.1)).add
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun s hs => sub_ne_zero.mpr hs.2))
  have pv : ∀ t : ℝ, (2 + (t : ℂ) * I) ∈ {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
    intro t
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := congrArg Complex.re h
      norm_num at h'
    · have h' := congrArg Complex.re h
      norm_num at h'
  have ph : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2, ((σ : ℂ) + (T : ℂ) * I) ∈ {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
    intro σ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := congrArg Complex.im h
      simp at h'
      linarith
    · have h' := congrArg Complex.im h
      simp at h'
      linarith
  have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 + (t : ℂ) * I) I t := by
    intro t
    have := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add 2
    simpa using this
  have dv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.log (2 + (t : ℂ) * I) +
      Complex.log (2 + (t : ℂ) * I - 1)) ((1 / (2 + (t : ℂ) * I) + 1 / (2 + (t : ℂ) * I - 1)) * I) t := by
    intro t
    have s1 : (2 + (t : ℂ) * I) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have s2 : (2 + (t : ℂ) * I - 1) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    have := ((hp t).clog_real s1).add (((hp t).sub_const 1).clog_real s2)
    convert this using 1
    ring
  have hq : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) 1 σ := by
    intro σ
    have := ((hasDerivAt_id σ).ofReal_comp).add_const ((T : ℂ) * I)
    simpa using this
  have dh : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => Complex.log ((σ : ℂ) + (T : ℂ) * I) +
      Complex.log ((σ : ℂ) + (T : ℂ) * I - 1))
      (1 / ((σ : ℂ) + (T : ℂ) * I) + 1 / ((σ : ℂ) + (T : ℂ) * I - 1)) σ := by
    intro σ
    have s1 : ((σ : ℂ) + (T : ℂ) * I) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hT.ne'))
    have s2 : ((σ : ℂ) + (T : ℂ) * I - 1) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hT.ne'))
    have := ((hq σ).clog_real s1).add (((hq σ).sub_const 1).clog_real s2)
    convert this using 1
  have hvert : (∫ t in (0 : ℝ)..T, (1 / (2 + (t : ℂ) * I) + 1 / (2 + (t : ℂ) * I - 1)) * I) =
      (Complex.log (2 + (T : ℂ) * I) + Complex.log (2 + (T : ℂ) * I - 1)) -
        (Complex.log 2 + Complex.log 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dv t) (ii_vert cA' T pv)]
    norm_num
  have hhor : (∫ σ in (1 / 2 : ℝ)..2,
      (1 / ((σ : ℂ) + (T : ℂ) * I) + 1 / ((σ : ℂ) + (T : ℂ) * I - 1))) =
      (Complex.log (2 + (T : ℂ) * I) + Complex.log (2 + (T : ℂ) * I - 1)) -
        (Complex.log (1 / 2 + (T : ℂ) * I) + Complex.log (1 / 2 + (T : ℂ) * I - 1)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => dh σ) (ii_horiz cA' T ph)]
    push_cast
    ring
  have hlog2 : (Complex.log 2).im = 0 := by
    rw [Complex.log_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.arg_ofReal_of_nonneg (by norm_num)]
  have harg : Complex.arg ((1 / 2 : ℂ) + (T : ℂ) * I) +
      Complex.arg ((1 / 2 : ℂ) + (T : ℂ) * I - 1) = Real.pi := by
    set z : ℂ := (1 / 2 : ℂ) + (T : ℂ) * I with hz
    have hzim : z.im = T := by simp [hz]
    have hw : z - 1 = -(starRingEnd ℂ z) := by
      apply Complex.ext <;> simp [hz] <;> norm_num
    have hcim : (starRingEnd ℂ z).im < 0 := by
      rw [Complex.conj_im, hzim]
      linarith
    rw [hw, Complex.arg_neg_eq_arg_add_pi_of_im_neg hcim, Complex.arg_conj, if_neg]
    · ring
    · intro h
      rw [Complex.arg_eq_pi_iff] at h
      linarith [h.2]
  rw [hvert, hhor]
  have hc : (Complex.log (2 + (T : ℂ) * I) + Complex.log (2 + (T : ℂ) * I - 1) -
        (Complex.log 2 + Complex.log 1) -
      (Complex.log (2 + (T : ℂ) * I) + Complex.log (2 + (T : ℂ) * I - 1) -
        (Complex.log (1 / 2 + (T : ℂ) * I) + Complex.log (1 / 2 + (T : ℂ) * I - 1)))) =
      Complex.log (1 / 2 + (T : ℂ) * I) + Complex.log (1 / 2 + (T : ℂ) * I - 1) -
        Complex.log 2 - Complex.log 1 := by ring
  rw [hc, Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.log_im, Complex.log_im, hlog2,
    Complex.log_one, harg]
  simp

/-- Helfgott book Part I, page 73, display 3.62, the change of argument of pi to the minus s
over 2 along L, Titchmarsh section 9.3: minus T/2 times log pi. PROVED, the integral of a
constant. -/
theorem backlund_K4 (T : ℝ) :
    ((∫ t in (0 : ℝ)..T, -(Real.log Real.pi : ℂ) / 2 * I) -
      ∫ σ in (1 / 2 : ℝ)..2, -(Real.log Real.pi : ℂ) / 2).im = -(T / 2) * Real.log Real.pi := by
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp [Complex.real_smul]
  ring

/-- The logarithmic derivative of Gamma is real at a positive real point. -/
lemma logDeriv_Gamma_ofReal_im {x : ℝ} (hx : 0 < x) : (logDeriv Gamma (x : ℂ)).im = 0 := by
  have hxm : ∀ m : ℕ, (x : ℂ) ≠ -m := by
    intro m h
    have h' := congrArg Complex.re h
    simp at h'
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hxr : ∀ m : ℕ, x ≠ -m := by
    intro m h
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hC := (differentiableAt_Gamma _ hxm).hasDerivAt.comp_ofReal
  have hR := (Real.differentiableAt_Gamma hxr).hasDerivAt.ofReal_comp
  have hfun : (fun y : ℝ => Gamma (y : ℂ)) = fun y : ℝ => ((Real.Gamma y : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [hfun] at hC
  have hu := hC.unique hR
  rw [logDeriv_apply, hu, Complex.Gamma_ofReal, ← Complex.ofReal_div, Complex.ofReal_im]

/-- 1/2 times the logarithmic derivative of Gamma at s/2 is holomorphic on real part positive. -/
lemma diff_B0 : DifferentiableOn ℂ (fun s : ℂ => 1 / 2 * logDeriv Gamma (s / 2))
    {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGd : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    refine (differentiableAt_Gamma z (fun m hm => ?_)).differentiableWithinAt
    have h0 : 0 < z.re := hz
    rw [hm] at h0
    simp at h0
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hGa := hGd.analyticOnNhd hopen
  have hU : DifferentiableOn ℂ (fun z => deriv Gamma z / Gamma z) {z : ℂ | 0 < z.re} :=
    hGa.deriv.differentiableOn.div hGd (fun z hz => Gamma_ne_zero_of_re_pos hz)
  have hmap : Set.MapsTo (fun s : ℂ => s / 2) {s : ℂ | 0 < s.re} {z : ℂ | 0 < z.re} := by
    intro s hs
    have h0 : 0 < s.re := hs
    show 0 < (s / 2).re
    simp only [Complex.div_ofNat_re]
    linarith
  exact (hU.comp (differentiableOn_id.div_const 2) hmap).const_mul (1 / 2)

/-- Helfgott book Part I, page 73, display 3.62, the change of argument of Gamma of s/2
along L, Titchmarsh section 9.3: the imaginary part of the integral of 1/2 times the logarithmic
derivative of Gamma at s/2 along L equals the integral from 0 to T of one half of the real part
of the logarithmic derivative of Gamma at 1/4 + it/2, the first term of `rsTheta`. PROVED by
Cauchy's theorem on the rectangle 1/2 to 2 by 0 to T, where Gamma of s/2 is holomorphic and
nonzero, Mathlib `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, the real segment
from 1/2 to 2 contributing no imaginary part. -/
theorem backlund_K5 {T : ℝ} (hT : 0 < T) :
    ((∫ t in (0 : ℝ)..T, 1 / 2 * logDeriv Gamma ((2 + (t : ℂ) * I) / 2) * I) -
      ∫ σ in (1 / 2 : ℝ)..2, 1 / 2 * logDeriv Gamma (((σ : ℂ) + (T : ℂ) * I) / 2)).im =
      ∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2 := by
  have hsub : (Set.uIcc (1 / 2 : ℂ).re (2 + (T : ℂ) * I).re ×ℂ
      Set.uIcc (1 / 2 : ℂ).im (2 + (T : ℂ) * I).im) ⊆ {s : ℂ | 0 < s.re} := by
    intro p hp
    rw [Complex.mem_reProdIm] at hp
    have h1 := hp.1
    rw [Set.mem_uIcc] at h1
    show 0 < p.re
    norm_num at h1
    rcases h1 with h | h <;> linarith [h.1, h.2]
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun s : ℂ => 1 / 2 * logDeriv Gamma (s / 2)) (1 / 2 : ℂ) (2 + (T : ℂ) * I) (diff_B0.mono hsub)
  have r1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have i1 : (1 / 2 : ℂ).im = 0 := by norm_num
  have r2 : (2 + (T : ℂ) * I).re = 2 := by simp
  have i2 : (2 + (T : ℂ) * I).im = T := by simp
  rw [r1, i1, r2, i2] at hc
  beta_reduce at hc
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_ofNat, smul_eq_mul] at hc
  have hcont := diff_B0.continuousOn
  have hint_bot : IntervalIntegrable (fun x : ℝ => 1 / 2 * logDeriv Gamma ((x : ℂ) / 2))
      MeasureTheory.volume (1 / 2) 2 := by
    apply ContinuousOn.intervalIntegrable
    refine hcont.comp (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousOn ?_
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    show 0 < (x : ℂ).re
    simp only [Complex.ofReal_re]
    linarith [hx.1]
  have hint_left : IntervalIntegrable
      (fun y : ℝ => 1 / 2 * logDeriv Gamma ((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) / 2))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    refine hcont.comp (f := fun y : ℝ => (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))
      (Continuous.continuousOn (by fun_prop)) ?_
    intro y _
    show 0 < (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re
    simp
  have hBot : (∫ x in (1 / 2 : ℝ)..2, 1 / 2 * logDeriv Gamma ((x : ℂ) / 2)).im = 0 := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_bot]
    simp only [Complex.imCLM_apply]
    have h0 : (∫ x in (1 / 2 : ℝ)..2, (1 / 2 * logDeriv Gamma ((x : ℂ) / 2)).im) =
        ∫ x in (1 / 2 : ℝ)..2, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      show (1 / 2 * logDeriv Gamma ((x : ℂ) / 2)).im = 0
      rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_im,
        logDeriv_Gamma_ofReal_im (by linarith [hx.1]), i1]
      ring
    rw [h0]
    simp
  have hLeft : (∫ y in (0 : ℝ)..T,
      1 / 2 * logDeriv Gamma ((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re =
      ∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2 := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_left]
    simp only [Complex.reCLM_apply]
    apply intervalIntegral.integral_congr
    intro y _
    show (1 / 2 * logDeriv Gamma ((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) / 2)).re =
      (logDeriv Complex.Gamma (1 / 4 + (y / 2 : ℝ) * I)).re / 2
    rw [show ((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) / 2) = 1 / 4 + ((y / 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.mul_re, r1, i1]
    ring
  rw [intervalIntegral.integral_mul_const]
  have key : (∫ t in (0 : ℝ)..T, 1 / 2 * logDeriv Gamma ((2 + (t : ℂ) * I) / 2)) * I -
      (∫ σ in (1 / 2 : ℝ)..2, 1 / 2 * logDeriv Gamma (((σ : ℂ) + (T : ℂ) * I) / 2)) =
      I * (∫ y in (0 : ℝ)..T, 1 / 2 * logDeriv Gamma ((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) / 2)) -
        ∫ x in (1 / 2 : ℝ)..2, 1 / 2 * logDeriv Gamma ((x : ℂ) / 2) := by
    linear_combination hc
  rw [key, Complex.sub_im, hBot, Complex.mul_im, Complex.I_re, Complex.I_im, hLeft]
  ring

/-- Linearity of the integral along L for functions continuous on a set holding L. -/
lemma path_add {f g : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (T : ℝ) (hv : ∀ t : ℝ, (2 + (t : ℂ) * I) ∈ S)
    (hh : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2, ((σ : ℂ) + (T : ℂ) * I) ∈ S) :
    ((∫ t in (0 : ℝ)..T, (f (2 + (t : ℂ) * I) + g (2 + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, (f ((σ : ℂ) + (T : ℂ) * I) + g ((σ : ℂ) + (T : ℂ) * I))) =
      ((∫ t in (0 : ℝ)..T, f (2 + (t : ℂ) * I) * I) -
          ∫ σ in (1 / 2 : ℝ)..2, f ((σ : ℂ) + (T : ℂ) * I)) +
        ((∫ t in (0 : ℝ)..T, g (2 + (t : ℂ) * I) * I) -
          ∫ σ in (1 / 2 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)) := by
  simp only [add_mul]
  rw [intervalIntegral.integral_add (ii_vert hf T hv) (ii_vert hg T hv),
    intervalIntegral.integral_add (ii_horiz hf T hh) (ii_horiz hg T hh)]
  ring

/-- Continuity of 1/s + 1/(s - 1) on the region where every factor of xi is regular and nonzero. -/
lemma cont_A : ContinuousOn (fun s : ℂ => 1 / s + 1 / (s - 1))
    {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := by
  apply ContinuousOn.add
  · refine continuousOn_const.div continuousOn_id (fun s hs => ?_)
    intro h
    have h0 := hs.1
    rw [show s = 0 from h] at h0
    simp at h0
  · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun s hs => sub_ne_zero.mpr hs.2.1)

lemma cont_C : ContinuousOn (fun _ : ℂ => -(Real.log Real.pi : ℂ) / 2)
    {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := continuousOn_const

lemma cont_B : ContinuousOn (fun s : ℂ => 1 / 2 * logDeriv Gamma (s / 2))
    {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGd : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    refine (differentiableAt_Gamma z (fun m hm => ?_)).differentiableWithinAt
    have h0 : 0 < z.re := hz
    rw [hm] at h0
    simp at h0
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hGa := hGd.analyticOnNhd hopen
  have hLG : ContinuousOn (fun z => deriv Gamma z / Gamma z) {z : ℂ | 0 < z.re} :=
    hGa.deriv.continuousOn.div hGd.continuousOn (fun z hz => Gamma_ne_zero_of_re_pos hz)
  have hmap : Set.MapsTo (fun s : ℂ => s / 2) {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0}
      {z : ℂ | 0 < z.re} := by
    intro s hs
    have h0 : 0 < s.re := hs.1
    show 0 < (s / 2).re
    simp only [Complex.div_ofNat_re]
    linarith
  exact continuousOn_const.mul (hLG.comp (continuousOn_id.div_const 2) hmap)

lemma cont_D : ContinuousOn (logDeriv riemannZeta)
    {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := by
  have hZd : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hZa := hZd.analyticOnNhd isOpen_compl_singleton
  have hsub : {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} ⊆ {1}ᶜ := fun s hs => hs.2.1
  have : ContinuousOn (fun s => deriv riemannZeta s / riemannZeta s)
      {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} :=
    (hZa.deriv.continuousOn.mono hsub).div (hZd.continuousOn.mono hsub) (fun s hs => hs.2.2)
  exact this

/-! ### Assembly. -/

/-- Twin of `BookZeroS1127b.backlund_362`, PROVED from `backlund_K1`, `backlund_K2`,
`backlund_K3`, `backlund_K4`, `backlund_K5` and the linearity of the integral along L. -/
theorem backlund_362_of (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    bookCount χ T = rsTheta T / Real.pi + 1 + zetaS T := by
  have hT0 : 0 < T := by linarith
  have hv : ∀ t : ℝ, (2 + (t : ℂ) * I) ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := by
    intro t
    refine ⟨by simp, ?_, riemannZeta_ne_zero_of_one_le_re (by simp)⟩
    intro h
    have h' := congrArg Complex.re h
    simp at h'
  have hh : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2,
      ((σ : ℂ) + (T : ℂ) * I) ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := by
    intro σ hσ
    rw [Set.uIcc_of_le (by norm_num)] at hσ
    have hre : ((σ : ℂ) + (T : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (T : ℂ) * I).im = T := by simp
    refine ⟨by rw [hre]; linarith [hσ.1], ?_, ?_⟩
    · intro h
      have h' := congrArg Complex.im h
      rw [him] at h'
      simp at h'
      linarith
    · by_cases h1 : 1 ≤ σ
      · exact riemannZeta_ne_zero_of_one_le_re (by rw [hre]; exact h1)
      · intro hz
        exact hord _ hz (by rw [hre]; linarith [hσ.1]) (by rw [hre]; linarith) him
  have hpt : ∀ s ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0},
      logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
        Gamma (s / 2) * riemannZeta s) s =
      1 / s + 1 / (s - 1) + -(Real.log Real.pi : ℂ) / 2 + 1 / 2 * logDeriv Gamma (s / 2) +
        logDeriv riemannZeta s := by
    intro s hs
    rw [backlund_K2 hs.1 hs.2.1 hs.2.2]
    ring
  have e1 : (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
      (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) =
      ∫ t in (0 : ℝ)..T, (1 / (2 + (t : ℂ) * I) + 1 / (2 + (t : ℂ) * I - 1) +
        -(Real.log Real.pi : ℂ) / 2 + 1 / 2 * logDeriv Gamma ((2 + (t : ℂ) * I) / 2) +
          logDeriv riemannZeta (2 + (t : ℂ) * I)) * I := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [hpt _ (hv t)]
  have e2 : (∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
      (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) =
      ∫ σ in (1 / 2 : ℝ)..2, (1 / ((σ : ℂ) + (T : ℂ) * I) + 1 / ((σ : ℂ) + (T : ℂ) * I - 1) +
        -(Real.log Real.pi : ℂ) / 2 + 1 / 2 * logDeriv Gamma (((σ : ℂ) + (T : ℂ) * I) / 2) +
          logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only
    rw [hpt _ (hh σ hσ)]
  have cAC : ContinuousOn (fun s : ℂ => 1 / s + 1 / (s - 1) + -(Real.log Real.pi : ℂ) / 2)
      {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := cont_A.add cont_C
  have cACB : ContinuousOn (fun s : ℂ => 1 / s + 1 / (s - 1) + -(Real.log Real.pi : ℂ) / 2 +
      1 / 2 * logDeriv Gamma (s / 2)) {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} :=
    cAC.add cont_B
  have l3 := path_add cACB cont_D T hv hh
  have l2 := path_add cAC cont_B T hv hh
  have l1 := path_add cont_A cont_C T hv hh
  beta_reduce at l1 l2 l3
  have hK1 := backlund_K1 χ hT hord
  rw [e1, e2, l3, l2, l1] at hK1
  simp only [Complex.add_im] at hK1
  rw [backlund_K3 hT0, backlund_K4 T, backlund_K5 hT0] at hK1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have key : Real.pi * bookCount χ T = Real.pi * (rsTheta T / Real.pi + 1 + zetaS T) := by
    rw [hK1, rsTheta, zetaS]
    generalize (∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2) = A
    generalize ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
      ∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) = B
    field_simp
    ring
  exact mul_left_cancel₀ hpi key

example : type_of% @backlund_362_of = type_of% @LeanLab.HelfgottMajor.BookZeroS1127b.backlund_362 :=
  rfl

end LeanLab.HelfgottMajor.SplitS1Backlund362
