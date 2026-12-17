import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper
import LeanLab.HelfgottMajor.BacklundContour715

/-!
# Split of `book_zero_count_large_height_upper_short`
(`HelfgottMajor/SPLIT_book_zero_count_large_height_upper`)

The leaf asks, on the short heights `2 ≤ T ≤ 20` together with `2 * π * exp 1 ≤ q * T`, for the
upper side

`bookCount χ T - bookMain q T ≤ bookError q T`,

that is, for the half-weighted zero count `bookCount χ T` not to exceed the main term
`T / (2π) log (qT / (2πe))` by more than `0.15 log (qT) + 3.389`.

On this range the height is bounded, so `T / (2π) ≤ 20 / (2π) < 3.2` and the main term is at most
`3.2 log (qT / (2πe))`: the whole estimate is a statement about how fast the count can grow with
the conductor `q`, and the answer is a factor `T / (2π) + 0.15` in front of `log q`. There are
therefore two mechanisms, and the range is cut between them by comparing the conductor with the
height:

* `q = 1` is level one: one `L`-function, conductor contributing `log 1 = 0`, and the whole error
  `0.15 log T + 3.389` is at the disposal of a count that is an absolute constant, since the
  height never exceeds `20`. Here the main term can be dropped entirely, and that is what the
  first leaf does: it bounds the count by `3.389` alone, a statement with no main term in it.
  The assembly recovers the estimate from it using only `bookMain q T ≥ 0` on the range and
  `bookError q T ≥ 3.389`, both proved below without any input.
* `2 ≤ q ≤ T` puts both the conductor and the height at most `20`, so only the finitely many
  `L`-functions of conductor at most `20` are involved and the count is again an absolute
  constant; but here the main term already grows like `T / (2π) log q` and the constrained budget
  `0.15 log (qT) + 3.389` no longer carries the count on its own, so the main term has to be
  kept. This leaf is the target on a compact range: a finite amount of explicit information
  about finitely many `L`-functions would settle it, which is a different task from the next
  one, where the conductor is unbounded.
* `2 ≤ q` with `T < q` is the range where the conductor is the large parameter: `log q` can
  exceed anything the height supplies, the main term itself grows like `T / (2π) log q`, and
  the count is bounded above by that main term with the whole error left over. This is the
  uniform-in-`q` direction.

The last two leaves are the target statement restricted to a proper subrange of its hypotheses
rather than a decomposition of the estimate: the analytic input, the bound on the increment of
the argument of the completed `L`-function around the rectangle with corners `1 ± iT`, `-iT`,
is the same in both, which is why neither is weaker in content than the target, only in range.
The first leaf is weaker in content, not just in range.
-/

namespace LeanLab.HelfgottMajor.ZetaRealSegment1123Short
open Complex Set Filter Topology
open scoped ComplexConjugate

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


end LeanLab.HelfgottMajor.ZetaRealSegment1123Short


namespace LeanLab.PNTPort.ZetaZerosShort

open Complex Filter Topology

private theorem tendsto_mul_logDeriv {f : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hf : AnalyticAt ℂ f ρ)
    (hord : analyticOrderAt f ρ = m) :
    Tendsto (fun s => (s - ρ) * (deriv f s / f s)) (𝓝[≠] ρ) (𝓝 (m : ℂ)) := by
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast).mp hord
  simp only [smul_eq_mul] at hfg
  -- near `ρ`, `f = (s - ρ)^m g` and `f' = m (s - ρ)^(m-1) g + (s - ρ)^m g'`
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

end LeanLab.PNTPort.ZetaZerosShort


namespace LeanLab.HelfgottMajor.SplitStripCountShort

open Real MeasureTheory Set Filter
open scoped Topology
open scoped Interval
open LeanLab.PNTPort.ZetaZerosShort (tendsto_mul_logDeriv)

/-! ### The residue step of the argument principle -/

/-- At a zero of an analytic function the logarithmic derivative has a simple pole. -/
private theorem ord_logDeriv_zero {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u)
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

/-- Away from the zeros of an analytic function the logarithmic derivative is analytic
(hence has nonnegative order). -/
private theorem ord_logDeriv_nonneg {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u) (h : f u ≠ 0) :
    0 ≤ meromorphicOrderAt (logDeriv f) u := by
  have haz : analyticOrderAt f u = 0 := hf.analyticOrderAt_eq_zero.mpr h
  refine meromorphicOrderAt_logDeriv_nonneg hf.meromorphicAt ?_
  rw [hf.meromorphicOrderAt_eq, haz]; simp

/-- The residue of `f'/f` at a point of analyticity of `f` is the multiplicity. -/
private theorem residue_logDeriv_eq {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u)
    (htop : analyticOrderAt f u ≠ ⊤) :
    residue (logDeriv f) u = (analyticOrderNatAt f u : ℂ) := by
  refine residue_eq_of_tendsto ?_
  have h := tendsto_mul_logDeriv hf (Nat.cast_analyticOrderNatAt htop).symm
  simpa [logDeriv] using h

/-- **Argument principle on a rectangle, residue form.** -/
private theorem rect_logDeriv_eq_sum_mult {f : ℂ → ℂ} {z w : ℂ} (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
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
      exact absurd hlt (not_lt.mpr (ord_logDeriv_nonneg (hf u huR) hne))
    · rintro ⟨huR, h0⟩
      refine ⟨huR, ?_⟩
      rw [ord_logDeriv_zero (hf u huR) (hntop u huR) h0]
      decide
  have hmero : MeromorphicOn (logDeriv f) (Complex.Rectangle z w) :=
    fun u hu => (hf u hu).meromorphicAt.logDeriv
  have hdisj : Disjoint (RectangleBorder z w) {u | meromorphicOrderAt (logDeriv f) u < 0} := by
    rw [Set.disjoint_left]
    intro u hub hlt
    have h0 := ord_logDeriv_nonneg (hf u (hbz hub)) (hb u hub)
    exact absurd hlt (not_lt.mpr h0)
  have hsimple : HasSimplePolesOn (logDeriv f) (Complex.Rectangle z w) := by
    intro u hu
    by_cases h : f u = 0
    · rw [ord_logDeriv_zero (hf u hu) (hntop u hu) h]
      exact le_rfl
    · exact le_trans (by decide) (ord_logDeriv_nonneg (hf u hu) h)
  have hpol : (Complex.Rectangle z w ∩ {u | meromorphicOrderAt (logDeriv f) u < 0}).Finite := by
    rw [hzeros]; exact hfin
  rw [RectangleIntegral'_eq_sumResiduesIn hzw hzw' hmero hdisj hpol hsimple, hzeros,
    sumResiduesIn, tsum_subtype, tsum_eq_sum (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl ?_
    intro x hx
    rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hx),
      residue_logDeriv_eq (hf x (hfin.mem_toFinset.mp hx).1) (hntop x (hfin.mem_toFinset.mp hx).1)]
  · intro x hx
    rw [Set.indicator_of_notMem]
    intro hmem
    exact hx (hfin.mem_toFinset.mpr hmem)

/-! ### Two elementary facts about an entire function -/

/-- The zero set of an entire function that is not identically zero is finite inside any
axis-parallel rectangle. -/
private theorem rect_zeros_finite {g : ℂ → ℂ} {z w : ℂ} (gd : Differentiable ℂ g)
    (hex : ∃ v, g v ≠ 0) :
    (Complex.Rectangle z w ∩ {u : ℂ | g u = 0}).Finite := by
  have hKc : IsCompact (Complex.Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hcod : g ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ :=
    AnalyticOnNhd.preimage_zero_mem_codiscrete (f := g)
      (gd.differentiableOn.analyticOnNhd isOpen_univ) hex.choose_spec
  rw [Set.preimage_compl] at hcod
  obtain ⟨hclosed, hdisc⟩ := compl_mem_codiscrete_iff.mp hcod
  exact (hKc.inter_right hclosed).finite (hdisc.mono Set.inter_subset_right)

/-- An entire function that is not identically zero has finite order of vanishing at every
point: an infinite order at one point would force the function to vanish everywhere. -/
private theorem analyticOrderAt_ne_top_of_entire {g : ℂ → ℂ} (gd : Differentiable ℂ g)
    (hex : ∃ v, g v ≠ 0) (u : ℂ) : analyticOrderAt g u ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have h0 : AnalyticOnNhd ℂ g Set.univ := gd.differentiableOn.analyticOnNhd isOpen_univ
  have hz : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ := analyticOnNhd_const
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq h0 hz isPreconnected_univ
    (Set.mem_univ u) htop
  exact hex.choose_spec (heq (Set.mem_univ hex.choose))


end LeanLab.HelfgottMajor.SplitStripCountShort


namespace LeanLab.HelfgottMajor.SplitS1Backlund362Short
open Complex

private lemma ii_vert {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) (T : ℝ)
    (hS : ∀ t : ℝ, (2 + (t : ℂ) * I) ∈ S) :
    IntervalIntegrable (fun t : ℝ => f (2 + (t : ℂ) * I) * I) MeasureTheory.volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul _ continuousOn_const
  exact hf.comp (Continuous.continuousOn (by fun_prop)) (by intro t _; exact hS t)

private lemma ii_horiz {f : ℂ → ℂ} {S : Set ℂ} (hf : ContinuousOn f S) (T : ℝ)
    (hS : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2, ((σ : ℂ) + (T : ℂ) * I) ∈ S) :
    IntervalIntegrable (fun σ : ℝ => f ((σ : ℂ) + (T : ℂ) * I)) MeasureTheory.volume (1 / 2) 2 := by
  apply ContinuousOn.intervalIntegrable
  exact hf.comp (Continuous.continuousOn (by fun_prop)) (by intro σ hσ; exact hS σ hσ)

private lemma cont_D : ContinuousOn (logDeriv riemannZeta)
    {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} := by
  have hZd : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hZa := hZd.analyticOnNhd isOpen_compl_singleton
  have hsub : {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} ⊆ {1}ᶜ := fun s hs => hs.2.1
  have : ContinuousOn (fun s => deriv riemannZeta s / riemannZeta s)
      {s : ℂ | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0} :=
    (hZa.deriv.continuousOn.mono hsub).div (hZd.continuousOn.mono hsub) (fun s hs => hs.2.2)
  exact this


end LeanLab.HelfgottMajor.SplitS1Backlund362Short


namespace LeanLab.HelfgottMajor.Backlund715Short
open Complex Set ZeroCount1623 Filter Topology
open LeanLab.HelfgottMajor.Backlund715
open LeanLab.HelfgottMajor.SplitS1Backlund362Short
open scoped ComplexConjugate

local notation "ζ" => riemannZeta

private theorem xi_one_sub (s : ℂ) : (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (1 - s) = (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) s := by
  dsimp only
  rw [completedRiemannZeta₀_one_sub]
  ring


private theorem xi_at_zero_and_one : (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) 0 = 1 / 2 ∧ (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) 1 = 1 / 2 := by
  constructor <;> norm_num


private theorem xi_zero_iff :
    (∀ ρ : ℂ, (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) ρ = 0 ↔ (ζ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1)) ∧
    (∀ ρ : ℂ, ζ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      analyticOrderNatAt (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) ρ = analyticOrderNatAt ζ ρ) := by
  have heq : ∀ z : ℂ, 0 < z.re → z ≠ 1 → (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) z =
      (z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) / 2) * riemannZeta z := by
    intro z hz hz1
    have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
    have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hG : Gamma (z / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [riemannZeta_eq_completedRiemannZeta₀ hz0]
    dsimp only
    field_simp
    ring
  have hfac : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
      z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) / 2 ≠ 0 := by
    intro z hz hz1
    apply div_ne_zero _ (by norm_num)
    apply mul_ne_zero _ (Gamma_ne_zero_of_re_pos (by simp; linarith))
    apply mul_ne_zero _ ((Complex.cpow_ne_zero_iff).mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
    exact mul_ne_zero (by intro h; norm_num [h] at hz) (sub_ne_zero.mpr hz1)
  have hp : ∀ z : ℂ, 0 < z.re → z ≠ 1 → ((fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) z = 0 ↔ riemannZeta z = 0) := by
    intro z hz hz1
    rw [heq z hz hz1, mul_eq_zero, or_iff_right (hfac z hz hz1)]
  constructor
  · intro z
    constructor
    · intro hz
      have hz0 : z ≠ 0 := by intro h; subst z; norm_num at hz
      have hz1 : z ≠ 1 := by intro h; subst z; norm_num at hz
      have hre : 0 < z.re := by
        by_contra hn
        have hwr : 1 ≤ (1 - z).re := by simp; linarith
        have hw1 : 1 - z ≠ 1 := by intro h; apply hz0; linear_combination -h
        have hw0 := riemannZeta_ne_zero_of_one_le_re hwr
        have hsym : (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (1 - z) = (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) z := by
          dsimp only
          rw [completedRiemannZeta₀_one_sub]
          ring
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
      apply DifferentiableOn.analyticAt _ ((isOpen_re_gt 0).mem_nhds h0)
      intro w hw
      change 0 < w.re at hw
      apply DifferentiableAt.differentiableWithinAt
      unfold a
      have hdG : DifferentiableAt ℂ (fun v : ℂ => Gamma (v / 2)) w :=
        (hasDerivAt_Gamma_of_re_pos (by simp; linarith)).differentiableAt.comp w (by fun_prop)
      have hdpi : DifferentiableAt ℂ (fun v : ℂ => (Real.pi : ℂ) ^ (-v / 2)) w :=
        (show DifferentiableAt ℂ (fun v : ℂ => -v / 2) w by fun_prop).const_cpow
          (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
      fun_prop
    have he : (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) =ᶠ[𝓝 z] a * riemannZeta := by
      filter_upwards [(isOpen_re_gt 0).mem_nhds h0, isOpen_ne.mem_nhds hza] with w hw hw1
      exact heq w hw hw1
    have hζ : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hza
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hζ,
      analyticOrderAt_eq_zero.mpr (Or.inr ha0), zero_add]


/-- On an upper rectangle without boundary zeros the book gives each enclosed zero full weight. -/
private theorem count_rectangle {f : ℂ → ℂ} (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 0 < T)
    (hz : ∀ z, f z = 0 ↔ riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1)
    (hm : ∀ z, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
      analyticOrderNatAt f z = analyticOrderNatAt riemannZeta z)
    (hr : ∀ z, f z = 0 → z.im ≠ 0)
    (ho : ∀ z, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T)
    (hf : (Complex.Rectangle (⟨-1,0⟩ : ℂ) (⟨2,T⟩ : ℂ) ∩ {z : ℂ | f z = 0}).Finite) :
    (bookCount χ T : ℂ) = ∑ z ∈ hf.toFinset, (analyticOrderNatAt f z : ℂ) := by
  classical
  have hset : (stripZeros_finite χ T).toFinset.filter (fun z => 0 ≤ z.im) = hf.toFinset := by
    ext z
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq,
      stripZeros, DirichletCharacter.LFunction_modOne_eq, Complex.Rectangle, mem_reProdIm]
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 2), uIcc_of_le hT.le, hz]
    constructor
    · rintro ⟨⟨h0, h1, h2, h3⟩, h4⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, h4, (le_abs_self _).trans h3⟩, h0, h1, h2⟩
    · rintro ⟨⟨_, h3, h4⟩, h0, h1, h2⟩
      exact ⟨⟨h0, h1, h2, by rwa [abs_of_nonneg h3]⟩, h3⟩
  unfold bookCount
  rw [hset]
  push_cast
  refine Finset.sum_congr rfl fun z h => ?_
  have h0 : f z = 0 := (hf.mem_toFinset.mp h).2
  obtain ⟨h1,h2,h3⟩ := (hz z).mp h0
  simp [halfWeight, hr z h0, ho z h1 h2 h3, mult, DirichletCharacter.LFunction_modOne_eq,
    hm z h1 h2 h3]
private theorem xi_conj (s : ℂ) : (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (conj s) = conj ((fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) s) := by
  have h := completedRiemannZeta_conj s
  simp only [completedRiemannZeta_eq, map_sub, map_div₀, map_one] at h
  have h' : completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by linear_combination h
  simp only [h', map_add, map_div₀, map_mul, map_sub, map_one, map_ofNat]

private theorem xi_diff : Differentiable ℂ (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) := by
  have hg := differentiable_completedZeta₀
  fun_prop

private theorem xi_log_conj (s : ℂ) : logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (conj s) = conj (logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) s) := by
  have he : (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) = fun z => conj ((fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (conj z)) := by funext z; simp [xi_conj]
  have hd : deriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (conj s) = conj (deriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) s) := by
    conv_lhs => rw [he]
    exact deriv_conj_conj' (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) s
  simp [logDeriv_apply, hd, xi_conj]

/-- The logarithmic derivative of (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) changes sign and conjugates on reflection in the critical line. -/
private theorem xi_reflect (s : ℂ) : logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (1 - conj s) = -conj (logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) s) := by
  let w := conj s
  have h := (xi_diff (1-w)).hasDerivAt.comp w ((hasDerivAt_id w).const_sub 1)
  have he : (fun z : ℂ => (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (1-z)) = (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) := funext xi_one_sub
  change HasDerivAt (fun z => (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (1-z)) (deriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (1-w) * -1) w at h
  rw [he] at h
  have hd : deriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (1-w) = - deriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) w := by rw [h.deriv]; ring
  change logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (1-w) = _
  have hsym := xi_one_sub w
  dsimp only at hsym
  rw [← xi_log_conj, logDeriv_apply, logDeriv_apply, hd, hsym, neg_div]

private theorem xi_real_nonzero {z : ℂ} (hz : (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) z = 0) : z.im ≠ 0 := by
  intro hi
  obtain ⟨h, h0, h1⟩ := (xi_zero_iff.1 z).mp hz
  have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  have hv := ZetaRealSegment1123Short.zeta_ne_zero_of_real h0 h1
  apply hv
  rwa [he]

/-- The real part of the normalized upper rectangle integral equals the one sided zero count. -/
private theorem xi_rectangle_count (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 0 < T)
    (ho : ∀ z, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T) :
    RectangleIntegral' (logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)) (⟨-1,0⟩ : ℂ) (⟨2,T⟩ : ℂ) = (bookCount χ T : ℂ) := by
  have he : ∃ w, (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) w ≠ 0 := ⟨0, by rw [xi_at_zero_and_one.1]; norm_num⟩
  have hf := SplitStripCountShort.rect_zeros_finite (z := (⟨-1,0⟩ : ℂ)) (w := (⟨2,T⟩ : ℂ)) xi_diff he
  rw [count_rectangle χ hT xi_zero_iff.1 xi_zero_iff.2 (fun _ => xi_real_nonzero) ho hf]
  apply SplitStripCountShort.rect_logDeriv_eq_sum_mult (by norm_num) hT.le
    (fun u _ => xi_diff.analyticAt u) (fun u _ => SplitStripCountShort.analyticOrderAt_ne_top_of_entire xi_diff he u)
  intro z hb hz
  obtain ⟨h,h0,h1⟩ := (xi_zero_iff.1 z).mp hz
  rcases hb with ((hbot | hleft) | htop) | hright
  · exact xi_real_nonzero hz hbot.2
  · have hr : z.re = -1 := hleft.1
    linarith
  · exact ho z h h0 h1 htop.2
  · have hr : z.re = 2 := hright.1
    linarith

/-- Logarithmic differentiation of (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) on the zero free part of the right half plane. -/
private theorem logDeriv_xi_off_zeros (s : ℂ) (hs : 0 < s.re) (hne : s ≠ 1)
    (hzeta : riemannZeta s ≠ 0) :
    logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) s = 1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2
      + logDeriv riemannZeta s := by
  have heq : ∀ z : ℂ, 0 < z.re → z ≠ 1 → (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) z =
      z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) * riemannZeta z * (2 : ℂ)⁻¹ := by
    intro z hz hz1'
    have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1')
    have hG : Gamma (z / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hpi : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [riemannZeta_eq_completedRiemannZeta₀ hz0]
    dsimp only
    field_simp
    ring
  have heq' : (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) =ᶠ[𝓝 s] (fun z =>
      z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) * riemannZeta z * (2 : ℂ)⁻¹) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs, isOpen_ne.mem_nhds hne] with z hz hn
    exact heq z hz hn
  rw [(logDeriv_congr_nhds heq').self_of_nhds, logDeriv_mul_const _ _ (by norm_num)]
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hG : Gamma (s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hdG : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s := by
    apply DifferentiableAt.comp s ((hasDerivAt_Gamma_of_re_pos (by simp; linarith)).differentiableAt)
    fun_prop
  have hdpi : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
    exact (show DifferentiableAt ℂ (fun z : ℂ => -z / 2) s by fun_prop).const_cpow
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [logDeriv_fun_mul s (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hpi) hG)
    hzeta (by fun_prop) (differentiableAt_riemannZeta hne)]
  rw [logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2))
    (g := fun z : ℂ => Gamma (z / 2)) s (mul_ne_zero (mul_ne_zero hs0 hs1) hpi) hG
    ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hdpi) hdG]
  rw [logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1))
    (g := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s (mul_ne_zero hs0 hs1) hpi (by fun_prop) hdpi]
  rw [logDeriv_fun_mul s hs0 hs1 (by fun_prop) (by fun_prop)]
  have hp : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_fun_comp (f := fun z : ℂ => (Real.pi : ℂ) ^ z)
      (g := fun z : ℂ => -z / 2) (by fun_prop (disch := exact Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) (by fun_prop)]
    simp only [Complex.logDeriv_const_cpow (ofReal_ne_zero.mpr Real.pi_ne_zero)]
    simp [← Complex.ofReal_log Real.pi_pos.le]
    ring
  have hgamma : logDeriv (fun z : ℂ => Gamma (z / 2)) s = digamma (s / 2) / 2 := by
    rw [logDeriv_fun_comp (f := Gamma) (g := fun z : ℂ => z / 2)
      (hasDerivAt_Gamma_of_re_pos (by simp; linarith)).differentiableAt (by fun_prop)]
    simp [← digamma_def, div_eq_mul_inv]
  rw [hp, hgamma]
  simp [logDeriv_apply]
  ring
open MeasureTheory intervalIntegral

private theorem pathIm_add (f g : ℂ → ℂ) (T : ℝ)
    (fv : IntervalIntegrable (fun y : ℝ => f (2 + (y : ℂ) * I)) volume 0 T)
    (gv : IntervalIntegrable (fun y : ℝ => g (2 + (y : ℂ) * I)) volume 0 T)
    (fh : IntervalIntegrable (fun x : ℝ => f (x + (T : ℂ) * I)) volume (1/2) 2)
    (gh : IntervalIntegrable (fun x : ℝ => g (x + (T : ℂ) * I)) volume (1/2) 2) :
    pathIm (fun z => f z + g z) T = pathIm f T + pathIm g T := by
  unfold pathIm
  simp_rw [add_mul]
  rw [integral_add (fv.mul_const _) (gv.mul_const _), integral_add fh gh]
  simp only [sub_im, add_im]
  ring

/-- Off zero ordinates the upper rectangle gives the exact Riemann von Mangoldt identity. -/
private theorem backlund_identity (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 0 < T)
    (ho : ∀ z, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T) :
    bookCount χ T = BookZeroS1127b.rsTheta T / Real.pi + 1 + pathIm (logDeriv riemannZeta) T / Real.pi := by
  let P (z : ℂ) := z⁻¹ + (z-1)⁻¹
  let G (z : ℂ) := logDeriv Complex.Gamma (z/2)/2 - (Real.log Real.pi : ℂ)/2
  let Z := logDeriv riemannZeta
  have top_nz (x : ℝ) : (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) ((x : ℂ) + T*I) ≠ 0 := by
    intro h
    obtain ⟨ha,hb,hc⟩ := (xi_zero_iff.1 _).mp h
    exact ho _ ha hb hc (by simp)
  have lc {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (hn : f z ≠ 0) :
      ContinuousAt (logDeriv f) z :=
    h.deriv.continuousAt.div h.continuousAt hn
  have top_cont : Continuous (fun x : ℝ => logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) (x + (T : ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + T*I)
    · exact lc (xi_diff.analyticAt _) (top_nz x)
    · fun_prop
  have fold := rectangle_fold T xi_reflect
    (fun x => by simpa only [conj_ofReal] using (xi_log_conj (x : ℂ)).symm) top_cont
  change _ = 2 * pathIm (logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)) T at fold
  have hcount := xi_rectangle_count χ hT ho
  let R := RectangleIntegral (logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)) (⟨-1,0⟩ : ℂ) (⟨2,T⟩ : ℂ)
  change (1 / (2 * (Real.pi : ℂ) * I)) * R = _ at hcount
  have he : R = (2 * (Real.pi : ℂ) * I) * (bookCount χ T : ℂ) := by
    have hn : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [hn] at hcount
    linear_combination hcount
  have him := congrArg im he
  change R.im = _ at fold
  norm_num [mul_im, mul_re] at him
  have hval : Real.pi * bookCount χ T = pathIm (logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)) T := by linarith
  have top_point (x : ℝ) (hx : x ∈ Set.uIcc (1/2 : ℝ) 2) :
      0 < ((x : ℂ)+T*I).re ∧ (x : ℂ)+T*I ≠ 1 ∧ riemannZeta ((x : ℂ)+T*I) ≠ 0 := by
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hp : 0 < ((x : ℂ)+T*I).re := by simp; linarith [hx.1]
    refine ⟨hp, fun h => ?_, fun h => ?_⟩
    · have := congrArg im h
      simp at this
      linarith
    · by_cases h1 : ((x : ℂ)+T*I).re < 1
      · exact ho _ h hp h1 (by simp)
      · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h1) h
  have right_point (y : ℝ) : 0 < (2+(y : ℂ)*I).re ∧ 2+(y : ℂ)*I ≠ 1 ∧
      riemannZeta (2+(y : ℂ)*I) ≠ 0 := by
    refine ⟨by norm_num, fun h => ?_, riemannZeta_ne_zero_of_one_le_re (by norm_num)⟩
    have := congrArg re h
    norm_num at this
  have integr {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.re → z ≠ 1 → riemannZeta z ≠ 0 → ContinuousAt f z) :
      IntervalIntegrable (fun y : ℝ => f (2 + (y : ℂ)*I)) volume 0 T ∧
      IntervalIntegrable (fun x : ℝ => f (x + (T : ℂ)*I)) volume (1/2) 2 := by
    constructor
    · apply ContinuousOn.intervalIntegrable
      intro y _
      obtain ⟨h1,h2,h3⟩ := right_point y
      exact ((hf _ h1 h2 h3).comp (f := fun y : ℝ => 2 + (y : ℂ)*I) (by fun_prop)).continuousWithinAt
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      obtain ⟨h1,h2,h3⟩ := top_point x hx
      exact ((hf _ h1 h2 h3).comp (f := fun x : ℝ => (x : ℂ)+T*I) (by fun_prop)).continuousWithinAt
  obtain ⟨pv,ph⟩ := integr (f := P) (by
    intro z hz hn _
    have hnz : z ≠ 0 := by intro h; subst z; norm_num at hz
    exact (continuousAt_id.inv₀ hnz).add
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hn)))
  obtain ⟨gv,gh⟩ := integr (f := G) (by
    intro z hz _ _
    have hh : 0 < (z/2).re := by simpa using half_pos hz
    have ha : AnalyticAt ℂ Complex.Gamma (z/2) :=
      DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re})
        (fun w hw => (hasDerivAt_Gamma_of_re_pos hw).differentiableAt.differentiableWithinAt)
        ((isOpen_re_gt 0).mem_nhds hh)
    exact (((lc ha (Gamma_ne_zero_of_re_pos hh)).comp (f := fun z : ℂ => z/2)
      (by fun_prop)).div_const 2).sub continuousAt_const)
  obtain ⟨zv,zh⟩ := integr (f := Z) (fun z _ h1 hn => lc (analyticOn_riemannZeta z h1) hn)
  have eqp (z : ℂ) (h1 : 0 < z.re) (h2 : z ≠ 1) (h3 : riemannZeta z ≠ 0) :
      logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) z = P z + G z + Z z := by
    rw [logDeriv_xi_off_zeros z h1 h2 h3]
    simp only [P,G,Z,one_div,digamma_def]
    ring
  have hpath : pathIm (logDeriv (fun s : ℂ => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)) T = pathIm (fun z => P z + G z + Z z) T := by
    unfold pathIm
    congr 2
    · apply integral_congr
      intro y _
      obtain ⟨h1,h2,h3⟩ := right_point y
      exact congrArg (fun w : ℂ => w * I) (eqp _ h1 h2 h3)
    · apply integral_congr
      intro x hx
      obtain ⟨h1,h2,h3⟩ := top_point x hx
      exact eqp _ h1 h2 h3
  rw [hpath, pathIm_add _ Z T (pv.add gv) zv (ph.add gh) zh, pathIm_add P G T pv gv ph gh,
    show pathIm P T = Real.pi from pathIm_poles hT, show pathIm G T = _ from pathIm_gamma T] at hval
  change bookCount χ T = _ / Real.pi + 1 + pathIm (logDeriv riemannZeta) T / Real.pi
  field_simp [Real.pi_ne_zero]
  linarith

end LeanLab.HelfgottMajor.Backlund715Short


namespace LeanLab.HelfgottMajor.Backlund746Short
open Complex Set
open LeanLab.HelfgottMajor.Backlund715 LeanLab.HelfgottMajor.SplitS1Backlund362Short

/-- Zeta has positive real part along the vertical path at real part two. -/
private theorem zeta_re_pos_vertical (t : ℝ) : 0 < (riemannZeta (2 + (t : ℂ) * I)).re := by
  let s : ℂ := 2 + (t : ℂ) * I
  let f (n : ℕ) := 1 / (n : ℂ) ^ s
  have hre : s.re = 2 := by norm_num [s, Complex.mul_re]
  have hs : 1 < s.re := by rw [hre]; norm_num
  have hne : s ≠ 0 := by intro h; rw [h, zero_re] at hre; norm_num at hre
  have hsum : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hI : ∑ n ∈ Finset.range 2, f n = 1 := by
    simp [Finset.sum_range_succ, f, zero_cpow hne]
  have htail : riemannZeta s - 1 = ∑' n, f (n + 2) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs, ← hsum.sum_add_tsum_nat_add 2, hI, add_sub_cancel_left]
  have hnorm (n : ℕ) : ‖f (n + 2)‖ = 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    dsimp only [f]
    rw [norm_div, norm_one, ← Complex.ofReal_natCast (n + 2),
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrealI : ∑ n ∈ Finset.range 2, (1 : ℝ) / (n : ℝ) ^ 2 = 1 := by
    norm_num [Finset.sum_range_succ]
  have hrealTail : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
    rw [hasSum_zeta_two.tsum_eq, hrealI] at h
    linarith
  have hn : ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [htail, ← hrealTail, ← tsum_congr hnorm]
    apply norm_tsum_le_tsum_norm
    simpa only [hnorm] using (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
  have hπ : Real.pi ^ 2 / 6 - 1 < 1 := by
    have hh := pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num : (2 : ℕ) ≠ 0)
    nlinarith
  have h := (Complex.abs_re_le_norm (riemannZeta s - 1)).trans_lt (hn.trans_lt hπ)
  rw [sub_re, one_re] at h
  change 0 < (riemannZeta s).re
  linarith [(abs_lt.mp h).1]

/-- Positivity along the horizontal edge keeps the argument term within one half. -/
private theorem zetaS_abs_lt_half_of_re_pos {T : ℝ} (hT : 0 < T)
    (htop : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → 0 < (riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re) :
    |pathIm (logDeriv riemannZeta) T / Real.pi| < 1 / 2 := by
  let V (t : ℝ) : ℂ := 2 + (t : ℂ) * I
  let H (σ : ℝ) : ℂ := (σ : ℂ) + (T : ℂ) * I
  let U : Set ℂ := {s | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0}
  have hpre (t : ℝ) : 0 < (riemannZeta (V t)).re := zeta_re_pos_vertical t
  have hpos (σ : ℝ) (hσ : σ ∈ Set.uIcc (1 / 2 : ℝ) 2) : 0 < (riemannZeta (H σ)).re := by
    rw [Set.uIcc_of_le (by norm_num)] at hσ
    exact htop σ hσ.1 hσ.2
  have hvU (t : ℝ) : V t ∈ U := by
    have hv : (V t).re = 2 := by simp [V]
    refine ⟨by rw [hv]; norm_num, ?_, ?_⟩
    · intro h
      rw [h, one_re] at hv
      norm_num at hv
    · intro h
      have hp := hpre t
      rw [h, zero_re] at hp
      exact (lt_irrefl 0) hp
  have hhU (σ : ℝ) (hσ : σ ∈ Set.uIcc (1 / 2 : ℝ) 2) : H σ ∈ U := by
    have hr : (H σ).re = σ := by simp [H]
    have hi : (H σ).im = T := by simp [H]
    have ha : 1 / 2 ≤ σ := by rw [Set.uIcc_of_le (by norm_num)] at hσ; exact hσ.1
    refine ⟨by rw [hr]; linarith, ?_, ?_⟩
    · intro h
      rw [h, one_im] at hi
      exact hT.ne' hi.symm
    · intro h
      have hp := hpos σ hσ
      rw [h, zero_re] at hp
      exact (lt_irrefl 0) hp
  have hD (s : ℂ) (hs : s ∈ U) (hp : 0 < (riemannZeta s).re) :
      HasDerivAt (fun w : ℂ => Complex.log (riemannZeta w)) (logDeriv riemannZeta s) s := by
    have h := (Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hp))).comp s
      (differentiableAt_riemannZeta hs.2.1).hasDerivAt
    exact h.congr_deriv (by rw [logDeriv_apply]; ring)
  have hvD (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.log (riemannZeta (V t)))
      (logDeriv riemannZeta (V t) * I) t := by
    have hv : HasDerivAt V I t := by
      simpa [V] using (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add 2
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      (hD (V t) (hvU t) (hpre t)).scomp t hv
  have hhD (σ : ℝ) (hσ : σ ∈ Set.uIcc (1 / 2 : ℝ) 2) :
      HasDerivAt (fun σ : ℝ => Complex.log (riemannZeta (H σ))) (logDeriv riemannZeta (H σ)) σ := by
    have hh : HasDerivAt H 1 σ := by
      simpa [H] using ((hasDerivAt_id σ).ofReal_comp).add_const ((T : ℂ) * I)
    simpa only [Function.comp_def, smul_eq_mul, one_mul] using
      (hD (H σ) (hhU σ hσ) (hpos σ hσ)).scomp σ hh
  have hvint : (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I) =
      Complex.log (riemannZeta (V T)) - Complex.log (riemannZeta (V 0)) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hvD t)
      (ii_vert cont_D T hvU)
  have hhint : (∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (H σ)) =
      Complex.log (riemannZeta (H 2)) - Complex.log (riemannZeta (H (1 / 2))) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhD (ii_horiz cont_D T hhU)
  have he : V T = H 2 := by norm_num [V, H]
  have hzero : (Complex.log (riemannZeta (V 0))).im = 0 := by
    rw [Complex.log_im, Complex.arg_eq_zero_iff]
    refine ⟨(hpre 0).le, ?_⟩
    have h : riemannZeta (V 0) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by simp [V, riemannZeta_two]
    rw [h, ofReal_im]
  have hpath : pathIm (logDeriv riemannZeta) T / Real.pi =
        (riemannZeta (H (1 / 2))).arg / Real.pi := by
    unfold pathIm
    change ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I) -
      (∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (H σ))).im / Real.pi = _
    rw [hvint, hhint, he, sub_im, sub_im, sub_im, hzero]
    simp only [Complex.log_im]
    ring
  rw [hpath, abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  have hp : 0 < (riemannZeta (H (1 / 2))).re := htop _ le_rfl (by norm_num)
  convert Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp) using 1
  ring

end LeanLab.HelfgottMajor.Backlund746Short


namespace LeanLab.HelfgottMajor.Prep1122BinetSplit
open Complex MeasureTheory Set

section DigammaLaplace1122b
open Filter
open scoped Topology

section Series1122b
open Real

private theorem one_sub_pow_le_n_mul_1122b {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) :
    1 - b ^ n ≤ (n : ℝ) * (1 - b) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hmem0 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb0, hb1⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmono : MonotoneOn (fun t : ℝ => (1 - t ^ n) - (n : ℝ) * (1 - t)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · fun_prop
    · exact (by fun_prop : DifferentiableOn ℝ (fun t : ℝ => t ^ n) (interior (Set.Icc 0 1))).const_sub
        (1 : ℝ) |>.sub ((differentiableOn_const (c := (n : ℝ))).mul
          ((differentiableOn_const (c := (1 : ℝ))).sub differentiableOn_id))
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
      have hderiv : deriv (fun t : ℝ => (1 - t ^ n) - (n : ℝ) * (1 - t)) x
          = (n : ℝ) - (n : ℝ) * x ^ (n - 1) := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1) * 1) x :=
          (hasDerivAt_id x).pow n
        have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ n) (-((n : ℝ) * x ^ (n - 1) * 1)) x :=
          h1.const_sub 1
        have h3 : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        have h4 : HasDerivAt (fun t : ℝ => (n : ℝ) * (1 - t)) ((n : ℝ) * (-1)) x :=
          h3.const_mul (n : ℝ)
        have h5 := h2.sub h4
        change deriv ((fun t : ℝ => 1 - t ^ n) - fun t : ℝ => (n : ℝ) * (1 - t)) x
          = (n : ℝ) - (n : ℝ) * x ^ (n - 1)
        rw [h5.deriv]
        ring
      rw [hderiv]
      have hle : x ^ (n - 1) ≤ 1 := pow_le_one₀ hx'.1 hx'.2
      nlinarith
  have h := hmono hmem0 hmem1 hb1
  simp only [one_pow] at h
  linarith

private theorem exp_le_two_of_le_half_1122b {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : Real.exp x ≤ Real.exp (1 / 2) := Real.exp_le_exp_of_le hx
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hlt : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    calc Real.exp (1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp_of_le hlt
      _ = 2 := Real.exp_log (by norm_num)
  exact h1.trans h2

/-- `1 - v^2 ≤ exp v * (1 - v)` on `[0, 1/2]`. -/
private theorem one_sub_sq_le_exp_mul_1122b {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    1 - v ^ 2 ≤ Real.exp v * (1 - v) := by
  have hmono :
      MonotoneOn (fun t : ℝ => Real.exp t * (1 - t) - 1 + t ^ 2) (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · fun_prop
    · intro x hx
      have he : DifferentiableWithinAt ℝ (fun t : ℝ => Real.exp t) (interior (Set.Icc 0 (1 / 2))) x :=
        Real.differentiableAt_exp.differentiableWithinAt
      have h1 : DifferentiableWithinAt ℝ (fun t : ℝ => 1 - t) (interior (Set.Icc 0 (1 / 2))) x := by
        fun_prop
      have h3 : DifferentiableWithinAt ℝ (fun t : ℝ => t ^ 2) (interior (Set.Icc 0 (1 / 2))) x := by
        fun_prop
      exact ((he.mul h1).sub_const 1).add h3
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
      have hderiv : deriv (fun t : ℝ => Real.exp t * (1 - t) - 1 + t ^ 2) x
          = x * (2 - Real.exp x) := by
        have he : HasDerivAt (fun t : ℝ => Real.exp t) (Real.exp x) x := Real.hasDerivAt_exp x
        have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x := by
          simpa using (hasDerivAt_id x).const_sub 1
        have h2 : HasDerivAt (fun t : ℝ => Real.exp t * (1 - t))
            (Real.exp x * (1 - x) + Real.exp x * (-1)) x := he.mul h1
        have h3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1) * 1) x :=
          (hasDerivAt_id x).pow 2
        have h4 := (h2.sub_const 1).add h3
        change deriv (((fun x : ℝ => Real.exp x * (1 - x) - 1) + fun t : ℝ => t ^ 2)) x
          = x * (2 - Real.exp x)
        rw [h4.deriv]
        ring
      rw [hderiv]
      have hexp : Real.exp x ≤ 2 := exp_le_two_of_le_half_1122b hx'.2
      have hnn : 0 ≤ 2 - Real.exp x := by linarith
      exact mul_nonneg hx'.1 hnn
  have h := hmono (Set.mem_Icc.mpr ⟨le_refl 0, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨hv0, hv⟩) hv0
  beta_reduce at h
  simp only [Real.exp_zero, pow_two, mul_zero, add_zero] at h
  linarith

/-- The reverse half of the exponential comparison, with the harmless constant `2`. -/
private theorem exp_neg_sub_one_sub_div_pow_le_1122b {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    Real.exp (-x) - (1 - x / n) ^ n ≤ 2 * x ^ 2 * Real.exp (-x) / n := by
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set v : ℝ := x / n with hv
  have hx_eq : x = (n : ℝ) * v := by
    rw [hv]; field_simp
  have hv0 : 0 ≤ v := by
    rw [hv]; positivity
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_one hnpos]; exact_mod_cast hxn
  have hpow : (1 - x / n) ^ n = (1 - v) ^ n := by rw [hv]
  have hexp : Real.exp (-x) = (Real.exp (-v)) ^ n := by
    rw [hx_eq, show -((n : ℝ) * v) = (n : ℝ) * (-v) by ring, Real.exp_nat_mul]
  have hb0 : 0 ≤ Real.exp v * (1 - v) := by
    have h : 0 ≤ 1 - v := by linarith
    positivity
  have hb1 : Real.exp v * (1 - v) ≤ 1 := by
    have h := Real.one_sub_div_pow_le_exp_neg (n := 1) (t := v) (by
      have hc : ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [hc]; exact hv1)
    simp only [Nat.cast_one, div_one, pow_one] at h
    have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos v).le
    have h3 : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add]; simp
    exact h2.trans_eq h3
  have hmul : Real.exp (-v) * Real.exp v = 1 := by
    rw [← Real.exp_add]; simp
  have hone : (Real.exp (-v)) ^ n * (Real.exp v) ^ n = 1 := by
    rw [← mul_pow, hmul, one_pow]
  have hkey : (Real.exp (-v)) ^ n - (1 - v) ^ n =
      (Real.exp (-v)) ^ n * (1 - (Real.exp v * (1 - v)) ^ n) := by
    rw [mul_pow, mul_sub, mul_one]
    have hassoc : (Real.exp (-v)) ^ n * ((Real.exp v) ^ n * (1 - v) ^ n) =
        ((Real.exp (-v)) ^ n * (Real.exp v) ^ n) * (1 - v) ^ n := by ring
    rw [hassoc, hone, one_mul]
  have hmain : Real.exp (-x) - (1 - x / n) ^ n =
      Real.exp (-x) * (1 - (Real.exp v * (1 - v)) ^ n) := by
    rw [hpow, hexp]
    exact hkey
  rw [hmain]
  have hstep : 1 - (Real.exp v * (1 - v)) ^ n ≤ 2 * (n : ℝ) * v ^ 2 := by
    rcases lt_or_ge (2 * (n : ℝ) * v ^ 2) 1 with hsmall | hbig
    · have hv2 : v ^ 2 < 1 / (2 * (n : ℝ)) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
        nlinarith
      have hvhalf : v ≤ 1 / 2 := by
        have h4 : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          linarith
        have hv24 : v ^ 2 ≤ 1 / 4 := le_of_lt (lt_of_lt_of_le hv2 h4)
        nlinarith [sq_nonneg (v - 1 / 2)]
      have hb : 1 - v ^ 2 ≤ Real.exp v * (1 - v) := one_sub_sq_le_exp_mul_1122b hv0 hvhalf
      have h := one_sub_pow_le_n_mul_1122b hb0 hb1 n
      nlinarith
    · have hle1 : (Real.exp v * (1 - v)) ^ n ≤ 1 := pow_le_one₀ hb0 hb1
      have hnn : (0 : ℝ) ≤ (Real.exp v * (1 - v)) ^ n := pow_nonneg hb0 n
      have h1 : 1 - (Real.exp v * (1 - v)) ^ n ≤ 1 := by linarith
      exact h1.trans hbig
  have hx2 : x ^ 2 = (n : ℝ) ^ 2 * v ^ 2 := by rw [hx_eq]; ring
  have hrhs : 2 * x ^ 2 * Real.exp (-x) / n = Real.exp (-x) * (2 * (n : ℝ) * v ^ 2) := by
    rw [hx2]; field_simp
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-x)).le

/-! ### The closed form of `logDeriv (GammaSeq · n)` -/

private theorem hasDerivAt_GammaSeq_1122b {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    HasDerivAt (fun w : ℂ => Complex.GammaSeq w n)
      (Complex.GammaSeq s n *
        ((Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹)) s := by
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  set P : ℂ → ℂ := fun w => ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)) with hPdef
  have hne : ∀ j ∈ Finset.range (n + 1), (s + (j : ℂ)) ≠ 0 := by
    intro j hj
    have hre : (s + (j : ℂ)).re = s.re + (j : ℝ) := by simp
    have hpos : 0 < (s + (j : ℂ)).re := by
      rw [hre]
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    exact fun h => by rw [h] at hpos; exact lt_irrefl 0 hpos
  have hPne : P s ≠ 0 := by
    rw [hPdef, Finset.prod_ne_zero_iff]
    exact hne
  have hP : HasDerivAt P (P s * ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹) s := by
    have hsum : (∑ j ∈ Finset.range (n + 1),
        (∏ i ∈ (Finset.range (n + 1)).erase j, (s + (i : ℂ))) • (1 : ℂ))
        = P s * ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [smul_eq_mul, mul_one, hPdef]
      rw [← Finset.prod_erase_mul (Finset.range (n + 1)) (fun i => (s + (i : ℂ))) hj]
      rw [mul_assoc, mul_inv_cancel₀ (hne j hj), mul_one]
    have h := HasDerivAt.finsetProd (u := Finset.range (n + 1))
      (f := fun j : ℕ => fun w : ℂ => w + (j : ℂ)) (f' := fun j : ℕ => (1 : ℂ))
      (fun j hj => (hasDerivAt_id s).add_const (j : ℂ))
    rw [hsum] at h
    rw [hPdef] at h
    have hfun : (fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)))
        = ∏ i ∈ Finset.range (n + 1), fun w : ℂ => w + (i : ℂ) := by
      funext w
      rw [Finset.prod_apply]
    rw [hfun] at h
    rw [hPdef, hfun]
    exact h
  have hbase : HasDerivAt (fun w : ℂ => (n : ℂ) ^ w)
      ((n : ℂ) ^ s * Complex.log (n : ℂ) * 1) s :=
    HasDerivAt.const_cpow (hasDerivAt_id s) (Or.inl (Nat.cast_ne_zero.mpr hn))
  have hA : HasDerivAt (fun w : ℂ => (n : ℂ) ^ w * (Nat.factorial n : ℂ))
      ((n : ℂ) ^ s * Complex.log (n : ℂ) * 1 * (Nat.factorial n : ℂ)) s :=
    hbase.mul_const _
  have hquot := hA.div hP hPne
  have hfun : (fun w : ℂ => Complex.GammaSeq w n) =
      ((fun w : ℂ => (n : ℂ) ^ w * (Nat.factorial n : ℂ)) / P) := by
    funext w
    simp only [hPdef, Pi.div_apply, Complex.GammaSeq]
  have hprod : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ≠ 0 := by
    simpa only [hPdef] using hPne
  have hval : (((n : ℂ) ^ s * Complex.log (n : ℂ) * 1 * (Nat.factorial n : ℂ)) * P s -
      ((n : ℂ) ^ s * (Nat.factorial n : ℂ)) *
        (P s * ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹)) / (P s) ^ 2 =
      Complex.GammaSeq s n *
        ((Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹) := by
    rw [hlog]
    simp only [hPdef, Complex.GammaSeq]
    field_simp
  rw [hfun, ← hval]
  exact hquot

/-- `GammaSeq · n` does not vanish on `Re s > 0`. -/
private theorem GammaSeq_ne_zero_1122b {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq s n ≠ 0 := by
  have hne : ∀ j ∈ Finset.range (n + 1), (s + (j : ℂ)) ≠ 0 := by
    intro j hj
    have hre : (s + (j : ℂ)).re = s.re + (j : ℝ) := by simp
    have hpos : 0 < (s + (j : ℂ)).re := by
      rw [hre]
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    exact fun h => by rw [h] at hpos; exact lt_irrefl 0 hpos
  simp only [Complex.GammaSeq]
  refine div_ne_zero (mul_ne_zero ?_ ?_) (Finset.prod_ne_zero_iff.mpr hne)
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- The digamma-series summand: the logarithmic derivative of `GammaSeq · n`. -/
private theorem logDeriv_GammaSeq_1122b {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    logDeriv (fun w : ℂ => Complex.GammaSeq w n) s =
      (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹ := by
  have hG : Complex.GammaSeq s n ≠ 0 := GammaSeq_ne_zero_1122b hs hn
  rw [logDeriv_apply, (hasDerivAt_GammaSeq_1122b hs hn).deriv]
  field_simp

/-! ### The real weight, its integrability, and its vanishing tail -/

/-- On `Re s ∈ [σ, R]` the modulus weight `x^(Re s - 1)` is dominated by
`x^(σ-1) + x^(R-1)`, separately on `(0,1]` and `[1,∞)`. -/
private theorem rpow_re_sub_one_le_1122b {σ R : ℝ} {s : ℂ} (h1 : σ ≤ s.re) (h2 : s.re ≤ R) {x : ℝ}
    (hx : 0 < x) :
    x ^ (s.re - 1) ≤ x ^ (σ - 1) + x ^ (R - 1) := by
  have h0σ : (0 : ℝ) ≤ x ^ (σ - 1) := Real.rpow_nonneg hx.le _
  have h0R : (0 : ℝ) ≤ x ^ (R - 1) := Real.rpow_nonneg hx.le _
  rcases le_total (1:ℝ) x with hx1 | hx1
  · have hle : x ^ (s.re - 1) ≤ x ^ (R - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  · have hle : x ^ (s.re - 1) ≤ x ^ (σ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
    linarith

private theorem integrableOn_exp_mul_rpow_sub_one_1122b {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (p - 1)) (Set.Ioi (0 : ℝ)) :=
  Real.GammaIntegral_convergent hp

private theorem integrableOn_exp_mul_weight_1122b {σ R : ℝ} (hσ : 0 < σ) (hR : σ ≤ R) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * (x ^ (σ - 1) + x ^ (R - 1)))
      (Set.Ioi (0 : ℝ)) := by
  have hR0 : 0 < R := lt_of_lt_of_le hσ hR
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (σ - 1)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_rpow_sub_one_1122b hσ
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (R - 1)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_rpow_sub_one_1122b hR0
  have h := h1.add h2
  convert h using 1
  ext x
  simp only [Pi.add_apply, mul_add]

/-- The tail of an integrable function on `Ioi 0` vanishes. -/
private theorem tendsto_integral_Ioi_natCast_zero_1122b {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi (0 : ℝ))) :
    Tendsto (fun n : ℕ => ∫ x in Set.Ioi (n : ℝ), g x) atTop (𝓝 0) := by
  have hmain : Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(n : ℝ), g x) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), g x)) :=
    intervalIntegral_tendsto_integral_Ioi (μ := volume) (a := (0 : ℝ)) (f := g) hg
      tendsto_natCast_atTop_atTop
  have hfun : ∀ n : ℕ, (∫ x in Set.Ioi (n : ℝ), g x) =
      (∫ x in Set.Ioi (0 : ℝ), g x) - ∫ x in (0 : ℝ)..(n : ℝ), g x := by
    intro n
    have h := intervalIntegral.integral_Ioi_sub_Ioi (μ := volume) (f := g) (a := (0 : ℝ))
      (b := (n : ℝ)) hg (by positivity)
    linarith
  have hlim : Tendsto (fun n : ℕ => ((∫ x in Set.Ioi (0 : ℝ), g x) -
      ∫ x in (0 : ℝ)..(n : ℝ), g x)) atTop (𝓝 ((∫ x in Set.Ioi (0 : ℝ), g x) -
      (∫ x in Set.Ioi (0 : ℝ), g x))) :=
    tendsto_const_nhds.sub hmain
  simp only [sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards with n
  exact (hfun n).symm

/-! ### Toward `tendstoLocallyUniformlyOn_GammaSeq`: the uniform strip bound -/

/-- `x^2 * x^(p-1) = x^(p+1)` for `x > 0`. -/
private theorem sq_mul_rpow_sub_one_1122b {p x : ℝ} (hx : 0 < x) : x ^ 2 * x ^ (p - 1) = x ^ (p + 1) := by
  rw [← Real.rpow_natCast (x := x) (n := 2), ← Real.rpow_add hx]
  congr 1
  push_cast
  ring

private theorem integrableOn_exp_mul_weight_sq_1122b {σ R : ℝ} (hσ : 0 < σ) (hR : σ ≤ R) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ 2 * (x ^ (σ - 1) + x ^ (R - 1)))
      (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_exp_mul_weight_1122b (σ := σ + 2) (R := R + 2) (by linarith) (by linarith)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := hx
  have e1 : x ^ (σ + 2 - 1) = x ^ 2 * x ^ (σ - 1) := by
    rw [show σ + 2 - 1 = (σ - 1) + 2 by ring, Real.rpow_add hx0,
      ← Real.rpow_natCast (x := x) (n := 2)]
    ring
  have e2 : x ^ (R + 2 - 1) = x ^ 2 * x ^ (R - 1) := by
    rw [show R + 2 - 1 = (R - 1) + 2 by ring, Real.rpow_add hx0,
      ← Real.rpow_natCast (x := x) (n := 2)]
    ring
  simp only []
  rw [e1, e2]
  ring

/-- The uniform-in-`s` bound on a vertical strip. -/
private theorem norm_GammaSeq_sub_Gamma_le_1122b {σ R : ℝ} (hσ : 0 < σ) (hR : σ ≤ R) {n : ℕ}
    (hn : 2 ≤ n) {s : ℂ} (h1 : σ ≤ s.re) (h2 : s.re ≤ R) :
    ‖Complex.GammaSeq s n - Complex.Gamma s‖ ≤
      (2 / (n : ℝ)) * (∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-x) * x ^ 2 * (x ^ (σ - 1) + x ^ (R - 1))) +
        ∫ x in Set.Ioi (n : ℝ), Real.exp (-x) * (x ^ (σ - 1) + x ^ (R - 1)) := by
  have hsr : 0 < s.re := lt_of_lt_of_le hσ h1
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by positivity
  have hle : (0 : ℝ) ≤ (n : ℝ) := hnpos.le
  set F : ℝ → ℂ := fun x => ↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1) with hF
  set G : ℝ → ℂ := fun x => ↑((1 - x / n) ^ n) * (x : ℂ) ^ (s - 1) with hG
  have hFint : IntegrableOn F (Set.Ioi (0 : ℝ)) := by
    rw [hF]; exact Complex.GammaIntegral_convergent hsr
  have hFs : Complex.Gamma s = ∫ x in Set.Ioi (0 : ℝ), F x := by
    rw [hF]
    exact Complex.Gamma_eq_integral hsr
  have hGs : Complex.GammaSeq s n = ∫ x in (0 : ℝ)..(n : ℝ), G x := by
    rw [hG]; exact Complex.GammaSeq_eq_approx_Gamma_integral hsr hn0
  have hFI' : IntervalIntegrable F volume (0 : ℝ) (n : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hFint.mono_set Set.Ioc_subset_Ioi_self
  have hFIn : IntegrableOn F (Set.Ioi (n : ℝ)) := hFint.mono_set (Set.Ioi_subset_Ioi hle)
  have hGI : IntervalIntegrable G volume (0 : ℝ) (n : ℝ) := by
    rw [hG]
    apply IntervalIntegrable.continuousOn_mul
    · exact intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
    · fun_prop
  have hsplit : (∫ x in (0 : ℝ)..(n : ℝ), F x) + ∫ x in Set.Ioi (n : ℝ), F x
      = ∫ x in Set.Ioi (0 : ℝ), F x :=
    intervalIntegral.integral_interval_add_Ioi hFint hFIn
  have hd : Complex.GammaSeq s n - Complex.Gamma s =
      (∫ x in (0 : ℝ)..(n : ℝ), (G x - F x)) - ∫ x in Set.Ioi (n : ℝ), F x := by
    rw [hGs, hFs, intervalIntegral.integral_sub hGI hFI', ← hsplit]
    ring
  rw [hd]
  have hmaj : ∀ x ∈ Set.Ioo (0 : ℝ) (n : ℝ),
      ‖G x - F x‖ ≤ 2 / (n : ℝ) * (Real.exp (-x) * x ^ 2 * (x ^ (σ - 1) + x ^ (R - 1))) := by
    intro x hx
    obtain ⟨hx0, hxn⟩ := hx
    have hxn' : x ≤ (n : ℝ) := le_of_lt hxn
    have hGF : G x - F x = ↑((1 - x / n) ^ n - Real.exp (-x)) * (x : ℂ) ^ (s - 1) := by
      rw [hG, hF]; push_cast; ring
    rw [hGF, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
        Real.norm_eq_abs]
    have hnonpos : (1 - x / n) ^ n - Real.exp (-x) ≤ 0 := by
      have := Real.one_sub_div_pow_le_exp_neg (n := n) (t := x) hxn'
      linarith
    rw [abs_of_nonpos hnonpos, neg_sub]
    have hkey := exp_neg_sub_one_sub_div_pow_le_1122b hn hx0.le hxn'
    have hrw : x ^ (s.re - 1) ≤ x ^ (σ - 1) + x ^ (R - 1) := rpow_re_sub_one_le_1122b h1 h2 hx0
    have h1' : (0 : ℝ) ≤ x ^ (s.re - 1) := Real.rpow_nonneg hx0.le _
    calc (Real.exp (-x) - (1 - x / n) ^ n) * x ^ (s.re - 1)
        ≤ (2 * x ^ 2 * Real.exp (-x) / n) * (x ^ (σ - 1) + x ^ (R - 1)) :=
          mul_le_mul hkey hrw h1' (by positivity)
      _ = 2 / (n : ℝ) * (Real.exp (-x) * x ^ 2 * (x ^ (σ - 1) + x ^ (R - 1))) := by
          field_simp
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    have stepA : (∫ x in (0 : ℝ)..(n : ℝ), ‖G x - F x‖) ≤ 2 / (n : ℝ) *
        ∫ x in (0 : ℝ)..(n : ℝ),
          (Real.exp (-x) * x ^ 2 * (x ^ (σ - 1) + x ^ (R - 1))) := by
      have hInt : IntervalIntegrable (fun x : ℝ =>
          2 / (n : ℝ) * (Real.exp (-x) * x ^ 2 * (x ^ (σ - 1) + x ^ (R - 1))))
          volume (0 : ℝ) (n : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
        exact ((integrableOn_exp_mul_weight_sq_1122b (σ := σ) (R := R) hσ hR).mono_set
          Set.Ioc_subset_Ioi_self).const_mul _
      have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hle ((hGI.sub hFI').norm)
        hInt hmaj
      rwa [intervalIntegral.integral_const_mul] at hmono
    have stepB : (∫ x in (0 : ℝ)..(n : ℝ),
          (Real.exp (-x) * x ^ 2 * (x ^ (σ - 1) + x ^ (R - 1))))
        ≤ ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-x) * x ^ 2 * (x ^ (σ - 1) + x ^ (R - 1))) := by
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_mono_set (f := fun x : ℝ =>
        Real.exp (-x) * x ^ 2 * (x ^ (σ - 1) + x ^ (R - 1)))
        (integrableOn_exp_mul_weight_sq_1122b (σ := σ) (R := R) hσ hR) ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        have hw : (0 : ℝ) ≤ x ^ (σ - 1) + x ^ (R - 1) := by
          have a := Real.rpow_nonneg hx0.le (σ - 1)
          have b := Real.rpow_nonneg hx0.le (R - 1)
          linarith
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg x)) hw
      · exact ae_of_all _ (fun x hx => Set.Ioc_subset_Ioi_self hx)
    exact stepA.trans (mul_le_mul_of_nonneg_left stepB (by positivity))
  · refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (f := fun x => ‖F x‖)
      (g := fun x => Real.exp (-x) * (x ^ (σ - 1) + x ^ (R - 1)))
      (hFIn.norm) ((integrableOn_exp_mul_weight_1122b hσ hR).mono_set (Set.Ioi_subset_Ioi hle))
      measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := lt_trans hnpos hx
    rw [hF, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (rpow_re_sub_one_le_1122b h1 h2 hx0) (Real.exp_pos _).le

/-- `GammaSeq · n` converges to `Gamma` locally uniformly on `Re s > 0`.  This is the
Mathlib-missing locally uniform strengthening of `Complex.GammaSeq_tendsto_Gamma`. -/
private theorem GammaSeq_tendstoLocallyUniformlyOn_1122b :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => Complex.GammaSeq s n) Complex.Gamma
      atTop {z : ℂ | 0 < z.re} := by
  intro u hu x hx
  rw [Metric.mem_uniformity_dist] at hu
  obtain ⟨ε, hε, hεu⟩ := hu
  have hx0 : 0 < x.re := hx
  have hσ : 0 < x.re / 2 := by linarith
  have hσR : x.re / 2 ≤ x.re + 1 := by linarith
  set C : ℝ := ∫ y in Set.Ioi (0 : ℝ),
    Real.exp (-y) * y ^ 2 * (y ^ (x.re / 2 - 1) + y ^ (x.re + 1 - 1)) with hCdef
  have htend1 : Tendsto (fun n : ℕ => 2 / (n : ℝ) * C) atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
    have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ) * C) atTop (𝓝 (0 * C)) := h.mul_const C
    simpa using h2
  have htend2 : Tendsto (fun n : ℕ => ∫ y in Set.Ioi (n : ℝ),
      Real.exp (-y) * (y ^ (x.re / 2 - 1) + y ^ (x.re + 1 - 1))) atTop (𝓝 0) :=
    tendsto_integral_Ioi_natCast_zero_1122b (integrableOn_exp_mul_weight_1122b hσ hσR)
  have htendB : Tendsto (fun n : ℕ => 2 / (n : ℝ) * C + ∫ y in Set.Ioi (n : ℝ),
      Real.exp (-y) * (y ^ (x.re / 2 - 1) + y ^ (x.re + 1 - 1))) atTop (𝓝 (0 + 0)) :=
    htend1.add htend2
  rw [add_zero] at htendB
  have hev : ∀ᶠ n : ℕ in atTop, 2 / (n : ℝ) * C + ∫ y in Set.Ioi (n : ℝ),
      Real.exp (-y) * (y ^ (x.re / 2 - 1) + y ^ (x.re + 1 - 1)) < ε :=
    htendB.eventually (isOpen_Iio.mem_nhds hε)
  have hopen : IsOpen {y : ℂ | x.re / 2 < y.re ∧ y.re < x.re + 1} := by
    have h : {y : ℂ | x.re / 2 < y.re ∧ y.re < x.re + 1} =
        Complex.re ⁻¹' Set.Ioo (x.re / 2) (x.re + 1) := by
      ext y
      simp [Set.mem_Ioo]
    rw [h]
    exact isOpen_Ioo.preimage Complex.continuous_re
  refine ⟨{y : ℂ | x.re / 2 < y.re ∧ y.re < x.re + 1}, ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨by linarith, by linarith⟩)
  · filter_upwards [hev, eventually_ge_atTop 2] with n hnB hn2
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    refine hεu ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (norm_GammaSeq_sub_Gamma_le_1122b hσ hσR hn2 (s := y) hy1.le hy2.le) hnB


/-- The digamma series: `ψ(z) = lim_n (log n - Σ_{j≤n} 1/(z+j))` on `Re z > 0`,
from the locally uniform convergence of the Weierstrass product. -/
private theorem digamma_tendsto_1122b {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹)
      atTop (𝓝 (Complex.digamma z)) := by
  have hs : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (fun w : ℂ => Complex.GammaSeq w n) {w : ℂ | 0 < w.re} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro w hw
    exact (hasDerivAt_GammaSeq_1122b (n := n) hw (Nat.one_le_iff_ne_zero.mp hn)).differentiableAt.differentiableWithinAt
  have hg : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  have h := Complex.logDeriv_tendsto hs (show z ∈ {w : ℂ | 0 < w.re} from hz)
    GammaSeq_tendstoLocallyUniformlyOn_1122b hf hg
  rw [Complex.digamma_def]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact logDeriv_GammaSeq_1122b hz (Nat.one_le_iff_ne_zero.mp hn)




end Series1122b

/-- The Laplace integral of a complex exponential: for re a positive,
∫_0^∞ e^{-ta} dt = 1/a, with integrability. -/
private lemma laplace_exp_1122b (a : ℂ) (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(t : ℂ) * a)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * a) = 1 / a := by
  have ha' : (-a).re < 0 := by simp; linarith
  have he : (fun t : ℝ => Complex.exp (-(t : ℂ) * a)) = fun t : ℝ => Complex.exp (-a * t) := by
    funext t; ring_nf
  rw [he]
  refine ⟨integrableOn_exp_mul_complex_Ioi ha' 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi ha' 0]
  simp

/-- Frullani's integral for complex w with re w positive:
log w = ∫_0^∞ (e^{-t} - e^{-tw})/t dt, with integrability. Proved by Fubini on
(e^{-t} - e^{-tw})/t = ∫_0^1 (w - 1) e^{-t(1 + u(w - 1))} du. -/
private lemma frullani_1122b (w : ℂ) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => ((Real.exp (-t) : ℂ) - Complex.exp (-(t : ℂ) * w)) / (t : ℂ))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) : ℂ) - Complex.exp (-(t : ℂ) * w)) / (t : ℂ) =
        Complex.log w := by
  by_cases hw1 : w = 1
  · subst hw1
    simp only [mul_one, Complex.ofReal_exp, Complex.ofReal_neg, sub_self, zero_div,
      integral_zero, Complex.log_one, and_true]
    exact integrableOn_zero
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  set c : ℝ := min 1 w.re with hc
  have hc0 : 0 < c := lt_min one_pos hw
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcw : c ≤ w.re := min_le_right _ _
  -- the real part of 1 + u(w - 1) on [0, 1]
  have hre : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → c ≤ (1 + (u : ℂ) * (w - 1)).re := by
    intro u hu0 hu1
    simp only [add_re, one_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, one_im, zero_mul,
      sub_zero]
    nlinarith
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hμ
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  set F : ℝ → ℝ → ℂ := fun t u => (w - 1) * Complex.exp (-(t : ℂ) * (1 + (u : ℂ) * (w - 1)))
    with hF
  have hFm : Continuous (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]; fun_prop
  have hg1 : Integrable (fun t : ℝ => ‖w - 1‖ * Real.exp (-c * t)) μ :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hg2 : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrableOn_const measure_Ioc_lt_top.ne
  have hFI : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (hg1.mul_prod hg2).mono' hFm.aestronglyMeasurable ?_
    rw [hμ, hν, Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall (fun p hp => ?_)
    obtain ⟨ht, hu⟩ := hp
    have ht0 : (0 : ℝ) < p.1 := ht
    obtain ⟨hu0, hu1⟩ := hu
    have h := hre p.2 hu0.le hu1
    simp only [hF, Function.uncurry_def, norm_mul, Complex.norm_exp, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have : (-(p.1 : ℂ) * (1 + (p.2 : ℂ) * (w - 1))).re =
        -(p.1 * (1 + (p.2 : ℂ) * (w - 1)).re) := by simp
    rw [this]
    nlinarith
  -- the inner integral in u
  have hinner_u : ∀ t : ℝ, 0 < t → ∫ u, F t u ∂ν =
      ((Real.exp (-t) : ℂ) - Complex.exp (-(t : ℂ) * w)) / (t : ℂ) := by
    intro t ht
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hcne : -(t : ℂ) * (w - 1) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr htne) hw1'
    have hpt : ∀ u : ℝ, F t u = ((w - 1) * Complex.exp (-(t : ℂ))) *
        Complex.exp ((-(t : ℂ) * (w - 1)) * u) := by
      intro u; simp only [hF]; rw [mul_assoc, ← Complex.exp_add]; ring_nf
    rw [hν, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hcne]
    have e1 : Complex.exp (-(t : ℂ)) * Complex.exp (-(t : ℂ) * (w - 1) * ((1 : ℝ) : ℂ)) =
        Complex.exp (-(t : ℂ) * w) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e0 : Complex.exp (-(t : ℂ) * (w - 1) * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [e0, Complex.ofReal_exp, Complex.ofReal_neg, ← e1]
    field_simp
    ring
  -- the inner integral in t
  have hinner_t : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∫ t, F t u ∂μ = (w - 1) / (1 + (u : ℂ) * (w - 1)) := by
    intro u hu0 hu1
    have hpos : 0 < (1 + (u : ℂ) * (w - 1)).re := lt_of_lt_of_le hc0 (hre u hu0 hu1)
    simp only [hF]
    rw [integral_const_mul, hμ, (laplace_exp_1122b _ hpos).2]
    ring
  -- the outer integral in u
  have hlog : ∫ u in (0 : ℝ)..1, (w - 1) / (1 + (u : ℂ) * (w - 1)) = Complex.log w := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => Complex.log (1 + (u : ℂ) * (w - 1)))
        ((w - 1) / (1 + (u : ℂ) * (w - 1))) u := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      have hpos : 0 < (1 + (u : ℂ) * (w - 1)).re := lt_of_lt_of_le hc0 (hre u hu.1 hu.2)
      have h1 : HasDerivAt (fun u : ℝ => 1 + (u : ℂ) * (w - 1)) (w - 1) u := by
        have := ((hasDerivAt_id u).ofReal_comp).mul_const (w - 1)
        simpa using this.const_add 1
      exact h1.clog_real (Or.inl hpos)
    have hcont : ContinuousOn (fun u : ℝ => (w - 1) / (1 + (u : ℂ) * (w - 1))) (uIcc 0 1) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      have hpos : 0 < (1 + (u : ℂ) * (w - 1)).re := lt_of_lt_of_le hc0 (hre u hu.1 hu.2)
      intro h; rw [h] at hpos; simp at hpos
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
    simp
  have hleft : Integrable (fun t => ∫ u, F t u ∂ν) μ := hFI.integral_prod_left
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), ∫ u, F t u ∂ν =
      ((Real.exp (-t) : ℂ) - Complex.exp (-(t : ℂ) * w)) / (t : ℂ) := fun t ht => hinner_u t ht
  refine ⟨?_, ?_⟩
  · exact (show IntegrableOn (fun t => ∫ u, F t u ∂ν) (Ioi 0) by
      rw [IntegrableOn, ← hμ]; exact hleft).congr_fun hcongr
      measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi hcongr]
    change ∫ t, ∫ u, F t u ∂ν ∂μ = _
    rw [integral_integral_swap hFI, hν, ← hlog, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
    exact hinner_t u hu.1.le hu.2

/-- The kernel 1/t - 1/(1 - e^{-t}) lies in [-1, 0] for t positive,
from 1 - t ≤ e^{-t} and 1 + t ≤ e^{t}. -/
private lemma kernel_bound_1122b (t : ℝ) (ht : 0 < t) :
    -1 ≤ 1 / t - 1 / (1 - Real.exp (-t)) ∧ 1 / t - 1 / (1 - Real.exp (-t)) ≤ 0 := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h3 : (1 + t) * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    have hm : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-t)]
  have hd : 0 < 1 - Real.exp (-t) := by linarith
  constructor
  · rw [div_sub_div _ _ ht.ne' hd.ne', le_div_iff₀ (mul_pos ht hd)]
    nlinarith
  · rw [sub_nonpos, div_le_div_iff₀ ht hd]
    linarith

/-- The complex kernel has norm at most 1 for t positive. -/
private lemma kernel_norm_1122b (t : ℝ) (ht : 0 < t) :
    ‖1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))‖ ≤ 1 := by
  have hc : (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) =
      ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_le]
  obtain ⟨a, b⟩ := kernel_bound_1122b t ht
  exact ⟨a, by linarith⟩

/-- The Laplace transform of the kernel: integrable for re w positive, with norm at most
1/re w. -/
private lemma kernel_laplace_1122b (w : ℂ) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ =>
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w)) (Ioi 0) ∧
      ‖∫ t in Ioi (0 : ℝ),
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w)‖ ≤
          1 / w.re := by
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-w.re * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hb : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w)‖ ≤
        Real.exp (-w.re * t) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(t : ℂ) * w).re = -w.re * t := by simp; ring
    rw [hre]
    calc ‖1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))‖ * Real.exp (-w.re * t)
        ≤ 1 * Real.exp (-w.re * t) :=
          mul_le_mul_of_nonneg_right (kernel_norm_1122b t ht) (Real.exp_pos _).le
      _ = Real.exp (-w.re * t) := one_mul _
  have hm : AEStronglyMeasurable (fun t : ℝ =>
      (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w))
        (volume.restrict (Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop
  refine ⟨Integrable.mono' hg hm hb, ?_⟩
  refine (norm_integral_le_of_norm_le hg hb).trans_eq ?_
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp

/-- One step of the recurrence: for re w positive,
1/w = L(w + 1) - L(w) + log(w + 1) - log w, where L is the kernel Laplace transform. -/
private lemma step_1122b (w : ℂ) (hw : 0 < w.re) :
    1 / w = (∫ t in Ioi (0 : ℝ),
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * (w + 1))) -
      (∫ t in Ioi (0 : ℝ),
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w)) +
      Complex.log (w + 1) - Complex.log w := by
  have hw' : 0 < (w + 1).re := by simp; linarith
  obtain ⟨hL1, -⟩ := kernel_laplace_1122b (w + 1) hw'
  obtain ⟨hL0, -⟩ := kernel_laplace_1122b w hw
  obtain ⟨hF1, hF1v⟩ := frullani_1122b (w + 1) hw'
  obtain ⟨hF0, hF0v⟩ := frullani_1122b w hw
  obtain ⟨-, hE⟩ := laplace_exp_1122b w hw
  have hpt : ∀ t : ℝ, t ∈ Ioi (0 : ℝ) → Complex.exp (-(t : ℂ) * w) =
      (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * (w + 1)) -
          (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w) +
          ((Real.exp (-t) : ℂ) - Complex.exp (-(t : ℂ) * (w + 1))) / (t : ℂ) -
          ((Real.exp (-t) : ℂ) - Complex.exp (-(t : ℂ) * w)) / (t : ℂ) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hd : (1 - (Real.exp (-t) : ℂ)) ≠ 0 := by
      intro h
      have h' : ((1 - Real.exp (-t) : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]; exact h
      rw [Complex.ofReal_eq_zero] at h'
      linarith
    have hE1 : Complex.exp (-(t : ℂ) * (w + 1)) =
        Complex.exp (-(t : ℂ) * w) * (Real.exp (-t) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hE1]
    field_simp
    ring
  rw [← hF1v, ← hF0v, ← hE]
  have hcongr : ∫ t in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * w) =
      ∫ t in Ioi (0 : ℝ),
        ((1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * (w + 1)) -
          (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w) +
          ((Real.exp (-t) : ℂ) - Complex.exp (-(t : ℂ) * (w + 1))) / (t : ℂ) -
          ((Real.exp (-t) : ℂ) - Complex.exp (-(t : ℂ) * w)) / (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    exact hpt t ht
  have hA : IntegrableOn (fun t : ℝ =>
      (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * (w + 1)) -
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w)) (Ioi 0) :=
    hL1.sub hL0
  have hB : IntegrableOn (fun t : ℝ =>
      (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * (w + 1)) -
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * w) +
        ((Real.exp (-t) : ℂ) - Complex.exp (-(t : ℂ) * (w + 1))) / (t : ℂ)) (Ioi 0) :=
    hA.add hF1
  rw [hcongr, integral_sub hB hF0, integral_add hA hF1, integral_sub hL1 hL0]

/-- Telescoping the recurrence: Σ_{j<m} 1/(z + j) = L(z + m) - L(z) + log(z + m) - log z. -/
private lemma telescope_1122b (z : ℂ) (hz : 0 < z.re) (m : ℕ) :
    ∑ j ∈ Finset.range m, (z + (j : ℂ))⁻¹ =
      (∫ t in Ioi (0 : ℝ),
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * (z + m))) -
      (∫ t in Ioi (0 : ℝ),
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * z)) +
      Complex.log (z + m) - Complex.log z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hm : 0 < (z + (m : ℂ)).re := by
      simp; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have hs := step_1122b (z + m) hm
    have hc : z + ((m + 1 : ℕ) : ℂ) = z + (m : ℂ) + 1 := by push_cast; ring
    rw [hc, inv_eq_one_div, hs]
    ring

/-- The logarithmic correction tends to 0: log(z + n + 1) - log n → 0. -/
private lemma log_shift_tendsto_1122b (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => Complex.log (z + ((n + 1 : ℕ) : ℂ)) - (Real.log n : ℂ)) atTop
      (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (((1 / (n : ℝ)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at this
    exact this
  have h1 : Tendsto (fun n : ℕ => 1 + (z + 1) * (((1 / (n : ℝ)) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have := (h0.const_mul (z + 1)).const_add 1
    simpa using this
  have h2 := ((continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto).comp h1
  rw [Complex.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 1 + (z + 1) * (((1 / (n : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      zero_re, add_im, one_im] at hre
    have : 0 < (z.re + 1) * (1 / (n : ℝ)) := by positivity
    linarith
  have heq : z + ((n + 1 : ℕ) : ℂ) = (1 + (z + 1) * (((1 / (n : ℝ)) : ℝ) : ℂ)) * ((n : ℝ) : ℂ) := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
    push_cast
    field_simp
    ring
  simp only [Function.comp_apply]
  rw [heq, Complex.log_mul_ofReal _ hnpos _ hx]
  ring

/-- OLBC10 DLMF 5.9.13, the Laplace form of the digamma function from which Binet's
second formula DLMF 5.9.15, quoted at P0014 page 34 display 4.10 first line, is derived:
for re z above 0, ψ(z) = ln z + ∫_0^∞ (1/t - 1/(1 - e^{-t})) e^{-tz} dt.
PROVED here with no sorry: the recurrence of the right side, from Frullani's integral and
the Laplace transform of e^{-tw}, telescopes against the digamma series
ψ(z) = lim_n (ln n - Σ_{j ≤ n} 1/(z + j)), and the tail terms tend to 0. -/
private theorem digamma_log_laplace (z : ℂ) (hz : 0 < z.re) :
    digamma z = Complex.log z +
      ∫ t in Ioi (0 : ℝ),
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * z) := by
  have hL : Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ),
      (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) *
        Complex.exp (-(t : ℂ) * (z + ((n + 1 : ℕ) : ℂ)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hre : (z + ((n + 1 : ℕ) : ℂ)).re = z.re + ((n : ℝ) + 1) := by simp
    have hpos : 0 < (z + ((n + 1 : ℕ) : ℂ)).re := by rw [hre]; positivity
    refine (kernel_laplace_1122b _ hpos).2.trans ?_
    rw [hre]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlim : Tendsto (fun n : ℕ =>
      (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹) atTop
      (𝓝 (Complex.log z + ∫ t in Ioi (0 : ℝ),
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * z))) := by
    have h := (tendsto_const_nhds (x := Complex.log z + ∫ t in Ioi (0 : ℝ),
        (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * z))).sub
      (hL.add (log_shift_tendsto_1122b z hz))
    rw [add_zero, sub_zero] at h
    refine h.congr (fun n => ?_)
    rw [telescope_1122b z hz (n + 1)]
    ring
  exact tendsto_nhds_unique (digamma_tendsto_1122b hz) hlim

end DigammaLaplace1122b

section SinePlanck1122b

private lemma coth_hasSum_1122b (y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℕ => 2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2))
      (Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) - 1 / y) := by
  have hx : (I * y : ℂ) ∈ integerComplement := by
    rw [mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have h2 := congrArg Complex.im hn
    simp at h2
    linarith
  have hs := (summable_cotTerm hx).hasSum
  have hs1 := cot_series_rep' hx
  simp only [cotTerm] at hs
  rw [← hs1] at hs
  have hs2 := hs.mul_left I
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hsh : Real.sinh (Real.pi * y) ≠ 0 := by
    have := Real.sinh_pos_iff.mpr (by positivity : 0 < Real.pi * y); exact this.ne'
  have hshC : Complex.sinh ((Real.pi * y : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]; exact_mod_cast hsh
  rw [← Complex.hasSum_ofReal]
  convert hs2 using 1
  · funext n
    have hd : ((y : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < y ^ 2 + ((n : ℝ) + 1) ^ 2 := by positivity
      exact_mod_cast this.ne'
    have h1 : I * y - ((n : ℂ) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : I * y + ((n : ℂ) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    push_cast
    rw [div_add_div _ _ h1 h2, mul_div_assoc', div_eq_div_iff hd (mul_ne_zero h1 h2)]
    linear_combination (-(2 : ℂ) * y * (y ^ 2 + ((n : ℂ) + 1) ^ 2) + 2 * (y : ℂ) ^ 3) * I_sq
  · have hc : Complex.cot ((Real.pi : ℂ) * (I * y)) = Complex.cosh ((Real.pi * y : ℝ) : ℂ) /
        (Complex.sinh ((Real.pi * y : ℝ) : ℂ) * I) := by
      rw [Complex.cot, show (Real.pi : ℂ) * (I * y) = ((Real.pi * y : ℝ) : ℂ) * I by push_cast; ring,
        Complex.cos_mul_I, Complex.sin_mul_I]
    rw [hc, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    field_simp
private lemma laplace_sin_1122b (t : ℝ) (z : ℂ) (hz : 0 < z.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) * z) * (Real.sin (u * t) : ℂ) =
      (t : ℂ) / ((t : ℂ) ^ 2 + z ^ 2) := by
  have hA : (-z + t * I).re < 0 := by simp; linarith
  have hB : (-z - t * I).re < 0 := by simp; linarith
  have hpt : ∀ u : ℝ, Complex.exp (-(u : ℂ) * z) * (Real.sin (u * t) : ℂ) =
      (I / 2) * (Complex.exp ((-z - t * I) * u) - Complex.exp ((-z + t * I) * u)) := by
    intro u
    have e1 : Complex.exp ((-z - t * I) * u) =
        Complex.exp (-(u : ℂ) * z) * Complex.exp (-(((u * t : ℝ) : ℂ)) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp ((-z + t * I) * u) =
        Complex.exp (-(u : ℂ) * z) * Complex.exp (((u * t : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2, Complex.ofReal_sin, Complex.sin]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub (integrableOn_exp_mul_complex_Ioi hB 0)
    (integrableOn_exp_mul_complex_Ioi hA 0), integral_exp_mul_complex_Ioi hB,
    integral_exp_mul_complex_Ioi hA]
  have h1 : z + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : z - t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (t : ℂ) ^ 2 + z ^ 2 = (z + t * I) * (z - t * I) := by
    ring_nf; rw [I_sq]; ring
  have hB' : -z - t * I = -(z + t * I) := by ring
  have hA' : -z + t * I = -(z - t * I) := by ring
  rw [h3, hB', hA']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [div_neg, div_neg, neg_div, neg_div, neg_neg, neg_neg, div_sub_div _ _ h1 h2,
    eq_div_iff (mul_ne_zero h1 h2), mul_assoc, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]
  ring_nf
  rw [I_sq]
  ring

private lemma term_integral_1122b (a c : ℝ) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.sin (a * t) * Real.exp (-(c * t)) = a / (a ^ 2 + c ^ 2) := by
  have h := laplace_sin_1122b a (c : ℂ) (by simpa using hc)
  have hcongr : (fun u : ℝ => Complex.exp (-(u : ℂ) * c) * (Real.sin (u * a) : ℂ)) =
      fun u : ℝ => ((Real.sin (a * u) * Real.exp (-(c * u)) : ℝ) : ℂ) := by
    funext u
    push_cast
    rw [mul_comm (a : ℂ) u]
    ring_nf
  rw [hcongr, integral_complex_ofReal] at h
  exact_mod_cast h

private lemma geom_1122b (β t : ℝ) (hβ : 0 < β) (ht : 0 < t) :
    ∑' n : ℕ, Real.exp (-(((n : ℝ) + 1) * β * t)) = 1 / (Real.exp (β * t) - 1) := by
  set u := β * t with hu
  have hu0 : 0 < u := by positivity
  have hq0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hq1 : Real.exp (-u) < 1 := by
    have := Real.exp_lt_exp.mpr (show -u < 0 by linarith)
    simpa using this
  have hterm : ∀ n : ℕ, Real.exp (-(((n : ℝ) + 1) * β * t)) =
      Real.exp (-u) * Real.exp (-u) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add, hu]
    congr 1; ring
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have he : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu0
  have hne : Real.exp u - 1 ≠ 0 := by linarith
  have hne' : 1 - Real.exp (-u) ≠ 0 := by linarith
  rw [Real.exp_neg] at hne' ⊢
  field_simp

/-- GR00 3.911.2, PROVED: for a and β positive,
∫_0^∞ sin(at)/(e^{βt} - 1) dt = (π/(2β)) coth(aπ/β) - 1/(2a), by the geometric series,
termwise integration and Mathlib's `cot_series_rep'` at an imaginary point. -/
private theorem sine_planck (a β : ℝ) (ha : 0 < a) (hβ : 0 < β) :
    ∫ t in Ioi (0 : ℝ), Real.sin (a * t) / (Real.exp (β * t) - 1) =
      Real.pi / (2 * β) * (Real.cosh (a * Real.pi / β) / Real.sinh (a * Real.pi / β)) -
        1 / (2 * a) := by
  have codex_proof :
      ∫ t in Ioi (0 : ℝ), Real.sin (a * t) / (Real.exp (β * t) - 1) =
        Real.pi / (2 * β) * (Real.cosh (a * Real.pi / β) / Real.sinh (a * Real.pi / β)) -
          1 / (2 * a) := by
    have geometric_kernel (β t : ℝ) (hβ : 0 < β) (ht : 0 < t) :
        (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * β * t)) = 1 / (Real.exp (β * t) - 1) := by
      have he (n : ℕ) : Real.exp (-((n : ℝ) + 1) * β * t) =
          Real.exp (-β * t) * Real.exp (-β * t) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      have hr : ‖Real.exp (-β * t)‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_lt_one_iff.mpr
        nlinarith
      simp_rw [he]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
      rw [show -β * t = -(β * t) by ring, Real.exp_neg]
      have hE : Real.exp (β * t) ≠ 0 := (Real.exp_pos _).ne'
      have hE1 : Real.exp (β * t) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ ht))).ne'
      field_simp
      <;> ring

    have integrable_sine_exp (a c : ℝ) (hc : 0 < c) :
        IntegrableOn (fun t : ℝ => Real.exp (-c * t) * Real.sin (a * t)) (Ioi 0) := by
      have hM : IntegrableOn (fun t : ℝ => |a| * (t * Real.exp (-c * t))) (Ioi 0) := by
        apply Integrable.const_mul
        simpa only [Real.rpow_one] using!
          (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := c)
            (by norm_num) (by norm_num) hc)
      apply hM.mono' (by fun_prop)
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have hs := Real.abs_sin_le_abs (x := a * t)
      rw [abs_mul, abs_of_pos (show 0 < t from ht)] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (-c * t)]

    have sine_exp_integral (a c : ℝ) (hc : 0 < c) :
        (∫ t in Ioi (0 : ℝ), Real.exp (-c * t) * Real.sin (a * t)) = a / (c ^ 2 + a ^ 2) := by
      have hneg : (((-c : ℝ) : ℂ) + (a : ℂ) * Complex.I).re < 0 := by
        simp
        linarith
      have hi := integrableOn_exp_mul_complex_Ioi hneg 0
      have h := congrArg Complex.im (integral_exp_mul_complex_Ioi hneg 0)
      change RCLike.im (∫ x in Ioi (0 : ℝ),
        Complex.exp ((((-c : ℝ) : ℂ) + (a : ℂ) * Complex.I) * x)) = _ at h
      rw [← integral_im hi] at h
      simpa [Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.div_im, Complex.normSq_apply, pow_two, mul_comm, neg_div, neg_neg] using h

    have coth_series (x : ℝ) (hx : 0 < x) :
        (∑' n : ℕ, x / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) =
          Real.pi / 2 * (Real.cosh (Real.pi * x) / Real.sinh (Real.pi * x)) - 1 / (2 * x) := by
      have hz : (x : ℂ) * Complex.I ∈ Complex.integerComplement :=
        UpperHalfPlane.coe_mem_integerComplement ⟨(x : ℂ) * Complex.I, by simpa using hx⟩
      have hs := summable_cotTerm hz
      have h := congrArg Complex.im (cot_series_rep' hz)
      rw [Complex.im_tsum hs] at h
      have hterm (n : ℕ) :
          (1 / ((x : ℂ) * Complex.I - ((n : ℂ) + 1)) +
            1 / ((x : ℂ) * Complex.I + ((n : ℂ) + 1))).im =
              -2 * (x / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) := by
        simp only [Complex.add_im, Complex.div_im, Complex.one_im, Complex.one_re,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, mul_one, add_zero,
          zero_add, sub_zero, zero_sub, Complex.normSq_apply]
        ring
      simp_rw [hterm] at h
      rw [tsum_mul_left] at h
      have hcot : Complex.cot ((Real.pi : ℂ) * ((x : ℂ) * Complex.I)) =
          -((Real.cosh (Real.pi * x) / Real.sinh (Real.pi * x) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.cot, show (Real.pi : ℂ) * ((x : ℂ) * Complex.I) =
          (((Real.pi * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
        field_simp
        <;> ring_nf
        <;> simp [Complex.I_sq]
      rw [hcot] at h
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.div_im,
        Complex.one_im, Complex.one_re, Complex.mul_re, Complex.normSq_apply,
        zero_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_sub] at h
      have hx0 : x ≠ 0 := hx.ne'
      field_simp at h ⊢
      <;> nlinarith

    have sine_planck_series (a β : ℝ) (hβ : 0 < β) :
        (∫ t in Ioi (0 : ℝ), Real.sin (a * t) / (Real.exp (β * t) - 1)) =
          ∑' n : ℕ, a / ((((n : ℝ) + 1) * β) ^ 2 + a ^ 2) := by
      let F : ℕ → ℝ → ℝ := fun n t => Real.exp (-((n : ℝ) + 1) * β * t) * Real.sin (a * t)
      have hint (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
        simpa only [F, neg_mul] using!
          integrable_sine_exp a (((n : ℝ) + 1) * β) (by positivity)
      have hmajor (c : ℝ) (hc : 0 < c) :
          (∫ t in Ioi (0 : ℝ), ‖Real.exp (-c * t) * Real.sin (a * t)‖) ≤ |a| / c ^ 2 := by
        have htint : IntegrableOn (fun t : ℝ => t * Real.exp (-c * t)) (Ioi 0) := by
          simpa only [Real.rpow_one] using!
            (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := c)
              (by norm_num) (by norm_num) hc)
        have hcmp : (∫ t in Ioi (0 : ℝ), ‖Real.exp (-c * t) * Real.sin (a * t)‖) ≤
            ∫ t in Ioi (0 : ℝ), |a| * (t * Real.exp (-c * t)) := by
          apply integral_mono_ae (integrable_sine_exp a c hc).norm (htint.const_mul |a|)
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
          have hs := Real.abs_sin_le_abs (x := a * t)
          rw [abs_mul, abs_of_pos (show 0 < t from ht)] at hs
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          nlinarith [Real.exp_pos (-c * t)]
        have hGamma2 : Real.Gamma 2 = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
        have hG : (∫ t in Ioi (0 : ℝ), t * Real.exp (-c * t)) = (1 / c) ^ 2 := by
          simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one, hGamma2, neg_mul] using
            (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := c) (by norm_num) hc)
        calc (∫ t in Ioi (0 : ℝ), ‖Real.exp (-c * t) * Real.sin (a * t)‖)
          ≤ ∫ t in Ioi (0 : ℝ), |a| * (t * Real.exp (-c * t)) := hcmp
          _ = |a| / c ^ 2 := by rw [integral_const_mul, hG]; ring
      have hsBase : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
        have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
          simpa only [Real.rpow_two] using
            (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
        simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
      have hsum : Summable (fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
        apply Summable.of_nonneg_of_le
          (fun n => integral_nonneg (fun t => norm_nonneg (F n t)))
          (fun n => ?_) (hsBase.mul_left (|a| / β ^ 2))
        calc
          (∫ t in Ioi (0 : ℝ), ‖F n t‖) ≤ |a| / (((n : ℝ) + 1) * β) ^ 2 := by
            simpa only [F, neg_mul] using (hmajor (((n : ℝ) + 1) * β) (by positivity))
          _ = |a| / β ^ 2 * (((n : ℝ) + 1) ^ 2)⁻¹ := by
            simp [mul_pow, div_eq_mul_inv, mul_inv, mul_comm, mul_assoc, mul_left_comm]
      have hinter := integral_tsum_of_summable_integral_norm hint hsum
      have heq : ∀ t ∈ Ioi (0 : ℝ), (∑' n : ℕ, F n t) =
          Real.sin (a * t) / (Real.exp (β * t) - 1) := by
        intro t ht
        dsimp only [F]
        rw [tsum_mul_right, geometric_kernel β t hβ ht]
        ring
      calc (∫ t in Ioi (0 : ℝ), Real.sin (a * t) / (Real.exp (β * t) - 1))
        = ∫ t in Ioi (0 : ℝ), ∑' n : ℕ, F n t :=
          setIntegral_congr_fun measurableSet_Ioi (fun t ht => (heq t ht).symm)
        _ = ∑' n : ℕ, ∫ t in Ioi (0 : ℝ), F n t := hinter.symm
        _ = _ := by
          apply tsum_congr
          intro n
          simpa only [F, neg_mul] using
            sine_exp_integral a (((n : ℝ) + 1) * β) (by positivity)

    rw [sine_planck_series a β hβ]
    have hterm (n : ℕ) :
        a / ((((n : ℝ) + 1) * β) ^ 2 + a ^ 2) =
          (1 / β) * ((a / β) / ((a / β) ^ 2 + ((n : ℝ) + 1) ^ 2)) := by
      field_simp
      <;> ring
    simp_rw [hterm]
    rw [tsum_mul_left, coth_series (a / β) (div_pos ha hβ)]
    have harg : Real.pi * (a / β) = a * Real.pi / β := by ring
    simp_rw [harg]
    field_simp
    <;> ring
  have main_proof :
      ∫ t in Ioi (0 : ℝ), Real.sin (a * t) / (Real.exp (β * t) - 1) =
        Real.pi / (2 * β) * (Real.cosh (a * Real.pi / β) / Real.sinh (a * Real.pi / β)) -
          1 / (2 * a) := by
    set F : ℕ → ℝ → ℝ := fun n t => Real.sin (a * t) * Real.exp (-(((n : ℝ) + 1) * β * t)) with hF
    have hc : ∀ n : ℕ, 0 < ((n : ℝ) + 1) * β := fun n => by positivity
    -- the dominating functions a t e^{-ct}
    have hdomI : ∀ n : ℕ, Integrable (fun t : ℝ => a * (t * Real.exp (-((((n : ℝ) + 1) * β) * t))))
        (volume.restrict (Ioi 0)) := by
      intro n
      refine Integrable.const_mul ?_ _
      refine Integrable.of_integral_ne_zero ?_
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := ((n : ℝ) + 1) * β)
        (by norm_num) (hc n)
      have hcg : ∫ t in Ioi (0 : ℝ), t * Real.exp (-((((n : ℝ) + 1) * β) * t)) =
          ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-((((n : ℝ) + 1) * β) * t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      rw [hcg, h, Real.Gamma_two]
      have := hc n
      positivity
    have hdomV : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), a * (t * Real.exp (-((((n : ℝ) + 1) * β) * t))) =
        a / ((((n : ℝ) + 1) * β) ^ 2) := by
      intro n
      rw [integral_const_mul]
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := ((n : ℝ) + 1) * β)
        (by norm_num) (hc n)
      have hcg : ∫ t in Ioi (0 : ℝ), t * Real.exp (-((((n : ℝ) + 1) * β) * t)) =
          ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-((((n : ℝ) + 1) * β) * t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      rw [hcg, h, Real.Gamma_two, Real.rpow_two]
      field_simp
    have hbound : ∀ n : ℕ, ∀ t ∈ Ioi (0 : ℝ),
        ‖F n t‖ ≤ a * (t * Real.exp (-((((n : ℝ) + 1) * β) * t))) := by
      intro n t ht
      have ht0 : (0 : ℝ) < t := ht
      have hsin : |Real.sin (a * t)| ≤ a * t := by
        have := Real.abs_sin_le_abs (x := a * t)
        rwa [abs_of_pos (mul_pos ha ht0)] at this
      simp only [hF, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      have he := Real.exp_pos (-((((n : ℝ) + 1) * β) * t))
      rw [show -(((n : ℝ) + 1) * β * t) = -((((n : ℝ) + 1) * β) * t) by ring]
      nlinarith
    have hFm : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := by
      intro n
      refine Continuous.aestronglyMeasurable ?_
      simp only [hF]
      fun_prop
    have hint : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) := by
      intro n
      refine (hdomI n).mono' (hFm n) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall (hbound n)
    have hsumdom : Summable fun n : ℕ => a / ((((n : ℝ) + 1) * β) ^ 2) := by
      have h2 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
        have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
        simpa using this
      have := h2.mul_left (a / β ^ 2)
      refine this.congr (fun n => ?_)
      field_simp
    have hsum : Summable fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _))
        (fun n => ?_) hsumdom
      rw [← hdomV n]
      exact setIntegral_mono_on (hint n).norm (hdomI n) measurableSet_Ioi (hbound n)
    have key := integral_tsum_of_summable_integral_norm hint hsum
    have hgeo : ∀ t ∈ Ioi (0 : ℝ), Real.sin (a * t) / (Real.exp (β * t) - 1) = ∑' n, F n t := by
      intro t ht
      simp only [hF]
      rw [tsum_mul_left, geom_1122b β t hβ ht]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hgeo, ← key]
    have hterm : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), F n t =
        (1 / (2 * β)) * (2 * (a / β) / ((a / β) ^ 2 + ((n : ℝ) + 1) ^ 2)) := by
      intro n
      have h := term_integral_1122b a (((n : ℝ) + 1) * β) (hc n)
      have hcg : ∫ t in Ioi (0 : ℝ), F n t =
          ∫ t in Ioi (0 : ℝ), Real.sin (a * t) * Real.exp (-((((n : ℝ) + 1) * β) * t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
        simp only [hF]
      rw [hcg, h]
      have hβ0 : β ≠ 0 := hβ.ne'
      have hd : 0 < a ^ 2 + (((n : ℝ) + 1) * β) ^ 2 := by positivity
      have hd' : 0 < (a / β) ^ 2 + ((n : ℝ) + 1) ^ 2 := by positivity
      field_simp
    simp only [hterm]
    have hs := (coth_hasSum_1122b (a / β) (by positivity)).mul_left (1 / (2 * β))
    rw [hs.tsum_eq]
    have hβ0 : β ≠ 0 := hβ.ne'
    have ha0 : a ≠ 0 := ha.ne'
    rw [show Real.pi * (a / β) = a * Real.pi / β by ring]
    field_simp
  exact codex_proof.trans (main_proof.symm.trans main_proof)



end SinePlanck1122b

/-- LEAF: the Laplace transform of the sine, ∫_0^∞ e^{-uz} sin(ut) du = t/(t² + z²) for
real t and re z above 0, the inner integral of the interchange step from DLMF 5.9.13 to
DLMF 5.9.15, P0014 page 34 display 4.10 first line. Class EASY. PROVED here. -/
private theorem laplace_sin (t : ℝ) (z : ℂ) (hz : 0 < z.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) * z) * (Real.sin (u * t) : ℂ) =
      (t : ℂ) / ((t : ℂ) ^ 2 + z ^ 2) := by
  have hA : (-z + t * I).re < 0 := by simp; linarith
  have hB : (-z - t * I).re < 0 := by simp; linarith
  have hpt : ∀ u : ℝ, Complex.exp (-(u : ℂ) * z) * (Real.sin (u * t) : ℂ) =
      (I / 2) * (Complex.exp ((-z - t * I) * u) - Complex.exp ((-z + t * I) * u)) := by
    intro u
    have e1 : Complex.exp ((-z - t * I) * u) =
        Complex.exp (-(u : ℂ) * z) * Complex.exp (-(((u * t : ℝ) : ℂ)) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp ((-z + t * I) * u) =
        Complex.exp (-(u : ℂ) * z) * Complex.exp (((u * t : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2, Complex.ofReal_sin, Complex.sin]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub (integrableOn_exp_mul_complex_Ioi hB 0)
    (integrableOn_exp_mul_complex_Ioi hA 0), integral_exp_mul_complex_Ioi hB,
    integral_exp_mul_complex_Ioi hA]
  have h1 : z + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : z - t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (t : ℂ) ^ 2 + z ^ 2 = (z + t * I) * (z - t * I) := by
    ring_nf; rw [I_sq]; ring
  have hB' : -z - t * I = -(z + t * I) := by ring
  have hA' : -z + t * I = -(z - t * I) := by ring
  rw [h3, hB', hA']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [div_neg, div_neg, neg_div, neg_div, neg_neg, neg_neg, div_sub_div _ _ h1 h2,
    eq_div_iff (mul_ne_zero h1 h2), mul_assoc, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]
  ring_nf
  rw [I_sq]
  ring

/-- The kernel identity behind DLMF 5.9.13 to 5.9.15: for t positive,
1/t - 1/(1 - e^{-t}) = -1/2 - 2((π/(4π)) coth(tπ/(2π)) - 1/(2t)),
the right side being -1/2 - 2 ∫_0^∞ sin(tτ)/(e^{2πτ} - 1) dτ by `sine_planck`. -/
private lemma kernel_eq (t : ℝ) (ht : 0 < t) :
    1 / t - 1 / (1 - Real.exp (-t)) =
      -1 / 2 - 2 * (Real.pi / (2 * (2 * Real.pi)) *
        (Real.cosh (t * Real.pi / (2 * Real.pi)) / Real.sinh (t * Real.pi / (2 * Real.pi))) -
          1 / (2 * t)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hq : Real.pi / (2 * (2 * Real.pi)) = 1 / 4 := by field_simp; ring
  have hh : t * Real.pi / (2 * Real.pi) = t / 2 := by field_simp
  rw [hq, hh, Real.cosh_eq, Real.sinh_eq]
  set w := Real.exp (t / 2) with hw
  have hw1 : 1 < w := Real.one_lt_exp_iff.mpr (by linarith)
  have hw0 : 0 < w := by linarith
  have hneg : Real.exp (-(t / 2)) = w⁻¹ := by rw [Real.exp_neg]
  have hnegt : Real.exp (-t) = (w ^ 2)⁻¹ := by
    rw [hw, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [hneg, hnegt]
  have hwne : w ≠ 0 := hw0.ne'
  have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
  have hwd : w - w⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have : w * w = 1 := by
      have h0 := mul_inv_cancel₀ hwne
      rw [← h] at h0; exact h0
    nlinarith
  have hwd' : 1 - (w ^ 2)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have : w ^ 2 = 1 := by rw [eq_comm, inv_eq_one] at h; exact h
    nlinarith
  have htne : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- The bound τ/(e^{2πτ} - 1) ≤ e^{-πτ}/(2π) for τ positive, from sinh y ≥ y. -/
private lemma planck_le (τ : ℝ) (hτ : 0 < τ) :
    τ / (Real.exp (2 * Real.pi * τ) - 1) ≤ Real.exp (-(Real.pi * τ)) / (2 * Real.pi) := by
  have hy : 0 ≤ Real.pi * τ := by positivity
  have hs := (Real.self_le_sinh_iff (x := Real.pi * τ)).mpr hy
  rw [Real.sinh_eq] at hs
  have hE : 0 < Real.exp (2 * Real.pi * τ) - 1 := by
    have : 1 < Real.exp (2 * Real.pi * τ) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have hsplit : Real.exp (2 * Real.pi * τ) = Real.exp (Real.pi * τ) * Real.exp (Real.pi * τ) := by
    rw [← Real.exp_add]; ring_nf
  have hprod : Real.exp (Real.pi * τ) * Real.exp (-(Real.pi * τ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.pi_pos
  have hepos := Real.exp_pos (Real.pi * τ)
  have hnpos := Real.exp_pos (-(Real.pi * τ))
  rw [div_le_div_iff₀ hE (by positivity)]
  -- τ · 2π ≤ e^{-y}(e^{2y} - 1) = e^{y} - e^{-y}
  have key : Real.exp (-(Real.pi * τ)) * (Real.exp (2 * Real.pi * τ) - 1) =
      Real.exp (Real.pi * τ) - Real.exp (-(Real.pi * τ)) := by
    rw [hsplit]
    have : Real.exp (-(Real.pi * τ)) * (Real.exp (Real.pi * τ) * Real.exp (Real.pi * τ)) =
        Real.exp (Real.pi * τ) := by
      rw [← mul_assoc, mul_comm (Real.exp (-(Real.pi * τ))), hprod, one_mul]
    linarith [this]
  rw [key]
  nlinarith

/-- P0014 page 34, display 4.10, first line, OLBC10 DLMF 5.9.15: Binet's second formula,
with the exact statement of the parent leaf `Prep1121VIPointwiseA.binet_formula`.
Assembled from the leaves `digamma_log_laplace`, `sine_planck` and `laplace_sin` by
Fubini on the product of two half lines. -/
private theorem binet_formula (z : ℂ) (hz : 0 < z.re) :
    digamma z = Complex.log z - 1 / (2 * z) -
      2 * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * t) : ℂ) - 1)) := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hμ
  set F : ℝ → ℝ → ℂ := fun t τ => Complex.exp (-(t : ℂ) * z) *
    ((Real.sin (t * τ) / (Real.exp (2 * Real.pi * τ) - 1) : ℝ) : ℂ) with hF
  -- integrability of e^{-tz} on the half line, and its integral 1/z
  have hz' : (-z).re < 0 := by simp; linarith
  have hexp_eq : (fun t : ℝ => Complex.exp (-(t : ℂ) * z)) =
      fun t : ℝ => Complex.exp (-z * t) := by funext t; ring_nf
  have hexpI : Integrable (fun t : ℝ => Complex.exp (-(t : ℂ) * z)) μ := by
    rw [hexp_eq]; exact integrableOn_exp_mul_complex_Ioi hz' 0
  have hexpV : ∫ t, Complex.exp (-(t : ℂ) * z) ∂μ = 1 / z := by
    rw [hexp_eq, hμ, integral_exp_mul_complex_Ioi hz' 0]
    simp
  -- integrability of F on the product of half lines
  have hg1 : Integrable (fun t : ℝ => t * Real.exp (-(z.re * t))) μ := by
    refine Integrable.of_integral_ne_zero ?_
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := z.re) (by norm_num) hz
    have hc : ∫ t, t * Real.exp (-(z.re * t)) ∂μ =
        ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(z.re * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [hc, h, Real.Gamma_two]
    positivity
  have hg2 : Integrable (fun τ : ℝ => Real.exp (-(Real.pi * τ)) / (2 * Real.pi)) μ := by
    refine Integrable.div_const ?_ _
    have := integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) 0
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [neg_mul]
  have hG := hg1.mul_prod hg2
  have hFm : Measurable (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]
    fun_prop
  have hFI : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hG.mono' hFm.aestronglyMeasurable ?_
    rw [hμ, Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
    refine Filter.Eventually.of_forall (fun p hp => ?_)
    obtain ⟨ht, hτ⟩ := hp
    have ht0 : (0 : ℝ) < p.1 := ht
    have hτ0 : (0 : ℝ) < p.2 := hτ
    have hE : 0 < Real.exp (2 * Real.pi * p.2) - 1 := by
      have : 1 < Real.exp (2 * Real.pi * p.2) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    simp only [hF, Function.uncurry_def, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hE]
    have hre : (-(p.1 : ℂ) * z).re = -(z.re * p.1) := by simp; ring
    rw [hre]
    have hsin : |Real.sin (p.1 * p.2)| ≤ p.1 * p.2 := by
      have := Real.abs_sin_le_abs (x := p.1 * p.2)
      rwa [abs_of_pos (mul_pos ht0 hτ0)] at this
    have hpl := planck_le p.2 hτ0
    have hq : |Real.sin (p.1 * p.2)| / (Real.exp (2 * Real.pi * p.2) - 1) ≤
        p.1 * (Real.exp (-(Real.pi * p.2)) / (2 * Real.pi)) := by
      calc |Real.sin (p.1 * p.2)| / (Real.exp (2 * Real.pi * p.2) - 1)
          ≤ p.1 * p.2 / (Real.exp (2 * Real.pi * p.2) - 1) :=
            div_le_div_of_nonneg_right hsin hE.le
        _ = p.1 * (p.2 / (Real.exp (2 * Real.pi * p.2) - 1)) := by ring
        _ ≤ p.1 * (Real.exp (-(Real.pi * p.2)) / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hpl ht0.le
    calc Real.exp (-(z.re * p.1)) * (|Real.sin (p.1 * p.2)| / (Real.exp (2 * Real.pi * p.2) - 1))
        ≤ Real.exp (-(z.re * p.1)) * (p.1 * (Real.exp (-(Real.pi * p.2)) / (2 * Real.pi))) :=
          mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
      _ = p.1 * Real.exp (-(z.re * p.1)) * (Real.exp (-(Real.pi * p.2)) / (2 * Real.pi)) := by
          ring
  -- the inner integral in τ, through GR00 3.911.2
  have hinner : ∀ t : ℝ, 0 < t →
      (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * z) =
        -(1 / 2) * Complex.exp (-(t : ℂ) * z) - 2 * ∫ τ, F t τ ∂μ := by
    intro t ht
    have hI : ∫ τ, F t τ ∂μ = Complex.exp (-(t : ℂ) * z) *
        ((∫ τ in Ioi (0 : ℝ), Real.sin (t * τ) / (Real.exp (2 * Real.pi * τ) - 1) : ℝ) : ℂ) := by
      simp only [hF]
      rw [integral_const_mul, hμ, integral_complex_ofReal]
    rw [hI, sine_planck t (2 * Real.pi) ht (by positivity)]
    have hk := kernel_eq t ht
    have hc : (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) =
        ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, hk]
    push_cast
    ring
  -- the outer integral in t, through the Laplace transform of the sine
  have houter : ∀ τ : ℝ, 0 < τ →
      ∫ t, F t τ ∂μ =
        (τ : ℂ) / (((τ : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) := by
    intro τ hτ
    have hE : (Real.exp (2 * Real.pi * τ) : ℂ) - 1 ≠ 0 := by
      have : 1 < Real.exp (2 * Real.pi * τ) := Real.one_lt_exp_iff.mpr (by positivity)
      intro h
      have h' : ((Real.exp (2 * Real.pi * τ) - 1 : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]; exact h
      rw [Complex.ofReal_eq_zero] at h'
      linarith
    have hpt : ∀ t : ℝ, F t τ = (1 / ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) *
        (Complex.exp (-(t : ℂ) * z) * (Real.sin (t * τ) : ℂ)) := by
      intro t
      simp only [hF]
      push_cast
      ring
    simp_rw [hpt]
    rw [integral_const_mul, hμ, laplace_sin τ z hz]
    field_simp
  -- assembly
  rw [digamma_log_laplace z hz]
  have hcongr : ∫ t in Ioi (0 : ℝ),
      (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) * Complex.exp (-(t : ℂ) * z) =
      ∫ t, (-(1 / 2) * Complex.exp (-(t : ℂ) * z) - 2 * ∫ τ, F t τ ∂μ) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => hinner t ht)
  have hleft : Integrable (fun t => ∫ τ, F t τ ∂μ) μ := hFI.integral_prod_left
  rw [hcongr, integral_sub (hexpI.const_mul _) (hleft.const_mul _), integral_const_mul,
    integral_const_mul, hexpV, integral_integral_swap hFI]
  have hswap : ∫ τ, ∫ t, F t τ ∂μ ∂μ = ∫ τ in Ioi (0 : ℝ),
      (τ : ℂ) / (((τ : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => houter τ hτ)
  rw [hswap]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  field_simp
  ring

end LeanLab.HelfgottMajor.Prep1122BinetSplit


namespace LeanLab.HelfgottMajor.SPLIT_S1_digamma_stirling6
open Complex MeasureTheory Set Filter Topology

/-- PROVED, step a: the exact finite geometric expansion of the Binet kernel,
`t/(t² + z²) = t/z² - t³/z⁴ + t⁵/z⁶ - t⁷/(z⁶ (t² + z²))`, Whittaker and Watson 12.33. -/
private theorem binet_kernel_expand (t : ℝ) (z : ℂ) (hz : z ≠ 0) (hw : (t : ℂ) ^ 2 + z ^ 2 ≠ 0) :
    (t : ℂ) / ((t : ℂ) ^ 2 + z ^ 2) =
      (t : ℂ) / z ^ 2 - (t : ℂ) ^ 3 / z ^ 4 + (t : ℂ) ^ 5 / z ^ 6 -
        (t : ℂ) ^ 7 / (z ^ 6 * ((t : ℂ) ^ 2 + z ^ 2)) := by
  field_simp
  ring

/-- PROVED, step a in the form used by the assembly: the expansion of the Binet integrand,
with the Planck factor `c = e^{2πt} - 1` carried along; true also when `c = 0`. -/
private theorem kernel_split (t z c : ℂ) (hz : z ≠ 0) (hw : t ^ 2 + z ^ 2 ≠ 0) :
    t / ((t ^ 2 + z ^ 2) * c) =
      1 / z ^ 2 * (t / c) - 1 / z ^ 4 * (t ^ 3 / c) + 1 / z ^ 6 * (t ^ 5 / c) -
        t ^ 7 / (z ^ 6 * (t ^ 2 + z ^ 2) * c) := by
  by_cases hc : c = 0
  · simp [hc]
  · field_simp
    ring

/-- PROVED, step e: Mathlib's digamma is the logarithmic derivative of Gamma, by definition. -/
private theorem logDeriv_Gamma_eq_digamma (z : ℂ) : logDeriv Complex.Gamma z = Complex.digamma z := rfl

/-- PROVED: the Bose integral behind DLMF 24.7.2 and 25.5.1,
`∫₀^∞ tⁿ/(e^{2πt} - 1) dt = n! ζ(n+1)/(2π)^{n+1}`, with `ζ(n+1)` given as the sum `L` of
`1/(k+1)^{n+1}`: expand `1/(e^{2πt} - 1) = Σ_{k ≥ 1} e^{-2πkt}`, integrate termwise with the
Gamma integral. Adapted from `integral_t_div_exp_two_pi_sub_one` in
`SPLIT_S3_digamma_binet_three_halves_le`, the case n = 1. -/
private theorem planck_moment_gen (n : ℕ) (L : ℝ)
    (hL : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (n + 1)) L) :
    ∫ t in Ioi (0 : ℝ), t ^ n / (Real.exp (2 * Real.pi * t) - 1) =
      (Nat.factorial n : ℝ) * L / (2 * Real.pi) ^ (n + 1) := by
  set c : ℝ := 2 * Real.pi with hc
  have hc0 : 0 < c := by positivity
  set F : ℕ → ℝ → ℝ := fun k t => t ^ n * Real.exp (-((c * ((k : ℝ) + 1)) * t)) with hF
  have hval : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), F k t =
      (Nat.factorial n : ℝ) / (c * ((k : ℝ) + 1)) ^ (n + 1) := by
    intro k
    have hr : 0 < c * ((k : ℝ) + 1) := by positivity
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr
    have e1 : ∀ t : ℝ, t ^ (((n : ℝ) + 1) - 1) = t ^ n := fun t => by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    have hG : Real.Gamma ((n : ℝ) + 1) = (Nat.factorial n : ℝ) := Real.Gamma_nat_eq_factorial n
    simp only [e1, hG] at h
    simp only [hF]
    rw [h, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow,
      one_pow, div_mul_eq_mul_div, one_mul]
  have hint : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi (0 : ℝ))) := by
    intro k
    refine Integrable.of_integral_ne_zero ?_
    rw [hval k]
    have : 0 < c * ((k : ℝ) + 1) := by positivity
    have : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    positivity
  have hnorm : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), ‖F k t‖ =
      (Nat.factorial n : ℝ) / (c * ((k : ℝ) + 1)) ^ (n + 1) := by
    intro k
    rw [← hval k]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    simp only [hF]
    exact Real.norm_of_nonneg (by positivity)
  have hS : HasSum (fun k : ℕ => (Nat.factorial n : ℝ) / (c * ((k : ℝ) + 1)) ^ (n + 1))
      ((Nat.factorial n : ℝ) * L / c ^ (n + 1)) := by
    have := hL.mul_left ((Nat.factorial n : ℝ) / c ^ (n + 1))
    convert this using 1
    · funext k
      have : 0 < (k : ℝ) + 1 := by positivity
      rw [mul_pow]; field_simp
    · ring
  have hsum : Summable fun k : ℕ => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    simp only [hnorm]; exact hS.summable
  have hmain := integral_tsum_of_summable_integral_norm hint hsum
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ∑' k : ℕ, F k t = t ^ n / (Real.exp (c * t) - 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set r : ℝ := Real.exp (-(c * t)) with hrdef
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by
      rw [hrdef, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
    have hterm : ∀ k : ℕ, F k t = (t ^ n * r) * r ^ k := by
      intro k
      simp only [hF, hrdef]
      rw [← Real.exp_nat_mul, mul_assoc (t ^ n), ← Real.exp_add]
      congr 2; ring
    have hrinv : r * Real.exp (c * t) = 1 := by
      rw [hrdef, ← Real.exp_add]; simp
    have hE : 0 < Real.exp (c * t) - 1 := by
      have : 1 < Real.exp (c * t) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    simp only [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have h1r : 0 < 1 - r := by linarith
    have h1e : (1 - r) * Real.exp (c * t) = Real.exp (c * t) - 1 := by
      linear_combination (-1 : ℝ) * hrinv
    rw [eq_div_iff hE.ne']
    calc t ^ n * r * (1 - r)⁻¹ * (Real.exp (c * t) - 1)
        = t ^ n * r * (1 - r)⁻¹ * ((1 - r) * Real.exp (c * t)) := by rw [h1e]
      _ = t ^ n * (r * Real.exp (c * t)) := by
        have := h1r.ne'
        field_simp
      _ = t ^ n := by rw [hrinv, mul_one]
  rw [← setIntegral_congr_fun measurableSet_Ioi hpt, ← hmain]
  simp only [hval]
  rw [hS.tsum_eq]

/-- PROVED: `bernoulli' 6 = 1/42`, from the defining recursion, Mathlib `bernoulli'_def`. -/
private theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_four, h5, c2, c3, c4, c5]

/-- PROVED: `ζ(6) = π⁶/945` as a sum over the positive integers, from Mathlib `hasSum_zeta_nat`
at k = 3 and `bernoulli'_six`. -/
private theorem hasSum_zeta_six : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 6) (Real.pi ^ 6 / 945) := by
  convert hasSum_zeta_nat (k := 3) (by norm_num) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_one_sub_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_six]
  simp [Nat.factorial]; ring

/-- PROVED, formerly a LEAF: Planck moment DLMF 24.7.2 at n = 1, the first Bernoulli moment of
the Binet kernel: `∫₀^∞ t/(e^{2πt} - 1) dt = |B₂|/4 = 1/24`, from `planck_moment_gen` and
`ζ(2) = π²/6`, Mathlib `hasSum_zeta_two`. -/
private theorem planck_moment_one :
    ∫ t in Ioi (0 : ℝ), t / (Real.exp (2 * Real.pi * t) - 1) = 1 / 24 := by
  have hz : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (1 + 1)) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using h
  have h := planck_moment_gen 1 _ hz
  simp only [pow_one] at h
  rw [h]
  have := Real.pi_pos
  simp [Nat.factorial]
  field_simp
  ring

/-- PROVED, formerly a LEAF: Planck moment DLMF 24.7.2 at n = 2:
`∫₀^∞ t³/(e^{2πt} - 1) dt = |B₄|/8 = 1/240`, from `planck_moment_gen` and `ζ(4) = π⁴/90`,
Mathlib `hasSum_zeta_four`. -/
private theorem planck_moment_two :
    ∫ t in Ioi (0 : ℝ), t ^ 3 / (Real.exp (2 * Real.pi * t) - 1) = 1 / 240 := by
  have hz : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (3 + 1)) (Real.pi ^ 4 / 90) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
    simpa using h
  rw [planck_moment_gen 3 _ hz]
  have := Real.pi_pos
  simp [Nat.factorial]
  field_simp
  ring

/-- PROVED, formerly a LEAF: Planck moment DLMF 24.7.2 at n = 3:
`∫₀^∞ t⁵/(e^{2πt} - 1) dt = |B₆|/12 = 1/504`, from `planck_moment_gen` and `ζ(6) = π⁶/945`,
`hasSum_zeta_six` above. -/
private theorem planck_moment_three :
    ∫ t in Ioi (0 : ℝ), t ^ 5 / (Real.exp (2 * Real.pi * t) - 1) = 1 / 504 := by
  have hz : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (5 + 1)) (Real.pi ^ 6 / 945) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_six
    simpa using h
  rw [planck_moment_gen 5 _ hz]
  have := Real.pi_pos
  simp [Nat.factorial]
  field_simp
  ring

/-- PROVED, formerly a LEAF: convergence of the Planck moments DLMF 24.7.2, step c: for `n ≥ 1`,
`t^n/(e^{2πt} - 1)` is integrable on `(0, ∞)`. It is at most
`t^{n-1} e^{-πt}/(2π)`, since `e^{2x} - 1 ≥ 2x e^x`. -/
private theorem planck_integrable (n : ℕ) (hn : 1 ≤ n) :
    IntegrableOn (fun t : ℝ => t ^ n / (Real.exp (2 * Real.pi * t) - 1)) (Ioi 0) := by
  have hs : (-1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hdom : IntegrableOn (fun t : ℝ => (1 / (2 * Real.pi)) *
      (t ^ ((n - 1 : ℕ) : ℝ) * Real.exp (-Real.pi * t ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos Real.pi_pos).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((measurable_id.pow_const n).div ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.sub_const 1)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.rpow_one, Real.rpow_natCast]
    set x : ℝ := Real.pi * t with hx
    have hx0 : 0 < x := by positivity
    have hsinh : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx0.le
    have hexp2 : Real.exp (2 * Real.pi * t) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add]; congr 1; rw [hx]; ring
    have hinv : Real.exp (-Real.pi * t) * Real.exp x = 1 := by
      rw [← Real.exp_add, hx]; simp
    have hkey : 2 * x * Real.exp x ≤ Real.exp (2 * Real.pi * t) - 1 := by
      rw [hexp2]
      have hs : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := Real.sinh_eq x
      have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      have hp : 0 < Real.exp x := Real.exp_pos x
      nlinarith
    have he : 0 < Real.exp (2 * Real.pi * t) - 1 := by
      have : 0 < 2 * x * Real.exp x := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (pow_pos ht0 n) he), div_le_iff₀ he]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hxt : x / Real.pi = t := by rw [hx]; field_simp
    have h2 : 1 / (2 * Real.pi) * (t ^ (n - 1) * Real.exp (-Real.pi * t)) *
        (2 * x * Real.exp x) = t ^ n := by
      have e : 1 / (2 * Real.pi) * (t ^ (n - 1) * Real.exp (-Real.pi * t)) *
          (2 * x * Real.exp x) =
          (Real.exp (-Real.pi * t) * Real.exp x) * (t ^ (n - 1) * (x / Real.pi)) := by
        field_simp
      rw [e, hinv, one_mul, hxt, ← pow_succ, Nat.sub_add_cancel hn]
    have h3 : 0 ≤ 1 / (2 * Real.pi) * (t ^ (n - 1) * Real.exp (-Real.pi * t)) := by positivity
    calc t ^ n = _ := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hkey h3

/-- PROVED, formerly a LEAF: convergence of the Binet remainder integral at `z = 1/4 + i s`,
step c, Whittaker and Watson 12.33: `t⁷/(z⁶ (t² + z²)(e^{2πt} - 1))` is integrable on `(0, ∞)`. The
imaginary part of `t² + z²` is `s/2`, so the integrand is at most `2 t⁷/(s⁷ (e^{2πt} - 1))`,
integrable by `planck_integrable 7`. -/
private theorem remainder_integrable {s : ℝ} (hs : 7 ≤ s) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ 7 / ((1 / 4 + (s : ℂ) * I) ^ 6 *
      ((t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * t) : ℂ) - 1))) (Ioi 0) := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hdom : IntegrableOn (fun t : ℝ => (2 / s ^ 7) *
      (t ^ 7 / (Real.exp (2 * Real.pi * t) - 1))) (Ioi 0) :=
    (planck_integrable 7 (by norm_num)).const_mul _
  refine hdom.mono' ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set z : ℂ := 1 / 4 + (s : ℂ) * I with hzdef
    have hzim : z.im = s := by rw [hzdef]; simp
    have hwim : ((t : ℂ) ^ 2 + z ^ 2).im = s / 2 := by
      rw [hzdef]; simp [pow_two]; ring
    have hzn : s ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z
      rw [hzim, abs_of_pos hs0] at this; exact this
    have hwn : s / 2 ≤ ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
      have := Complex.abs_im_le_norm ((t : ℂ) ^ 2 + z ^ 2)
      rw [hwim, abs_of_pos (by positivity)] at this; exact this
    have he : 0 < Real.exp (2 * Real.pi * t) - 1 := by
      have h0 : 0 < 2 * Real.pi * t := by positivity
      have := Real.add_one_le_exp (2 * Real.pi * t)
      linarith
    have hc : ((Real.exp (2 * Real.pi * t) : ℂ) - 1) =
        ((Real.exp (2 * Real.pi * t) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos he]
    have hA : s ^ 7 / 2 ≤ ‖z‖ ^ 6 * ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
      have h6 : s ^ 6 ≤ ‖z‖ ^ 6 := pow_le_pow_left₀ hs0.le hzn 6
      calc s ^ 7 / 2 = s ^ 6 * (s / 2) := by ring
        _ ≤ _ := mul_le_mul h6 hwn (by positivity) (by positivity)
    have hA0 : 0 < s ^ 7 / 2 := by positivity
    have hB : 0 < ‖z‖ ^ 6 * ‖(t : ℂ) ^ 2 + z ^ 2‖ := lt_of_lt_of_le hA0 hA
    rw [div_le_iff₀ (mul_pos hB he)]
    generalize Real.exp (2 * Real.pi * t) - 1 = E at he ⊢
    generalize ‖z‖ ^ 6 * ‖(t : ℂ) ^ 2 + z ^ 2‖ = A at hA hB ⊢
    have hE0 : E ≠ 0 := he.ne'
    have hs7 : s ^ 7 ≠ 0 := by positivity
    calc t ^ 7 = (t ^ 7 / E) * (2 / s ^ 7) * (s ^ 7 / 2 * E) := by
          field_simp
      _ ≤ (t ^ 7 / E) * (2 / s ^ 7) * (A * E) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hA he.le
      _ = 2 / s ^ 7 * (t ^ 7 / E) * (A * E) := by ring

/-- PROVED: the weight bound for `1/|t² + z²|` at `z = 1/4 + i s`, `s ≥ 7`, step d:
`s² ≤ ‖t² + z²‖ (1.03 + 8 t⁴/s³)`. For `t² ≤ s²/2` from `‖t² + z²‖ ≥ s² - t² - 1/16`, else from
`‖t² + z²‖ ≥ s/2`. -/
private theorem remainder_weight {s : ℝ} (hs : 7 ≤ s) (t : ℝ) :
    s ^ 2 ≤ ‖(t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2‖ * (103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3) := by
  have hs0 : 0 < s := by linarith
  set w : ℂ := (t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2 with hwdef
  have hwim : w.im = s / 2 := by rw [hwdef]; simp [pow_two]; ring
  have hwre : w.re = t ^ 2 + 1 / 16 - s ^ 2 := by rw [hwdef]; simp [pow_two]; ring
  have hN1 : s / 2 ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    rw [hwim, abs_of_pos (by positivity)] at this; exact this
  have hN2 : s ^ 2 - t ^ 2 - 1 / 16 ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    rw [hwre] at this
    have := neg_abs_le (t ^ 2 + 1 / 16 - s ^ 2)
    linarith
  set u : ℝ := t ^ 2 with hu
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hs3 : 0 < s ^ 3 := by positivity
  rcases le_or_gt u (s ^ 2 / 2) with h | h
  · set D : ℝ := s ^ 2 - u - 1 / 16 with hD
    have hD4 : s ^ 2 / 4 ≤ D := by rw [hD]; nlinarith
    have hinner : 0 ≤ 2 * u ^ 2 - 103 / 100 * s * u + 3 / 100 * s ^ 3 - 103 / 1600 * s := by
      have h7 : 0 ≤ s - 7 := by linarith
      nlinarith [sq_nonneg (u - 103 / 400 * s), sq_nonneg (s - 7), mul_nonneg h7 h7,
        mul_nonneg (mul_nonneg h7 h7) hs0.le, mul_nonneg h7 hs0.le]
    have hkey : s ^ 5 ≤ D * (103 / 100 * s ^ 3 + 8 * u ^ 2) := by
      have e : D * (103 / 100 * s ^ 3 + 8 * u ^ 2) - s ^ 5 =
          3 / 100 * s ^ 5 - 103 / 100 * s ^ 3 * u - 103 / 1600 * s ^ 3 + 8 * u ^ 2 * D := by
        rw [hD]; ring
      have h8 : 2 * u ^ 2 * s ^ 2 ≤ 8 * u ^ 2 * D := by
        have : 0 ≤ u ^ 2 := sq_nonneg u
        nlinarith
      have hprod : 0 ≤ s ^ 2 * (2 * u ^ 2 - 103 / 100 * s * u + 3 / 100 * s ^ 3 - 103 / 1600 * s) :=
        mul_nonneg (sq_nonneg s) hinner
      nlinarith
    have hDpos : 0 < D := by nlinarith
    have hW : 0 ≤ 103 / 100 + 8 * u ^ 2 / s ^ 3 := by positivity
    calc s ^ 2 = s ^ 5 / s ^ 3 := by field_simp
      _ ≤ D * (103 / 100 * s ^ 3 + 8 * u ^ 2) / s ^ 3 := by gcongr
      _ = D * (103 / 100 + 8 * u ^ 2 / s ^ 3) := by field_simp
      _ ≤ ‖w‖ * (103 / 100 + 8 * u ^ 2 / s ^ 3) := by gcongr
  · have hW : 2 * s ≤ 103 / 100 + 8 * u ^ 2 / s ^ 3 := by
      have hu2 : s ^ 4 / 4 ≤ u ^ 2 := by nlinarith
      have : 2 * s = 8 * (s ^ 4 / 4) / s ^ 3 := by field_simp; ring
      rw [this]
      have : 8 * (s ^ 4 / 4) / s ^ 3 ≤ 8 * u ^ 2 / s ^ 3 := by gcongr
      linarith
    calc s ^ 2 = s / 2 * (2 * s) := by ring
      _ ≤ ‖w‖ * (103 / 100 + 8 * u ^ 2 / s ^ 3) := by
        apply mul_le_mul hN1 hW (by positivity) (norm_nonneg _)

/-- PROVED: the Planck moment `∫₀^∞ t⁷/(e^{2πt} - 1) dt = 7! ζ(8)/(2π)⁸`, DLMF 24.7.2 at n = 4,
is at most `1/(48 π²)`, from `ζ(8) ≤ ζ(6) = π⁶/945`. -/
private theorem planck_moment_seven_le :
    ∫ t in Ioi (0 : ℝ), t ^ 7 / (Real.exp (2 * Real.pi * t) - 1) ≤ 1 / (48 * Real.pi ^ 2) := by
  have hz6 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 6) (Real.pi ^ 6 / 945) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_six
    simpa using h
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ^ (7 + 1) ≤ 1 / ((k : ℝ) + 1) ^ 6 := by
    intro k
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  have hsum : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (7 + 1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hle hz6.summable
  have hL := hasSum_le hle hsum.hasSum hz6
  rw [planck_moment_gen 7 _ hsum.hasSum]
  have hpi := Real.pi_pos
  have hf : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hf]
  calc 5040 * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (7 + 1)) / (2 * Real.pi) ^ (7 + 1)
      ≤ 5040 * (Real.pi ^ 6 / 945) / (2 * Real.pi) ^ (7 + 1) := by gcongr
    _ = 1 / (48 * Real.pi ^ 2) := by field_simp; ring

/-- PROVED: the Planck moment `∫₀^∞ t¹¹/(e^{2πt} - 1) dt = 11! ζ(12)/(2π)¹²`, DLMF 24.7.2 at
n = 6, is at most `165/(16 π⁶)`, from `ζ(12) ≤ ζ(6) = π⁶/945`. -/
private theorem planck_moment_eleven_le :
    ∫ t in Ioi (0 : ℝ), t ^ 11 / (Real.exp (2 * Real.pi * t) - 1) ≤ 165 / (16 * Real.pi ^ 6) := by
  have hz6 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 6) (Real.pi ^ 6 / 945) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_six
    simpa using h
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ^ (11 + 1) ≤ 1 / ((k : ℝ) + 1) ^ 6 := by
    intro k
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  have hsum : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (11 + 1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hle hz6.summable
  have hL := hasSum_le hle hsum.hasSum hz6
  rw [planck_moment_gen 11 _ hsum.hasSum]
  have hpi := Real.pi_pos
  have hf : (Nat.factorial 11 : ℝ) = 39916800 := by norm_num [Nat.factorial]
  rw [hf]
  calc 39916800 * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (11 + 1)) / (2 * Real.pi) ^ (11 + 1)
      ≤ 39916800 * (Real.pi ^ 6 / 945) / (2 * Real.pi) ^ (11 + 1) := by gcongr
    _ = 165 / (16 * Real.pi ^ 6) := by field_simp; ring

/-- PROVED, formerly a LEAF: the remainder of the Stirling series for digamma, step d,
Whittaker and Watson 12.33 and DLMF 5.11.2 with the Binet remainder: at `z = 1/4 + i s`, `s ≥ 7`,
`‖2 ∫₀^∞ t⁷ dt / (z⁶ (t² + z²)(e^{2πt} - 1))‖ ≤ 0.005/s⁸`. Was class HARD, true but tight;
`|t² + z²| ≥ s/2` always and `≥ s² - t² - 1/16` for `t < s`, the mass of `t⁷/(e^{2πt} - 1)`,
total `|B₈|/16 = 1/480`, sits near t = 1, so the leading constant is `2/480 ≈ 0.0042`.
mpmath: the left side times `s⁸` is 0.004308 at s = 7 and 0.004234 at s = 10.
Proof: `s² ≤ ‖t² + z²‖ (1.03 + 8 t⁴/s³)`, `remainder_weight`, and the moment bounds
`planck_moment_seven_le`, `planck_moment_eleven_le` from `ζ(8), ζ(12) ≤ ζ(6)` and `π > 3.14`. -/
private theorem remainder_bound {s : ℝ} (hs : 7 ≤ s) :
    ‖2 * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 7 / ((1 / 4 + (s : ℂ) * I) ^ 6 *
      ((t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * t) : ℂ) - 1))‖ ≤ 0.005 / s ^ 8 := by
  have hs0 : (0 : ℝ) < s := by linarith
  set g : ℝ → ℝ := fun t => 1 / s ^ 8 * (103 / 100 * (t ^ 7 / (Real.exp (2 * Real.pi * t) - 1)) +
    8 / s ^ 3 * (t ^ 11 / (Real.exp (2 * Real.pi * t) - 1))) with hg
  have hgi : IntegrableOn g (Ioi 0) :=
    (((planck_integrable 7 (by norm_num)).const_mul _).add
      ((planck_integrable 11 (by norm_num)).const_mul _)).const_mul _
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ 7 / ((1 / 4 + (s : ℂ) * I) ^ 6 *
      ((t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * t) : ℂ) - 1))‖ ≤ g t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hW := remainder_weight hs t
    set z : ℂ := 1 / 4 + (s : ℂ) * I with hzdef
    have hzim : z.im = s := by rw [hzdef]; simp
    have hzn : s ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z
      rw [hzim, abs_of_pos hs0] at this; exact this
    have he : 0 < Real.exp (2 * Real.pi * t) - 1 := by
      have h0 : 0 < 2 * Real.pi * t := by positivity
      have := Real.add_one_le_exp (2 * Real.pi * t)
      linarith
    have hc : ((Real.exp (2 * Real.pi * t) : ℂ) - 1) =
        ((Real.exp (2 * Real.pi * t) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos he]
    have h6 : s ^ 6 ≤ ‖z‖ ^ 6 := pow_le_pow_left₀ hs0.le hzn 6
    have hN0 : 0 < ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
      have : 0 < s ^ 2 := by positivity
      have hWp : 0 < 103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3 := by positivity
      by_contra hcon
      push Not at hcon
      have : ‖(t : ℂ) ^ 2 + z ^ 2‖ * (103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcon hWp.le
      linarith
    have hA0 : 0 < ‖z‖ ^ 6 := lt_of_lt_of_le (by positivity) h6
    rw [div_le_iff₀ (mul_pos (mul_pos hA0 hN0) he)]
    simp only [hg]
    generalize Real.exp (2 * Real.pi * t) - 1 = E at he ⊢
    generalize ‖(t : ℂ) ^ 2 + z ^ 2‖ = N at hN0 hW ⊢
    generalize ‖z‖ ^ 6 = A at hA0 h6 ⊢
    have hE0 : E ≠ 0 := he.ne'
    have hs8 : s ^ 8 ≠ 0 := by positivity
    have hs3 : s ^ 3 ≠ 0 := by positivity
    have e : 1 / s ^ 8 * (103 / 100 * (t ^ 7 / E) + 8 / s ^ 3 * (t ^ 11 / E)) * (A * N * E) =
        t ^ 7 * (A * (N * (103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3))) / s ^ 8 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    calc t ^ 7 * s ^ 8 = t ^ 7 * (s ^ 6 * s ^ 2) := by ring
      _ ≤ t ^ 7 * (A * (N * (103 / 100 + 8 * (t ^ 2) ^ 2 / s ^ 3))) := by gcongr
  have h1 := norm_integral_le_of_norm_le hgi
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hpt))
  have hgv : ∫ t in Ioi (0 : ℝ), g t = 1 / s ^ 8 * (103 / 100 *
      (∫ t in Ioi (0 : ℝ), t ^ 7 / (Real.exp (2 * Real.pi * t) - 1)) +
      8 / s ^ 3 * (∫ t in Ioi (0 : ℝ), t ^ 11 / (Real.exp (2 * Real.pi * t) - 1))) := by
    simp only [hg]
    rw [integral_const_mul, integral_add ((planck_integrable 7 (by norm_num)).const_mul _)
      ((planck_integrable 11 (by norm_num)).const_mul _), integral_const_mul, integral_const_mul]
  rw [hgv] at h1
  have hM7 := planck_moment_seven_le
  have hM11 := planck_moment_eleven_le
  have hM11n : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ 11 / (Real.exp (2 * Real.pi * t) - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    have h0 : 0 < 2 * Real.pi * t := by positivity
    have := Real.add_one_le_exp (2 * Real.pi * t)
    have : 0 < Real.exp (2 * Real.pi * t) - 1 := by linarith
    positivity
  generalize (∫ t in Ioi (0 : ℝ), t ^ 7 / (Real.exp (2 * Real.pi * t) - 1)) = M7 at h1 hM7
  generalize (∫ t in Ioi (0 : ℝ), t ^ 11 / (Real.exp (2 * Real.pi * t) - 1)) = M11 at h1 hM11 hM11n
  have hpi := Real.pi_gt_d2
  have hp2 : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi.le 2
  have hp6 : (3.14 : ℝ) ^ 6 ≤ Real.pi ^ 6 := pow_le_pow_left₀ (by norm_num) hpi.le 6
  have hb7 : 1 / (48 * Real.pi ^ 2) ≤ 1 / (48 * (3.14 : ℝ) ^ 2) := by gcongr
  have hb11 : 165 / (16 * Real.pi ^ 6) ≤ 165 / (16 * (3.14 : ℝ) ^ 6) := by gcongr
  have hs3 : (343 : ℝ) ≤ s ^ 3 := by
    calc (343 : ℝ) = 7 ^ 3 := by norm_num
      _ ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
  have h8s : 8 / s ^ 3 ≤ 8 / 343 := by gcongr
  have hT : 103 / 100 * M7 + 8 / s ^ 3 * M11 ≤ 0.0025 := by
    have h8n : 0 ≤ 8 / s ^ 3 := by positivity
    have hA : 8 / s ^ 3 * M11 ≤ 8 / 343 * (165 / (16 * (3.14 : ℝ) ^ 6)) := by
      calc 8 / s ^ 3 * M11 ≤ 8 / 343 * M11 := mul_le_mul_of_nonneg_right h8s hM11n
        _ ≤ 8 / 343 * (165 / (16 * (3.14 : ℝ) ^ 6)) := by
          apply mul_le_mul_of_nonneg_left (hM11.trans hb11) (by norm_num)
    have hB : 103 / 100 * M7 ≤ 103 / 100 * (1 / (48 * (3.14 : ℝ) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left (hM7.trans hb7) (by norm_num)
    have hnum : 103 / 100 * (1 / (48 * (3.14 : ℝ) ^ 2)) +
        8 / 343 * (165 / (16 * (3.14 : ℝ) ^ 6)) ≤ 0.0025 := by norm_num
    linarith
  rw [norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hs8 : 0 < s ^ 8 := by positivity
  calc 2 * ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 7 / ((1 / 4 + (s : ℂ) * I) ^ 6 *
      ((t : ℂ) ^ 2 + (1 / 4 + (s : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * t) : ℂ) - 1))‖
      ≤ 2 * (1 / s ^ 8 * (103 / 100 * M7 + 8 / s ^ 3 * M11)) := by linarith
    _ ≤ 2 * (1 / s ^ 8 * 0.0025) := by gcongr
    _ = 0.005 / s ^ 8 := by ring

/-- PROVED from the pieces above: the parent `BookZeroS1127d.digamma_stirling6`, statement copied
character for character. -/
private theorem digamma_stirling6_of {s : ℝ} (hs : 7 ≤ s) :
    ‖Complex.log (1 / 4 + (s : ℂ) * I) - 1 / (2 * (1 / 4 + (s : ℂ) * I)) -
      1 / (12 * (1 / 4 + (s : ℂ) * I) ^ 2) + 1 / (120 * (1 / 4 + (s : ℂ) * I) ^ 4) -
      1 / (252 * (1 / 4 + (s : ℂ) * I) ^ 6) - logDeriv Complex.Gamma (1 / 4 + (s : ℂ) * I)‖ ≤
      0.005 / s ^ 8 := by
  have hR := remainder_bound hs
  have hRi := remainder_integrable hs
  set z : ℂ := 1 / 4 + (s : ℂ) * I with hzdef
  have hzre : 0 < z.re := by rw [hzdef]; simp
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hzre; simp at hzre
  have hw (t : ℝ) : (t : ℂ) ^ 2 + z ^ 2 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hs0 : (0 : ℝ) < s := by linarith
    rw [hzdef] at him
    simp [pow_two] at him
    nlinarith
  rw [logDeriv_Gamma_eq_digamma, Prep1122BinetSplit.binet_formula z hzre]
  set E : ℝ → ℝ := fun t => Real.exp (2 * Real.pi * t) - 1 with hE
  have hpt : (fun t : ℝ => (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) *
      ((Real.exp (2 * Real.pi * t) : ℂ) - 1))) =
      fun t : ℝ => ((1 / z ^ 2) * (((t / E t : ℝ)) : ℂ) -
        (1 / z ^ 4) * (((t ^ 3 / E t : ℝ)) : ℂ)) +
        (1 / z ^ 6) * (((t ^ 5 / E t : ℝ)) : ℂ) -
        (t : ℂ) ^ 7 / (z ^ 6 * ((t : ℂ) ^ 2 + z ^ 2) *
          ((Real.exp (2 * Real.pi * t) : ℂ) - 1)) := by
    funext t
    simp only [hE, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
    exact kernel_split (t : ℂ) z _ hz0 (hw t)
  have h1 : IntegrableOn (fun t : ℝ => (1 / z ^ 2) * (((t / E t : ℝ)) : ℂ)) (Ioi 0) := by
    have := (planck_integrable 1 le_rfl)
    simp only [pow_one] at this
    exact (this.ofReal).const_mul _
  have h3 : IntegrableOn (fun t : ℝ => (1 / z ^ 4) * (((t ^ 3 / E t : ℝ)) : ℂ)) (Ioi 0) :=
    ((planck_integrable 3 (by norm_num)).ofReal).const_mul _
  have h5 : IntegrableOn (fun t : ℝ => (1 / z ^ 6) * (((t ^ 5 / E t : ℝ)) : ℂ)) (Ioi 0) :=
    ((planck_integrable 5 (by norm_num)).ofReal).const_mul _
  have h13 : IntegrableOn (fun t : ℝ => (1 / z ^ 2) * (((t / E t : ℝ)) : ℂ) -
      (1 / z ^ 4) * (((t ^ 3 / E t : ℝ)) : ℂ)) (Ioi 0) := h1.sub h3
  have h135 : IntegrableOn (fun t : ℝ => ((1 / z ^ 2) * (((t / E t : ℝ)) : ℂ) -
      (1 / z ^ 4) * (((t ^ 3 / E t : ℝ)) : ℂ)) +
        (1 / z ^ 6) * (((t ^ 5 / E t : ℝ)) : ℂ)) (Ioi 0) := h13.add h5
  rw [hpt, integral_sub h135 hRi, integral_add h13 h5,
    integral_sub h1 h3, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal]
  simp only [hE]
  rw [planck_moment_one, planck_moment_two, planck_moment_three]
  generalize (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 7 / (z ^ 6 * ((t : ℂ) ^ 2 + z ^ 2) *
    ((Real.exp (2 * Real.pi * t) : ℂ) - 1))) = R at hR ⊢
  rw [← norm_neg]
  convert hR using 2
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring_nf

end LeanLab.HelfgottMajor.SPLIT_S1_digamma_stirling6


namespace LeanLab.HelfgottMajor.BookZeroS1127d
open Complex Filter Topology

/-- PROVED, formerly a LEAF, burst-20261129 S1, by `SPLIT_S1_digamma_stirling6.digamma_stirling6_of`:
Stirling series for digamma, DLMF 5.11.2 to the term 1/252 z^6, the differentiated
Stirling 3.41 of book Part I page 73, at z = 1/4 + is with s at least 7: the remainder has norm at
most 0.005 over s to the 8. Class HARD, see the module doc; numerically about 0.0043 over abs z
to the 8, and abs z is at least s. -/
private theorem digamma_stirling6 {s : ℝ} (hs : 7 ≤ s) :
    ‖Complex.log (1 / 4 + (s : ℂ) * I) - 1 / (2 * (1 / 4 + (s : ℂ) * I)) -
      1 / (12 * (1 / 4 + (s : ℂ) * I) ^ 2) + 1 / (120 * (1 / 4 + (s : ℂ) * I) ^ 4) -
      1 / (252 * (1 / 4 + (s : ℂ) * I) ^ 6) - logDeriv Complex.Gamma (1 / 4 + (s : ℂ) * I)‖ ≤
      0.005 / s ^ 8 := by
  exact LeanLab.HelfgottMajor.SPLIT_S1_digamma_stirling6.digamma_stirling6_of hs

/-- The rational remainder: the Stirling terms in closed form at z = 1/4 + is, minus the target
log s - 1/96 s^2, are -n of s^2 over 322560 s^4 (16 s^2 + 1)^6, at most 0.0006/s^4 for s at least 7. -/
private lemma rat_bound {s : ℝ} (hs : 7 ≤ s) :
    |1 / (16 * s ^ 2) / 2 - (1 / (16 * s ^ 2)) ^ 2 / 4 - (1 / (4 * (s ^ 2 + 1 / 16))) / 2 -
      ((1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 - (-s / (s ^ 2 + 1 / 16)) ^ 2) / 12 +
      (((1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 - (-s / (s ^ 2 + 1 / 16)) ^ 2) ^ 2 -
        4 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 * (-s / (s ^ 2 + 1 / 16)) ^ 2) / 120 -
      ((1 / (4 * (s ^ 2 + 1 / 16))) ^ 6 -
        15 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 4 * (-s / (s ^ 2 + 1 / 16)) ^ 2 +
        15 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 * (-s / (s ^ 2 + 1 / 16)) ^ 4 -
        (-s / (s ^ 2 + 1 / 16)) ^ 6) / 252 + 1 / (96 * s ^ 2)| ≤ 0.0006 / s ^ 4 := by
  have hs0 : 0 < s := by linarith
  set v := s ^ 2 with hv
  have hv49 : 49 ≤ v := by rw [hv]; nlinarith
  have hv0 : 0 < v := by linarith
  set n := 2466250752 * v ^ 6 + 1470103552 * v ^ 5 + 22974627840 * v ^ 4 - 1167802368 * v ^ 3 +
    5549312 * v ^ 2 + 16800 * v + 315 with hn
  have hD : 0 < 322560 * v ^ 2 * (16 * v + 1) ^ 6 := by positivity
  have e : 1 / (16 * s ^ 2) / 2 - (1 / (16 * s ^ 2)) ^ 2 / 4 - (1 / (4 * (s ^ 2 + 1 / 16))) / 2 -
      ((1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 - (-s / (s ^ 2 + 1 / 16)) ^ 2) / 12 +
      (((1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 - (-s / (s ^ 2 + 1 / 16)) ^ 2) ^ 2 -
        4 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 * (-s / (s ^ 2 + 1 / 16)) ^ 2) / 120 -
      ((1 / (4 * (s ^ 2 + 1 / 16))) ^ 6 -
        15 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 4 * (-s / (s ^ 2 + 1 / 16)) ^ 2 +
        15 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 * (-s / (s ^ 2 + 1 / 16)) ^ 4 -
        (-s / (s ^ 2 + 1 / 16)) ^ 6) / 252 + 1 / (96 * s ^ 2) =
      -n / (322560 * v ^ 2 * (16 * v + 1) ^ 6) := by
    have h1 : (-s / (s ^ 2 + 1 / 16)) ^ 2 = v / (v + 1 / 16) ^ 2 := by
      rw [div_pow, neg_sq]
    have h4 : (-s / (s ^ 2 + 1 / 16)) ^ 4 = v ^ 2 / (v + 1 / 16) ^ 4 := by
      rw [div_pow, show (-s) ^ 4 = (s ^ 2) ^ 2 by ring]
    have h6 : (-s / (s ^ 2 + 1 / 16)) ^ 6 = v ^ 3 / (v + 1 / 16) ^ 6 := by
      rw [div_pow, show (-s) ^ 6 = (s ^ 2) ^ 3 by ring]
    rw [h1, h4, h6, ← hv]
    rw [hn]
    field_simp
    ring
  rw [e, abs_div, abs_neg, abs_of_pos hD]
  have hnpos : 0 ≤ n := by
    rw [hn]; nlinarith [pow_pos hv0 3, pow_pos hv0 4, pow_pos hv0 5, pow_pos hv0 6,
      mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 3).le]
  rw [abs_of_nonneg hnpos, div_le_div_iff₀ hD (by positivity)]
  have hp : (16 * v) ^ 6 ≤ (16 * v + 1) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
  have a5 : 49 * v ^ 5 ≤ v ^ 6 := by
    have := mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 5).le; nlinarith
  have a4 : 49 * v ^ 4 ≤ v ^ 5 := by
    have := mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 4).le; nlinarith
  have a3 : 49 * v ^ 3 ≤ v ^ 4 := by
    have := mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 3).le; nlinarith
  have a2 : 49 * v ^ 2 ≤ v ^ 3 := by
    have := mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 2).le; nlinarith
  have a1 : 49 * v ≤ v ^ 2 := by nlinarith
  have hs4 : s ^ 4 = v ^ 2 := by rw [hv]; ring
  rw [hs4]
  have hq : n * v ^ 2 ≤ 0.0006 * (322560 * v ^ 2 * (16 * v) ^ 6) := by
    have : n ≤ 0.0006 * 322560 * 16 ^ 6 * v ^ 6 := by
      rw [hn]; nlinarith [pow_pos hv0 3, pow_pos hv0 2]
    have hv2 : 0 ≤ v ^ 2 := by positivity
    calc n * v ^ 2 ≤ (0.0006 * 322560 * 16 ^ 6 * v ^ 6) * v ^ 2 :=
          mul_le_mul_of_nonneg_right this hv2
      _ = 0.0006 * (322560 * v ^ 2 * (16 * v) ^ 6) := by ring
  have : 0.0006 * (322560 * v ^ 2 * (16 * v) ^ 6) ≤ 0.0006 * (322560 * v ^ 2 * (16 * v + 1) ^ 6) := by
    have : 0 ≤ 322560 * v ^ 2 := by positivity
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- Twin of `BookZeroS1127c.digamma_line`, PROVED from `digamma_stirling6`. -/
private theorem digamma_line_of {t : ℝ} (ht : 14 ≤ t) :
    |(logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (t / 2) +
      1 / (24 * t ^ 2)| ≤ 0.01 / t ^ 4 := by
  have hL0 := digamma_stirling6 (s := t / 2) (by linarith)
  have hR0 := rat_bound (s := t / 2) (by linarith)
  have ht2 : t = 2 * (t / 2) := by ring
  rw [show 1 / (24 * t ^ 2) = 1 / (96 * (t / 2) ^ 2) by rw [ht2]; ring,
    show 0.01 / t ^ 4 = 0.000625 / (t / 2) ^ 4 by rw [ht2]; ring]
  set s := t / 2 with hsdef
  have hs : 7 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  set z : ℂ := 1 / 4 + (s : ℂ) * I with hz
  set N := s ^ 2 + 1 / 16 with hN
  have hN0 : 0 < N := by positivity
  set a := 1 / (4 * N) with ha
  set b := -s / N with hb
  have hz0 : z ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this
  have hinv : z⁻¹ = (a : ℂ) + (b : ℂ) * I := by
    apply Complex.ext
    · simp only [Complex.inv_re, Complex.normSq_apply, hz, ha, hN, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      norm_num
      field_simp
      ring
    · simp only [Complex.inv_im, Complex.normSq_apply, hz, hb, hN, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      norm_num
      field_simp
      ring
  set w : ℂ := (a : ℂ) + (b : ℂ) * I with hw
  have hw1 : w.re = a := by simp [hw]
  have hw2 : (w ^ 2).re = a ^ 2 - b ^ 2 := by
    simp [hw, pow_succ, Complex.mul_re, Complex.mul_im]; try ring
  have hw4 : (w ^ 4).re = (a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2 := by
    simp [hw, pow_succ, Complex.mul_re, Complex.mul_im]; try ring
  have hw6 : (w ^ 6).re = a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6 := by
    simp [hw, pow_succ, Complex.mul_re, Complex.mul_im]; try ring
  have e1 : 1 / (2 * z) = w / 2 := by rw [← hinv]; field_simp
  have e2 : 1 / (12 * z ^ 2) = w ^ 2 / 12 := by rw [← hinv]; field_simp
  have e4 : 1 / (120 * z ^ 4) = w ^ 4 / 120 := by rw [← hinv]; field_simp
  have e6 : 1 / (252 * z ^ 6) = w ^ 6 / 252 := by rw [← hinv]; field_simp
  rw [e1, e2, e4, e6] at hL0
  have hre := (Complex.abs_re_le_norm _).trans hL0
  simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, hw1, hw2, hw4, hw6] at hre
  -- the logarithm
  set x := 1 / (16 * s ^ 2) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 784 := by
    rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlog : (Complex.log z).re = Real.log s + Real.log (1 + x) / 2 := by
    rw [Complex.log_re]
    have hn : ‖z‖ ^ 2 = N := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz, hN]; simp; ring
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h2 : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by rw [Real.log_pow]; push_cast; ring
    have hNs : N = s ^ 2 * (1 + x) := by rw [hN, hx]; field_simp
    rw [hn, hNs, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  rw [hlog] at hre
  have hlb : |Real.log (1 + x) - x + x ^ 2 / 2| ≤ x ^ 3 / (1 - x) := by
    have := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg, abs_of_pos hx0]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    rw [abs_neg, abs_of_pos hx0, sub_neg_eq_add] at this
    have e : (0 : ℝ) + (-x) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + (-x) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ) +
        Real.log (1 + x) = Real.log (1 + x) - x + x ^ 2 / 2 := by push_cast; ring
    rw [e] at this
    exact this
  have hx3 : x ^ 3 / (1 - x) ≤ 2 * x ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hx0 3]
  have hs4 : 0 < s ^ 4 := by positivity
  have hxs : x ^ 3 ≤ 1 / 200000 / s ^ 4 := by
    rw [hx, div_pow, one_pow, div_le_div_iff₀ (by positivity) hs4]
    have : (16 * s ^ 2) ^ 3 = 4096 * s ^ 6 := by ring
    have h49 : 49 ≤ s ^ 2 := by nlinarith
    have h6 : s ^ 6 = s ^ 4 * s ^ 2 := by ring
    rw [this, h6]; nlinarith [mul_le_mul_of_nonneg_left h49 hs4.le]
  have hs8 : 0.005 / s ^ 8 ≤ 1 / 400000 / s ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) hs4]
    have : s ^ 8 = s ^ 4 * s ^ 4 := by ring
    rw [this]
    have h74 : (7 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs 4
    have := mul_le_mul_of_nonneg_left h74 hs4.le
    norm_num at this ⊢
    linarith
  set P := Real.log s + Real.log (1 + x) / 2 - a / 2 - (a ^ 2 - b ^ 2) / 12 +
      ((a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) / 120 -
      (a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6) / 252 -
      (logDeriv Complex.Gamma z).re with hP
  set M := Real.log (1 + x) - x + x ^ 2 / 2 with hM
  set RR := x / 2 - x ^ 2 / 4 - a / 2 - (a ^ 2 - b ^ 2) / 12 +
      ((a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) / 120 -
      (a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6) / 252 + 1 / (96 * s ^ 2) with hRR
  have key : (logDeriv Complex.Gamma z).re - Real.log s + 1 / (96 * s ^ 2) = M / 2 + RR - P := by
    rw [hP, hM, hRR]; ring
  rw [key]
  set u := 1 / s ^ 4 with hu
  have c1 : 0.0006 / s ^ 4 = 0.0006 * u := by rw [hu]; ring
  have c2 : 1 / 200000 / s ^ 4 = 1 / 200000 * u := by rw [hu]; ring
  have c3 : 1 / 400000 / s ^ 4 = 1 / 400000 * u := by rw [hu]; ring
  have c4 : 0.000625 / s ^ 4 = 0.000625 * u := by rw [hu]; ring
  rw [c1] at hR0
  rw [c2] at hxs
  rw [c3] at hs8
  rw [c4]
  rw [abs_le] at hre hlb hR0 ⊢
  constructor <;> linarith [hre.1, hre.2, hlb.1, hlb.2, hR0.1, hR0.2]

end LeanLab.HelfgottMajor.BookZeroS1127d


namespace LeanLab.HelfgottMajor.BookZeroS1127b
open Complex Filter Topology LeanLab.HelfgottMajor.BookZeroS1127b

private lemma path_ne (t : ℝ) : ∀ m : ℕ, (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ -m := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The integrand of `rsTheta` is continuous. -/
private lemma cont_f : Continuous (fun t : ℝ => (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2) := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s (fun m h => by
      have := congrArg Complex.re h; simp at this hs; rw [this] at hs
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith)).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ Complex.Gamma {s : ℂ | 0 < s.re} := hd.analyticOnNhd hU
  have hcd : ContinuousOn (deriv Complex.Gamma) {s : ℂ | 0 < s.re} := ha.deriv.continuousOn
  have hcg : ContinuousOn Complex.Gamma {s : ℂ | 0 < s.re} := hd.continuousOn
  have hp : Continuous (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) := by fun_prop
  have hmem : ∀ t : ℝ, (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ∈ {s : ℂ | 0 < s.re} := by
    intro t; simp
  have h1 : Continuous (fun t : ℝ => logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) := by
    simp only [logDeriv_apply]
    refine Continuous.div ?_ ?_ ?_
    · exact hcd.comp_continuous hp hmem
    · exact hcg.comp_continuous hp hmem
    · intro t; exact Complex.Gamma_ne_zero (path_ne t)
  exact (Complex.continuous_re.comp h1).div_const 2

/-- The derivative of `rsTheta`. -/
private lemma theta_hasDerivAt (t : ℝ) : HasDerivAt rsTheta
    ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 - Real.log Real.pi / 2) t := by
  have h1 := (cont_f.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 : HasDerivAt (fun T : ℝ => T / 2 * Real.log Real.pi) (Real.log Real.pi / 2) t := by
    have := ((hasDerivAt_id t).div_const 2).mul_const (Real.log Real.pi)
    convert this using 1; simp; ring
  unfold rsTheta
  convert h1.sub h2 using 1

/-- The derivative of the Stirling main term with the 1/48 T term. -/
private lemma theta0_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun T : ℝ => T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8 + 1 / (48 * T))
      (Real.log (t / (2 * Real.pi)) / 2 - 1 / (48 * t ^ 2)) t := by
  have hpi := Real.pi_pos
  have hA : HasDerivAt (fun T : ℝ => T / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
  have hl : HasDerivAt (fun T : ℝ => Real.log (T / (2 * Real.pi))) (1 / t) t := by
    have := ((hasDerivAt_id' t).div_const (2 * Real.pi)).log (by positivity)
    exact this.congr_deriv (by field_simp)
  have hi : HasDerivAt (fun T : ℝ => 1 / (48 * T)) (-(1 / (48 * t ^ 2))) t := by
    have := ((hasDerivAt_id' t).const_mul 48).inv (by positivity)
    have e : (fun T : ℝ => 1 / (48 * T)) = fun T => (48 * T)⁻¹ := by funext T; simp
    rw [e]; exact this.congr_deriv (by field_simp)
  have := (((hA.mul hl).sub hA).sub_const (Real.pi / 8)).add hi
  exact this.congr_deriv (by field_simp; ring)

/-- The derivative of c over t cubed. -/
private lemma cube_hasDerivAt {t : ℝ} (ht : 0 < t) (c : ℝ) :
    HasDerivAt (fun T : ℝ => c / T ^ 3) (-(3 * c) / t ^ 4) t := by
  have := ((hasDerivAt_pow 3 t).inv (by positivity)).const_mul c
  convert this using 1
  · funext T; simp [div_eq_mul_inv]
  · field_simp; ring



end LeanLab.HelfgottMajor.BookZeroS1127b


namespace LeanLab.HelfgottMajor.BookZeroS1127c
open Complex Filter Topology LeanLab.HelfgottMajor.BookZeroS1127b

private lemma path_ne (t : ℝ) : ∀ m : ℕ, (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ -m := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The integrand of `rsTheta` is continuous. -/
private lemma cont_f : Continuous (fun t : ℝ => (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2) := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s (fun m h => by
      have := congrArg Complex.re h; simp at this hs; rw [this] at hs
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith)).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ Complex.Gamma {s : ℂ | 0 < s.re} := hd.analyticOnNhd hU
  have hcd : ContinuousOn (deriv Complex.Gamma) {s : ℂ | 0 < s.re} := ha.deriv.continuousOn
  have hcg : ContinuousOn Complex.Gamma {s : ℂ | 0 < s.re} := hd.continuousOn
  have hp : Continuous (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) := by fun_prop
  have hmem : ∀ t : ℝ, (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ∈ {s : ℂ | 0 < s.re} := by
    intro t; simp
  have h1 : Continuous (fun t : ℝ => logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) := by
    simp only [logDeriv_apply]
    refine Continuous.div ?_ ?_ ?_
    · exact hcd.comp_continuous hp hmem
    · exact hcg.comp_continuous hp hmem
    · intro t; exact Complex.Gamma_ne_zero (path_ne t)
  exact (Complex.continuous_re.comp h1).div_const 2

/-- The derivative of `rsTheta`. -/
private lemma theta_hasDerivAt (t : ℝ) : HasDerivAt rsTheta
    ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 - Real.log Real.pi / 2) t := by
  have h1 := (cont_f.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 : HasDerivAt (fun T : ℝ => T / 2 * Real.log Real.pi) (Real.log Real.pi / 2) t := by
    have := ((hasDerivAt_id t).div_const 2).mul_const (Real.log Real.pi)
    convert this using 1; simp; ring
  unfold rsTheta
  convert h1.sub h2 using 1

/-- The derivative of the Stirling main term with the 1/48 T term. -/
private lemma theta0_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun T : ℝ => T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8 + 1 / (48 * T))
      (Real.log (t / (2 * Real.pi)) / 2 - 1 / (48 * t ^ 2)) t := by
  have hpi := Real.pi_pos
  have hA : HasDerivAt (fun T : ℝ => T / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
  have hl : HasDerivAt (fun T : ℝ => Real.log (T / (2 * Real.pi))) (1 / t) t := by
    have := ((hasDerivAt_id' t).div_const (2 * Real.pi)).log (by positivity)
    exact this.congr_deriv (by field_simp)
  have hi : HasDerivAt (fun T : ℝ => 1 / (48 * T)) (-(1 / (48 * t ^ 2))) t := by
    have := ((hasDerivAt_id' t).const_mul 48).inv (by positivity)
    have e : (fun T : ℝ => 1 / (48 * T)) = fun T => (48 * T)⁻¹ := by funext T; simp
    rw [e]; exact this.congr_deriv (by field_simp)
  have := (((hA.mul hl).sub hA).sub_const (Real.pi / 8)).add hi
  exact this.congr_deriv (by field_simp; ring)

/-- The derivative of c over t cubed. -/
private lemma cube_hasDerivAt {t : ℝ} (ht : 0 < t) (c : ℝ) :
    HasDerivAt (fun T : ℝ => c / T ^ 3) (-(3 * c) / t ^ 4) t := by
  have := ((hasDerivAt_pow 3 t).inv (by positivity)).const_mul c
  convert this using 1
  · funext T; simp [div_eq_mul_inv]
  · field_simp; ring



end LeanLab.HelfgottMajor.BookZeroS1127c


namespace LeanLab.HelfgottMajor.SPLIT_S1_theta_limit
open Complex Filter Topology MeasureTheory Set LeanLab.HelfgottMajor.BookZeroS1127b

/-- The path 1/4 + it/2 has real part 1/4. -/
private lemma path_re (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I).re = 1 / 4 := by
  simp

/-- The path 1/4 + it/2 has imaginary part t/2. -/
private lemma path_im (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I).im = t / 2 := by
  simp

/-- The path 1/4 + it/2 has positive real part. -/
private lemma path_re_pos (t : ℝ) : 0 < (1 / 4 + ((t / 2 : ℝ) : ℂ) * I).re := by
  rw [path_re]; norm_num

/-- The path 1/4 + it/2 lies in the slit plane. -/
private lemma path_mem_slitPlane (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (path_re_pos t))

/-- The path 1/4 + it/2 avoids 0. -/
private lemma path_ne_zero (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 := by
  intro h
  have := path_re_pos t
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- The main part of the Binet split of the integrand of `rsTheta` is continuous. -/
private lemma cont_g : Continuous (fun t : ℝ =>
    (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
      1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2) := by
  have hp : Continuous (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) := by fun_prop
  have hne : ∀ t : ℝ, (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) ≠ 0 :=
    fun t => mul_ne_zero two_ne_zero (path_ne_zero t)
  have h1 : Continuous (fun t : ℝ => Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) :=
    hp.clog path_mem_slitPlane
  have h2 : Continuous (fun t : ℝ => 1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))) :=
    continuous_const.div (continuous_const.mul hp) hne
  exact (Complex.continuous_re.comp (h1.sub h2)).div_const 2

/-- L1, the fundamental theorem of calculus step: the integral from 0 to T of one half the real
part of log z - 1/(2z), z = 1/4 + it/2, is Im of (z_T - 1/2) log z_T - z_T. PROVED. -/
private theorem stirling_main_integral (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
      1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2 =
    ((1 / 4 + ((T / 2 : ℝ) : ℂ) * I - 1 / 2) * Complex.log (1 / 4 + ((T / 2 : ℝ) : ℂ) * I) -
      (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)).im := by
  have hF : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((1 / 4 + ((s / 2 : ℝ) : ℂ) * I - 1 / 2) *
      Complex.log (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) - (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).im)
      ((Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
        1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2) t := by
    intro t
    have hz : HasDerivAt (fun s : ℝ => (1 / 4 + ((s / 2 : ℝ) : ℂ) * I))
        (((1 / 2 : ℝ) : ℂ) * I) t := by
      have h0 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      exact (h0.ofReal_comp.mul_const I).const_add (1 / 4 : ℂ)
    have hG : HasDerivAt (fun u : ℂ => (u - 1 / 2) * Complex.log u - u)
        (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
          1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))) (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) := by
      have h := (((hasDerivAt_id (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).sub_const (1 / 2)).mul
        (Complex.hasDerivAt_log (path_mem_slitPlane t))).sub
        (hasDerivAt_id (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))
      refine h.congr_deriv ?_
      have hw0 := path_ne_zero t
      generalize (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) = w at hw0 ⊢
      simp only [id]
      field_simp
      ring
    have hc := hG.comp t hz
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
    refine him.congr_deriv ?_
    generalize Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
      1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) = A
    simp [Complex.mul_im]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (cont_g.intervalIntegrable 0 T)]
  have h0 : ((1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I - 1 / 2) *
      Complex.log (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I) -
      (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I)).im = 0 := by
    have e : (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_log (by norm_num)]
    have e2 : (((1 / 4 : ℝ) : ℂ) - 1 / 2) * ((Real.log (1 / 4) : ℝ) : ℂ) - ((1 / 4 : ℝ) : ℂ) =
        (((1 / 4 - 1 / 2) * Real.log (1 / 4) - 1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.ofReal_im]
  rw [h0, sub_zero]

/-- L2, the explicit limit: Im of (z_T - 1/2) log z_T - z_T, z_T = 1/4 + iT/2, minus
T/2 log(T/2) - T/2 - pi/8 tends to 0. It equals T/2 times log |z_T| - log(T/2), between 0 and
1/(16 T), minus one quarter of arg z_T - pi/2, and arg z_T = arcsin of T/2 over |z_T| tends to
pi/2. PROVED. -/
private theorem stirling_main_limit : Tendsto (fun T : ℝ =>
    ((1 / 4 + ((T / 2 : ℝ) : ℂ) * I - 1 / 2) * Complex.log (1 / 4 + ((T / 2 : ℝ) : ℂ) * I) -
      (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)).im -
    (T / 2 * Real.log (T / 2) - T / 2 - Real.pi / 8)) atTop (𝓝 0) := by
  -- the norm of the path point
  have hn2 : ∀ T : ℝ, ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ ^ 2 = 1 / 16 + T ^ 2 / 4 := by
    intro T
    rw [Complex.sq_norm, Complex.normSq_apply, path_re, path_im]
    ring
  have hlow : ∀ T : ℝ, 0 ≤ T → T / 2 ≤ ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := by
    intro T hT
    have := Complex.abs_im_le_norm (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)
    rwa [path_im, abs_of_nonneg (by linarith)] at this
  have hup : ∀ T : ℝ, 0 < T →
      ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - T / 2 ≤ 1 / (16 * T) := by
    intro T hT
    have h2 := hn2 T
    have hl := hlow T hT.le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl)]
  -- the log part
  have hA : Tendsto (fun T : ℝ =>
      T / 2 * (Real.log ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - Real.log (T / 2))) atTop (𝓝 0) := by
    have h16 : Tendsto (fun T : ℝ => 1 / (16 * T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h16 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have hl := hlow T hT.le
      have : Real.log (T / 2) ≤ Real.log ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ :=
        Real.log_le_log (by positivity) hl
      have : 0 ≤ T / 2 := by positivity
      nlinarith
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have hl := hlow T hT.le
      have hT2 : 0 < T / 2 := by positivity
      have hnpos : 0 < ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := lt_of_lt_of_le hT2 hl
      have hd : Real.log ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - Real.log (T / 2) ≤
          ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ / (T / 2) - 1 := by
        rw [← Real.log_div hnpos.ne' hT2.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hnpos hT2)
      have e : T / 2 * (‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ / (T / 2) - 1) =
          ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - T / 2 := by
        field_simp
      calc T / 2 * (Real.log ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - Real.log (T / 2))
          ≤ T / 2 * (‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ / (T / 2) - 1) :=
            mul_le_mul_of_nonneg_left hd hT2.le
        _ = ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - T / 2 := e
        _ ≤ 1 / (16 * T) := hup T hT
  -- the argument part
  have hq : Tendsto (fun T : ℝ =>
      (1 / 4 + ((T / 2 : ℝ) : ℂ) * I).im / ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖) atTop (𝓝 1) := by
    have hlo : Tendsto (fun T : ℝ => 1 - 1 / (2 * T)) atTop (𝓝 1) := by
      have := tendsto_const_nhds (x := (1 : ℝ)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have hl := hlow T hT.le
      have hT2 : 0 < T / 2 := by positivity
      have hnpos : 0 < ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := lt_of_lt_of_le hT2 hl
      have hu : ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ ≤ T / 2 + 1 / 4 := by
        have h2 := hn2 T
        nlinarith
      rw [path_im, le_div_iff₀ hnpos]
      have : 1 / (2 * T) * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ ≥ 1 / (2 * T) * (T / 2) := by
        exact mul_le_mul_of_nonneg_left hl (by positivity)
      have e1 : 1 / (2 * T) * (T / 2) = 1 / 4 := by field_simp; ring
      have e2 : (1 - 1 / (2 * T)) * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ =
          ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ -
            1 / (2 * T) * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := by ring
      rw [e2]
      linarith
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have hl := hlow T hT.le
      have hT2 : 0 < T / 2 := by positivity
      have hnpos : 0 < ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := lt_of_lt_of_le hT2 hl
      rw [div_le_one hnpos]
      exact (Complex.abs_im_le_norm _).trans' (le_abs_self _)
  have hB : Tendsto (fun T : ℝ => Complex.arg (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) atTop
      (𝓝 (Real.pi / 2)) := by
    have h := (Real.continuous_arcsin.tendsto 1).comp hq
    rw [Real.arcsin_one] at h
    refine h.congr (fun T => ?_)
    rw [Function.comp_apply, Complex.arg_of_re_nonneg (path_re_pos T).le]
  -- assembly
  have hlim := hA.sub ((hB.sub_const (Real.pi / 2)).div_const 4)
  rw [sub_self, zero_div, sub_zero] at hlim
  refine hlim.congr (fun T => ?_)
  have hre : (1 / 4 + ((T / 2 : ℝ) : ℂ) * I - 1 / 2).re = -1 / 4 := by
    rw [Complex.sub_re, path_re]; norm_num
  have him : (1 / 4 + ((T / 2 : ℝ) : ℂ) * I - 1 / 2).im = T / 2 := by
    rw [Complex.sub_im, path_im]; norm_num
  rw [Complex.sub_im, Complex.mul_im, Complex.log_re, Complex.log_im, hre, him, path_im]
  ring

/-- Whittaker and Watson 12.33, the bound behind mu z tends to 0, on the path of book Part I
page 73: for T at least 1 and tau positive, |arctan(tau / z_T)| is at most 3 tau,
z_T = 1/4 + iT/2. PROVED by the mean value bound for s maps to arctan(s w), w = tau / z_T, on
0..1: its derivative is w / (1 + s^2 w^2), the quotient (1 + swi)/(1 - swi) lying in the upper
half plane; |w / (1 + s^2 w^2)| = tau |z_T| / |z_T^2 + s^2 tau^2| is at most 4 tau |z_T| / T since
Im z_T^2 = T/4, and |z_T| is at most 3T/4. mpmath: the ratio is at most 1.95 on a grid. -/
private theorem arctan_line_bound {T τ : ℝ} (hT : 1 ≤ T) (hτ : 0 < τ) :
    ‖Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I))‖ ≤ 3 * τ := by
  have hzre := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_re T
  have hzim := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_im T
  have hz0 := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_ne_zero T
  set z : ℂ := 1 / 4 + ((T / 2 : ℝ) : ℂ) * I with hz
  have hT0 : 0 < T := by linarith
  set w : ℂ := (τ : ℂ) / z with hw
  have hnz : ‖z‖ ≤ 3 * T / 4 := by
    have h2 : ‖z‖ ^ 2 = 1 / 16 + T ^ 2 / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]; ring
    have : 0 ≤ ‖z‖ := norm_nonneg _
    nlinarith
  have hden : ∀ s : ℝ, T / 4 ≤ ‖z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2‖ := by
    intro s
    have h := Complex.abs_im_le_norm (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2)
    have e : ((s : ℂ) * (τ : ℂ)) ^ 2 = (((s * τ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have him : (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2).im = T / 4 := by
      rw [e, Complex.add_im, Complex.ofReal_im, sq, Complex.mul_im, hzre, hzim]; ring
    rw [him, abs_of_pos (by positivity)] at h
    exact h
  have hden0 : ∀ s : ℝ, z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2 ≠ 0 := by
    intro s h
    have := hden s
    rw [h, norm_zero] at this
    linarith
  have hv_re : ∀ s : ℝ, 0 < s → 0 < ((s : ℂ) * w).re := by
    intro s hs
    have hN : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have e : ((s : ℂ) * w).re = s * (τ * (1 / 4) / Complex.normSq z) := by
      rw [hw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_re,
        Complex.ofReal_re, Complex.ofReal_im, hzre]
      ring
    rw [e]
    exact mul_pos hs (div_pos (by positivity) hN)
  have hq : ∀ s : ℝ, 0 ≤ s → (1 + (s : ℂ) * w * I) / (1 - (s : ℂ) * w * I) ∈ slitPlane := by
    intro s hs
    rcases hs.eq_or_lt with h | h
    · rw [← h]; simp
    · refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      have hu : 0 < ((s : ℂ) * w * I).im := by
        rw [Complex.mul_im, Complex.I_re, Complex.I_im]
        have := hv_re s h
        linarith
      have hb : 1 - (s : ℂ) * w * I ≠ 0 := by
        intro hb
        have := congrArg Complex.im hb
        rw [Complex.sub_im, Complex.one_im, Complex.zero_im] at this
        linarith
      have hN : 0 < Complex.normSq (1 - (s : ℂ) * w * I) := Complex.normSq_pos.mpr hb
      rw [Complex.div_im]
      simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.add_re,
        Complex.sub_re, Complex.one_re]
      have e : (0 + ((s : ℂ) * w * I).im) * (1 - ((s : ℂ) * w * I).re) /
            Complex.normSq (1 - (s : ℂ) * w * I) -
          (1 + ((s : ℂ) * w * I).re) * (0 - ((s : ℂ) * w * I).im) /
            Complex.normSq (1 - (s : ℂ) * w * I) =
          2 * ((s : ℂ) * w * I).im / Complex.normSq (1 - (s : ℂ) * w * I) := by ring
      rw [e]
      exact (div_pos (by linarith) hN).ne'
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun r : ℝ => Complex.arctan ((r : ℂ) * w))
      (w / (1 + ((s : ℂ) * w) ^ 2)) s := by
    intro s hs
    have hv : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w s := by
      have := ((hasDerivAt_id s).ofReal_comp).mul_const w
      simpa using this
    have hA : HasDerivAt (fun r : ℝ => 1 + (r : ℂ) * w * I) (w * I) s :=
      (hv.mul_const I).const_add 1
    have hB : HasDerivAt (fun r : ℝ => 1 - (r : ℂ) * w * I) (-(w * I)) s :=
      (hv.mul_const I).const_sub 1
    have hqs := hq s hs
    have hBne : (1 - (s : ℂ) * w * I) ≠ 0 := by
      intro h
      rw [h, div_zero] at hqs
      exact Complex.zero_notMem_slitPlane hqs
    have hAne : (1 + (s : ℂ) * w * I) ≠ 0 := by
      intro h
      rw [h, zero_div] at hqs
      exact Complex.zero_notMem_slitPlane hqs
    have hL := ((hA.div hB hBne).clog_real hqs).const_mul (-I / 2)
    have e1 : 1 + ((s : ℂ) * w) ^ 2 = (1 + (s : ℂ) * w * I) * (1 - (s : ℂ) * w * I) := by
      ring_nf; rw [Complex.I_sq]; ring
    simp only [Pi.div_apply] at hL
    refine hL.congr_deriv ?_
    have num : w * I * (1 - (s : ℂ) * w * I) - (1 + (s : ℂ) * w * I) * -(w * I) =
        2 * w * I := by ring
    rw [num, e1]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w / (1 + ((s : ℂ) * w) ^ 2)‖ ≤ 3 * τ := by
    intro s hs
    have e1 : 1 + ((s : ℂ) * w) ^ 2 = (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2) / z ^ 2 := by
      rw [hw]; field_simp
    have e : w / (1 + ((s : ℂ) * w) ^ 2) = (τ : ℂ) * z / (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2) := by
      rw [e1, hw]
      have := hden0 s
      field_simp
    have hD := hden s
    rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
      div_le_iff₀ (by linarith)]
    calc τ * ‖z‖ ≤ τ * (3 * T / 4) := mul_le_mul_of_nonneg_left hnz hτ.le
      _ = 3 * τ * (T / 4) := by ring
      _ ≤ 3 * τ * ‖z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2‖ :=
          mul_le_mul_of_nonneg_left hD (by positivity)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => Complex.arctan ((r : ℂ) * w))
    (f' := fun s : ℝ => w / (1 + ((s : ℂ) * w) ^ 2))
    (fun s hs => (hderiv s hs.1).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have e0 : Complex.arctan 0 = 0 := by simp [Complex.arctan]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, e0, sub_zero,
    norm_one, mul_one] at hmvt
  exact hmvt

/-- The Planck bound tau / (e^{2 pi tau} - 1) at most e^{-pi tau} / (2 pi), a copy of the private
`Prep1122BinetSplit.planck_le`, from sinh y at least y. -/
private lemma planck_le' (τ : ℝ) (hτ : 0 < τ) :
    τ / (Real.exp (2 * Real.pi * τ) - 1) ≤ Real.exp (-(Real.pi * τ)) / (2 * Real.pi) := by
  have hy : 0 ≤ Real.pi * τ := by positivity
  have hs := (Real.self_le_sinh_iff (x := Real.pi * τ)).mpr hy
  rw [Real.sinh_eq] at hs
  have hE : 0 < Real.exp (2 * Real.pi * τ) - 1 := by
    have : 1 < Real.exp (2 * Real.pi * τ) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have hsplit : Real.exp (2 * Real.pi * τ) = Real.exp (Real.pi * τ) * Real.exp (Real.pi * τ) := by
    rw [← Real.exp_add]; ring_nf
  have hprod : Real.exp (Real.pi * τ) * Real.exp (-(Real.pi * τ)) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.pi_pos
  have hepos := Real.exp_pos (Real.pi * τ)
  have hnpos := Real.exp_pos (-(Real.pi * τ))
  rw [div_le_div_iff₀ hE (by positivity)]
  have key : Real.exp (-(Real.pi * τ)) * (Real.exp (2 * Real.pi * τ) - 1) =
      Real.exp (Real.pi * τ) - Real.exp (-(Real.pi * τ)) := by
    rw [hsplit]
    have : Real.exp (-(Real.pi * τ)) * (Real.exp (Real.pi * τ) * Real.exp (Real.pi * τ)) =
        Real.exp (Real.pi * τ) := by
      rw [← mul_assoc, mul_comm (Real.exp (-(Real.pi * τ))), hprod, one_mul]
    linarith [this]
  rw [key]
  nlinarith

/-- e^{2 pi tau} - 1 is positive for tau positive. -/
private lemma exp_sub_one_pos' {τ : ℝ} (hτ : 0 < τ) : 0 < Real.exp (2 * Real.pi * τ) - 1 := by
  have : 1 < Real.exp (2 * Real.pi * τ) := Real.one_lt_exp_iff.mpr (by positivity)
  linarith

/-- The majorant 3 tau / (e^{2 pi tau} - 1) is integrable on the half line. -/
private lemma planck_integrable : Integrable (fun τ : ℝ => 3 * τ / (Real.exp (2 * Real.pi * τ) - 1))
    (volume.restrict (Ioi (0 : ℝ))) := by
  have hg2 : Integrable (fun τ : ℝ => 3 * (Real.exp (-(Real.pi * τ)) / (2 * Real.pi)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Integrable.const_mul (Integrable.div_const ?_ _) 3
    have := integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith [Real.pi_pos]) 0
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [neg_mul]
  have hmeas : Measurable (fun τ : ℝ => 3 * τ / (Real.exp (2 * Real.pi * τ) - 1)) := by
    fun_prop
  refine hg2.mono' hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun τ hτ => ?_)
  have hτ0 : (0 : ℝ) < τ := hτ
  have hE := exp_sub_one_pos' hτ0
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hE)]
  have := planck_le' τ hτ0
  calc 3 * τ / (Real.exp (2 * Real.pi * τ) - 1) =
      3 * (τ / (Real.exp (2 * Real.pi * τ) - 1)) := by ring
    _ ≤ 3 * (Real.exp (-(Real.pi * τ)) / (2 * Real.pi)) := by linarith

/-- `Complex.arctan` is continuous at 0. -/
private lemma arctan_continuousAt_zero : ContinuousAt Complex.arctan 0 := by
  have h1 : ContinuousAt (fun z : ℂ => (1 + z * I) / (1 - z * I)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have h2 : ContinuousAt (fun z : ℂ => Complex.log ((1 + z * I) / (1 - z * I))) 0 :=
    h1.clog (by simp)
  exact continuousAt_const.mul h2

/-- Whittaker and Watson 12.33 on the path of book Part I page 73: mu z_T over 2, the integral
over tau > 0 of arctan(tau / z_T) / (e^{2 pi tau} - 1), z_T = 1/4 + iT/2, tends to 0. PROVED from
`arctan_line_bound` by dominated convergence with the majorant 3 tau / (e^{2 pi tau} - 1). -/
private theorem binet_mu_line_limit : Tendsto (fun T : ℝ => ∫ τ in Ioi (0 : ℝ),
    Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) atTop (𝓝 0) := by
  have hmeas : ∀ᶠ T : ℝ in atTop, AEStronglyMeasurable (fun τ : ℝ =>
      Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Eventually.of_forall (fun T => ?_)
    have hm : Measurable (fun τ : ℝ =>
        Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
          ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) := by
      unfold Complex.arctan
      have := Complex.measurable_log
      fun_prop
    exact hm.aestronglyMeasurable
  have hbound : ∀ᶠ T : ℝ in atTop, ∀ᵐ (τ : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)‖ ≤
        3 * τ / (Real.exp (2 * Real.pi * τ) - 1) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun τ hτ => ?_)
    have hτ0 : (0 : ℝ) < τ := hτ
    have hE := exp_sub_one_pos' hτ0
    have hEc : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
        ((Real.exp (2 * Real.pi * τ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hEc, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
    exact div_le_div_of_nonneg_right (arctan_line_bound hT hτ0) hE.le
  have hlim : ∀ᵐ (τ : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), Tendsto (fun T : ℝ =>
      Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) atTop (𝓝 0) := by
    refine Eventually.of_forall (fun τ => ?_)
    have hw : Tendsto (fun T : ℝ => (τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_
        ((tendsto_const_nhds (x := 2 * |τ|)).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop 0] with T hT
      have hl : T / 2 ≤ ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := by
        have := Complex.abs_im_le_norm (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)
        rwa [LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_im,
          abs_of_nonneg (by linarith)] at this
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      show _ ≤ 2 * |τ| / T
      calc |τ| / ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ ≤ |τ| / (T / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg τ) (by positivity) hl
        _ = 2 * |τ| / T := by field_simp
    have h0 : Complex.arctan 0 = 0 := by simp [Complex.arctan]
    have h := (arctan_continuousAt_zero.tendsto.comp hw).div_const
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)
    rw [h0, zero_div] at h
    exact h
  have key := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := atTop) (f := fun _ => (0 : ℂ))
    (F := fun (T : ℝ) (τ : ℝ) => Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))
    (fun τ : ℝ => 3 * τ / (Real.exp (2 * Real.pi * τ) - 1)) hmeas hbound planck_integrable hlim
  simpa using key

/-- The path z of t = 1/4 + it/2 has t derivative i/2. -/
private lemma path_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) (I / 2) t := by
  have h := ((((hasDerivAt_id' t).div_const (2 : ℝ)).ofReal_comp).mul_const I).const_add
    (1 / 4 : ℂ)
  convert h using 1
  push_cast
  ring

/-- On the path, (1 + wi)/(1 - wi) with w = tau / z equals (z + tau i)/(z - tau i). -/
private lemma arctan_path_eq (τ t : ℝ) :
    Complex.arctan ((τ : ℂ) / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) =
      -I / 2 * Complex.log ((1 / 4 + ((t / 2 : ℝ) : ℂ) * I + (τ : ℂ) * I) /
        (1 / 4 + ((t / 2 : ℝ) : ℂ) * I - (τ : ℂ) * I)) := by
  unfold Complex.arctan
  have hz := path_ne_zero t
  set z : ℂ := 1 / 4 + ((t / 2 : ℝ) : ℂ) * I
  have e1 : 1 + (τ : ℂ) / z * I = (z + (τ : ℂ) * I) / z := by field_simp
  have e2 : 1 - (τ : ℂ) / z * I = (z - (τ : ℂ) * I) / z := by field_simp
  rw [e1, e2, div_div_div_cancel_right₀ hz]

/-- The t derivative of -2 arctan(tau / z of t) / E is i tau / ((tau^2 + z of t^2) E), for
tau > 0 and E nonzero, Whittaker and Watson 12.32 on the path. -/
private lemma arctan_path_hasDerivAt {τ : ℝ} (hτ : 0 < τ) {E : ℂ} (hE : E ≠ 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => -2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) / E))
      (I * ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * E))) t := by
  have hre := path_re t
  have him := path_im t
  set z : ℂ := 1 / 4 + ((t / 2 : ℝ) : ℂ) * I with hzdef
  have hA : HasDerivAt (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) + (τ : ℂ) * I) (I / 2) t :=
    (path_hasDerivAt t).add_const _
  have hB : HasDerivAt (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) - (τ : ℂ) * I) (I / 2) t :=
    (path_hasDerivAt t).sub_const _
  have hBre : (z - (τ : ℂ) * I).re = 1 / 4 := by
    rw [Complex.sub_re, hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hAre : (z + (τ : ℂ) * I).re = 1 / 4 := by
    rw [Complex.add_re, hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hBim : (z - (τ : ℂ) * I).im = t / 2 - τ := by
    rw [Complex.sub_im, him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hAim : (z + (τ : ℂ) * I).im = t / 2 + τ := by
    rw [Complex.add_im, him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hBne : z - (τ : ℂ) * I ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hBre; norm_num at hBre
  have hAne : z + (τ : ℂ) * I ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hAre; norm_num at hAre
  have hq : (z + (τ : ℂ) * I) / (z - (τ : ℂ) * I) ∈ slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
    have hN : 0 < Complex.normSq (z - (τ : ℂ) * I) := Complex.normSq_pos.mpr hBne
    rw [Complex.div_im, hAre, hBre, hAim, hBim]
    have e : (t / 2 + τ) * (1 / 4) / Complex.normSq (z - (τ : ℂ) * I) -
        1 / 4 * (t / 2 - τ) / Complex.normSq (z - (τ : ℂ) * I) =
        τ / 2 / Complex.normSq (z - (τ : ℂ) * I) := by ring
    rw [e]
    exact (div_pos (by linarith) hN).ne'
  have hL := (((hA.div hB hBne).clog_real hq).const_mul (-I / 2)).div_const E |>.const_mul (-2)
  have hfun : (fun t : ℝ => -2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) / E)) =
      (fun t : ℝ => -2 * (-I / 2 * Complex.log ((1 / 4 + ((t / 2 : ℝ) : ℂ) * I + (τ : ℂ) * I) /
        (1 / 4 + ((t / 2 : ℝ) : ℂ) * I - (τ : ℂ) * I)) / E)) := by
    funext s
    rw [arctan_path_eq]
  rw [hfun]
  simp only [Pi.div_apply] at hL
  refine hL.congr_deriv ?_
  rw [← hzdef]
  have num : I / 2 * (z - (τ : ℂ) * I) - (z + (τ : ℂ) * I) * (I / 2) = (τ : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have eAB : (τ : ℂ) ^ 2 + z ^ 2 = (z + (τ : ℂ) * I) * (z - (τ : ℂ) * I) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [num, eAB]
  field_simp

/-- The denominator bound |tau^2 + z of t^2| at least 3/64 for all real t and tau, z of t =
1/4 + it/2: its real part tau^2 + 1/16 - t^2/4 is at least 3/64 for |t| at most 1/4, and its
imaginary part t/4 is at least 1/16 in absolute value otherwise. -/
private lemma path_den_bound (t τ : ℝ) :
    3 / 64 ≤ ‖(τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2‖ := by
  have hzre := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_re t
  have hzim := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_im t
  set z : ℂ := 1 / 4 + ((t / 2 : ℝ) : ℂ) * I
  have e : (τ : ℂ) ^ 2 = ((τ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hre' : ((τ : ℂ) ^ 2 + z ^ 2).re = τ ^ 2 + 1 / 16 - t ^ 2 / 4 := by
    rw [e, Complex.add_re, Complex.ofReal_re, sq z, Complex.mul_re, hzre, hzim]; ring
  have him' : ((τ : ℂ) ^ 2 + z ^ 2).im = t / 4 := by
    rw [e, Complex.add_im, Complex.ofReal_im, sq z, Complex.mul_im, hzre, hzim]; ring
  rcases le_or_gt |t| (1 / 4) with h | h
  · have h1 := Complex.abs_re_le_norm ((τ : ℂ) ^ 2 + z ^ 2)
    rw [hre'] at h1
    have hT2 : t ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg t, sq_abs t]
    have h2 := le_abs_self (τ ^ 2 + 1 / 16 - t ^ 2 / 4)
    nlinarith [sq_nonneg τ]
  · have h1 := Complex.abs_im_le_norm ((τ : ℂ) ^ 2 + z ^ 2)
    rw [him', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    linarith

/-- The integrand of J along the path is at most (64/9) |3 tau / (e^{2 pi tau} - 1)| in norm,
for all real t and tau, from `path_den_bound`. -/
private lemma path_integrand_le (t τ : ℝ) :
    ‖(τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))‖ ≤
      64 / 9 * ‖3 * τ / (Real.exp (2 * Real.pi * τ) - 1)‖ := by
  have hD := path_den_bound t τ
  have hEc : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
      ((Real.exp (2 * Real.pi * τ) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hEc, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rcases (abs_nonneg (Real.exp (2 * Real.pi * τ) - 1)).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · calc |τ| / (‖(τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2‖ *
          |Real.exp (2 * Real.pi * τ) - 1|) ≤ |τ| / (3 / 64 * |Real.exp (2 * Real.pi * τ) - 1|) :=
          div_le_div_of_nonneg_left (abs_nonneg τ) (by positivity)
            (mul_le_mul_of_nonneg_right hD hpos.le)
      _ = 64 / 9 * (3 * |τ| / |Real.exp (2 * Real.pi * τ) - 1|) := by
          field_simp
          ring

/-- Measurability of the integrand of J along the path, jointly in t and tau. -/
private lemma path_integrand_measurable : Measurable (fun p : ℝ × ℝ =>
    ((p.2 : ℂ) / (((p.2 : ℂ) ^ 2 + (1 / 4 + ((p.1 / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * p.2) : ℂ) - 1))).re) := by
  fun_prop

/-- Whittaker and Watson 12.32, the interchange of the two integrals, on the path
z of t = 1/4 + it/2 of book Part I page 73: Fubini on [0, T] x Ioi 0 for
tau / ((tau^2 + z of t^2)(e^{2 pi tau} - 1)), first taking the real part inside the tau integral.
PROVED: the integrand is continuous and bounded on the strip, as tau^2 + z of t^2 has
imaginary part t/4 and real part tau^2 + 1/16 at t = 0, and it is dominated for large tau by a
constant times tau / (e^{2 pi tau} - 1). -/
private theorem binet_J_line_fubini (T : ℝ) :
    ∫ t in (0 : ℝ)..T,
      (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
    ∫ τ in Ioi (0 : ℝ), ∫ t in (0 : ℝ)..T,
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
  have hg := planck_integrable.norm.const_mul
    (64 / 9 : ℝ)
  have hInt : ∀ t : ℝ, Integrable (fun τ : ℝ => (τ : ℂ) / (((τ : ℂ) ^ 2 +
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    intro t
    have hm : Measurable (fun τ : ℝ => (τ : ℂ) / (((τ : ℂ) ^ 2 +
        (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))) := by
      fun_prop
    exact hg.mono' hm.aestronglyMeasurable
      (Eventually.of_forall (fun τ => path_integrand_le t τ))
  have hre : ∀ t : ℝ, (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 +
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
      ∫ τ in Ioi (0 : ℝ), ((τ : ℂ) / (((τ : ℂ) ^ 2 +
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
    intro t
    have h := Complex.reCLM.integral_comp_comm (hInt t)
    simp only [Complex.reCLM_apply] at h
    exact h.symm
  simp_rw [hre]
  have hprod : ∀ a b : ℝ, Integrable (Function.uncurry fun (t τ : ℝ) =>
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro a b
    have hg2 := hg.comp_snd (volume.restrict (Ioc a b))
    refine hg2.mono' path_integrand_measurable.aestronglyMeasurable
      (Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (path_integrand_le p.1 p.2)
  have swap : ∀ a b : ℝ, ∫ t in Ioc a b, ∫ τ in Ioi (0 : ℝ),
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
      ∫ τ in Ioi (0 : ℝ), ∫ t in Ioc a b,
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re :=
    fun a b => integral_integral_swap (hprod a b)
  rcases le_or_gt 0 T with h | h
  · simp_rw [intervalIntegral.integral_of_le h]
    exact swap 0 T
  · simp_rw [intervalIntegral.integral_symm T 0, intervalIntegral.integral_of_le h.le]
    rw [integral_neg, swap T 0]

/-- Whittaker and Watson 12.32, the inner integral, on the path z of t = 1/4 + it/2 of
book Part I page 73: for fixed tau > 0 the t integral from 0 to T of the real part of
tau / ((tau^2 + z of t^2)(e^{2 pi tau} - 1)) is -2 Im of arctan(tau / z_T) / (e^{2 pi tau} - 1).
PROVED: the FTC for t maps to arctan(tau / z of t), with t derivative
-(i/2) tau / (tau^2 + z of t^2), from the derivative of `Complex.arctan` as in
`SPLIT_S1_binet_J_line.arctan_line_bound`, the quotient (1 + wi)/(1 - wi) lying in the upper half
plane for re w > 0; the value at t = 0, arctan(4 tau), is real.
mpmath: at tau, T = 2.5, 5 both sides without the weight are 2.9969807136532845929. -/
private theorem binet_J_line_inner (T τ : ℝ) (hτ : 0 < τ) :
    ∫ t in (0 : ℝ)..T,
      ((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
    -2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)).im := by
  have hEpos := exp_sub_one_pos' hτ
  have hEc : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
      ((Real.exp (2 * Real.pi * τ) - 1 : ℝ) : ℂ) := by push_cast; ring
  have hE0 : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) ≠ 0 := by
    rw [hEc]; exact Complex.ofReal_ne_zero.mpr hEpos.ne'
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt
      (fun t : ℝ => (-2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).im)
      (((τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re) t := by
    intro t _
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (arctan_path_hasDerivAt hτ hE0 t)
    refine h.congr_deriv ?_
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_add]
  have hden : ∀ t : ℝ, ((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) ≠ 0 := by
    intro t
    refine mul_ne_zero ?_ hE0
    intro h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    have e : ((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) =
        (((τ ^ 2 + 1 / 16 - t ^ 2 / 4 : ℝ) : ℂ) + ((t / 4 : ℝ) : ℂ) * I) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [e] at him hre
    simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_im,
      Complex.zero_re, mul_zero, sub_zero, add_zero, mul_one, zero_add] at him hre
    have ht : t = 0 := by linarith
    rw [ht] at hre
    nlinarith [sq_nonneg τ]
  have hcont : Continuous (fun t : ℝ => ((τ : ℂ) / (((τ : ℂ) ^ 2 +
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) * ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re) :=
    Complex.continuous_re.comp (continuous_const.div (by fun_prop) hden)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h0 : Complex.arctan ((τ : ℂ) / (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I)) /
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
      ((Real.arctan (4 * τ) / (Real.exp (2 * Real.pi * τ) - 1) : ℝ) : ℂ) := by
    have e : (τ : ℂ) / (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I) = ((4 * τ : ℝ) : ℂ) := by
      push_cast; simp; field_simp
    rw [e, ← Complex.ofReal_arctan, hEc, ← Complex.ofReal_div]
  have hm2re : ((-2 : ℂ)).re = -2 := by norm_num
  have hm2im : ((-2 : ℂ)).im = 0 := by norm_num
  have h0' : (-2 * (Complex.arctan ((τ : ℂ) / (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I)) /
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).im = 0 := by
    rw [h0, Complex.mul_im, hm2im, Complex.ofReal_im, Complex.ofReal_re]; ring
  rw [h0', sub_zero, Complex.mul_im, hm2re, hm2im]
  ring

/-- Whittaker and Watson 12.32, the bound behind the convergence of the integral for mu z, at
z_T = 1/4 + iT/2 for every real T: |arctan(tau / z_T)| is at most (64/3) |z_T| tau for tau > 0.
PROVED by the mean value bound for s maps to arctan(s w), w = tau / z_T, on 0..1, as in
`SPLIT_S1_binet_J_line.arctan_line_bound`, now with |z_T^2 + s^2 tau^2| at least 3/64: its real
part is at least 3/64 for |T| at most 1/4, its imaginary part T/4 is at least 1/16 otherwise. -/
private lemma arctan_path_bound (T : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ‖Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I))‖ ≤
      64 / 3 * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ * τ := by
  have hzre := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_re T
  have hzim := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_im T
  have hz0 := LeanLab.HelfgottMajor.SPLIT_S1_theta_limit.path_ne_zero T
  set z : ℂ := 1 / 4 + ((T / 2 : ℝ) : ℂ) * I with hz
  set w : ℂ := (τ : ℂ) / z with hw
  have hden : ∀ s : ℝ, 3 / 64 ≤ ‖z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2‖ := by
    intro s
    have e : ((s : ℂ) * (τ : ℂ)) ^ 2 = (((s * τ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hre' : (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2).re = 1 / 16 - T ^ 2 / 4 + (s * τ) ^ 2 := by
      rw [e, Complex.add_re, Complex.ofReal_re, sq, Complex.mul_re, hzre, hzim]; ring
    have him' : (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2).im = T / 4 := by
      rw [e, Complex.add_im, Complex.ofReal_im, sq, Complex.mul_im, hzre, hzim]; ring
    rcases le_or_gt |T| (1 / 4) with h | h
    · have h1 := Complex.abs_re_le_norm (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2)
      rw [hre'] at h1
      have hT2 : T ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg T, sq_abs T]
      have h2 := le_abs_self (1 / 16 - T ^ 2 / 4 + (s * τ) ^ 2)
      nlinarith [sq_nonneg (s * τ)]
    · have h1 := Complex.abs_im_le_norm (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2)
      rw [him', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
      linarith
  have hden0 : ∀ s : ℝ, z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2 ≠ 0 := by
    intro s h
    have := hden s
    rw [h, norm_zero] at this
    linarith
  have hv_re : ∀ s : ℝ, 0 < s → 0 < ((s : ℂ) * w).re := by
    intro s hs
    have hN : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have e : ((s : ℂ) * w).re = s * (τ * (1 / 4) / Complex.normSq z) := by
      rw [hw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_re,
        Complex.ofReal_re, Complex.ofReal_im, hzre]
      ring
    rw [e]
    exact mul_pos hs (div_pos (by positivity) hN)
  have hq : ∀ s : ℝ, 0 ≤ s → (1 + (s : ℂ) * w * I) / (1 - (s : ℂ) * w * I) ∈ slitPlane := by
    intro s hs
    rcases hs.eq_or_lt with h | h
    · rw [← h]; simp
    · refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      have hu : 0 < ((s : ℂ) * w * I).im := by
        rw [Complex.mul_im, Complex.I_re, Complex.I_im]
        have := hv_re s h
        linarith
      have hb : 1 - (s : ℂ) * w * I ≠ 0 := by
        intro hb
        have := congrArg Complex.im hb
        rw [Complex.sub_im, Complex.one_im, Complex.zero_im] at this
        linarith
      have hN : 0 < Complex.normSq (1 - (s : ℂ) * w * I) := Complex.normSq_pos.mpr hb
      rw [Complex.div_im]
      simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.add_re,
        Complex.sub_re, Complex.one_re]
      have e : (0 + ((s : ℂ) * w * I).im) * (1 - ((s : ℂ) * w * I).re) /
            Complex.normSq (1 - (s : ℂ) * w * I) -
          (1 + ((s : ℂ) * w * I).re) * (0 - ((s : ℂ) * w * I).im) /
            Complex.normSq (1 - (s : ℂ) * w * I) =
          2 * ((s : ℂ) * w * I).im / Complex.normSq (1 - (s : ℂ) * w * I) := by ring
      rw [e]
      exact (div_pos (by linarith) hN).ne'
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun r : ℝ => Complex.arctan ((r : ℂ) * w))
      (w / (1 + ((s : ℂ) * w) ^ 2)) s := by
    intro s hs
    have hv : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w s := by
      have := ((hasDerivAt_id s).ofReal_comp).mul_const w
      simpa using this
    have hA : HasDerivAt (fun r : ℝ => 1 + (r : ℂ) * w * I) (w * I) s :=
      (hv.mul_const I).const_add 1
    have hB : HasDerivAt (fun r : ℝ => 1 - (r : ℂ) * w * I) (-(w * I)) s :=
      (hv.mul_const I).const_sub 1
    have hqs := hq s hs
    have hBne : (1 - (s : ℂ) * w * I) ≠ 0 := by
      intro h
      rw [h, div_zero] at hqs
      exact Complex.zero_notMem_slitPlane hqs
    have hAne : (1 + (s : ℂ) * w * I) ≠ 0 := by
      intro h
      rw [h, zero_div] at hqs
      exact Complex.zero_notMem_slitPlane hqs
    have hL := ((hA.div hB hBne).clog_real hqs).const_mul (-I / 2)
    have e1 : 1 + ((s : ℂ) * w) ^ 2 = (1 + (s : ℂ) * w * I) * (1 - (s : ℂ) * w * I) := by
      ring_nf; rw [Complex.I_sq]; ring
    simp only [Pi.div_apply] at hL
    refine hL.congr_deriv ?_
    have num : w * I * (1 - (s : ℂ) * w * I) - (1 + (s : ℂ) * w * I) * -(w * I) =
        2 * w * I := by ring
    rw [num, e1]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w / (1 + ((s : ℂ) * w) ^ 2)‖ ≤ 64 / 3 * ‖z‖ * τ := by
    intro s hs
    have e1 : 1 + ((s : ℂ) * w) ^ 2 = (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2) / z ^ 2 := by
      rw [hw]; field_simp
    have e : w / (1 + ((s : ℂ) * w) ^ 2) = (τ : ℂ) * z / (z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2) := by
      rw [e1, hw]
      have := hden0 s
      field_simp
    have hD := hden s
    rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
      div_le_iff₀ (by linarith)]
    calc τ * ‖z‖ = 64 / 3 * ‖z‖ * τ * (3 / 64) := by ring
      _ ≤ 64 / 3 * ‖z‖ * τ * ‖z ^ 2 + ((s : ℂ) * (τ : ℂ)) ^ 2‖ :=
          mul_le_mul_of_nonneg_left hD (by positivity)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => Complex.arctan ((r : ℂ) * w))
    (f' := fun s : ℝ => w / (1 + ((s : ℂ) * w) ^ 2))
    (fun s hs => (hderiv s hs.1).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have e0 : Complex.arctan 0 = 0 := by simp [Complex.arctan]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, e0, sub_zero,
    norm_one, mul_one] at hmvt
  exact hmvt

/-- Whittaker and Watson 12.32, the absolute convergence of the integral for mu z at
z_T = 1/4 + iT/2 of book Part I page 73: arctan(tau / z_T) / (e^{2 pi tau} - 1) is integrable
on tau > 0. PROVED: |arctan(tau / z_T)| is at most a constant times tau, by the mean value
bound as in `SPLIT_S1_binet_J_line.arctan_line_bound`, which gives the constant 3 for T at
least 1, and tau / (e^{2 pi tau} - 1) is integrable. -/
private theorem binet_mu_line_integrable (T : ℝ) :
    Integrable (fun τ : ℝ => Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable (fun τ : ℝ =>
      Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)) := by
    unfold Complex.arctan
    have := Complex.measurable_log
    fun_prop
  set C : ℝ := 64 / 3 * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ with hC
  have hC0 : 0 ≤ C := by positivity
  refine (planck_integrable.const_mul (C / 3)).mono'
    hm.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun τ hτ => ?_)
  have hτ0 : (0 : ℝ) < τ := hτ
  have hE := exp_sub_one_pos' hτ0
  have hEc : ((Real.exp (2 * Real.pi * τ) : ℂ) - 1) =
      ((Real.exp (2 * Real.pi * τ) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hEc, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
  have hb := arctan_path_bound T hτ0
  calc ‖Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I))‖ /
        (Real.exp (2 * Real.pi * τ) - 1) ≤ C * τ / (Real.exp (2 * Real.pi * τ) - 1) :=
        div_le_div_of_nonneg_right hb hE.le
    _ = C / 3 * (3 * τ / (Real.exp (2 * Real.pi * τ) - 1)) := by ring

/-- Whittaker and Watson 12.32, Binet's second formula for mu, along z of t = 1/4 + it/2
of book Part I page 73: the integral from 0 to T of Re J z of t, J z the integral over tau > 0
of tau / ((tau^2 + z^2)(e^{2 pi tau} - 1)), equals minus Im of
mu z_T = 2 times the integral over tau > 0 of arctan(tau / z_T) / (e^{2 pi tau} - 1).
PROVED, burst-20261129 S1 step theta-limit-split-p3, formerly a HARD LEAF: Fubini,
`binet_J_line_fubini`, then the FTC for t maps to arctan(tau / z of t), `binet_J_line_inner`,
with t derivative -(i/2) tau / (tau^2 + z^2) and the value arctan(4 tau) at t = 0 real, and
`binet_mu_line_integrable`. mpmath: both sides are 0.0083309035521873411217 at T = 20. -/
private theorem binet_J_line_arctan (T : ℝ) :
    ∫ t in (0 : ℝ)..T,
      (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re =
    -(2 * ∫ τ in Ioi (0 : ℝ), Complex.arctan ((τ : ℂ) / (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) /
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1)).im := by
  rw [binet_J_line_fubini T,
    setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => binet_J_line_inner T τ hτ),
    integral_const_mul]
  have him := Complex.imCLM.integral_comp_comm (binet_mu_line_integrable T)
  simp only [Complex.imCLM_apply] at him
  rw [him, Complex.mul_im]
  simp

/-- LEAF: Whittaker and Watson 12.32 and 12.33, Binet's first and second formulas, used in book
Part I page 73 through Stirling 3.41 for log Gamma at 1/4 + iT/2: the integral from 0 to T of the
real part of J of 1/4 + it/2, J z = integral over tau > 0 of
tau / ((tau^2 + z^2)(e^{2 pi tau} - 1)), the Binet remainder of digamma, tends to 0 as T tends to
infinity. Class HARD: by Fubini and the arctan antiderivative of tau/(tau^2 + z^2) along the path,
the integral is minus Im of Binet's function mu z_T = 2 times the integral of
arctan(tau/z_T)/(e^{2 pi tau} - 1), since mu of 1/4 is real; and mu z tends to 0 as |z| tends to
infinity in re z > 0. mpmath: the integral equals minus Im mu z_T to 20 digits, 0.0331785 at
T = 5 and 0.0083309 at T = 20, about 1/(6T). -/
private theorem binet_J_line_limit : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
    (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re) atTop (𝓝 0) := by
  have h := ((Complex.continuous_im.tendsto _).comp (binet_mu_line_limit.const_mul 2)).neg
  simp only [mul_zero, Complex.zero_im, neg_zero] at h
  refine h.congr (fun T => ?_)
  exact (binet_J_line_arctan T).symm

/-- Twin of `BookZeroS1127c.theta_limit`, PROVED from `stirling_main_integral`,
`stirling_main_limit`, `binet_J_line_limit` and `Prep1122BinetSplit.binet_formula`. -/
private theorem theta_limit_of : Tendsto (fun T : ℝ => rsTheta T -
    (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) atTop (𝓝 0) := by
  have hpt : ∀ t : ℝ, (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 =
      (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
        1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2 -
      (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
    intro t
    have hb := LeanLab.HelfgottMajor.Prep1122BinetSplit.binet_formula
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) (path_re_pos t)
    rw [← Complex.digamma_def, hb]
    generalize Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
      1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) = A
    generalize (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))) = J
    simp [Complex.sub_re, Complex.mul_re]
    ring
  have hsplit : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2) =
      (∫ t in (0 : ℝ)..T, (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
        1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2) -
      ∫ t in (0 : ℝ)..T,
        (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
    intro T
    have hsub := intervalIntegral.integral_sub (cont_g.intervalIntegrable (μ := volume) 0 T)
      (LeanLab.HelfgottMajor.BookZeroS1127c.cont_f.intervalIntegrable (μ := volume) 0 T)
    have hcongr : (∫ t in (0 : ℝ)..T,
        ((Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
          1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2 -
        (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2)) =
        ∫ t in (0 : ℝ)..T,
          (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
            ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      rw [hpt t]
      ring
    rw [← hcongr, hsub]
    ring
  have hlim := stirling_main_limit.sub binet_J_line_limit
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hlog : Real.log (T / 2) = Real.log (T / (2 * Real.pi)) + Real.log Real.pi := by
    rw [← Real.log_mul (by positivity) Real.pi_pos.ne']
    congr 1
    field_simp
  rw [rsTheta, hsplit T, stirling_main_integral T, hlog]
  ring


end LeanLab.HelfgottMajor.SPLIT_S1_theta_limit


namespace LeanLab.HelfgottMajor.BookZeroS1127b
open Complex Filter Topology MeasureTheory
open BookZeroS1127c

/-- The corrected Stirling step for the theta term in display 3.62 on page 73.
The Stirling correction to theta is one over 48 T. -/
private theorem theta_stirling_wired {T : ℝ} (hT : 14 ≤ T) :
    |rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) - 1 / (48 * T)| ≤
      0.002 / T ^ 3 := by
  let g (t : ℝ) := rsTheta t -
    (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t))
  let g' (t : ℝ) :=
    ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (t / 2) +
      1 / (24 * t ^ 2)) / 2
  have hgd (t : ℝ) (ht : 0 < t) : HasDerivAt g (g' t) t := by
    have hlog : Real.log (t / (2 * Real.pi)) + Real.log Real.pi = Real.log (t / 2) := by
      rw [← Real.log_mul (by positivity) Real.pi_pos.ne']
      congr 1
      field_simp
    refine ((theta_hasDerivAt t).sub (theta0_hasDerivAt ht)).congr_deriv ?_
    dsimp [g']
    rw [← hlog]
    field_simp
    ring
  have hgb (t : ℝ) (ht : 14 ≤ t) : |g' t| ≤ 0.005 / t ^ 4 := by
    dsimp [g']
    rw [abs_div, abs_two]
    have h := div_le_div_of_nonneg_right (BookZeroS1127d.digamma_line_of ht) (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1
    ring
  have hcorrection : Tendsto (fun t : ℝ => 1 / (48 * t)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_assoc] using
      (tendsto_const_nhds (x := (48 : ℝ)⁻¹)).mul tendsto_inv_atTop_zero
  have hglim : Tendsto g atTop (𝓝 0) := by
    have h := SPLIT_S1_theta_limit.theta_limit_of.sub hcorrection
    rw [sub_zero] at h
    simpa only [g, sub_add_eq_sub_sub] using h
  have hbudget : Tendsto (fun t : ℝ => 0.002 / t ^ 3) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (0.002 : ℝ))).mul
      ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).inv_tendsto_atTop)
  have control (sign : ℝ) (hsign : |sign| ≤ 1) : sign * g T ≤ 0.002 / T ^ 3 := by
    let f (t : ℝ) := sign * g t - 0.002 / t ^ 3
    have hfd (t : ℝ) (ht : 0 < t) :
        HasDerivAt f (sign * g' t - (-(3 * 0.002) / t ^ 4)) t :=
      ((hgd t ht).const_mul sign).sub (cube_hasDerivAt ht 0.002)
    have hmono : MonotoneOn f (Set.Ici 14) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun t => sign * g' t - (-(3 * 0.002) / t ^ 4)) (convex_Ici 14) ?_ ?_ ?_
      · intro t ht
        exact (hfd t (by have := Set.mem_Ici.mp ht; linarith)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        exact (hfd t (by have := Set.mem_Ioi.mp ht; linarith)).hasDerivWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht14 : 14 ≤ t := (Set.mem_Ioi.mp ht).le
        have hz : |sign * g' t| ≤ 0.005 / t ^ 4 := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hsign (abs_nonneg _)).trans
            (by simpa using hgb t ht14)
        have hp : 0 ≤ t ^ 4 := by positivity
        have hb : 0.005 / t ^ 4 ≤ 0.006 / t ^ 4 :=
          div_le_div_of_nonneg_right (by norm_num) hp
        rw [show -(3 * 0.002) / t ^ 4 = -(0.006 / t ^ 4) by ring]
        linarith [(abs_le.mp hz).1]
    have hf : Tendsto f atTop (𝓝 0) := by
      simpa [f] using ((tendsto_const_nhds (x := sign)).mul hglim).sub hbudget
    have htbound : f T ≤ 0 := by
      refine ge_of_tendsto hf ?_
      filter_upwards [eventually_ge_atTop T] with X hX
      exact hmono hT (hT.trans hX) hX
    exact sub_nonpos.mp htbound
  rw [← sub_add_eq_sub_sub]
  change |g T| ≤ 0.002 / T ^ 3
  rw [abs_le]
  constructor
  · linarith [control (-1) (by norm_num)]
  · simpa using control 1 (by norm_num)


end LeanLab.HelfgottMajor.BookZeroS1127b


namespace Complex
-- see https://leanprover.zulipchat.com/#narrow/stream/217875-Is-there-code-for-X.3F/topic/Differentiability.20of.20the.20natural.20map.20.E2.84.9D.20.E2.86.92.20.E2.84.82/near/418095234

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt ofReal 1 x :=
  HasDerivAt.ofReal_comp <| hasDerivAt_id x

private lemma deriv_ofReal (x : ℝ) : deriv ofReal x = 1 :=
  (hasDerivAt_ofReal x).deriv

private lemma differentiableAt_ofReal (x : ℝ) : DifferentiableAt ℝ ofReal x :=
  (hasDerivAt_ofReal x).differentiableAt

end Complex

private lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

private lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

private lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal

private lemma DifferentiableAt.ofReal_comp {z : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt

private lemma Differentiable.ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) :=
  fun _ ↦ hf.differentiableAt.ofReal_comp

open Complex ContinuousLinearMap in
private lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z : ℝ} {f : ℝ → ℝ} {u : ℂ}
    (hf : HasDerivAt (fun y ↦ (f y : ℂ)) u z) :
    ∃ u' : ℝ, u = u' ∧ HasDerivAt f u' z := by
  lift u to ℝ
  · have H := (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def, imCLM_apply, ofReal_im, deriv_const] at H
    rwa [eq_comm, comp_apply, imCLM_apply, toSpanSingleton_apply_one] at H
  refine ⟨u, rfl, ?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply, toSpanSingleton_apply_one, reCLM_apply, ofReal_re]

private lemma DifferentiableAt.ofReal_comp_iff {z : ℝ} {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z ↔ DifferentiableAt ℝ f z := by
  refine ⟨fun H ↦ ?_, ofReal_comp⟩
  obtain ⟨u, _, hu₂⟩ := H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂

private lemma Differentiable.ofReal_comp_iff {f : ℝ → ℝ} :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff

private lemma deriv.ofReal_comp {z : ℝ} {f : ℝ → ℝ} :
    deriv (fun (y : ℝ) ↦ (f y : ℂ)) z = deriv f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf' := mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]


namespace EulerShort
open Finset Interval MeasureTheory
private theorem sum_eq_integral_add_integral_deriv {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * (a - ⌊a⌋₊ - 1 / 2) - f b * (b - ⌊b⌋₊ - 1 / 2) +
        (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * (t - ⌊t⌋₊ - 1 / 2) := by




  let B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

  have aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
    unfold B1
    exact ((measurable_id.sub (measurable_from_nat.comp Nat.measurable_floor)).sub measurable_const).aestronglyMeasurable

  have abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
    unfold B1
    refine abs_le.mpr ⟨?_, ?_⟩
    · grind [Nat.floor_le hx]
    · grind [Nat.lt_succ_floor x]

  have integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
      (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
      ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
    rw [← Set.uIcc_of_le hab] at hf_diff
    have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
      intro t ht
      simp only [hasDerivAt_add_const_iff]
      convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
      simp
    replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
    simp

  have intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
      IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
    refine IntervalIntegrable.continuousOn_mul ?_ h_cont
    rw [intervalIntegrable_iff']
    apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M := 1 / 2)
    filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
    rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
    norm_cast
    exact abs_B1_le_half (by linarith)

  have integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
      (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
      ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
    calc
    _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
      congr
      ext
      simp only [B1]
      push_cast
      ring
    _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
      exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
    _ = _ := by
      conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
      rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

  have sum_eq_integral_add_integral_deriv_local (ha : 0 ≤ a) (hab : a ≤ b)
      (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
      (h_cont : ContinuousOn (deriv f) [[a, b]]) :
      ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
        f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
    have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
    simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at this
    rw [this, ← intervalIntegral.integral_of_le hab]
    rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
    unfold B1
    push_cast
    ring
  have h := sum_eq_integral_add_integral_deriv_local ha hab hf_diff h_cont
  dsimp [B1] at h
  push_cast at h
  exact h

end EulerShort


section
open Complex Topology Filter Interval Set Asymptotics
private lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
private lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]
private lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

private lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

end


namespace LeanLab.HelfgottMajor.ShortZetaBounds
open Complex Topology Filter Interval Set Asymptotics EulerShort

set_option maxHeartbeats 1000000 in
private theorem Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ}
    (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    (-N ^ (1 - s)) / (1 - s) + (-N ^ (-s)) / 2 +
      s * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)) = riemannZeta s := by
  let riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    (-N ^ (1 - s)) / (1 - s) + (-N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
  have div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
    rw [div_eq_mul_inv, cpow_neg]

  have one_div_cpow_eq_cpow_neg (x s : ℂ) : 1 / x ^ s = x ^ (-s) := by
    convert div_cpow_eq_cpow_neg 1 x s using 1; simp

  have div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
    rw [div_eq_mul_inv, Real.rpow_neg hx]

  have div_rpow_neg_eq_rpow_div {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x ^ (-s) / y ^ (-s) = (y / x) ^ s := by
    rw [div_eq_mul_inv, Real.rpow_neg hx, Real.rpow_neg hy, Real.div_rpow hy hx]; field_simp

  have div_rpow_eq_rpow_div_neg {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x ^ s / y ^ s = (y / x) ^ (-s) := by
    convert div_rpow_neg_eq_rpow_div (s := -s) hx hy using 1; simp only [neg_neg]

  have riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
      (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
      ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
        + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
    simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

  -- move near `Real.differentiableAt_rpow_const_of_ne`
  have sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
      (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
      (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
        (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
          - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
    rw [uIcc_of_le a_lt_b.le] at φDiff
    convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
    push_cast
    suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
      rw [this]
      ring_nf!
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
    rw [← Int.natCast_floor_eq_floor (by linarith)]
    norm_cast
    push_cast
    ring


  have xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
      0 < x := by
    rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
    linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

  have ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
      (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
      (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
    convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
    · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
      exact (xpos_of_uIcc ha hx).ne'
    · norm_cast; ring_nf
    · right; refine ⟨(by grind), ?_⟩
      exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

  have ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
      HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
    exact hasDerivAt_deriv_iff.mpr <|
      DifferentiableAt.div (differentiableAt_const _)
        (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

  have ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
      deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
    let r := -s - 1
    have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
    have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
    have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
    have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
    convert! this using 2
    · ext y
      by_cases y_zero : (y : ℂ) = 0
      · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
        r_add1_ne_zero, zero_div, mul_zero]
      · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
        simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
        field_simp
    · simp only [r]
      ring_nf

  have ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
      ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
    have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
      fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
    refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
    exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

  have ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
      ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
      (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
        + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
    let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
    let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
    have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
    have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
      fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
    have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
      exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
    have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
    convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
    · congr <;> simp only [Nat.floor_natCast]
    · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
      simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
      conv => rhs; rw [sub_eq_add_neg]
      congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
      simp only [φ, one_div] at φderiv
      intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

  have ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
    lt_of_lt_of_le apos hx.1

  have ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
    lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1

  have ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
      (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
      ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
    rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
    have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
    simp only [sub_add_cancel] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro x hx
    have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
    simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]

  have ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
    abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

  have ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
        ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
        ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
    simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
    simp

  have ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
    ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
      ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
    apply intervalIntegral.integral_congr
    exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s

  have ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
    (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
    apply div_le_div_of_nonneg_right _ _
    · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
    · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)

  have ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
    refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
    · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
    · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]

  open MeasureTheory in
  have measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
    refine Measurable.add ?_ measurable_const |>.sub measurable_id
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

  open MeasureTheory in
  have ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
      let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
      AEStronglyMeasurable g
        (Measure.restrict volume (Ι a b)) := by
    intro
    refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
    exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub

  have ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
    set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
    apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
    conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
    refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
    exact le_trans (ZetaSum_aux1_3 x) <| by norm_num

  have ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
      ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
    apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
    · exact ZetaSum_aux1_5a apos
    · exact ZetaSum_aux1_5d apos a_lt_b σpos
    · exact ZetaSum_aux1_5b apos a_lt_b σpos

  have ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
      ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
        (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
    calc
      _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
      _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
      _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
    refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
    exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h

  have Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
    ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

  have Finset.Ioc_eq_Icc (M N : ℕ) : Finset.Ioc N M = Finset.Icc (N + 1) M := by
    ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

  have Finset.Icc_eq_Ico (M N : ℕ) : Finset.Icc N M = Finset.Ico N (M + 1) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

  have finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
      Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
    have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
    have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
    have := Filter.Tendsto.sub this const
    rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
    apply this.congr'
    filter_upwards [Filter.mem_atTop (N + 1)]
    intro M hM
    rw [Finset.sum_Ico_eq_sub]
    linarith

  have ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
    exact ⟨1 / 2, ZetaSum_aux1_3⟩

  have ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
      Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
      (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
    let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
    have hf := summable_one_div_nat_cpow.mpr s_re_gt
    simp_rw [Finset.Ioc_eq_Ico]
    convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
    · ext k
      rw [Finset.sum_Ico_add']
    · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
    · rwa [summable_nat_add_iff (k := 1)]

  have integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
      MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
      MeasureTheory.volume := by
    obtain ⟨c, hc⟩ := ZetaSum_aux2a
    apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
    · apply MeasureTheory.ae_of_all
      convert hc; simp only [← Complex.norm_real]; simp
    · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
    · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
      exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

  have ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
      ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
      (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
        + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
    have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
    have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
    apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
      (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
        1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
        + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
      (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
        + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    · apply Filter.Tendsto.congr'
        (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
      · apply Filter.eventually_atTop.mpr
        use N + 1
        intro k hk
        exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
      · exact ZetaSum_aux3 s_re_gt
    · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
      · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
        apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
        simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
        apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
      · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
      · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
          (b := (fun (n : ℕ) ↦ (n : ℝ)))
          (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

  open MeasureTheory in
  have ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
      ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
      ≤ N ^ (-σ) / σ := by
    apply le_trans (by apply norm_integral_le_integral_norm)
    apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
      ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
    · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
        (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
      · filter_upwards [Filter.mem_atTop ((N : ℝ))]
        intro u hu
        simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
        apply setIntegral_congr_fun (by simp)
        intro x hx; beta_reduce
        iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
        simp
      · apply IntegrableOn.integrable ?_ |>.norm
        convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
        simp_rw [div_eq_mul_inv, cpow_neg]
      · exact fun ⦃_⦄ a ↦ a
    · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
      have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
        div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
      apply le_trans ?_ this
      convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]

  have ZetaBnd_aux1 (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (hσ : σ ∈ Ioc 0 2) (ht : 2 ≤ |t|) :
      ‖(σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
      ≤ 2 * |t| * N ^ (-σ) / σ := by
    rw [norm_mul, mul_div_assoc]
    rw [Set.mem_Ioc] at hσ
    apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
    refine le_trans (by apply norm_add_le) ?_
    simp only [Complex.norm_of_nonneg hσ.1.le, Complex.norm_mul, norm_real, Real.norm_eq_abs, norm_I,
      mul_one]
    linarith [hσ.2]

  have ZetaBnd_aux1p (N : ℕ) (Npos : 1 ≤ N) {σ : ℝ} (hσ : σ ∈ Ioc 0 2) :
      (fun (t : ℝ) ↦
        ‖(σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖)
      =O[Filter.principal {t | 2 ≤ |t|}] fun t ↦ |t| * N ^ (-σ) / σ := by
    rw [Asymptotics.IsBigO_def]
    use 2
    rw [Asymptotics.isBigOWith_principal]
    intro t ht
    simp only [mem_ofPred_eq] at ht
    rw [norm_norm, norm_mul, mul_div_assoc, norm_mul]
    have : 2 * (‖|t|‖ * ‖↑N ^ (-σ) / σ‖) = (2 * |t|) * ((N : ℝ) ^ (-σ) / σ) := by
      simp only [Real.norm_eq_abs, _root_.abs_abs, norm_div]
      have : σ ≠ 0 := by linarith [hσ.1]
      field_simp
      rw [abs_of_pos hσ.1]
      have : 0 < (N : ℝ) ^ (-σ) := by
        refine Real.rpow_pos_of_pos ?_ _
        positivity
      rw [abs_of_pos this]
      ring
    rw [this]
    apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
    refine le_trans (by apply norm_add_le) ?_
    simp only [norm_real, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg hσ.1.le, Real.norm_eq_abs]
    linarith [hσ.2]

  have isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
    refine IsOpen.inter isOpen_ne ?_
    exact Complex.isOpen_re_gt 0

  open MeasureTheory in
  have integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
      IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
    apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
    apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
    · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
      · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
        intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
      · apply continuous_id.continuousOn.log ?_ |>.abs
        intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
      rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
      obtain ⟨C, hC⟩ := this
      have hh := hC C (by simp)
      rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
      have := Filter.eventually_atTop.mp hh
      obtain ⟨x₀, hx₀ ⟩ := this
      filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
      intro x hx x_gt x_pos
      use C
      intro y hy
      simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
      simp only [Real.norm_eq_abs] at hx
      have y_pos : 0 < y := by linarith
      have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
        rw [← Real.rpow_add y_pos]; ring_nf
      rw [this, abs_mul]
      have y_gt : y ≥ x₀ := by linarith
      have := hx₀ y y_gt
      simp only [Real.norm_eq_abs] at this
      rw [← mul_assoc, mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
    · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
        (by linarith [rneg])
      exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

  open MeasureTheory in
  have integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
      IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
      volume := by
    simp_rw [mul_assoc]
    obtain ⟨c, hc⟩ := ZetaSum_aux2a
    apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
    · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
      apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
      · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
        · intro x hx
          apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
          · exact RCLike.continuous_ofReal.continuousWithinAt
          · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
        · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
          refine continuous_id.continuousOn.log ?_
          intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
      · simp only [norm_mul, norm_real]
        have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
        apply IntegrableOn.congr_fun this ?_ (by simp)
        intro x hx
        simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
        left
        have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
        simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
          abs_eq_self.mpr xpos.le]
    · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
      exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
    · apply MeasureTheory.ae_of_all
      convert hc with _ x; simp only [← Complex.norm_real]; simp

  open MeasureTheory in
  have hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
    HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
      (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
    simp only [mem_ofPred_eq] at hs
    set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
    set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
    set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
    set ε := s.re / 2
    have ε_pos : 0 < ε := by dsimp [ε]; linarith
    set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
    let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
    have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
      have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
        rw [mem_nhds_iff]
        refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
      filter_upwards [this] with z hz
      convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
      simp only [F, f]; ext x; ring_nf
    have hF_int : Integrable (F s) μ := by
      convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
      simp only [F, f]; ext x; ring_nf
    have hF'_meas : AEStronglyMeasurable (F' s) μ := by
      convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
      simp only [F', f]; ext x; ring_nf
    have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
        fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
    have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
    have h_bound1 :
      ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
      filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
      intro z hz
      simp only [F', f, bound]
      calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
              simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
                ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
                Complex.norm_real]
           _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
           _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
           _ ≤ _ := ?_
      · congr! 2
        simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
          sub_re, neg_re, one_re]
        apply abs_eq_self.mpr ?_ |>.symm
        positivity
      · rw [mul_comm, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
        simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
        apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
        · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
        · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
          apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
          have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
          simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
          linarith [this.1]
    have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
      apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
      exact h_bound1
    have bound_integrable : Integrable bound μ := by
      simp only [bound]
      convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
    have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
      simp only [F, F', f]
      apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
      filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
      intro z hz
      convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
        (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
      convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
        (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
      · simp only [mul_neg, mul_one]; congr! 2
      · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
          (hasDerivAt_id _) ?_ using 1
        · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
          left
          rw [Complex.ofReal_log]
          linarith
        · right
          intro h
          simp only [Metric.mem_ball, ε, Complex.dist_eq,
            neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
          have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
          simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
          linarith
      · apply hasDerivAt_id _ |>.neg |>.sub_const
    convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
      (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
      hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
    · ext a; simp only [one_div, F, f]; ring_nf
    · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

  let riemannZeta0' (N : ℕ) (s : ℂ) : ℂ :=
      ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
      (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
      Real.log N * N ^ (-s) / 2 +
      (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
      s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

  have HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
      HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
    convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by exact Or.inl (by exact_mod_cast Npos.ne')) |>.neg |>.div_const _ using 1
    simp [mul_comm]

  have HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
      HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
        (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
    simp_rw [div_eq_mul_inv]
    convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
      (c' := - (N : ℂ) ^ z * Real.log N)
      (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
    · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
      ring_nf
    · simp only [natCast_log, neg_mul]
      apply HasDerivAt.neg
      convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
        (by simp [z_ne_zero]) using 1
      simp only [id_eq, mul_one]
    · exact hasDerivAt_inv z_ne_zero

  have HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
      HasDerivAt (riemannZeta0 N) (riemannZeta0' N s) s := by
    unfold riemannZeta0 riemannZeta0'
    apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
    · intro n _
      convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
      all_goals (ring_nf; simp [cpow_neg])
    · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
        (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
        (x := s) ?_ ?_ using 1
      · ring_nf
      · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
      · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
    · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
    · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
      convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

  have HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
      HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
    fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

  -- MOVE TO MATHLIB near `differentiableAt_riemannZeta`
  have HolomorphicOn_riemannZeta :
      HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    exact (differentiableAt_riemannZeta hz).differentiableWithinAt

  have isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
    use (2 : ℂ)
    constructor
    · simp
    intro w hw; simp only [ne_eq, mem_ofPred_eq] at hw
    by_cases w_im : w.im = 0
    · apply JoinedIn.trans (y := 1 + I)
      · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
        have cont : Continuous f := by fun_prop
        apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
        simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, one_re,
          I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
          sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
        intro x hx; simp only [mem_Icc] at hx
        refine ⟨?_, by linarith⟩
        intro h
        rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
      · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
        have cont : Continuous f := by fun_prop
        apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
        simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re,
          ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
          one_im, I_im, zero_add, sub_im, sub_self, f]
        intro x hx; simp only [mem_Icc] at hx
        simp only [mem_ofPred_eq]
        constructor
        · intro h
          refine hw.1 ?_
          rw [Complex.ext_iff] at h
          have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
          rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
        · by_cases hxx : x = 0
          · simp only [hxx]; linarith
          · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
            have : 0 ≤ 1 - x := by linarith
            have := hw.2
            positivity
    · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
      have cont : Continuous f := by fun_prop
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, ofReal_re,
        ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
        f]
      intro x hx; simp only [mem_Icc] at hx
      constructor
      · intro h
        rw [Complex.ext_iff] at h;
        simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity

  have Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
      riemannZeta0 N s = riemannZeta s := by
    let f := riemannZeta
    let g := riemannZeta0 N
    let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
    have f_an : AnalyticOnNhd ℂ f U := by
      apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
      simp only [ne_eq, ofPred_subset_ofPred, and_imp, U]
      exact fun a ha _ ↦ ha
    have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
    have preconU : IsPreconnected U := by
      apply IsConnected.isPreconnected
      apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
    have h2 : (2 : ℂ) ∈ U := by simp [U]
    have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
    convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
    have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
      apply mem_nhds_iff.mpr
      use {z : ℂ | 1 < z.re}
      simp only [ofPred_subset_ofPred, imp_self, forall_const, mem_ofPred_eq, re_ofNat,
        Nat.one_lt_ofNat, and_true, true_and]
      exact isOpen_lt (by continuity) (by continuity)
    filter_upwards [u_mem]
    intro z hz
    simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
    nth_rewrite 2 [neg_div]
    rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
      ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
    norm_cast

  exact Zeta0EqZeta N_pos reS_pos s_ne_one


end LeanLab.HelfgottMajor.ShortZetaBounds


namespace LeanLab.HelfgottMajor.Feed1122ZetaEM4
open Complex Set MeasureTheory Filter Topology


/-- The fractional part has right derivative `1` everywhere. -/
private lemma hasDerivWithinAt_fract (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
  have hlt : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hev : Int.fract =ᶠ[𝓝[>] x] fun y => y - ⌊x⌋ := by
    filter_upwards [Ico_mem_nhdsGT hlt] with y hy
    have : ⌊y⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    rw [Int.fract, this]
  have h1 : HasDerivWithinAt (fun y : ℝ => y - ⌊x⌋) 1 (Ioi x) x :=
    ((hasDerivAt_id x).sub_const _).hasDerivWithinAt
  exact h1.congr_of_eventuallyEq hev (by rw [Int.fract])

/-- `B₂({x})` is continuous, since `B₂(0) = B₂(1)`. -/
private lemma continuous_B2fract : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6)
    (by fun_prop) (by norm_num)
  exact this


/-- A bounded measurable real weight times `x^a`, `Re a < -1`, is integrable on `(1, ∞)`. -/
private lemma integrableOn_weight_cpow {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi 1) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hg).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)

/-- `|1/2 - {x}| ≤ 1/2`. -/
private lemma abs_half_sub_fract_le (x : ℝ) : |1 / 2 - Int.fract x| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> linarith

/-- `|B₂({x})| ≤ 1/6`. -/
private lemma abs_B2_le (x : ℝ) : |(Int.fract x) ^ 2 - Int.fract x + 1 / 6| ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> nlinarith


/-- generic integration by parts on `Ioi 1` against a continuous weight `P` with right
derivative `p`, constant `P0` at the integers. -/
private lemma ibp_gen {P p : ℝ → ℝ} (hPc : Continuous P) (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x)
    (hPm : Measurable P) (hpm : Measurable p) {C C' : ℝ} (hPb : ∀ x, |P x| ≤ C)
    (hpb : ∀ x, |p x| ≤ C') {P0 : ℝ} (hP0 : ∀ n : ℕ, P n = P0) {a : ℂ} (ha : a.re < -1) :
    (∫ x in Ioi (1 : ℝ), ((p x : ℝ) : ℂ) * (x : ℂ) ^ a) +
      a * ∫ x in Ioi (1 : ℝ), ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) = -(P0 : ℂ) := by
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * (x : ℂ) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi 1) := integrableOn_weight_cpow hpm hpb ha
  have i2 : IntegrableOn f2 (Ioi 1) := integrableOn_weight_cpow hPm hPb (by simp; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi 1) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by
    intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ a) (a * x ^ (a - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc 1 b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, 1 ≤ n → ∫ x in (1 : ℝ)..n, (f1 x + a * f2 x) = G n - G 1 := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n)
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hGn : ∀ n : ℕ, G n = (P0 : ℂ) * (n : ℂ) ^ a := by
    intro n
    simp only [hG, hP0]
    rfl
  have hG1 : G 1 = (P0 : ℂ) := by
    have := hGn 1
    simpa using this
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi (1 : ℝ), (f1 x + a * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi 1 i12 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ a.re) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply, neg_neg]
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (-(P0 : ℂ))) := by
    have : Tendsto (fun n : ℕ => G n - G 1) atTop (𝓝 ((P0 : ℂ) * 0 - P0)) := by
      simp_rw [hGn, hG1]
      exact ((hpow.const_mul _).sub_const _)
    rw [show ((P0 : ℂ) * 0 - P0) = -(P0 : ℂ) by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  exact hval

/-- Integration by parts on `Ioi 1`, first step: `∫ (1/2 - {x}) x^(-s-1) + (s+1)/2 ∫ B₂({x}) x^(-s-2) = 1/12`. -/
private lemma abs_B3_le (x : ℝ) : |((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

/-- `|B₄({x})/12| ≤ 1/360`, since `B₄(y) = y²(1-y)² - 1/30`. -/
private lemma abs_B4_le (x : ℝ) :
    |((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12| ≤ 1 / 360 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have e : (Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 =
      (Int.fract x * (1 - Int.fract x)) ^ 2 := by ring
  have hy : 0 ≤ Int.fract x * (1 - Int.fract x) := mul_nonneg h0 (by linarith)
  have hy' : Int.fract x * (1 - Int.fract x) ≤ 1 / 4 := by nlinarith [sq_nonneg (Int.fract x - 1 / 2)]
  rw [abs_le]; constructor <;> nlinarith

/-- `|B₃({x})|/3 ≤ 1`. -/
private lemma abs_B3d_le (x : ℝ) : |(Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x| / 3 ≤ 1 := by
  have := abs_B3_le x
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)] at this
  exact this

/-- step three: `∫ B₂ x^(-s-2) = (s+2) ∫ (B₃/3) x^(-s-3)`. -/
private lemma norm_weight_int_le {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {a : ℂ} (ha : a.re < -1) :
    ‖∫ x in Ioi (1 : ℝ), ((g x : ℝ) : ℂ) * (x : ℂ) ^ a‖ ≤ C / (-a.re - 1) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul C
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt ha one_pos
  have hval : ∫ x in Ioi (1 : ℝ), C * x ^ a.re = C / (-a.re - 1) := by
    rw [integral_const_mul, hI, Real.one_rpow]
    have hp : a.re + 1 ≠ 0 := by linarith
    have hq : -a.re - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ hint ?_
  · exact (integrableOn_weight_cpow hg hC ha).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)



end LeanLab.HelfgottMajor.Feed1122ZetaEM4


namespace LeanLab.HelfgottMajor.ZetaLineEMN1129
open Complex Set MeasureTheory Filter Topology
open LeanLab.HelfgottMajor.Feed1122ZetaEM4 LeanLab.HelfgottMajor.ShortZetaBounds

/-- A bounded measurable real weight times `x^a`, `Re a < -1`, is integrable on `(N, ∞)`. -/
private lemma integrableOn_weight_cpow_N {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi (N : ℝ)) :=
  (integrableOn_weight_cpow hg hC ha).mono_set (Ioi_subset_Ioi (by exact_mod_cast hN))

/-- Integration by parts on `(N, ∞)` against a continuous weight `P` with right derivative `p`
and constant value `P0` at the integers, the step of Edwards 1974 Section 6.2 that raises the
order of the Euler Maclaurin formula; `Feed1122ZetaEM4.ibp_gen` with lower limit `N`. -/
private lemma ibp_genN {N : ℕ} (hN : 1 ≤ N) {P p : ℝ → ℝ} (hPc : Continuous P)
    (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x)
    (hPm : Measurable P) (hpm : Measurable p) {C C' : ℝ} (hPb : ∀ x, |P x| ≤ C)
    (hpb : ∀ x, |p x| ≤ C') {P0 : ℝ} (hP0 : ∀ n : ℕ, P n = P0) {a : ℂ} (ha : a.re < -1) :
    (∫ x in Ioi (N : ℝ), ((p x : ℝ) : ℂ) * (x : ℂ) ^ a) +
      a * ∫ x in Ioi (N : ℝ), ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) =
      -(P0 : ℂ) * (N : ℂ) ^ a := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * (x : ℂ) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi (N : ℝ)) := integrableOn_weight_cpow_N hN hpm hpb ha
  have i2 : IntegrableOn f2 (Ioi (N : ℝ)) :=
    integrableOn_weight_cpow_N hN hPm hPb (by simp; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi (N : ℝ)) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by
    intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi (N : ℝ), HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ a) (a * x ^ (a - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc (N : ℝ) b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, N ≤ n → ∫ x in (N : ℝ)..n, (f1 x + a * f2 x) = G n - G N := by
    intro n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n)
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hGn : ∀ n : ℕ, G n = (P0 : ℂ) * (n : ℂ) ^ a := by
    intro n
    simp only [hG, hP0]
    rfl
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi (N : ℝ), (f1 x + a * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) i12 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ a.re) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply, neg_neg]
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (-(P0 : ℂ) * (N : ℂ) ^ a)) := by
    have : Tendsto (fun n : ℕ => G n - G N) atTop
        (𝓝 ((P0 : ℂ) * 0 - (P0 : ℂ) * (N : ℂ) ^ a)) := by
      simp_rw [hGn]
      exact ((hpow.const_mul _).sub_const _)
    rw [show ((P0 : ℂ) * 0 - (P0 : ℂ) * (N : ℂ) ^ a) = -(P0 : ℂ) * (N : ℂ) ^ a by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  exact hval

/-- Euler Maclaurin summation for `ζ` started at `N ≥ 1` with two Bernoulli terms, Edwards 1974
Section 6.4 display (1) with `ν = 2`; Titchmarsh display 2.1.5 with lower limit `N`, as in the
ported `Zeta0EqZeta`, after three integrations by parts on `(N, ∞)`. The term `n = 0` of the
sum over `range (N + 1)` is `1 / 0^s = 0`. -/
private theorem riemannZeta_eq_EM4N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) -
      s * (s + 1) * (s + 2) * (s + 3) / 2 * ∫ x in Ioi (N : ℝ),
        ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
          (x : ℂ) ^ (-s - 4) := by
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- step one
  have hc2 : Continuous fun x : ℝ => -((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2 :=
    (continuous_B2fract.neg).div_const 2
  have hd2 : ∀ x : ℝ, HasDerivWithinAt
      (fun x : ℝ => -((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2)
      (1 / 2 - Int.fract x) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 2).sub hf).add_const (1 / 6 : ℝ)).neg).div_const 2
    convert this using 1
    simp
    ring
  have hb2 : ∀ x : ℝ, |-((Int.fract x) ^ 2 - Int.fract x + 1 / 6) / 2| ≤ 1 / 12 := by
    intro x
    have := abs_B2_le x
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2 := ibp_genN hN hc2 hd2 (by fun_prop) (measurable_const.sub hmf)
    hb2 abs_half_sub_fract_le (P0 := -1 / 12) (by intro n; simp; norm_num) (a := -s - 1)
    (by simp; linarith)
  -- step two
  have hc3 : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3 := by
    have := ContinuousOn.comp_fract'' (f := fun y : ℝ => (y ^ 3 - 3 / 2 * y ^ 2 + 1 / 2 * y) / 3)
      (by fun_prop) (by norm_num)
    exact this
  have hd3 : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3)
      ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 3).sub ((hf.pow 2).const_mul (3 / 2))).add
      (hf.const_mul (1 / 2)))).div_const 3
    convert this using 1
    simp
    ring
  have h3 := ibp_genN hN hc3 hd3 (by fun_prop) (((hmf.pow_const 2).sub hmf).add_const _)
    abs_B3_le abs_B2_le (P0 := 0) (by intro n; simp) (a := -s - 2) (by simp; linarith)
  -- step three
  have hc4 : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30) / 12) (by fun_prop) (by norm_num)
    exact this
  have hd4 : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
      (((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 4).sub ((hf.pow 3).const_mul 2)).add (hf.pow 2)).sub_const
      (1 / 30 : ℝ)).div_const 12
    convert this using 1
    simp
    ring
  have h4 := ibp_genN hN hc4 hd4 (by fun_prop) (by fun_prop) abs_B4_le abs_B3_le
    (P0 := -1 / 360) (by intro n; simp; norm_num) (a := -s - 3) (by simp; linarith)
  have e2 : (-s - 1 - 1) = -s - 2 := by ring
  have e3 : (-s - 2 - 1) = -s - 3 := by ring
  have e4 : (-s - 3 - 1) = -s - 4 := by ring
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  -- the ported first order formula
  have h0 := Zeta0EqZeta hN hs h1
  have hcongr : ∫ x in Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s + 1) =
      ∫ x in Ioi (N : ℝ), (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [show (-s - 1) = -(s + 1) by ring, Complex.cpow_neg, div_eq_mul_inv, Int.fract]
    push_cast
    ring
  rw [hcongr] at h0
  have hpw : (N : ℂ) ^ (1 - s) / (s - 1) = -(N : ℂ) ^ (1 - s) / (1 - s) := by
    have ha : s - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hb : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    field_simp
    ring
  rw [hpw]
  push_cast at h0 h2 h3 h4 ⊢
  have hneg : ∫ x in Ioi (N : ℝ), -(((Int.fract x : ℝ) : ℂ) ^ 2 - ((Int.fract x : ℝ) : ℂ) +
      1 / 6) / 2 * (x : ℂ) ^ (-s - 2) = -1 / 2 * ∫ x in Ioi (N : ℝ),
      (((Int.fract x : ℝ) : ℂ) ^ 2 - ((Int.fract x : ℝ) : ℂ) + 1 / 6) * (x : ℂ) ^ (-s - 2) := by
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  rw [hneg] at h2
  linear_combination (-1 : ℂ) * h0 + s * h2 - s * (s + 1) / 2 * h3 -
    s * (s + 1) * (s + 2) / 2 * h4

/-- A bounded real weight against `x^a` on `(N, ∞)`: `‖∫‖ ≤ C N^{Re a + 1} / (-Re a - 1)`; the
remainder estimate of Edwards 1974 Section 6.4, `Feed1122ZetaEM4.norm_weight_int_le` with lower
limit `N`. -/
private lemma norm_weight_int_le_N {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {a : ℂ} (ha : a.re < -1) :
    ‖∫ x in Ioi (N : ℝ), ((g x : ℝ) : ℂ) * (x : ℂ) ^ a‖ ≤
      C * (N : ℝ) ^ (a.re + 1) / (-a.re - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt ha hN0).const_mul C
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt ha hN0
  have hval : ∫ x in Ioi (N : ℝ), C * x ^ a.re = C * (N : ℝ) ^ (a.re + 1) / (-a.re - 1) := by
    rw [integral_const_mul, hI, mul_div_assoc]
    congr 1
    rw [neg_div, ← div_neg]
    congr 1
    ring
  rw [← hval]
  refine integral_mono_ae ?_ hint ?_
  · exact (integrableOn_weight_cpow_N hN hg hC ha).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans hN0 hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg hx0.le _)

/-- The nonvanishing criterion of the formula started at `N` with two Bernoulli terms, Edwards
1974 Section 6.4: if at `s`, `Re s > 0`, `s ≠ 1`, the main term of `riemannZeta_eq_EM4N` is
larger in norm than the remainder bound `|s||s+1||s+2||s+3| N^{-Re s - 3} / (720 (Re s + 3))`,
then `ζ(s) ≠ 0`. This is how Gram's computation certifies a zero free range. -/
private theorem riemannZeta_ne_zero_of_EM4N_main_gt {N : ℕ} (hN : 1 ≤ N) (ρ : ℂ) (h0 : 0 < ρ.re)
    (hρ1 : ρ ≠ 1)
    (hlt : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * (N : ℝ) ^ (-ρ.re - 3) / (720 * (ρ.re + 3)) <
      ‖(∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3)‖) : riemannZeta ρ ≠ 0 := by
  intro hz
  have hEM := riemannZeta_eq_EM4N hN h0 hρ1
  set J := ∫ x in Ioi (N : ℝ),
    ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
      (x : ℂ) ^ (-ρ - 4) with hJ
  have hmain : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) =
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) / 2 * J := by
    rw [hz] at hEM; linear_combination -hEM
  have hJle : ‖J‖ ≤ 1 / 360 * (N : ℝ) ^ ((-ρ - 4).re + 1) / (-(-ρ - 4).re - 1) :=
    norm_weight_int_le_N hN (by fun_prop) abs_B4_le (by simp; linarith)
  have hre1 : (-ρ - 4).re + 1 = -ρ.re - 3 := by simp; ring
  have hre2 : (-(-ρ - 4).re - 1) = ρ.re + 3 := by simp; ring
  rw [hre1, hre2] at hJle
  rw [hmain, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at hlt
  have hpos : 0 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hJle hpos
  have hσ : 0 < ρ.re + 3 := by linarith
  have e : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ / 2 *
      (1 / 360 * (N : ℝ) ^ (-ρ.re - 3) / (ρ.re + 3)) =
      ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * (N : ℝ) ^ (-ρ.re - 3) / (720 * (ρ.re + 3)) := by
    field_simp
    ring
  linarith

end LeanLab.HelfgottMajor.ZetaLineEMN1129


namespace LeanLab.HelfgottMajor.SplitZetaEM6
open Complex Set MeasureTheory
open LeanLab.HelfgottMajor.Feed1122ZetaEM4

/-- `|B₅({x})/60| ≤ 1`, a crude bound. -/
private lemma abs_B5_le (x : ℝ) : |((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
    5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  have a3 : (Int.fract x) ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have a4 : (Int.fract x) ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have a5 : (Int.fract x) ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have b3 : 0 ≤ (Int.fract x) ^ 3 := pow_nonneg h0 3
  have b4 : 0 ≤ (Int.fract x) ^ 4 := pow_nonneg h0 4
  have b5 : 0 ≤ (Int.fract x) ^ 5 := pow_nonneg h0 5
  rw [abs_le]; constructor <;> linarith

/-- `|B₆({x})/360| ≤ 1/15120`, since `B₆(y) = 1/42 - w²(w + 1/2)`, `w = y(1-y) ∈ [0, 1/4]`. -/
private lemma abs_B6_le (x : ℝ) : |((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
    5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360| ≤ 1 / 15120 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  set y := Int.fract x
  have e : y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42 =
      1 / 42 - (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) := by ring
  have hw : 0 ≤ y * (1 - y) := mul_nonneg h0 (by linarith)
  have hw' : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hw2 : (y * (1 - y)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hp : 0 ≤ (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) := by positivity
  have hq : (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) ≤ 3 / 64 := by
    have := mul_le_mul hw2 (by linarith : y * (1 - y) + 1 / 2 ≤ 3 / 4) (by linarith)
      (by norm_num)
    linarith
  rw [e, abs_le]; constructor <;> linarith

end LeanLab.HelfgottMajor.SplitZetaEM6


namespace LeanLab.HelfgottMajor.S16ZetaEM6N
open Complex Set MeasureTheory
open LeanLab.HelfgottMajor.Feed1122ZetaEM4
open LeanLab.HelfgottMajor.SplitZetaEM6
open LeanLab.HelfgottMajor.ZetaLineEMN1129

/-- Step five on `(N, ∞)`, Edwards 1974 Section 6.2: `∫ (B₄/12) x^(-s-4) = (s+4) ∫ (B₅/60)
x^(-s-5)`; `SplitZetaEM6.ibp5` with lower limit `N`. -/
private lemma ibp5N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
        (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) =
      (s + 4) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
      5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 5 - 5 / 2 * y ^ 4 + 5 / 3 * y ^ 3 - 1 / 6 * y) / 60)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 5 -
      5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60)
      (((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
      (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := (((((hf.pow 5).sub ((hf.pow 4).const_mul (5 / 2))).add
      ((hf.pow 3).const_mul (5 / 3))).sub (hf.const_mul (1 / 6)))).div_const 60
    convert this using 1
    simp
    ring
  have h := ibp_genN hN hc hd (by fun_prop) (by fun_prop) abs_B5_le abs_B4_le
    (P0 := 0) (by intro n; simp) (a := -s - 4) (by simp; linarith)
  have e : (-s - 4 - 1) = -s - 5 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- Step six on `(N, ∞)`, Edwards 1974 Section 6.2: `∫ (B₅/60) x^(-s-5) = -N^(-s-5)/15120 +
(s+5) ∫ (B₆/360) x^(-s-6)`; `SplitZetaEM6.ibp6` with lower limit `N`. -/
private lemma ibp6N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5)) =
      -1 / 15120 * (N : ℂ) ^ (-s - 5) + (s + 5) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 6 -
        3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
        1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
      5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42) / 360)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 6 -
      3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
      1 / 42) / 360)
      (((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 -
        1 / 6 * Int.fract x) / 60) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((((hf.pow 6).sub ((hf.pow 5).const_mul 3)).add
      ((hf.pow 4).const_mul (5 / 2))).sub ((hf.pow 2).const_mul (1 / 2))).add_const
      (1 / 42 : ℝ))).div_const 360
    convert this using 1
    simp
    ring
  have h := ibp_genN hN hc hd (by fun_prop) (by fun_prop) abs_B6_le abs_B5_le
    (P0 := 1 / 15120) (by intro n; simp; norm_num) (a := -s - 5) (by simp; linarith)
  have e : (-s - 5 - 1) = -s - 6 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- Euler Maclaurin summation for `ζ` started at `N ≥ 1` with three Bernoulli terms, Edwards
1974 Section 6.4 display (1) with `ν = 3`: for `Re s > 0`, `s ≠ 1`,
`ζ(s) = Σ_{n ≤ N} n^{-s} + N^{1-s}/(s-1) - N^{-s}/2 + s N^{-s-1}/12 - s(s+1)(s+2) N^{-s-3}/720
+ s(s+1)(s+2)(s+3)(s+4) N^{-s-5}/30240 - s⋯(s+5)/2 · ∫_N^∞ (B₆({x})/360) x^{-s-6} dx`.
The term `n = 0` of the sum over `range (N + 1)` is `1 / 0^s = 0`. -/
private theorem riemannZeta_eq_EM6N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 * (N : ℂ) ^ (-s - 5) -
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 * ∫ x in Ioi (N : ℝ),
        ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 -
          1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  rw [riemannZeta_eq_EM4N hN hs h1, ibp5N hN hs, ibp6N hN hs]
  ring

end LeanLab.HelfgottMajor.S16ZetaEM6N


namespace LeanLab.HelfgottMajor.Backlund755

open Complex Set MeasureTheory
open ZetaLineEMN1129 S16ZetaEM6N SplitZetaEM6

/-- The first 64 Dirichlet terms approximate zeta with the explicit six-derivative error. -/
private theorem zeta_sum64_error (σ t : ℝ) (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 2) (ht : 13 ≤ t) :
    let s := (σ : ℂ) + (t : ℂ) * I
    ‖riemannZeta s - ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)‖ ≤ (8 / t + 1 / 16 + (t + 2) / (12 * 8 ^ 3) + (t + 2) ^ 3 / (720 * 8 ^ 7) +
    (t + 2) ^ 5 / (30240 * 8 ^ 11) + (t + 2) ^ 6 / (166320 * 8 ^ 11) : ℝ) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  have hs0 : 0 < s.re := by rw [hre]; linarith
  have ht0 : 0 < t := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_im] at him
    linarith
  have hnorm (k : ℝ) (hk₀ : 0 ≤ k) (hk₁ : k ≤ 5) : ‖s + (k : ℂ)‖ ≤ t + 2 := by
    rw [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, add_zero, hre, him,
      Real.sqrt_le_left (by linarith : 0 ≤ t + 2)]
    have hsq : (σ + k) ^ 2 ≤ 7 ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have h₀ : ‖s‖ ≤ t + 2 := by simpa using hnorm 0 (by norm_num) (by norm_num)
  have h₁ : ‖s + 1‖ ≤ t + 2 := by simpa using hnorm 1 (by norm_num) (by norm_num)
  have h₂ : ‖s + 2‖ ≤ t + 2 := by simpa using hnorm 2 (by norm_num) (by norm_num)
  have h₃ : ‖s + 3‖ ≤ t + 2 := by simpa using hnorm 3 (by norm_num) (by norm_num)
  have h₄ : ‖s + 4‖ ≤ t + 2 := by simpa using hnorm 4 (by norm_num) (by norm_num)
  have h₅ : ‖s + 5‖ ≤ t + 2 := by simpa using hnorm 5 (by norm_num) (by norm_num)
  have hdenom : t ≤ ‖s - 1‖ := by
    simpa [him, abs_of_pos ht0] using Complex.abs_im_le_norm (s - 1)
  have hcp (w : ℂ) : ‖(64 : ℂ) ^ w‖ = (64 : ℝ) ^ w.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 64) w
  have hroot : (64 : ℝ) ^ (1 / 2 : ℝ) = 8 := by
    rw [← Real.sqrt_eq_rpow, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow (k : ℕ) : (64 : ℝ) ^ (-σ - k) ≤ 1 / (8 : ℝ) ^ (2 * k + 1) := by
    calc
      _ ≤ (64 : ℝ) ^ (-(1 / 2 * (2 * (k : ℝ) + 1))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), hroot, one_div]
        rw [← Real.rpow_natCast]
        push_cast
        ring_nf
  have hA : ‖(64 : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 8 / t := by
    rw [norm_div, hcp, Complex.sub_re, Complex.one_re, hre, ← hroot]
    exact (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _) ht0 hdenom)
  have hB : ‖(64 : ℂ) ^ (-s) / 2‖ ≤ 1 / 16 := by
    rw [norm_div, hcp, Complex.neg_re, hre, Complex.norm_ofNat]
    have h := hpow 0
    norm_num at h
    linarith
  have hC : ‖s * (64 : ℂ) ^ (-s - 1) / 12‖ ≤ (t + 2) / (12 * 8 ^ 3) := by
    simp only [norm_div, norm_mul, hcp, Complex.sub_re, Complex.neg_re, Complex.one_re, hre,
      Complex.norm_ofNat]
    have h := mul_le_mul h₀ (by simpa using hpow 1)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 64) _) (by positivity : 0 ≤ t + 2)
    linarith
  have hD : ‖s * (s + 1) * (s + 2) / 720 * (64 : ℂ) ^ (-s - 3)‖ ≤
      (t + 2) ^ 3 / (720 * 8 ^ 7) := by
    simp only [norm_div, norm_mul, hcp, Complex.sub_re, Complex.neg_re, hre,
      Complex.norm_ofNat]
    rw [show (3 : ℂ).re = 3 by norm_num]
    have hp : (64 : ℝ) ^ (-σ - 3) ≤ 1 / (8 : ℝ) ^ 7 := by simpa using hpow 3
    calc
      _ ≤ ((t + 2) * (t + 2) * (t + 2) / 720) * (1 / (8 : ℝ) ^ 7) := by gcongr
      _ = _ := by ring
  have hE : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 * (64 : ℂ) ^ (-s - 5)‖ ≤
      (t + 2) ^ 5 / (30240 * 8 ^ 11) := by
    simp only [norm_div, norm_mul, hcp, Complex.sub_re, Complex.neg_re, hre,
      Complex.norm_ofNat]
    rw [show (5 : ℂ).re = 5 by norm_num]
    have hp : (64 : ℝ) ^ (-σ - 5) ≤ 1 / (8 : ℝ) ^ 11 := by simpa using hpow 5
    calc
      _ ≤ ((t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2) / 30240) *
          (1 / (8 : ℝ) ^ 11) := by gcongr
      _ = _ := by ring
  let w (x : ℝ) := ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
    5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360
  let J := ∫ x in Ioi (64 : ℝ), (w x : ℂ) * (x : ℂ) ^ (-s - 6)
  have hJ : ‖J‖ ≤ (1 / 15120 * (1 / (8 : ℝ) ^ 11)) / (11 / 2) := by
    have hw : Measurable w := by
      dsimp [w]
      fun_prop
    have h := norm_weight_int_le_N (N := 64) (by decide) hw abs_B6_le
      (a := -s - 6) (by simp [hre]; linarith)
    norm_num [Complex.sub_re, Complex.neg_re, hre] at h
    refine h.trans ?_
    have e : -σ - 6 + 1 = -σ - 5 := by ring
    have e' : 6 + σ - 1 = σ + 5 := by ring
    rw [e, e']
    have hp : (64 : ℝ) ^ (-σ - 5) ≤ 1 / (8 : ℝ) ^ 11 := by simpa using hpow 5
    gcongr
    linarith
  have hR : ‖s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 * J‖ ≤
      (t + 2) ^ 6 / (166320 * 8 ^ 11) := by
    simp only [norm_div, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ ((t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2) / 2) *
          ((1 / 15120 * (1 / (8 : ℝ) ^ 11)) / (11 / 2)) := by gcongr
      _ = _ := by ring
  have hsum : (∑ n ∈ Finset.range (64 + 1), 1 / (n : ℂ) ^ s) =
      ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s) := by
    rw [Finset.sum_range_succ']
    have hsne : s ≠ 0 := by
      intro he
      rw [he, Complex.zero_re] at hs0
      linarith
    simp [Complex.cpow_neg, one_div, Nat.cast_add, hsne]
  have he := riemannZeta_eq_EM6N (N := 64) (by decide) hs0 hs1
  push_cast at he
  rw [hsum] at he
  change ‖riemannZeta s - _‖ ≤ _
  rw [he]
  have triangle (a b c d e f g : ℂ) :
      ‖a + b - c + d - e + f - g - a‖ ≤ ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
    rw [show a + b - c + d - e + f - g - a = b - c + d - e + f - g by ring]
    calc
      _ ≤ ‖b - c + d - e + f‖ + ‖g‖ := norm_sub_le _ _
      _ ≤ (‖b - c + d - e‖ + ‖f‖) + ‖g‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖b - c + d‖ + ‖e‖) + ‖f‖) + ‖g‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (((‖b - c‖ + ‖d‖) + ‖e‖) + ‖f‖) + ‖g‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  refine (triangle _ _ _ _ _ _ _).trans ?_
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hD) hE) ?_
  simpa only [J, w, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one] using hR


end LeanLab.HelfgottMajor.Backlund755


namespace LeanLab.HelfgottMajor.Backlund755
open Complex
private theorem horizontal_sum_two_hundred (σ : ℝ) (ha : 1 / 2 ≤ σ) (hb : σ ≤ 2) :
    (1 / 2 : ℝ) <
      (∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-((σ : ℂ) + 200 * I))).re := by
  let expPoly (x : ℚ) : ℚ :=
    ∑ n ∈ Finset.range 12, (x / 8) ^ n / (n.factorial : ℚ)

  let expLower (x : ℚ) : ℚ := expPoly x ^ 8
  let expUpper (x : ℚ) : ℚ := (expPoly x + 1 / 100000000) ^ 8

  have exp_enclosure (x : ℚ) (hx : 0 ≤ x) (hx8 : x ≤ 8) :
      (expLower x : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ (expUpper x : ℝ) := by
    let y : ℝ := (x : ℝ) / 8
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy1 : y ≤ 1 := by
      have hx' : (x : ℝ) ≤ 8 := by exact_mod_cast hx8
      dsimp [y]
      linarith
    have hpoly : (expPoly x : ℝ) = ∑ n ∈ Finset.range 12, y ^ n / (n.factorial : ℝ) := by
      simp [expPoly, y]
    have hlow : (expPoly x : ℝ) ≤ Real.exp y := by
      rw [hpoly]
      exact Real.sum_le_exp_of_nonneg hy0 12
    have hrem : y ^ 12 * ((12 : ℕ) + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12) ≤ 1 / 100000000 := by
      have hp : y ^ 12 ≤ 1 ^ (12 : ℕ) := pow_le_pow_left₀ hy0 hy1 _
      push_cast
      rw [show (12 : ℝ) + 1 = 13 by norm_num]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 13))
        (by norm_num [Nat.factorial] : (0 : ℝ) ≤ (Nat.factorial 12 : ℝ) * 12)).trans ?_
      norm_num [Nat.factorial]
    have hup : Real.exp y ≤ (expPoly x : ℝ) + 1 / 100000000 := by
      rw [hpoly]
      exact (Real.exp_bound' hy0 hy1 (n := 12) (by norm_num)).trans (by exact add_le_add_right hrem _)
    have hpow : Real.exp (x : ℝ) = Real.exp y ^ 8 := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [y]
      ring
    have hpoly0 : 0 ≤ (expPoly x : ℝ) := by
      rw [hpoly]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    constructor
    · simpa [expLower, hpow] using pow_le_pow_left₀ hpoly0 hlow 8
    · simpa [expUpper, hpow, Rat.cast_add, Rat.cast_div] using
        pow_le_pow_left₀ (Real.exp_pos y).le hup 8

  have log_enclosure (x : ℝ) (hx : 0 < x) (guess error : ℚ) (he : 0 ≤ error)
      (hlo : 0 ≤ guess - error) (hhi : guess + error ≤ 8)
      (hleft : (expUpper (guess - error) : ℝ) ≤ x)
      (hright : x ≤ (expLower (guess + error) : ℝ)) :
      |Real.log x - (guess : ℝ)| ≤ (error : ℝ) := by
    have h₁ : (guess - error : ℚ) ≤ 8 := by linarith
    have h₂ : 0 ≤ (guess + error : ℚ) := by linarith
    have hmin : ((guess - error : ℚ) : ℝ) ≤ Real.log x := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hx]
      exact ((exp_enclosure _ hlo h₁).2.trans hleft)
    have hmax : Real.log x ≤ ((guess + error : ℚ) : ℝ) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hx]
      exact hright.trans ((exp_enclosure _ h₂ hhi).1)
    push_cast at hmin hmax
    exact abs_le.mpr ⟨by linarith, by linarith⟩



  let cosPoly (x : ℚ) : ℚ :=
    ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℚ)

  let sinPoly (x : ℚ) : ℚ :=
    ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)

  have trig_enclosure (x : ℚ) (hx : |x| ≤ 16 / 5) :
      |Real.cos (x : ℝ) - (cosPoly x : ℝ)| ≤ 1 / 80000 ∧
        |Real.sin (x : ℝ) - (sinPoly x : ℝ)| ≤ 1 / 80000 := by
    let y : ℝ := x
    let z : ℂ := (y : ℂ) * Complex.I
    have hz : ‖z‖ ≤ 16 / 5 := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      change |(x : ℝ)| ≤ _
      have hh : ((|x| : ℚ) : ℝ) ≤ ((16 / 5 : ℚ) : ℝ) := by exact_mod_cast hx
      simpa using hh
    have hev (n : ℕ) : z ^ (2 * n) =
        (((-1 : ℝ) ^ n * y ^ (2 * n) : ℝ) : ℂ) := by
      dsimp [z]
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
      push_cast
      ring
    have hod (n : ℕ) : z ^ (2 * n + 1) =
        (((-1 : ℝ) ^ n * y ^ (2 * n + 1) : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, hev]
      dsimp [z]
      push_cast
      ring
    let a (n : ℕ) : ℂ := z ^ n / (n.factorial : ℂ)
    have heosum (n : ℕ) : ∑ k ∈ Finset.range (2 * n), a k =
        (∑ k ∈ Finset.range n, a (2 * k)) + (∑ k ∈ Finset.range n, a (2 * k + 1)) := by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, hn, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    have hcos : (∑ n ∈ Finset.range 8, a (2 * n)) = ((cosPoly x : ℝ) : ℂ) := by
      simp only [a, hev, cosPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_sum, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_natCast, y]
    have hsin : (∑ n ∈ Finset.range 8, a (2 * n + 1)) = ((sinPoly x : ℝ) : ℂ) * Complex.I := by
      simp only [sinPoly, Rat.cast_sum, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      simp only [a, hod, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_natCast, y]
      ring
    have hb : ‖Complex.exp z - (∑ n ∈ Finset.range 16, a n)‖ ≤ 1 / 80000 := by
      refine (Complex.exp_bound' (x := z) (n := 16) (by norm_num; linarith)).trans ?_
      have hp := pow_le_pow_left₀ (norm_nonneg z) hz 16
      refine (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hp (by norm_num [Nat.factorial] : (0 : ℝ) ≤ Nat.factorial 16))
        (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      norm_num [Nat.factorial]
    rw [show 16 = 2 * 8 by rfl, heosum, hcos, hsin] at hb
    constructor
    · have h := (Complex.abs_re_le_norm _).trans hb
      simpa [z, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re] using h
    · have h := (Complex.abs_im_le_norm _).trans hb
      simpa [z, Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.exp_ofReal_mul_I_im] using h

  let piGuess : ℚ := 3.14159265

  have pi_error : |Real.pi - (piGuess : ℝ)| ≤ 1 / 100000000 := by
    have hlo : (piGuess : ℝ) ≤ Real.pi := by
      norm_num [piGuess]
      linarith [Real.pi_gt_d20]
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    norm_num [piGuess]
    linarith [Real.pi_lt_d20]

  let roundDown (x : ℚ) : ℚ := (⌊1000000 * x⌋ : ℚ) / 1000000

  have roundDown_error (x : ℚ) :
      |(roundDown x : ℝ) - (x : ℝ)| ≤ 1 / 1000000 := by
    have hlo := Int.floor_le (1000000 * x)
    have hhi := Int.lt_floor_add_one (1000000 * x)
    have hlo' : ((⌊1000000 * x⌋ : ℤ) : ℝ) ≤ 1000000 * (x : ℝ) := by exact_mod_cast hlo
    have hhi' : 1000000 * (x : ℝ) < ((⌊1000000 * x⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hhi
    rw [abs_le]
    simp only [roundDown, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    constructor <;> linarith

  let angleTurn (x : ℚ) : ℤ := ⌊x / (2 * piGuess) + 1 / 2⌋

  let reducedAngle (x : ℚ) : ℚ := x - (angleTurn x : ℚ) * (2 * piGuess)

  let cosApprox (x : ℚ) : ℚ := roundDown (cosPoly (reducedAngle x))

  have cos_approx_error (a : ℝ) (b : ℚ) (h : |a - (b : ℝ)| ≤ 31 / 100000)
      (hbound : |b| ≤ 1200) :
      |Real.cos a - (cosApprox b : ℝ)| ≤ 1 / 2500 := by
    have h₀ := Int.floor_le (b / (2 * piGuess) + 1 / 2)
    have h₁ := Int.lt_floor_add_one (b / (2 * piGuess) + 1 / 2)
    have hd : (0 : ℚ) < 2 * piGuess := by norm_num [piGuess]
    have hl := (le_div_iff₀ hd).mp
      (show (angleTurn b : ℚ) - 1 / 2 ≤ b / (2 * piGuess) by dsimp [angleTurn]; linarith)
    have hh := (div_lt_iff₀ hd).mp
      (show b / (2 * piGuess) < (angleTurn b : ℚ) + 1 / 2 by dsimp [angleTurn]; linarith)
    have hb : |reducedAngle b| ≤ 16 / 5 := by
      dsimp [reducedAngle]
      rw [abs_le]
      norm_num [piGuess] at hl hh ⊢
      constructor <;> linarith
    have hk : |angleTurn b| ≤ 200 := by
      have hkb : |(angleTurn b : ℚ)| ≤ 200 := by
        rw [abs_le] at hbound ⊢
        norm_num [piGuess] at hl hh
        constructor <;> linarith
      exact_mod_cast hkb
    let u : ℝ := a - (angleTurn b : ℝ) * (2 * Real.pi)
    let v : ℝ := reducedAngle b
    have hk' : |(angleTurn b : ℝ)| ≤ 200 := by exact_mod_cast hk
    have hphase : |(angleTurn b : ℝ) * (2 * (Real.pi - (piGuess : ℝ)))| ≤ 1 / 250000 := by
      rw [abs_mul, abs_mul, abs_two]
      have hh := mul_le_mul hk' (mul_le_mul_of_nonneg_left pi_error (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity) (by norm_num)
      linarith
    have huv : u - v = a - (b : ℝ) - (angleTurn b : ℝ) * (2 * (Real.pi - (piGuess : ℝ))) := by
      dsimp [u, v, reducedAngle]
      push_cast
      ring
    have hcos : Real.cos u = Real.cos a := Real.cos_sub_int_mul_two_pi _ _
    have htrig := (trig_enclosure _ hb).1
    have hround := roundDown_error (cosPoly (reducedAngle b))
    rw [← hcos]
    have hu : |u - v| ≤ 31 / 100000 + 1 / 250000 := by
      rw [huv]
      exact (abs_sub _ _).trans (add_le_add h hphase)
    calc
      _ ≤ |Real.cos u - Real.cos v| + |Real.cos v - (cosPoly (reducedAngle b) : ℝ)| +
          |(cosPoly (reducedAngle b) : ℝ) - (cosApprox b : ℝ)| :=
        (abs_sub_le _ (Real.cos v) _).trans (by
          rw [add_assoc]
          exact add_le_add le_rfl (abs_sub_le _ _ _))
      _ ≤ _ := by
        have h₁ := (Real.abs_cos_sub_cos_le u v).trans hu
        have h₂ : |(cosPoly (reducedAngle b) : ℝ) - (cosApprox b : ℝ)| ≤ 1 / 1000000 := by
          rw [abs_sub_comm]
          exact hround
        linarith

  let logIndex : Fin 64 → ℚ := ![
    0.00000000, 0.69314718, 1.09861229, 1.38629436, 1.60943791, 1.79175947, 1.94591015, 2.07944154,
    2.19722458, 2.30258509, 2.39789527, 2.48490665, 2.56494936, 2.63905733, 2.70805020, 2.77258872,
    2.83321334, 2.89037176, 2.94443898, 2.99573227, 3.04452244, 3.09104245, 3.13549422, 3.17805383,
    3.21887582, 3.25809654, 3.29583687, 3.33220451, 3.36729583, 3.40119738, 3.43398720, 3.46573590,
    3.49650756, 3.52636052, 3.55534806, 3.58351894, 3.61091791, 3.63758616, 3.66356165, 3.68887945,
    3.71357207, 3.73766962, 3.76120012, 3.78418963, 3.80666249, 3.82864140, 3.85014760, 3.87120101,
    3.89182030, 3.91202301, 3.93182563, 3.95124372, 3.97029191, 3.98898405, 4.00733319, 4.02535169,
    4.04305127, 4.06044301, 4.07753744, 4.09434456, 4.11087386, 4.12713439, 4.14313473, 4.15888308
  ]

  let invRoot : Fin 64 → ℚ := ![
    1.000000, 0.707106, 0.577350, 0.500000, 0.447213, 0.408248, 0.377964, 0.353553,
    0.333333, 0.316227, 0.301511, 0.288675, 0.277350, 0.267261, 0.258198, 0.250000,
    0.242535, 0.235702, 0.229415, 0.223606, 0.218217, 0.213200, 0.208514, 0.204124,
    0.200000, 0.196116, 0.192450, 0.188982, 0.185695, 0.182574, 0.179605, 0.176776,
    0.174077, 0.171498, 0.169030, 0.166666, 0.164398, 0.162221, 0.160128, 0.158113,
    0.156173, 0.154303, 0.152498, 0.150755, 0.149071, 0.147441, 0.145864, 0.144337,
    0.142857, 0.141421, 0.140028, 0.138675, 0.137360, 0.136082, 0.134839, 0.133630,
    0.132453, 0.131306, 0.130188, 0.129099, 0.128036, 0.127000, 0.125988, 0.125000
  ]

  have log_index_enclosure (j : Fin 64) :
      |Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)| ≤ 1 / 1000000 := by
    by_cases h0 : j = 0
    · subst j
      norm_num [logIndex]
    have hc : ∀ j : Fin 64, j ≠ 0 →
        0 ≤ logIndex j - 1 / 1000000 ∧ logIndex j + 1 / 1000000 ≤ 8 ∧
        expUpper (logIndex j - 1 / 1000000) ≤ (j.val : ℚ) + 1 ∧
        (j.val : ℚ) + 1 ≤ expLower (logIndex j + 1 / 1000000) := by decide +kernel
    obtain ⟨ha, hb, hl, hr⟩ := hc j h0
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      log_enclosure _ (by positivity) _ _ (by norm_num) ha hb
        (by exact_mod_cast hl) (by exact_mod_cast hr)

  have inv_root_enclosure (j : Fin 64) :
      (invRoot j : ℝ) ≤ (Real.sqrt ((j.val : ℝ) + 1))⁻¹ ∧
      (Real.sqrt ((j.val : ℝ) + 1))⁻¹ ≤ (invRoot j : ℝ) + 1 / 1000000 ∧
        0 ≤ (invRoot j : ℝ) ∧ (invRoot j : ℝ) ≤ 1 := by
    have hc : ∀ j : Fin 64, 0 ≤ invRoot j ∧ invRoot j ≤ 1 ∧
        invRoot j ^ 2 * ((j.val : ℚ) + 1) ≤ 1 ∧
        1 ≤ (invRoot j + 1 / 1000000) ^ 2 * ((j.val : ℚ) + 1) := by decide +kernel
    obtain ⟨h₀, h₁, hlo, hhi⟩ := hc j
    let n : ℝ := (j.val : ℝ) + 1
    let r := (Real.sqrt n)⁻¹
    have hn : 0 < n := by dsimp [n]; positivity
    have hr₀ : 0 ≤ r := by positivity
    have hr : r ^ 2 * n = 1 := by
      dsimp [r]
      rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
    have h₀' : (0 : ℝ) ≤ (invRoot j : ℝ) := by exact_mod_cast h₀
    have h₁' : (invRoot j : ℝ) ≤ 1 := by exact_mod_cast h₁
    have hlo' : (invRoot j : ℝ) ^ 2 * n ≤ 1 := by dsimp [n]; exact_mod_cast hlo
    have hhi' : 1 ≤ ((invRoot j : ℝ) + 1 / 1000000) ^ 2 * n := by
      dsimp [n]
      have hh : (1 : ℝ) ≤
          ((↑((invRoot j + 1 / 1000000 : ℚ)) : ℝ) ^ 2 * ↑((j.val : ℚ) + 1)) := by exact_mod_cast hhi
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hh
    refine ⟨(pow_le_pow_iff_left₀ h₀' hr₀ (by decide : (2 : ℕ) ≠ 0)).mp ?_,
      (pow_le_pow_iff_left₀ hr₀ (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp ?_,
      h₀', h₁'⟩
    · exact (mul_le_mul_iff_left₀ hn).mp (hr ▸ hlo')
    · exact (mul_le_mul_iff_left₀ hn).mp (hr ▸ hhi')



  have dirichlet_sum64_re (σ t θ : ℝ) :
      let s := (σ : ℂ) + (t : ℂ) * I
      (Complex.exp ((θ : ℂ) * I) * ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)).re =
        ∑ j : Fin 64, ((j.val : ℝ) + 1) ^ (-σ) *
          Real.cos (θ - t * Real.log ((j.val : ℝ) + 1)) := by
    let s := (σ : ℂ) + (t : ℂ) * I
    change (Complex.exp ((θ : ℂ) * I) * ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)).re =
      ∑ j : Fin 64, ((j.val : ℝ) + 1) ^ (-σ) *
        Real.cos (θ - t * Real.log ((j.val : ℝ) + 1))
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ) *
      Real.cos (θ - t * Real.log ((n : ℝ) + 1))), Finset.mul_sum]
    change Complex.reCLM (∑ n ∈ Finset.range 64, Complex.exp ((θ : ℂ) * I) *
      (((n : ℂ) + 1) ^ (-s))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have he : Complex.log (x : ℂ) * (-s) =
        ((Real.log x * (-σ) : ℝ) : ℂ) + ((-t * Real.log x : ℝ) : ℂ) * I := by
      rw [← Complex.ofReal_log hx.le]
      dsimp [s]
      push_cast
      ring
    have hphase : Complex.exp ((θ : ℂ) * I) * Complex.exp (((-t * Real.log x : ℝ) : ℂ) * I) =
        Complex.exp (((θ - t * Real.log x : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hcast : (x : ℂ) = (n : ℂ) + 1 := by simp [x]
    rw [← hcast]
    change (Complex.exp ((θ : ℂ) * I) * (x : ℂ) ^ (-s)).re =
      x ^ (-σ) * Real.cos (θ - t * Real.log x)
    rw [Complex.cpow_def_of_ne_zero hxC, he, Complex.exp_add, ← Complex.ofReal_exp, mul_left_comm,
      hphase, ← Real.rpow_def_of_pos hx]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]

  let horizontalCoef (j : Fin 64) : ℚ := cosApprox (-(200 * logIndex j)) - 1 / 2500

  have horizontal_coef_le (j : Fin 64) :
      (horizontalCoef j : ℝ) ≤ Real.cos (0 - 200 * Real.log ((j.val : ℝ) + 1)) := by
    have hc : ∀ j : Fin 64, |-(200 * logIndex j)| ≤ 1200 := by decide +kernel
    have hl := log_index_enclosure j
    have herr : |(0 : ℝ) - 200 * Real.log ((j.val : ℝ) + 1) - ((-(200 * logIndex j) : ℚ) : ℝ)| ≤
        31 / 100000 := by
      push_cast
      rw [show (0 : ℝ) - 200 * Real.log ((j.val : ℝ) + 1) - -(200 * (logIndex j : ℝ)) =
        -200 * (Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)) by ring, abs_mul]
      norm_num
      linarith
    have h := (abs_le.mp (cos_approx_error _ _ herr (hc j))).1
    simp only [horizontalCoef, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linarith

  let horizontalTerm (upper : Bool) (j : Fin 64) : ℚ :=
    let n : ℚ := j.val + 1
    let c := horizontalCoef j
    if 0 ≤ c then c * (if upper then n⁻¹ ^ 2 else n⁻¹)
    else c * (if upper then n⁻¹ else invRoot j + 1 / 1000000)

  have horizontal_term_le (σ : ℝ) (j : Fin 64) (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 2) :
      (horizontalTerm (decide (1 ≤ σ)) j : ℝ) ≤ ((j.val : ℝ) + 1) ^ (-σ) *
        Real.cos (0 - 200 * Real.log ((j.val : ℝ) + 1)) := by
    let n : ℝ := (j.val : ℝ) + 1
    let r := n ^ (-σ)
    have hn : 1 ≤ n := by
      dsimp [n]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hr : 0 ≤ r := Real.rpow_nonneg (by linarith) _
    have hcoef := horizontal_coef_le j
    change _ ≤ r * _
    have hmul : (horizontalCoef j : ℝ) * r ≤
        r * Real.cos (0 - 200 * Real.log ((j.val : ℝ) + 1)) := by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_right hcoef hr
    refine le_trans ?_ hmul
    have hinv : n ^ (-1 : ℝ) = n⁻¹ := by
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_one]
    have hinv₂ : n ^ (-2 : ℝ) = n⁻¹ ^ (2 : ℕ) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two, inv_pow]
    have hinvHalf : n ^ (-(1 / 2) : ℝ) = (Real.sqrt n)⁻¹ := by
      rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    by_cases hs : 1 ≤ σ <;> by_cases hc : 0 ≤ horizontalCoef j
    · have hh : n⁻¹ ^ (2 : ℕ) ≤ r := by
        rw [← hinv₂]
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      simpa [horizontalTerm, hs, hc, n] using
        mul_le_mul_of_nonneg_left hh (by exact_mod_cast hc : 0 ≤ (horizontalCoef j : ℝ))
    · have hh : r ≤ n⁻¹ := by
        rw [← hinv]
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      simpa [horizontalTerm, hs, hc, n] using
        mul_le_mul_of_nonpos_left hh (by exact_mod_cast (le_of_not_ge hc) :
          (horizontalCoef j : ℝ) ≤ 0)
    · have hh : n⁻¹ ≤ r := by
        rw [← hinv]
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      simpa [horizontalTerm, hs, hc, n] using
        mul_le_mul_of_nonneg_left hh (by exact_mod_cast hc : 0 ≤ (horizontalCoef j : ℝ))
    · have hh : r ≤ (invRoot j : ℝ) + 1 / 1000000 := by
        refine le_trans ?_ (inv_root_enclosure j).2.1
        rw [← hinvHalf]
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      simpa [horizontalTerm, hs, hc, n] using
        mul_le_mul_of_nonpos_left hh (by exact_mod_cast (le_of_not_ge hc) :
          (horizontalCoef j : ℝ) ≤ 0)

  have hc : ∀ b : Bool, (1 / 2 : ℚ) < ∑ j : Fin 64, horizontalTerm b j := by decide +kernel
  have hc' : (1 / 2 : ℝ) < ∑ j : Fin 64,
      (horizontalTerm (decide (1 ≤ σ)) j : ℝ) := by
    have h := hc (decide (1 ≤ σ))
    rw [← Rat.cast_sum]
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => horizontal_term_le σ j ha hb)
  have h := dirichlet_sum64_re σ 200 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_ofNat] at h
  rw [h]
  exact hc'.trans_le hs



end LeanLab.HelfgottMajor.Backlund755


namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics
private theorem norm_EM2_shift_int_le {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -1 < s.re) :
    ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
      (u : ℂ) ^ (-s - 2)‖ ≤ c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
  have hB : ∀ x : ℝ, |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 / 6 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    rw [abs_le]; constructor <;> nlinarith
  have domBound {x : ℝ} (hu : x ∈ Ioi c) :
      |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| * ‖(x : ℂ) ^ (-s - 2)‖
        ≤ 1 / 6 * x ^ (-s.re - 2) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (hB x) (Real.rpow_nonneg (by linarith) _)
  have domIntegral : Integrable (fun x : ℝ => 1 / 6 * x ^ (-s.re - 2))
      (volume.restrict (Set.Ioi c)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul _
  have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
    have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
      measurable_fract.comp (measurable_id.sub_const α)
    exact ((hf.pow_const 2).sub hf).add_const _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) hc
  have hval : ∫ x in Ioi c, 1 / 6 * x ^ (-s.re - 2) = c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
    rw [integral_const_mul, hI]
    have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]
    have hp : s.re + 1 ≠ 0 := by linarith
    have hp' : -s.re - 1 ≠ 0 := by intro h; apply hp; linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ domIntegral ?_
  · refine domIntegral.mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact domBound hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact domBound hx


/-- One unit interval of the two term Euler Maclaurin formula, Titchmarsh Section 2.1: with
`Q(y) = y^(1-s)/(s-1) + y^(-s)/2 + s y^(-s-1)/12` and `P(u) = (u-x)² - (u-x) + 1/6`,
`x^(-s) = Q(x) - Q(x+1) - s(s+1)/2 ∫_x^{x+1} P(u) u^(-s-2) du`, by the fundamental theorem of
calculus for `H(u) = Q(u) + (u-x-1) u^(-s) + s((u-x)² - (u-x))/2 · u^(-s-1)`, whose derivative is
`-s(s+1)/2 · P(u) u^(-s-2)`. -/
private lemma em2_unit {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm : -s - 1 ≠ 0)
    (hs2 : -s - 2 ≠ 0) :
    (x : ℂ) ^ (-s) = ((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 + s * (x : ℂ) ^ (-s - 1) / 12) -
      (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in x..x + 1,
        (((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : (1 - s) ≠ 0 := by intro h; apply hs1'; linear_combination -h
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  set H : ℝ → ℂ := fun y => ((y : ℂ) ^ (1 - s) / (s - 1) + (y : ℂ) ^ (-s) / 2 +
      s * (y : ℂ) ^ (-s - 1) / 12) + ((y : ℂ) - ((x : ℂ) + 1)) * (y : ℂ) ^ (-s) +
      s * (((y : ℂ) - x) ^ 2 - ((y : ℂ) - x)) / 2 * (y : ℂ) ^ (-s - 1) with hH
  have hle : x ≤ x + 1 := by linarith
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt H
      (-s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2))) u := by
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
    have p1 := hasDerivAt_ofReal_cpow_const hu0 h1s
    have p2 := hasDerivAt_ofReal_cpow_const hu0 hns
    have p3 := hasDerivAt_ofReal_cpow_const hu0 hsm
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have := ((((p1.div_const (s - 1)).add (p2.div_const 2)).add
      ((p3.const_mul s).div_const 12)).add ((lin.sub_const ((x : ℂ) + 1)).mul p2)).add
      (((((lin.sub_const (x : ℂ)).pow 2).sub (lin.sub_const (x : ℂ))).const_mul s).div_const 2
        |>.mul p3)
    convert this using 1
    have e1 : (u : ℂ) ^ (1 - s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [show (1 - s - 1) = -s - 2 + 2 by ring, cpow_add _ _ hu0', cpow_two]
    have e2 : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [← cpow_two, ← cpow_add _ _ hu0']
      congr 1
      ring
    have e3 : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) := by
      rw [show (-s - 1) = -s - 2 + 1 by ring, cpow_add _ _ hu0', cpow_one]
    have e4 : (u : ℂ) ^ (-s - 1 - 1) = (u : ℂ) ^ (-s - 2) := by
      rw [show (-s - 1 - 1) = -s - 2 by ring]
    simp only [Pi.sub_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_ofNat, mul_one]
    rw [e1, e4, e3, e2]
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ =>
      -s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2)))
      volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (hasDerivAt_ofReal_cpow_const hu0 hs2).continuousAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hF
  simp only [hH] at hF
  push_cast at hF ⊢
  linear_combination -hF

/-- PROVED burst 20261129 S1 EM2-split-p3, planned as LEAF MEDIUM: the two term Euler Maclaurin
identity for `ζ(s, α)` in the half plane of absolute convergence `Re s > 1`, `0 < α ≤ 1`:
`ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12
- s(s+1)/2 ∫_{N+α}^∞ B₂({u-α}) u^(-s-2) du`. Edwards, Riemann's Zeta Function, Chapter 6,
and Titchmarsh Section 2.1 display 2.1.5 shifted by `α`: `em2_unit` on each `[n+α, n+α+1]`,
`n ≥ N`, where `B₂({u-α}) = P(u)` on the closed interval, summed by induction, then `k → ∞`
against `hasSum_hurwitzZeta_of_one_lt_re`, using `(N+k+α)^r → 0` for `Re r < 0`. -/
private theorem hurwitzZeta_EM2_eq_of_one_lt_re {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 1 < s.re) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hsm : -s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : -s - 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set c : ℝ := (N : ℝ) + α with hcdef
  have hc : 0 < c := by positivity
  set y : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ) + α with hydef
  have hypos : ∀ k, 0 < y k := fun k => by simp only [hydef]; positivity
  have hy0 : y 0 = c := by simp [hydef, hcdef]
  have hysucc : ∀ k, y (k + 1) = y k + 1 := by
    intro k; simp only [hydef]; push_cast; ring
  set Qf : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
    s * (x : ℂ) ^ (-s - 1) / 12 with hQdef
  set Bf : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
    (u : ℂ) ^ (-s - 2) with hBfdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous fun u : ℝ =>
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBfi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable Bf volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) hu.1
    apply ContinuousAt.continuousWithinAt
    exact hBc.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0.ne' hs2).continuousAt
  have hcongr : ∀ k, (∫ u in y k..y k + 1,
      (((u : ℂ) - (y k : ℂ)) ^ 2 - ((u : ℂ) - (y k : ℂ)) + 1 / 6) * (u : ℂ) ^ (-s - 2)) =
      ∫ u in y k..y k + 1, Bf u := by
    intro k
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    have hfr : Int.fract (u - α) = if u < y k + 1 then u - y k else 0 := by
      have e : u - α = (u - y k) + ((k + N : ℕ) : ℝ) := by simp only [hydef]; ring
      split_ifs with h
      · rw [e, Int.fract_add_natCast, Int.fract_eq_self]
        constructor <;> linarith [hu.1]
      · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
        have e2 : u - α = ((k + N + 1 : ℕ) : ℝ) := by
          rw [hu1]; simp only [hydef]; push_cast; ring
        rw [e2, Int.fract_natCast]
    simp only [hBfdef]
    rw [hfr]
    split_ifs with h
    · push_cast; ring
    · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
      rw [hu1]; push_cast; ring
  have stepB : ∀ k : ℕ, ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s) =
      Qf c - Qf (y k) - s * (s + 1) / 2 * ∫ u in c..y k, Bf u := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hysucc]
      have hu := em2_unit (hypos k) hs0 hs1 hsm hs2
      rw [hcongr k] at hu
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hBfi c (y k) hc (hypos k)) (hBfi (y k) (y k + 1) (hypos k) (by linarith [hypos k]))]
      simp only [hQdef] at hu ⊢
      linear_combination hu
  -- the limit `k → ∞`
  have hy : Tendsto y atTop atTop := by
    have h0 : Tendsto (fun k : ℕ => (k : ℝ) + ((N : ℝ) + α)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h0.congr' (Eventually.of_forall fun k => ?_)
    simp only [hydef]; push_cast; ring
  have hcpow0 : ∀ r : ℂ, r.re < 0 → Tendsto (fun k => ((y k : ℝ) : ℂ) ^ r) atTop (𝓝 0) := by
    intro r hr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (tendsto_rpow_neg_atTop (y := -r.re) (by linarith)).comp hy
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, neg_neg]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hypos k)]
  have hQ0 : Tendsto (fun k => Qf (y k)) atTop (𝓝 0) := by
    have h1 := (hcpow0 (1 - s) (by simp; linarith)).div_const (s - 1)
    have h2 := (hcpow0 (-s) (by simp; linarith)).div_const 2
    have h3 := ((hcpow0 (-s - 1) (by simp; linarith)).const_mul s).div_const 12
    have := (h1.add h2).add h3
    simp only [zero_div, mul_zero, add_zero] at this
    exact this
  have hBint : IntegrableOn Bf (Ioi c) := by
    have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
      have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
        measurable_fract.comp (measurable_id.sub_const α)
      exact ((hf.pow_const 2).sub hf).add_const _
    refine (integrableOn_Ioi_rpow_of_lt (show -s.re - 2 < -1 by linarith) hc).mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      have h0 := Int.fract_nonneg (x - α)
      have h1 := Int.fract_lt_one (x - α)
      have hB1 : |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      simp only [hBfdef]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, re_ofNat]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hB1
  have hIoi := intervalIntegral_tendsto_integral_Ioi c hBint hy
  have hlim2 : Tendsto (fun k => ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (Qf c - 0 - s * (s + 1) / 2 * ∫ u in Ioi c, Bf u)) := by
    refine ((tendsto_const_nhds.sub hQ0).sub (hIoi.const_mul _)).congr'
      (Eventually.of_forall fun k => ?_)
    exact (stepB k).symm
  have hz := hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hz' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (hurwitzZeta (α : UnitAddCircle) s) := by
    convert hz using 1
    funext n
    rw [cpow_neg, one_div]
  have hz'' := (hasSum_nat_add_iff' N).mpr hz'
  have hz3 : HasSum (fun m => ((y m : ℝ) : ℂ) ^ (-s))
      (hurwitzZeta (α : UnitAddCircle) s - ∑ i ∈ Finset.range N, ((i : ℂ) + (α : ℂ)) ^ (-s)) := by
    convert hz'' using 1
    funext m
    simp only [hydef]
    push_cast
    ring_nf
  have hval := tendsto_nhds_unique hz3.tendsto_sum_nat hlim2
  simp only [hQdef, hcdef] at hval
  push_cast at hval ⊢
  linear_combination hval

/-- PROVED burst 20261129 S1 EM2-split-p3, planned as LEAF MEDIUM: for `c > 0` the remainder
integral `s ↦ ∫_c^∞ B₂({u-α}) u^(-s-2) du` is analytic on `Re s > -1`. Titchmarsh Section 2.1,
after display 2.1.5: the integral converges absolutely and locally uniformly there since
`|B₂| ≤ 1/6`. In Lean the integral is the Mellin transform at `-s-1` of the bounded weight
`1_{u>c} B₂({u-α})`, which vanishes near `0`, so `mellin_differentiableAt_of_isBigO_rpow` gives
differentiability and `DifferentiableOn.analyticOnNhd` analyticity on the open half plane. -/
private theorem EM2_shift_int_analyticOnNhd {α c : ℝ} (hc : 0 < c) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
      {s : ℂ | -1 < s.re} := by
  set B : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ)
    with hBdef
  set g : ℝ → ℂ := (Ioi c).indicator B with hgdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous B :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBb : ∀ x, ‖B x‖ ≤ 1 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> nlinarith
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    simp only [hgdef, indicator]
    split_ifs
    · exact hBb x
    · simp
  have key : ∀ s : ℂ, (∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      mellin g (-s - 1) := by
    intro s
    calc (∫ u in Ioi c,
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
        = ∫ t in Ioi 0 ∩ Ioi c, (t : ℂ) ^ (-s - 1 - 1) • B t := by
          rw [Ioi_inter_Ioi, sup_eq_right.mpr hc.le]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [smul_eq_mul, hBdef]
          rw [show -s - 1 - 1 = -s - 2 by ring]
          ring
      _ = ∫ t in Ioi 0, (Ioi c).indicator (fun t => (t : ℂ) ^ (-s - 1 - 1) • B t) t :=
          (setIntegral_indicator measurableSet_Ioi).symm
      _ = mellin g (-s - 1) := by
          unfold mellin
          congr 1
          ext t
          simp only [hgdef, indicator]
          split_ifs <;> simp
  have hfun : (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      fun s => mellin g (-s - 1) := funext key
  rw [hfun]
  have hfc : LocallyIntegrableOn g (Ioi 0) :=
    ((hBc.locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hf_top : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hgb x
  have hd : DifferentiableOn ℂ (fun s => mellin g (-s - 1)) {s : ℂ | -1 < s.re} := by
    intro z hz
    have hz' : -1 < z.re := hz
    have hf_bot : g =O[𝓝[>] 0] (· ^ (-((-z - 1).re - 1))) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      have hn : t ∉ Ioi c := by rw [mem_Ioi, not_lt]; exact ht.2.le
      simp only [hgdef]
      exact (Set.indicator_of_notMem hn _).symm
    have hm : DifferentiableAt ℂ (mellin g) (-z - 1) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top
        (by simp only [sub_re, neg_re, one_re]; linarith) hf_bot (by linarith)
    exact (hm.comp z ((differentiableAt_id.neg).sub_const 1)).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

/-- The set `{Re s > 0} \ {1}` is covered by four convex open pieces, upper and lower quadrant
strips, the half plane `Re s > 1` and the strip `0 < Re s < 1`, and their union is
preconnected through the points `2 + i`, `2 - i` and `1/2 + i`. -/
private lemma isPreconnected_EM2_pieces :
    IsPreconnected ((({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0})) ∪ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1})) := by
  have hHp : IsPreconnected ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hR : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hHm : IsPreconnected ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hS : IsPreconnected ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have m1 : (2 + I : ℂ) ∈ {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} := by
    constructor <;> simp
  have m2 : (2 + I : ℂ) ∈ {z : ℂ | 1 < z.re} := by
    show (1 : ℝ) < (2 + I).re
    norm_num
  have U1 := IsPreconnected.union (2 + I) m1 m2 hHp hR
  have m3 : (2 - I : ℂ) ∈ {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re} := by
    right
    show (1 : ℝ) < (2 - I).re
    norm_num
  have m4 : (2 - I : ℂ) ∈ {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0} := by
    constructor <;> simp
  have U2 := IsPreconnected.union (2 - I) m3 m4 U1 hHm
  have m5 : ((1 / 2 : ℂ) + I) ∈ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0}) := by
    left; left
    constructor
    · show (0 : ℝ) < ((1 / 2 : ℂ) + I).re
      norm_num
    · show (0 : ℝ) < ((1 / 2 : ℂ) + I).im
      norm_num
  have m6 : ((1 / 2 : ℂ) + I) ∈ {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1} := by
    constructor
    · show (0 : ℝ) < ((1 / 2 : ℂ) + I).re
      norm_num
    · show ((1 / 2 : ℂ) + I).re < 1
      norm_num
  exact IsPreconnected.union ((1 / 2 : ℂ) + I) m5 m6 U2 hS

/-- Assembly, burst 20261129 S1 EM2-split-p3: the statement of `LEAF_hurwitzZeta_EM2_eq`
character for character. Both sides are analytic on `{Re s > 0} \ {1}`, the left by
`differentiableAt_hurwitzZeta`, the right by `EM2_shift_int_analyticOnNhd` at `c = N + α`,
they agree near `s = 2` by `hurwitzZeta_EM2_eq_of_one_lt_re`, and the identity theorem
carries the equality over the preconnected set `isPreconnected_EM2_pieces`. -/
private theorem LEAF_hurwitzZeta_EM2_eq_of {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  set U : Set ℂ := (({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪
      ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0})) ∪ ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1})
    with hUdef
  set V : Set ℂ := {z : ℂ | 0 < z.re} ∩ {1}ᶜ with hVdef
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    isOpen_compl_singleton
  have hUV : U ⊆ V := by
    intro z hz
    rcases hz with ((⟨h0, him⟩ | h1') | ⟨h0, him⟩) | ⟨h0, hre⟩
    · refine ⟨h0, ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at him
      simp at him
    · have h1'' : (1 : ℝ) < z.re := h1'
      refine ⟨(lt_trans zero_lt_one h1'' : (0 : ℝ) < z.re), ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at h1''
      simp at h1''
    · refine ⟨h0, ?_⟩
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at him
      simp at him
    · refine ⟨h0, ?_⟩
      have hre' : z.re < 1 := hre
      intro h
      rw [mem_singleton_iff] at h
      rw [h] at hre'
      simp at hre'
  have hsU : s ∈ U := by
    rcases lt_trichotomy 0 s.im with him | him | him
    · exact Or.inl (Or.inl (Or.inl ⟨hs, him⟩))
    · rcases lt_trichotomy 1 s.re with hre | hre | hre
      · exact Or.inl (Or.inl (Or.inr hre))
      · exfalso
        apply h1
        apply Complex.ext
        · simp [hre]
        · simp [him]
      · exact Or.inr ⟨hs, hre⟩
    · exact Or.inl (Or.inr ⟨hs, him⟩)
  have h2U : (2 : ℂ) ∈ U := by
    refine Or.inl (Or.inl (Or.inr ?_))
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have hc : (0 : ℝ) < (N : ℝ) + α := by positivity
  have hb : ∀ m : ℕ, ((m : ℂ) + (α : ℂ)) ≠ 0 := by
    intro m h
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, ofReal_re, zero_re] at this
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hInt := EM2_shift_int_analyticOnNhd (α := α) hc
  -- the left side is analytic on `U`
  have hF : AnalyticOnNhd ℂ (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) U := by
    intro z hz
    have hd : DifferentiableOn ℂ (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) ({1}ᶜ) :=
      fun w hw => (differentiableAt_hurwitzZeta _ hw).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (hUV hz).2)
  -- the right side is differentiable on `V`, hence analytic on `U`
  have hG : AnalyticOnNhd ℂ (fun z : ℂ =>
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
        z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12) -
      z * (z + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 2)) U := by
    have hd : DifferentiableOn ℂ (fun z : ℂ =>
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
          ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
          z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12) -
        z * (z + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
            (u : ℂ) ^ (-z - 2)) V := by
      intro z hz
      have hz0 : 0 < z.re := hz.1
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
      have hI : DifferentiableAt ℂ (fun s : ℂ => ∫ u in Ioi ((N : ℝ) + α),
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
            (u : ℂ) ^ (-s - 2)) z :=
        (hInt z (show -1 < z.re by linarith)).differentiableAt
      have hneg : DifferentiableAt ℂ (fun s : ℂ => -s) z := differentiableAt_id.neg
      have hsum : DifferentiableAt ℂ
          (fun s : ℂ => ∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) z :=
        DifferentiableAt.fun_sum (fun n _ => hneg.const_cpow (Or.inl (hb n)))
      have h1s : DifferentiableAt ℂ (fun s : ℂ => ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1)) z :=
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id |>.const_cpow
          (Or.inl (hb N))).div (differentiableAt_id.sub_const 1) hz1
      have h2s : DifferentiableAt ℂ (fun s : ℂ => ((N : ℂ) + (α : ℂ)) ^ (-s) / 2) z :=
        (hneg.const_cpow (Or.inl (hb N))).div_const 2
      have h3s : DifferentiableAt ℂ (fun s : ℂ => s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) z :=
        (differentiableAt_id.mul ((hneg.sub_const 1).const_cpow (Or.inl (hb N)))).div_const 12
      have h4s : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1) / 2) z :=
        (differentiableAt_id.mul (differentiableAt_id.add_const 1)).div_const 2
      exact ((((hsum.add h1s).add h2s).add h3s).sub (h4s.mul hI)).differentiableWithinAt
    intro z hz
    exact hd.analyticAt (hVo.mem_nhds (hUV hz))
  have hev : (fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z) =ᶠ[𝓝 (2 : ℂ)] (fun z : ℂ =>
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-z)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - z) / (z - 1) + ((N : ℂ) + (α : ℂ)) ^ (-z) / 2 +
        z * ((N : ℂ) + (α : ℂ)) ^ (-z - 1) / 12) -
      z * (z + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 2)) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)
    filter_upwards [hmem] with z hz
    exact hurwitzZeta_EM2_eq_of_one_lt_re hα0 hα1 hz N
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG isPreconnected_EM2_pieces h2U
    hev hsU


/-- The statement of `LEAF_hurwitzZeta_EM2_bound` with no open leaf below it: the proof of
`LEAF_hurwitzZeta_EM2_bound_of` with the identity `LEAF_hurwitzZeta_EM2_eq_of` in place of the
leaf `LEAF_hurwitzZeta_EM2_eq`, and the bound `norm_EM2_shift_int_le`. -/
private theorem hurwitzZeta_EM2_bound_proved {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    ‖hurwitzZeta (α : UnitAddCircle) s -
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ * ((N : ℝ) + α) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  rw [LEAF_hurwitzZeta_EM2_eq_of hα0 hα1 hs h1 N, sub_sub_cancel_left, norm_neg, norm_mul,
    norm_div, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hc : (0 : ℝ) < (N : ℝ) + α := by positivity
  have hb := norm_EM2_shift_int_le (α := α) hc (s := s) (by linarith)
  have hnn : 0 ≤ ‖s‖ * ‖s + 1‖ / 2 := by positivity
  refine (mul_le_mul_of_nonneg_left hb hnn).trans (le_of_eq ?_)
  have hp : s.re + 1 ≠ 0 := by linarith
  field_simp
  ring

end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf


namespace LeanLab.HelfgottMajor.BookZeroS1127b
open Complex MeasureTheory

/-- The integrated Riemann Siegel theta of Helfgott gives the phase of Hardy Z. -/
private theorem hardyZ_eq_theta_mul_zeta (t : ℝ) :
    (hardyZ t : ℂ) = Complex.exp ((rsTheta t : ℂ) * I) *
      riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  let z (u : ℝ) := (1 / 4 : ℂ) + ((u / 2 : ℝ) : ℂ) * I
  let a (u : ℝ) := I / 2 * logDeriv Complex.Gamma (z u)
  let p (u : ℝ) := ∫ v in (0 : ℝ)..u, a v
  have hzd (u : ℝ) : HasDerivAt z (I / 2) u := by
    convert ((Complex.ofRealCLM.hasDerivAt (x := u)).div_const (2 : ℂ)).mul_const I |>.const_add
      (1 / 4 : ℂ) using 1 <;> simp [z]
    ring
  have hzRe (u : ℝ) : (z u).re = 1 / 4 := by simp [z]
  have hz_mem (u : ℝ) : z u ∈ {w : ℂ | 0 < w.re} := by
    change 0 < (z u).re
    rw [hzRe]
    norm_num
  have hG (u : ℝ) : Complex.Gamma (z u) ≠ 0 := by
    exact Complex.Gamma_ne_zero (BookZeroS1127c.path_ne u)
  have hGD : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    have hw' : 0 < w.re := hw
    apply (Complex.differentiableAt_Gamma w (fun n hn => ?_)).differentiableWithinAt
    rw [hn] at hw'
    simpa using hw'.not_ge (by simp : (-(n : ℂ)).re ≤ 0)
  have hGC : ContinuousOn (deriv Complex.Gamma) {w : ℂ | 0 < w.re} :=
    (hGD.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).deriv.continuousOn
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun u => (hzd u).continuousAt
  have ha : Continuous a := by
    simp only [a, logDeriv_apply]
    exact ((hGC.comp_continuous hzc hz_mem).div
      (hGD.continuousOn.comp_continuous hzc hz_mem) hG).const_mul _
  have hpd (u : ℝ) : HasDerivAt p (a u) u := (ha.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hgz (u : ℝ) : HasDerivAt (fun v => Complex.Gamma (z v))
      (a u * Complex.Gamma (z u)) u := by
    refine ((Complex.differentiableAt_Gamma (z u) (BookZeroS1127c.path_ne u)).hasDerivAt.comp u
      (hzd u)).congr_deriv ?_
    dsimp [a]
    rw [logDeriv_apply]
    field_simp [hG u]
  let F (u : ℝ) := Complex.exp (-p u) * Complex.Gamma (z u)
  have hFd (u : ℝ) : HasDerivAt F 0 u := by
    refine ((hpd u).neg.cexp.mul (hgz u)).congr_deriv ?_
    ring
  have hF : F t = F 0 := is_const_of_deriv_eq_zero
    (fun u => (hFd u).differentiableAt) (fun u => (hFd u).deriv) t 0
  have hΓ : Complex.Gamma (z t) = (Real.Gamma (1 / 4) : ℂ) * Complex.exp (p t) := by
    have hz0 : z 0 = ((1 / 4 : ℝ) : ℂ) := by simp [z]
    change Complex.exp (-p t) * Complex.Gamma (z t) = _ at hF
    have hF0 : F 0 = (Real.Gamma (1 / 4) : ℂ) := by
      have hp0 : p 0 = 0 := intervalIntegral.integral_same
      dsimp only [F]
      rw [hp0, neg_zero, Complex.exp_zero, one_mul, hz0, Complex.Gamma_ofReal]
    rw [hF0] at hF
    calc
      Complex.Gamma (z t) = (Complex.exp (p t) * Complex.exp (-p t)) * Complex.Gamma (z t) := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = _ := by rw [mul_assoc, hF, mul_comm]
  have hpim : (p t).im = ∫ u in (0 : ℝ)..t, (logDeriv Complex.Gamma (z u)).re / 2 := by
    change Complex.imCLM (∫ u in (0 : ℝ)..t, a u) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm (ha.intervalIntegrable 0 t)]
    apply intervalIntegral.integral_congr
    intro u _
    simp [a, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  let s := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs : s / 2 = z t := by dsimp [s, z]; push_cast; ring
  let A := p t - (Real.log Real.pi : ℂ) * z t
  have hAim : A.im = rsTheta t := by
    have hzim : (z t).im = t / 2 := by simp [z]
    simp only [A, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, hzim, hpim, rsTheta, z]
    ring
  have hg : Gammaℝ s = (Real.Gamma (1 / 4) : ℂ) * Complex.exp A := by
    rw [Gammaℝ_def, neg_div, hs, cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero),
      ← Complex.ofReal_log Real.pi_pos.le, hΓ]
    unfold A
    rw [sub_eq_add_neg, Complex.exp_add]
    ring_nf
  have hr : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hphase : Gammaℝ s / (‖Gammaℝ s‖ : ℝ) = Complex.exp ((rsTheta t : ℂ) * I) := by
    have hA : Complex.exp A =
        (Real.exp A.re : ℂ) * Complex.exp ((A.im : ℂ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp, hA,
      Complex.ofReal_mul, hAim]
    have hr' : (Real.Gamma (1 / 4) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have he' : (Real.exp A.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    field_simp
  have hsre : s.re = 1 / 2 := by simp [s]
  have hs0 : s ≠ 0 := by intro he; rw [he] at hsre; norm_num at hsre
  have hg0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hsre]; norm_num)
  have hc : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hg0]
  rw [ofReal_hardyZ]
  change completedRiemannZeta s / (‖Gammaℝ s‖ : ℝ) = _
  rw [hc, mul_div_assoc, hphase, mul_comm]

end LeanLab.HelfgottMajor.BookZeroS1127b


namespace LeanLab.HelfgottMajor
open Complex

/-- The two term Euler Maclaurin formula at cutoff 49 on the critical line.
The denominator in the remainder is 12 times three halves times the cube of seven. -/
private theorem zeta_critical_EM49_error (t : ℝ) (ht : 0 ≤ t) :
    let s := (1 / 2 : ℂ) + (t : ℂ) * I
    ‖riemannZeta s -
      ((∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)) +
        (49 : ℂ) ^ (1 - s) / (s - 1) + (49 : ℂ) ^ (-s) / 2 +
        s * (49 : ℂ) ^ (-s - 1) / 12)‖ ≤ (t + 1 / 2) * (t + 3 / 2) / 6174 := by
  let s := (1 / 2 : ℂ) + (t : ℂ) * I
  change ‖riemannZeta s - _‖ ≤ _
  have hre : s.re = 1 / 2 := by simp [s]
  have him : s.im = t := by simp [s]
  have hs : 0 < s.re := by rw [hre]; norm_num
  have h1 : s ≠ 1 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hEM := Feed1127LowZeroEMHalf.hurwitzZeta_EM2_bound_proved
    (α := 1) (s := s) (by norm_num) (by norm_num) hs h1 48
  have hcircle : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
  have hC : ((48 : ℕ) : ℂ) + ((1 : ℝ) : ℂ) = 49 := by norm_num
  have hR : ((48 : ℕ) : ℝ) + 1 = 49 := by norm_num
  rw [hcircle, HurwitzZeta.hurwitzZeta_zero, hC, hR, hre, Complex.ofReal_one] at hEM
  refine hEM.trans ?_
  have hx : ‖s‖ ≤ t + 1 / 2 := by
    calc
      ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = t + 1 / 2 := by rw [hre, him, abs_of_nonneg ht]; norm_num; ring
  have hy : ‖s + 1‖ ≤ t + 3 / 2 := by
    calc
      ‖s + 1‖ ≤ |(s + 1).re| + |(s + 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = t + 3 / 2 := by
        rw [Complex.add_re, Complex.add_im, hre, him, Complex.one_re, Complex.one_im, add_zero,
          abs_of_nonneg ht]
        norm_num
        ring
  have hpow : (49 : ℝ) ^ (-(1 / 2) - 1 : ℝ) = (343 : ℝ)⁻¹ := by
    rw [show (-(1 / 2) - 1 : ℝ) = -(1 / 2 * 3) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 49),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 49), ← Real.sqrt_eq_rpow,
      show Real.sqrt 49 = 7 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], show (3 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rw [hpow]
  have hp : ‖s‖ * ‖s + 1‖ ≤ (t + 1 / 2) * (t + 3 / 2) :=
    mul_le_mul hx hy (norm_nonneg _) (by positivity)
  calc
    ‖s‖ * ‖s + 1‖ * (343 : ℝ)⁻¹ / (12 * (1 / 2 + 1)) =
        (‖s‖ * ‖s + 1‖) / 6174 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hp (by norm_num)

end LeanLab.HelfgottMajor


namespace LeanLab.HelfgottMajor.BookZeroS1127b
open Complex

/-- The real cosine and sine form of the cutoff 49 Hardy Z approximation. -/
private theorem hardyZ_EM49_trig_error (t : ℝ) (ht : 0 ≤ t) :
    let arg (x : ℝ) := rsTheta t - t * Real.log x
    |hardyZ t -
      ((∑ n ∈ Finset.range 48, (Real.sqrt ((n : ℝ) + 1))⁻¹ * Real.cos (arg ((n : ℝ) + 1))) +
        (- (7 / 2) / (1 / 4 + t ^ 2) + 1 / 14 + 1 / 8232) * Real.cos (arg 49) -
        (-7 * t / (1 / 4 + t ^ 2) + t / 4116) * Real.sin (arg 49))| ≤
      (t + 1 / 2) * (t + 3 / 2) / 6174 := by
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let spin := Complex.exp ((rsTheta t : ℂ) * I)
  let arg (x : ℝ) := rsTheta t - t * Real.log x
  let wave (x : ℝ) := Complex.exp ((arg x : ℂ) * I)
  have hrot (x : ℝ) (hx : 0 < x) :
      spin * (x : ℂ) ^ (-s) = ((Real.sqrt x)⁻¹ : ℝ) * wave x := by
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hsplit : (Complex.log (x : ℂ)) * (-s) =
        ((Real.log x * (-(1 / 2)) : ℝ) : ℂ) + ((-t * Real.log x : ℝ) : ℂ) * I := by
      rw [← Complex.ofReal_log hx.le]
      dsimp [s]
      push_cast
      ring
    have hmag : Real.exp (Real.log x * (-(1 / 2))) = (Real.sqrt x)⁻¹ := by
      rw [← Real.rpow_def_of_pos hx, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    rw [Complex.cpow_def_of_ne_zero hxc, hsplit, Complex.exp_add, ← Complex.ofReal_exp, hmag]
    dsimp [spin, wave, arg]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h49 : (49 : ℂ) ≠ 0 := by norm_num
  have hpow1 : (49 : ℂ) ^ (1 - s) = 49 * (49 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h49, Complex.cpow_one]
  have hpowm1 : (49 : ℂ) ^ (-s - 1) = (49 : ℂ) ^ (-s) / 49 := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h49, Complex.cpow_neg (49 : ℂ) (1 : ℂ),
      Complex.cpow_one, div_eq_mul_inv]
  let main := (∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)) +
        (49 : ℂ) ^ (1 - s) / (s - 1) + (49 : ℂ) ^ (-s) / 2 + s * (49 : ℂ) ^ (-s - 1) / 12
  have hsum : spin * (∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)) =
      ∑ n ∈ Finset.range 48, ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) * wave ((n : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simpa using hrot ((n : ℝ) + 1) (by positivity)
  have hrot49 : spin * (49 : ℂ) ^ (-s) = wave 49 / 7 := by
    have h := hrot 49 (by norm_num)
    rw [show Real.sqrt 49 = 7 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    push_cast at h
    simpa [div_eq_mul_inv, mul_comm] using h
  let tail := 7 / (s - 1) + 1 / 14 + s / 4116
  have hmain : spin * main =
      (∑ n ∈ Finset.range 48, ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) * wave ((n : ℝ) + 1)) +
      tail * wave 49 := by
    dsimp only [main, tail]
    rw [hpow1, hpowm1]
    simp only [mul_add]
    rw [hsum]
    have htail : spin * (49 * (49 : ℂ) ^ (-s) / (s - 1)) + spin * ((49 : ℂ) ^ (-s) / 2) +
        spin * (s * ((49 : ℂ) ^ (-s) / 49) / 12) =
      (7 / (s - 1) + 1 / 14 + s / 4116) * wave 49 := by
      simp only [div_eq_mul_inv]
      rw [show spin * (49 * (49 : ℂ) ^ (-s) * (s - 1)⁻¹) =
          (spin * (49 : ℂ) ^ (-s)) * 49 * (s - 1)⁻¹ by ring,
        show spin * ((49 : ℂ) ^ (-s) * (2 : ℂ)⁻¹) =
          (spin * (49 : ℂ) ^ (-s)) * (2 : ℂ)⁻¹ by ring,
        show spin * (s * ((49 : ℂ) ^ (-s) * (49 : ℂ)⁻¹) * (12 : ℂ)⁻¹) =
          (spin * (49 : ℂ) ^ (-s)) * s * (49 : ℂ)⁻¹ * (12 : ℂ)⁻¹ by ring,
        hrot49]
      ring
    linear_combination htail
  have htailre : tail.re = -(7 / 2) / (1 / 4 + t ^ 2) + 1 / 14 + 1 / 8232 := by
    simp [tail, s, Complex.div_re, Complex.normSq_apply, Complex.inv_re, pow_two]
    ring
  have htailim : tail.im = -7 * t / (1 / 4 + t ^ 2) + t / 4116 := by
    simp [tail, s, Complex.div_im, Complex.normSq_apply, Complex.inv_im, pow_two]
    ring
  have hnorm : ‖spin * riemannZeta s - spin * main‖ ≤
      (t + 1 / 2) * (t + 3 / 2) / 6174 := by
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact zeta_critical_EM49_error t ht
  have hre := (Complex.abs_re_le_norm _).trans hnorm
  rw [Complex.sub_re, ← hardyZ_eq_theta_mul_zeta, Complex.ofReal_re, hmain] at hre
  have hRealSum : (∑ n ∈ Finset.range 48, ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) *
       wave ((n : ℝ) + 1) : ℂ).re =
      ∑ n ∈ Finset.range 48, (Real.sqrt ((n : ℝ) + 1))⁻¹ * Real.cos (arg ((n : ℝ) + 1)) := by
    change Complex.reCLM (∑ n ∈ Finset.range 48, ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) *
      wave ((n : ℝ) + 1)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp [wave, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  simpa only [Complex.add_re, hRealSum, Complex.mul_re, htailre, htailim, wave,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_sub_assoc] using hre

end LeanLab.HelfgottMajor.BookZeroS1127b


namespace LeanLab.HelfgottMajor.Backlund755
open Complex Set MeasureTheory Filter Topology
set_option maxHeartbeats 2000000 in
private theorem critical_ordinates_separated_at_twenty :
    ∃ f : Fin 79 → ℝ, Function.Injective f ∧
      (∀ i, 0 < f i ∧ f i < 200 ∧ riemannZeta (1 / 2 + f i * I) = 0) ∧
      f 0 < 20 ∧ ∀ i, i ≠ 0 → 20 < f i := by
  let sumErrorQ (t : ℚ) : ℚ :=
    8 / t + 1 / 16 + (t + 2) / (12 * 8 ^ 3) + (t + 2) ^ 3 / (720 * 8 ^ 7) +
      (t + 2) ^ 5 / (30240 * 8 ^ 11) + (t + 2) ^ 6 / (166320 * 8 ^ 11)
  let sumErrorR (t : ℝ) : ℝ :=
    8 / t + 1 / 16 + (t + 2) / (12 * 8 ^ 3) + (t + 2) ^ 3 / (720 * 8 ^ 7) +
      (t + 2) ^ 5 / (30240 * 8 ^ 11) + (t + 2) ^ 6 / (166320 * 8 ^ 11)
  let expPoly (x : ℚ) : ℚ :=
    ∑ n ∈ Finset.range 12, (x / 8) ^ n / (n.factorial : ℚ)

  let expLower (x : ℚ) : ℚ := expPoly x ^ 8
  let expUpper (x : ℚ) : ℚ := (expPoly x + 1 / 100000000) ^ 8

  have exp_enclosure (x : ℚ) (hx : 0 ≤ x) (hx8 : x ≤ 8) :
      (expLower x : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ (expUpper x : ℝ) := by
    let y : ℝ := (x : ℝ) / 8
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy1 : y ≤ 1 := by
      have hx' : (x : ℝ) ≤ 8 := by exact_mod_cast hx8
      dsimp [y]
      linarith
    have hpoly : (expPoly x : ℝ) = ∑ n ∈ Finset.range 12, y ^ n / (n.factorial : ℝ) := by
      simp [expPoly, y]
    have hlow : (expPoly x : ℝ) ≤ Real.exp y := by
      rw [hpoly]
      exact Real.sum_le_exp_of_nonneg hy0 12
    have hrem : y ^ 12 * ((12 : ℕ) + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12) ≤ 1 / 100000000 := by
      have hp : y ^ 12 ≤ 1 ^ (12 : ℕ) := pow_le_pow_left₀ hy0 hy1 _
      push_cast
      rw [show (12 : ℝ) + 1 = 13 by norm_num]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 13))
        (by norm_num [Nat.factorial] : (0 : ℝ) ≤ (Nat.factorial 12 : ℝ) * 12)).trans ?_
      norm_num [Nat.factorial]
    have hup : Real.exp y ≤ (expPoly x : ℝ) + 1 / 100000000 := by
      rw [hpoly]
      exact (Real.exp_bound' hy0 hy1 (n := 12) (by norm_num)).trans (by exact add_le_add_right hrem _)
    have hpow : Real.exp (x : ℝ) = Real.exp y ^ 8 := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [y]
      ring
    have hpoly0 : 0 ≤ (expPoly x : ℝ) := by
      rw [hpoly]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    constructor
    · simpa [expLower, hpow] using pow_le_pow_left₀ hpoly0 hlow 8
    · simpa [expUpper, hpow, Rat.cast_add, Rat.cast_div] using
        pow_le_pow_left₀ (Real.exp_pos y).le hup 8

  have log_enclosure (x : ℝ) (hx : 0 < x) (guess error : ℚ) (he : 0 ≤ error)
      (hlo : 0 ≤ guess - error) (hhi : guess + error ≤ 8)
      (hleft : (expUpper (guess - error) : ℝ) ≤ x)
      (hright : x ≤ (expLower (guess + error) : ℝ)) :
      |Real.log x - (guess : ℝ)| ≤ (error : ℝ) := by
    have h₁ : (guess - error : ℚ) ≤ 8 := by linarith
    have h₂ : 0 ≤ (guess + error : ℚ) := by linarith
    have hmin : ((guess - error : ℚ) : ℝ) ≤ Real.log x := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hx]
      exact ((exp_enclosure _ hlo h₁).2.trans hleft)
    have hmax : Real.log x ≤ ((guess + error : ℚ) : ℝ) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hx]
      exact hright.trans ((exp_enclosure _ h₂ hhi).1)
    push_cast at hmin hmax
    exact abs_le.mpr ⟨by linarith, by linarith⟩



  let cosPoly (x : ℚ) : ℚ :=
    ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℚ)

  let sinPoly (x : ℚ) : ℚ :=
    ∑ n ∈ Finset.range 8, (-1 : ℚ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)

  have trig_enclosure (x : ℚ) (hx : |x| ≤ 16 / 5) :
      |Real.cos (x : ℝ) - (cosPoly x : ℝ)| ≤ 1 / 80000 ∧
        |Real.sin (x : ℝ) - (sinPoly x : ℝ)| ≤ 1 / 80000 := by
    let y : ℝ := x
    let z : ℂ := (y : ℂ) * Complex.I
    have hz : ‖z‖ ≤ 16 / 5 := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      change |(x : ℝ)| ≤ _
      have hh : ((|x| : ℚ) : ℝ) ≤ ((16 / 5 : ℚ) : ℝ) := by exact_mod_cast hx
      simpa using hh
    have hev (n : ℕ) : z ^ (2 * n) =
        (((-1 : ℝ) ^ n * y ^ (2 * n) : ℝ) : ℂ) := by
      dsimp [z]
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
      push_cast
      ring
    have hod (n : ℕ) : z ^ (2 * n + 1) =
        (((-1 : ℝ) ^ n * y ^ (2 * n + 1) : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, hev]
      dsimp [z]
      push_cast
      ring
    let a (n : ℕ) : ℂ := z ^ n / (n.factorial : ℂ)
    have heosum (n : ℕ) : ∑ k ∈ Finset.range (2 * n), a k =
        (∑ k ∈ Finset.range n, a (2 * k)) + (∑ k ∈ Finset.range n, a (2 * k + 1)) := by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, hn, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    have hcos : (∑ n ∈ Finset.range 8, a (2 * n)) = ((cosPoly x : ℝ) : ℂ) := by
      simp only [a, hev, cosPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_sum, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_natCast, y]
    have hsin : (∑ n ∈ Finset.range 8, a (2 * n + 1)) = ((sinPoly x : ℝ) : ℂ) * Complex.I := by
      simp only [sinPoly, Rat.cast_sum, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      simp only [a, hod, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_natCast, y]
      ring
    have hb : ‖Complex.exp z - (∑ n ∈ Finset.range 16, a n)‖ ≤ 1 / 80000 := by
      refine (Complex.exp_bound' (x := z) (n := 16) (by norm_num; linarith)).trans ?_
      have hp := pow_le_pow_left₀ (norm_nonneg z) hz 16
      refine (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hp (by norm_num [Nat.factorial] : (0 : ℝ) ≤ Nat.factorial 16))
        (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      norm_num [Nat.factorial]
    rw [show 16 = 2 * 8 by rfl, heosum, hcos, hsin] at hb
    constructor
    · have h := (Complex.abs_re_le_norm _).trans hb
      simpa [z, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re] using h
    · have h := (Complex.abs_im_le_norm _).trans hb
      simpa [z, Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.exp_ofReal_mul_I_im] using h

  let piGuess : ℚ := 3.14159265

  have pi_error : |Real.pi - (piGuess : ℝ)| ≤ 1 / 100000000 := by
    have hlo : (piGuess : ℝ) ≤ Real.pi := by
      norm_num [piGuess]
      linarith [Real.pi_gt_d20]
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    norm_num [piGuess]
    linarith [Real.pi_lt_d20]

  let roundDown (x : ℚ) : ℚ := (⌊1000000 * x⌋ : ℚ) / 1000000

  have roundDown_error (x : ℚ) :
      |(roundDown x : ℝ) - (x : ℝ)| ≤ 1 / 1000000 := by
    have hlo := Int.floor_le (1000000 * x)
    have hhi := Int.lt_floor_add_one (1000000 * x)
    have hlo' : ((⌊1000000 * x⌋ : ℤ) : ℝ) ≤ 1000000 * (x : ℝ) := by exact_mod_cast hlo
    have hhi' : 1000000 * (x : ℝ) < ((⌊1000000 * x⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hhi
    rw [abs_le]
    simp only [roundDown, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    constructor <;> linarith

  let angleTurn (x : ℚ) : ℤ := ⌊x / (2 * piGuess) + 1 / 2⌋

  let reducedAngle (x : ℚ) : ℚ := x - (angleTurn x : ℚ) * (2 * piGuess)

  let cosApprox (x : ℚ) : ℚ := roundDown (cosPoly (reducedAngle x))

  have cos_approx_error (a : ℝ) (b : ℚ) (h : |a - (b : ℝ)| ≤ 31 / 100000)
      (hbound : |b| ≤ 1200) :
      |Real.cos a - (cosApprox b : ℝ)| ≤ 1 / 2500 := by
    have h₀ := Int.floor_le (b / (2 * piGuess) + 1 / 2)
    have h₁ := Int.lt_floor_add_one (b / (2 * piGuess) + 1 / 2)
    have hd : (0 : ℚ) < 2 * piGuess := by norm_num [piGuess]
    have hl := (le_div_iff₀ hd).mp
      (show (angleTurn b : ℚ) - 1 / 2 ≤ b / (2 * piGuess) by dsimp [angleTurn]; linarith)
    have hh := (div_lt_iff₀ hd).mp
      (show b / (2 * piGuess) < (angleTurn b : ℚ) + 1 / 2 by dsimp [angleTurn]; linarith)
    have hb : |reducedAngle b| ≤ 16 / 5 := by
      dsimp [reducedAngle]
      rw [abs_le]
      norm_num [piGuess] at hl hh ⊢
      constructor <;> linarith
    have hk : |angleTurn b| ≤ 200 := by
      have hkb : |(angleTurn b : ℚ)| ≤ 200 := by
        rw [abs_le] at hbound ⊢
        norm_num [piGuess] at hl hh
        constructor <;> linarith
      exact_mod_cast hkb
    let u : ℝ := a - (angleTurn b : ℝ) * (2 * Real.pi)
    let v : ℝ := reducedAngle b
    have hk' : |(angleTurn b : ℝ)| ≤ 200 := by exact_mod_cast hk
    have hphase : |(angleTurn b : ℝ) * (2 * (Real.pi - (piGuess : ℝ)))| ≤ 1 / 250000 := by
      rw [abs_mul, abs_mul, abs_two]
      have hh := mul_le_mul hk' (mul_le_mul_of_nonneg_left pi_error (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity) (by norm_num)
      linarith
    have huv : u - v = a - (b : ℝ) - (angleTurn b : ℝ) * (2 * (Real.pi - (piGuess : ℝ))) := by
      dsimp [u, v, reducedAngle]
      push_cast
      ring
    have hcos : Real.cos u = Real.cos a := Real.cos_sub_int_mul_two_pi _ _
    have htrig := (trig_enclosure _ hb).1
    have hround := roundDown_error (cosPoly (reducedAngle b))
    rw [← hcos]
    have hu : |u - v| ≤ 31 / 100000 + 1 / 250000 := by
      rw [huv]
      exact (abs_sub _ _).trans (add_le_add h hphase)
    calc
      _ ≤ |Real.cos u - Real.cos v| + |Real.cos v - (cosPoly (reducedAngle b) : ℝ)| +
          |(cosPoly (reducedAngle b) : ℝ) - (cosApprox b : ℝ)| :=
        (abs_sub_le _ (Real.cos v) _).trans (by
          rw [add_assoc]
          exact add_le_add le_rfl (abs_sub_le _ _ _))
      _ ≤ _ := by
        have h₁ := (Real.abs_cos_sub_cos_le u v).trans hu
        have h₂ : |(cosPoly (reducedAngle b) : ℝ) - (cosApprox b : ℝ)| ≤ 1 / 1000000 := by
          rw [abs_sub_comm]
          exact hround
        linarith

  let logIndex : Fin 64 → ℚ := ![
    0.00000000, 0.69314718, 1.09861229, 1.38629436, 1.60943791, 1.79175947, 1.94591015, 2.07944154,
    2.19722458, 2.30258509, 2.39789527, 2.48490665, 2.56494936, 2.63905733, 2.70805020, 2.77258872,
    2.83321334, 2.89037176, 2.94443898, 2.99573227, 3.04452244, 3.09104245, 3.13549422, 3.17805383,
    3.21887582, 3.25809654, 3.29583687, 3.33220451, 3.36729583, 3.40119738, 3.43398720, 3.46573590,
    3.49650756, 3.52636052, 3.55534806, 3.58351894, 3.61091791, 3.63758616, 3.66356165, 3.68887945,
    3.71357207, 3.73766962, 3.76120012, 3.78418963, 3.80666249, 3.82864140, 3.85014760, 3.87120101,
    3.89182030, 3.91202301, 3.93182563, 3.95124372, 3.97029191, 3.98898405, 4.00733319, 4.02535169,
    4.04305127, 4.06044301, 4.07753744, 4.09434456, 4.11087386, 4.12713439, 4.14313473, 4.15888308
  ]

  let invRoot : Fin 64 → ℚ := ![
    1.000000, 0.707106, 0.577350, 0.500000, 0.447213, 0.408248, 0.377964, 0.353553,
    0.333333, 0.316227, 0.301511, 0.288675, 0.277350, 0.267261, 0.258198, 0.250000,
    0.242535, 0.235702, 0.229415, 0.223606, 0.218217, 0.213200, 0.208514, 0.204124,
    0.200000, 0.196116, 0.192450, 0.188982, 0.185695, 0.182574, 0.179605, 0.176776,
    0.174077, 0.171498, 0.169030, 0.166666, 0.164398, 0.162221, 0.160128, 0.158113,
    0.156173, 0.154303, 0.152498, 0.150755, 0.149071, 0.147441, 0.145864, 0.144337,
    0.142857, 0.141421, 0.140028, 0.138675, 0.137360, 0.136082, 0.134839, 0.133630,
    0.132453, 0.131306, 0.130188, 0.129099, 0.128036, 0.127000, 0.125988, 0.125000
  ]

  have log_index_enclosure (j : Fin 64) :
      |Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)| ≤ 1 / 1000000 := by
    by_cases h0 : j = 0
    · subst j
      norm_num [logIndex]
    have hc : ∀ j : Fin 64, j ≠ 0 →
        0 ≤ logIndex j - 1 / 1000000 ∧ logIndex j + 1 / 1000000 ≤ 8 ∧
        expUpper (logIndex j - 1 / 1000000) ≤ (j.val : ℚ) + 1 ∧
        (j.val : ℚ) + 1 ≤ expLower (logIndex j + 1 / 1000000) := by decide +kernel
    obtain ⟨ha, hb, hl, hr⟩ := hc j h0
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      log_enclosure _ (by positivity) _ _ (by norm_num) ha hb
        (by exact_mod_cast hl) (by exact_mod_cast hr)

  have inv_root_enclosure (j : Fin 64) :
      (invRoot j : ℝ) ≤ (Real.sqrt ((j.val : ℝ) + 1))⁻¹ ∧
      (Real.sqrt ((j.val : ℝ) + 1))⁻¹ ≤ (invRoot j : ℝ) + 1 / 1000000 ∧
        0 ≤ (invRoot j : ℝ) ∧ (invRoot j : ℝ) ≤ 1 := by
    have hc : ∀ j : Fin 64, 0 ≤ invRoot j ∧ invRoot j ≤ 1 ∧
        invRoot j ^ 2 * ((j.val : ℚ) + 1) ≤ 1 ∧
        1 ≤ (invRoot j + 1 / 1000000) ^ 2 * ((j.val : ℚ) + 1) := by decide +kernel
    obtain ⟨h₀, h₁, hlo, hhi⟩ := hc j
    let n : ℝ := (j.val : ℝ) + 1
    let r := (Real.sqrt n)⁻¹
    have hn : 0 < n := by dsimp [n]; positivity
    have hr₀ : 0 ≤ r := by positivity
    have hr : r ^ 2 * n = 1 := by
      dsimp [r]
      rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
    have h₀' : (0 : ℝ) ≤ (invRoot j : ℝ) := by exact_mod_cast h₀
    have h₁' : (invRoot j : ℝ) ≤ 1 := by exact_mod_cast h₁
    have hlo' : (invRoot j : ℝ) ^ 2 * n ≤ 1 := by dsimp [n]; exact_mod_cast hlo
    have hhi' : 1 ≤ ((invRoot j : ℝ) + 1 / 1000000) ^ 2 * n := by
      dsimp [n]
      have hh : (1 : ℝ) ≤
          ((↑((invRoot j + 1 / 1000000 : ℚ)) : ℝ) ^ 2 * ↑((j.val : ℚ) + 1)) := by exact_mod_cast hhi
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hh
    refine ⟨(pow_le_pow_iff_left₀ h₀' hr₀ (by decide : (2 : ℕ) ≠ 0)).mp ?_,
      (pow_le_pow_iff_left₀ hr₀ (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp ?_,
      h₀', h₁'⟩
    · exact (mul_le_mul_iff_left₀ hn).mp (hr ▸ hlo')
    · exact (mul_le_mul_iff_left₀ hn).mp (hr ▸ hhi')



  have dirichlet_sum64_re (σ t θ : ℝ) :
      let s := (σ : ℂ) + (t : ℂ) * I
      (Complex.exp ((θ : ℂ) * I) * ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)).re =
        ∑ j : Fin 64, ((j.val : ℝ) + 1) ^ (-σ) *
          Real.cos (θ - t * Real.log ((j.val : ℝ) + 1)) := by
    let s := (σ : ℂ) + (t : ℂ) * I
    change (Complex.exp ((θ : ℂ) * I) * ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)).re =
      ∑ j : Fin 64, ((j.val : ℝ) + 1) ^ (-σ) *
        Real.cos (θ - t * Real.log ((j.val : ℝ) + 1))
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ) *
      Real.cos (θ - t * Real.log ((n : ℝ) + 1))), Finset.mul_sum]
    change Complex.reCLM (∑ n ∈ Finset.range 64, Complex.exp ((θ : ℂ) * I) *
      (((n : ℂ) + 1) ^ (-s))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have he : Complex.log (x : ℂ) * (-s) =
        ((Real.log x * (-σ) : ℝ) : ℂ) + ((-t * Real.log x : ℝ) : ℂ) * I := by
      rw [← Complex.ofReal_log hx.le]
      dsimp [s]
      push_cast
      ring
    have hphase : Complex.exp ((θ : ℂ) * I) * Complex.exp (((-t * Real.log x : ℝ) : ℂ) * I) =
        Complex.exp (((θ - t * Real.log x : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hcast : (x : ℂ) = (n : ℂ) + 1 := by simp [x]
    rw [← hcast]
    change (Complex.exp ((θ : ℂ) * I) * (x : ℂ) ^ (-s)).re =
      x ^ (-σ) * Real.cos (θ - t * Real.log x)
    rw [Complex.cpow_def_of_ne_zero hxC, he, Complex.exp_add, ← Complex.ofReal_exp, mul_left_comm,
      hphase, ← Real.rpow_def_of_pos hx]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]

  let horizontalCoef (j : Fin 64) : ℚ := cosApprox (-(200 * logIndex j)) - 1 / 2500

  have horizontal_coef_le (j : Fin 64) :
      (horizontalCoef j : ℝ) ≤ Real.cos (0 - 200 * Real.log ((j.val : ℝ) + 1)) := by
    have hc : ∀ j : Fin 64, |-(200 * logIndex j)| ≤ 1200 := by decide +kernel
    have hl := log_index_enclosure j
    have herr : |(0 : ℝ) - 200 * Real.log ((j.val : ℝ) + 1) - ((-(200 * logIndex j) : ℚ) : ℝ)| ≤
        31 / 100000 := by
      push_cast
      rw [show (0 : ℝ) - 200 * Real.log ((j.val : ℝ) + 1) - -(200 * (logIndex j : ℝ)) =
        -200 * (Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)) by ring, abs_mul]
      norm_num
      linarith
    have h := (abs_le.mp (cos_approx_error _ _ herr (hc j))).1
    simp only [horizontalCoef, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    linarith

  let horizontalTerm (upper : Bool) (j : Fin 64) : ℚ :=
    let n : ℚ := j.val + 1
    let c := horizontalCoef j
    if 0 ≤ c then c * (if upper then n⁻¹ ^ 2 else n⁻¹)
    else c * (if upper then n⁻¹ else invRoot j + 1 / 1000000)

  have horizontal_term_le (σ : ℝ) (j : Fin 64) (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 2) :
      (horizontalTerm (decide (1 ≤ σ)) j : ℝ) ≤ ((j.val : ℝ) + 1) ^ (-σ) *
        Real.cos (0 - 200 * Real.log ((j.val : ℝ) + 1)) := by
    let n : ℝ := (j.val : ℝ) + 1
    let r := n ^ (-σ)
    have hn : 1 ≤ n := by
      dsimp [n]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hr : 0 ≤ r := Real.rpow_nonneg (by linarith) _
    have hcoef := horizontal_coef_le j
    change _ ≤ r * _
    have hmul : (horizontalCoef j : ℝ) * r ≤
        r * Real.cos (0 - 200 * Real.log ((j.val : ℝ) + 1)) := by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_right hcoef hr
    refine le_trans ?_ hmul
    have hinv : n ^ (-1 : ℝ) = n⁻¹ := by
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_one]
    have hinv₂ : n ^ (-2 : ℝ) = n⁻¹ ^ (2 : ℕ) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two, inv_pow]
    have hinvHalf : n ^ (-(1 / 2) : ℝ) = (Real.sqrt n)⁻¹ := by
      rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    by_cases hs : 1 ≤ σ <;> by_cases hc : 0 ≤ horizontalCoef j
    · have hh : n⁻¹ ^ (2 : ℕ) ≤ r := by
        rw [← hinv₂]
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      simpa [horizontalTerm, hs, hc, n] using
        mul_le_mul_of_nonneg_left hh (by exact_mod_cast hc : 0 ≤ (horizontalCoef j : ℝ))
    · have hh : r ≤ n⁻¹ := by
        rw [← hinv]
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      simpa [horizontalTerm, hs, hc, n] using
        mul_le_mul_of_nonpos_left hh (by exact_mod_cast (le_of_not_ge hc) :
          (horizontalCoef j : ℝ) ≤ 0)
    · have hh : n⁻¹ ≤ r := by
        rw [← hinv]
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      simpa [horizontalTerm, hs, hc, n] using
        mul_le_mul_of_nonneg_left hh (by exact_mod_cast hc : 0 ≤ (horizontalCoef j : ℝ))
    · have hh : r ≤ (invRoot j : ℝ) + 1 / 1000000 := by
        refine le_trans ?_ (inv_root_enclosure j).2.1
        rw [← hinvHalf]
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      simpa [horizontalTerm, hs, hc, n] using
        mul_le_mul_of_nonpos_left hh (by exact_mod_cast (le_of_not_ge hc) :
          (horizontalCoef j : ℝ) ≤ 0)


  have horizontal_sum_gt_half (σ : ℝ) (ha : 1 / 2 ≤ σ) (hb : σ ≤ 2) :
      (1 / 2 : ℝ) <
        (∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-((σ : ℂ) + 200 * I))).re := by
    have hc : ∀ b : Bool, (1 / 2 : ℚ) < ∑ j : Fin 64, horizontalTerm b j := by decide +kernel
    have hc' : (1 / 2 : ℝ) < ∑ j : Fin 64,
        (horizontalTerm (decide (1 ≤ σ)) j : ℝ) := by
      have h := hc (decide (1 ≤ σ))
      rw [← Rat.cast_sum]
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 h
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => horizontal_term_le σ j ha hb)
    have h := dirichlet_sum64_re σ 200 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_ofNat] at h
    rw [h]
    exact hc'.trans_le hs


  have log_height_ratio_lt : Real.log (200 / (2 * Real.pi)) < 3.465 := by
    apply (Real.log_lt_iff_lt_exp (by positivity)).2
    have hE := (exp_enclosure (3.465 : ℚ) (by norm_num) (by norm_num)).1
    have hQ : (200 / (2 * 3.1415) : ℚ) < expLower (3.465 : ℚ) := by decide +kernel
    have hQ' : (200 / (2 * 3.1415) : ℝ) < (expLower (3.465 : ℚ) : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).2 hQ
      norm_num at h ⊢
    have hdiv : (200 / (2 * Real.pi) : ℝ) ≤ 200 / (2 * 3.1415) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d4])
    have hE' : (expLower (3.465 : ℚ) : ℝ) ≤ Real.exp 3.465 := by simpa using hE
    exact hdiv.trans_lt (hQ'.trans_le hE')


  have log_height_ratio_gt : (3.45 : ℝ) < Real.log (200 / (2 * Real.pi)) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).2
    have hE := (exp_enclosure (3.45 : ℚ) (by norm_num) (by norm_num)).2
    have hQ : expUpper (3.45 : ℚ) < (200 / (2 * 3.1416) : ℚ) := by decide +kernel
    have hQ' : (expUpper (3.45 : ℚ) : ℝ) < (200 / (2 * 3.1416) : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).2 hQ
      norm_num at h ⊢
    have hdiv : (200 / (2 * 3.1416) : ℝ) ≤ 200 / (2 * Real.pi) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [Real.pi_lt_d4])
    have hE' : Real.exp (3.45 : ℝ) ≤ (expUpper (3.45 : ℚ) : ℝ) := by simpa using hE
    exact hE'.trans_lt (hQ'.trans_le hdiv)




  let sampleQuarter : Fin 80 → ℕ := ![
    56, 80, 92, 110, 128, 140, 158, 170,
    184, 195, 206, 219, 231, 241, 253, 264,
    273, 284, 295, 305, 314, 325, 335, 345,
    352, 363, 374, 381, 390, 400, 410, 418,
    425, 436, 446, 453, 461, 470, 480, 489,
    495, 504, 514, 521, 529, 537, 546, 556,
    562, 569, 578, 587, 594, 602, 609, 618,
    627, 633, 640, 648, 657, 665, 672, 678,
    687, 696, 702, 710, 717, 725, 733, 741,
    746, 754, 762, 770, 777, 784, 790, 799
  ]

  let ratioLog : Fin 80 → ℚ := ![
    0.80118026, 1.15785521, 1.29761715, 1.47630894, 1.62785884, 1.71747100, 1.83842361, 1.91162701,
    1.99076433, 2.04882813, 2.10370474, 2.16490030, 2.21824628, 2.26062551, 2.30921806, 2.35177768,
    2.38530037, 2.42480281, 2.46280393, 2.49614035, 2.52522156, 2.55965375, 2.58995910, 2.61937299,
    2.63945975, 2.67023141, 2.70008437, 2.71862795, 2.74197531, 2.76729312, 2.79198573, 2.81131000,
    2.82791774, 2.85347082, 2.87614752, 2.89172070, 2.90922662, 2.92856127, 2.94961468, 2.96819106,
    2.98038634, 2.99840484, 3.01805184, 3.03157861, 3.04681700, 3.06182667, 3.07844755, 3.09659687,
    3.10733042, 3.11970901, 3.13540244, 3.15085339, 3.16270789, 3.17608602, 3.18764684, 3.20231703,
    3.21677511, 3.22629899, 3.23729675, 3.24971927, 3.26351259, 3.27561561, 3.28608691, 3.29497586,
    3.30816286, 3.32117823, 3.32976198, 3.34109354, 3.35090441, 3.36200023, 3.37297427, 3.38382920,
    3.39055417, 3.40122094, 3.41177513, 3.42221909, 3.43126892, 3.44023759, 3.44786152, 3.45918952
  ]

  let sampleHeight (i : Fin 80) : ℝ :=
    (sampleQuarter i : ℝ) / 4

  let phaseApprox (i : Fin 80) : ℚ :=
    let t : ℚ := (sampleQuarter i : ℚ) / 4
    t / 2 * ratioLog i - t / 2 - piGuess / 8 + 1 / (48 * t)

  have sample_height_bounds (i : Fin 80) :
      (14 : ℝ) ≤ sampleHeight i ∧ (sampleHeight i : ℝ) ≤ 200 := by
    have h : ∀ i : Fin 80, 56 ≤ sampleQuarter i ∧ sampleQuarter i ≤ 800 := by decide +kernel
    obtain ⟨hl, hh⟩ := h i
    have hl' : (56 : ℝ) ≤ sampleQuarter i := by exact_mod_cast hl
    have hh' : (sampleQuarter i : ℝ) ≤ 800 := by exact_mod_cast hh
    dsimp [sampleHeight]
    constructor <;> linarith

  have sample_ratio_log (i : Fin 80) :
      |Real.log (sampleHeight i / (2 * Real.pi)) - (ratioLog i : ℝ)| ≤ 1 / 1000000 := by
    have h : ∀ i : Fin 80,
        0 ≤ ratioLog i - 1 / 1000000 ∧ ratioLog i + 1 / 1000000 ≤ 8 ∧
        expUpper (ratioLog i - 1 / 1000000) ≤
        (sampleQuarter i : ℚ) / 4 / (2 * (piGuess + 1 / 100000000)) ∧
        (sampleQuarter i : ℚ) / 4 / (2 * piGuess) ≤ expLower (ratioLog i + 1 / 1000000) := by
      decide +kernel
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h i
    have ht : 0 < (sampleHeight i : ℝ) := by linarith [(sample_height_bounds i).1]
    have hbound := abs_le.mp pi_error
    have hl : (((sampleQuarter i : ℚ) / 4 / (2 * (piGuess + 1 / 100000000)) : ℚ) : ℝ) ≤
        sampleHeight i / (2 * Real.pi) := by
      simp only [sampleHeight, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
        Rat.cast_one, Rat.cast_natCast]
      change (sampleHeight i : ℝ) / (2 * ((piGuess : ℝ) + 1 / 100000000)) ≤ _
      exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith [hbound.2])
    have hh : sampleHeight i / (2 * Real.pi) ≤ (((sampleQuarter i : ℚ) / 4 / (2 * piGuess) : ℚ) : ℝ) := by
      simp only [sampleHeight, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      change _ ≤ (sampleHeight i : ℝ) / (2 * (piGuess : ℝ))
      have hpi : (piGuess : ℝ) ≤ Real.pi := by norm_num [piGuess]; linarith [Real.pi_gt_d20]
      exact div_le_div_of_nonneg_left ht.le (by norm_num [piGuess]) (by linarith)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      log_enclosure _ (by positivity) _ _ (by norm_num) h₀ h₁
        ((by exact_mod_cast h₂ : (expUpper (ratioLog i - 1 / 1000000) : ℝ) ≤ _) |>.trans hl)
        (hh.trans (by exact_mod_cast h₃))

  have phase_approx_error (i : Fin 80) :
      |BookZeroS1127b.rsTheta (sampleHeight i) - (phaseApprox i : ℝ)| ≤ 102 / 1000000 := by
    let t : ℝ := sampleHeight i
    let m : ℝ := t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t)
    obtain ⟨htl, htu⟩ := sample_height_bounds i
    have ht0 : 0 < t := by linarith
    have hrem : |BookZeroS1127b.rsTheta t - m| ≤ 1 / 1000000 := by
      have hs : |BookZeroS1127b.rsTheta t - m| ≤ 0.002 / t ^ 3 := by
        dsimp only [m]
        rw [sub_add_eq_sub_sub]
        exact BookZeroS1127b.theta_stirling_wired (by linarith)
      refine hs.trans ?_
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 14) htl 3
      rw [div_le_iff₀ (by positivity)]
      norm_num at hp
      linarith
    have hm : m - (phaseApprox i : ℝ) =
        t / 2 * (Real.log (t / (2 * Real.pi)) - (ratioLog i : ℝ)) -
          (Real.pi - (piGuess : ℝ)) / 8 := by
      simp only [m, phaseApprox, sampleHeight, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
        Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, t]
      ring
    have hm' : |m - (phaseApprox i : ℝ)| ≤ 1 / 10000 + 1 / 800000000 := by
      rw [hm]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / 2), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h₁ := mul_le_mul (show t / 2 ≤ 100 by linarith) (sample_ratio_log i)
        (abs_nonneg _) (by norm_num)
      have h₂ := div_le_div_of_nonneg_right pi_error (by norm_num : (0 : ℝ) ≤ 8)
      linarith
    exact (abs_sub_le _ m _).trans ((add_le_add hrem hm').trans (by norm_num))

  let sampleArg (i : Fin 80) (j : Fin 64) : ℚ :=
    phaseApprox i - ((sampleQuarter i : ℚ) / 4) * logIndex j

  have sample_argument_bounds (i : Fin 80) (j : Fin 64) :
      let t : ℝ := sampleHeight i
      |BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1) -
        (sampleArg i j : ℝ)| ≤ 303 / 1000000 ∧ |sampleArg i j| ≤ 1100 := by
    let t : ℝ := sampleHeight i
    have ht0 : 0 ≤ t := by linarith [(sample_height_bounds i).1]
    have htMax : t ≤ 200 := (sample_height_bounds i).2
    have hp : ∀ i : Fin 80, |phaseApprox i| ≤ 250 ∧ |((sampleQuarter i : ℚ) / 4)| ≤ 200 := by
      decide +kernel
    have hL : ∀ j : Fin 64, |logIndex j| ≤ 21 / 5 := by decide +kernel
    constructor
    · have he : BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1) -
            (sampleArg i j : ℝ) = BookZeroS1127b.rsTheta t - (phaseApprox i : ℝ) -
            t * (Real.log ((j.val : ℝ) + 1) - (logIndex j : ℝ)) := by
        simp only [sampleArg, t, sampleHeight, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
          Rat.cast_natCast, Rat.cast_ofNat]
        ring
      rw [he]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht0]
      have hh := mul_le_mul htMax (log_index_enclosure j) (abs_nonneg _) (by norm_num)
      linarith [phase_approx_error i]
    · unfold sampleArg
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hh := mul_le_mul (hp i).2 (hL j) (abs_nonneg _) (by norm_num)
      linarith [(hp i).1]

  have sample_cosine_error (i : Fin 80) (j : Fin 64) :
      let t : ℝ := sampleHeight i
      |Real.cos (BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1)) -
        (cosApprox (sampleArg i j) : ℝ)| ≤ 1 / 2500 := by
    obtain ⟨ha, hb⟩ := sample_argument_bounds i j
    exact cos_approx_error _ _ (ha.trans (by norm_num)) (hb.trans (by norm_num))

  let sampleValue (i : Fin 80) (terms : Finset (Fin 64)) : ℚ :=
    ∑ j ∈ terms, invRoot j * cosApprox (sampleArg i j)

  have sample_sum_error (i : Fin 80) (terms : Finset (Fin 64)) :
      let t : ℝ := sampleHeight i
      |(∑ j ∈ terms, (Real.sqrt ((j.val : ℝ) + 1))⁻¹ *
          Real.cos (BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1))) -
        (sampleValue i terms : ℝ)| ≤ 1 / 100 := by
    let t : ℝ := sampleHeight i
    let c (j : Fin 64) := Real.cos (BookZeroS1127b.rsTheta t - t * Real.log ((j.val : ℝ) + 1))
    let r (j : Fin 64) := (Real.sqrt ((j.val : ℝ) + 1))⁻¹
    have hterm (j : Fin 64) :
        |r j * c j - (invRoot j : ℝ) * (cosApprox (sampleArg i j) : ℝ)| ≤
          1 / 1000000 + (invRoot j : ℝ) / 2500 := by
      obtain ⟨hl, hh, hnonneg, _⟩ := inv_root_enclosure j
      have hr : |r j - (invRoot j : ℝ)| ≤ 1 / 1000000 := by
        change (invRoot j : ℝ) ≤ r j at hl
        change r j ≤ _ at hh
        rw [abs_of_nonneg (sub_nonneg.mpr hl)]
        linarith
      have hcos := sample_cosine_error i j
      have hval : |c j| ≤ 1 := Real.abs_cos_le_one _
      have hcalc : r j * c j - (invRoot j : ℝ) * (cosApprox (sampleArg i j) : ℝ) =
          (r j - (invRoot j : ℝ)) * c j +
          (invRoot j : ℝ) * (c j - (cosApprox (sampleArg i j) : ℝ)) := by ring
      rw [hcalc]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hnonneg]
      have h₁ := mul_le_mul hr hval (abs_nonneg _) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_left hcos hnonneg
      linarith
    have hQ : (∑ j : Fin 64, invRoot j) ≤ 16 := by decide +kernel
    have hQ' : (∑ j ∈ terms, (invRoot j : ℝ)) ≤ 16 := by
      calc
        _ ≤ ∑ j : Fin 64, (invRoot j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => (inv_root_enclosure j).2.2.1)
        _ ≤ _ := by rw [← Rat.cast_sum]; exact_mod_cast hQ
    have hcard : (terms.card : ℝ) ≤ 64 := by
      have h : terms.card ≤ 64 := by simpa using terms.card_le_univ
      exact_mod_cast h
    change |(∑ j ∈ terms, r j * c j) - (sampleValue i terms : ℝ)| ≤ _
    simp only [sampleValue, Rat.cast_sum]
    simp only [Rat.cast_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)
    have hd : (∑ j ∈ terms, (invRoot j : ℝ) / 2500) =
        (∑ j ∈ terms, (invRoot j : ℝ)) / 2500 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hd]
    calc
      _ = (terms.card : ℝ) * (1 / 1000000) + (∑ j ∈ terms, (invRoot j : ℝ)) / 2500 := by ring
      _ ≤ (64 : ℝ) * (1 / 1000000) + 16 / 2500 := add_le_add
        (mul_le_mul_of_nonneg_right hcard (by norm_num))
        (div_le_div_of_nonneg_right hQ' (by norm_num))
      _ ≤ (1 / 100 : ℝ) := by norm_num

  have hardy_sample_error (i : Fin 80) :
      |hardyZ (sampleHeight i) - (sampleValue i Finset.univ : ℝ)| ≤
        sumErrorR (sampleHeight i) + 1 / 100 := by
    let t : ℝ := sampleHeight i
    let s : ℂ := 1 / 2 + (t : ℂ) * I
    let w := Complex.exp ((BookZeroS1127b.rsTheta t : ℂ) * I)
    let P := ∑ n ∈ Finset.range 64, ((n : ℂ) + 1) ^ (-s)
    have herr := zeta_sum64_error (1 / 2) t (by norm_num) (by norm_num)
      (by linarith [(sample_height_bounds i).1])
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at herr
    have hrot : ‖w * riemannZeta s - w * P‖ ≤ sumErrorR t := by
      rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact herr
    have hreal := (Complex.abs_re_le_norm _).trans hrot
    have hZ : w * riemannZeta s = (hardyZ t : ℂ) := (BookZeroS1127b.hardyZ_eq_theta_mul_zeta t).symm
    rw [Complex.sub_re, hZ, Complex.ofReal_re] at hreal
    have hsum := dirichlet_sum64_re (1 / 2) t (BookZeroS1127b.rsTheta t)
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hsum
    change (w * P).re = _ at hsum
    have hroot (j : Fin 64) : ((j.val : ℝ) + 1) ^ (-(1 / 2) : ℝ) =
        (Real.sqrt ((j.val : ℝ) + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    simp_rw [hroot] at hsum
    have hsample := sample_sum_error i Finset.univ
    dsimp only at hsample
    rw [← hsum] at hsample
    exact (abs_sub_le _ (w * P).re _).trans (add_le_add hreal hsample)

  have hardy_first_sample_neg : hardyZ (sampleHeight (0 : Fin 80)) < 0 := by
    let j : Fin 64 := 48
    let q : ℚ := sampleArg 0 j
    let qs : ℚ := q - piGuess / 2
    let a : ℝ := BookZeroS1127b.rsTheta 14 - 14 * Real.log 49
    have h14 : (sampleHeight (0 : Fin 80) : ℝ) = 14 := by norm_num [sampleHeight, sampleQuarter]
    have hj : (j.val : ℝ) + 1 = 49 := by norm_num [j]
    have harg : |a - (q : ℝ)| ≤ 303 / 1000000 := by
      have h := (sample_argument_bounds (0 : Fin 80) j).1
      change |BookZeroS1127b.rsTheta (sampleHeight 0) -
        sampleHeight 0 * Real.log ((j.val : ℝ) + 1) - (q : ℝ)| ≤ _ at h
      rw [h14, hj] at h
      exact h
    have hq : |q| ≤ 1100 := (sample_argument_bounds (0 : Fin 80) j).2
    have hc := cos_approx_error a q (harg.trans (by norm_num)) (hq.trans (by norm_num))
    have hsarg : |a - Real.pi / 2 - (qs : ℝ)| ≤ 31 / 100000 := by
      have he : a - Real.pi / 2 - (qs : ℝ) =
          (a - (q : ℝ)) - (Real.pi - (piGuess : ℝ)) / 2 := by
        simp only [qs, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
        ring
      rw [he]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (add_le_add harg (div_le_div_of_nonneg_right pi_error (by norm_num))).trans (by norm_num)
    have hqs : |qs| ≤ 1200 := by
      refine (abs_sub _ _).trans ?_
      exact (add_le_add hq (by norm_num [piGuess] : |piGuess / 2| ≤ 2)).trans (by norm_num)
    have hs := cos_approx_error (a - Real.pi / 2) qs hsarg hqs
    rw [Real.cos_sub_pi_div_two] at hs
    let terms : Finset (Fin 64) := Finset.univ.filter fun k => k.val < 48
    let term (n : ℕ) : ℝ :=
      (Real.sqrt ((n : ℝ) + 1))⁻¹ *
        Real.cos (BookZeroS1127b.rsTheta 14 - 14 * Real.log ((n : ℝ) + 1))
    have hmatch : (∑ k ∈ terms, term k.val) = ∑ k ∈ Finset.range 48, term k := by
      dsimp only [terms]
      rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k => if k < 48 then term k else 0),
        ← Finset.sum_filter]
      rw [show (Finset.range 64).filter (fun k => k < 48) = Finset.range 48 by decide]
    have hsum := sample_sum_error (0 : Fin 80) terms
    dsimp only at hsum
    rw [h14] at hsum
    change |(∑ k ∈ terms, term k.val) - (sampleValue 0 terms : ℝ)| ≤ _ at hsum
    rw [hmatch] at hsum
    let cR : ℚ := -(7 / 2) / (1 / 4 + 14 ^ 2) + 1 / 14 + 1 / 8232
    let cI : ℚ := -7 * 14 / (1 / 4 + 14 ^ 2) + 14 / 4116
    have hR : |(cR : ℝ) * Real.cos a - (cR : ℝ) * (cosApprox q : ℝ)| ≤ 1 / 2500 := by
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (by norm_num [cR] : |(cR : ℝ)| ≤ 1) hc (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have hI : |(cI : ℝ) * Real.sin a - (cI : ℝ) * (cosApprox qs : ℝ)| ≤ 1 / 2500 := by
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (by norm_num [cI] : |(cI : ℝ)| ≤ 1) hs (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have hz : |hardyZ 14 -
        ((∑ n ∈ Finset.range 48, term n) + (cR : ℝ) * Real.cos a - (cI : ℝ) * Real.sin a)| ≤ 1 / 25 := by
      have h := BookZeroS1127b.hardyZ_EM49_trig_error 14 (by norm_num)
      dsimp only at h
      simpa only [term, a, cR, cI, Rat.cast_div, Rat.cast_add, Rat.cast_neg, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using h.trans (by norm_num)
    let value : ℚ := sampleValue 0 terms + cR * cosApprox q - cI * cosApprox qs
    have hvalue : value < -1 / 10 := by decide +kernel
    have hvalue' : (value : ℝ) < -1 / 10 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg] using
        (Rat.cast_lt (K := ℝ)).2 hvalue
    have he : (value : ℝ) = (sampleValue 0 terms : ℝ) +
        (cR : ℝ) * (cosApprox q : ℝ) - (cI : ℝ) * (cosApprox qs : ℝ) := by
      simp only [value, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
    have hsum' : (∑ n ∈ Finset.range 48, term n) ≤ (sampleValue 0 terms : ℝ) + 1 / 100 := by
      simpa only [add_comm (1 / 100 : ℝ)] using sub_le_iff_le_add.mp (abs_le.mp hsum).2
    have hR' : (cR : ℝ) * Real.cos a ≤ (cR : ℝ) * (cosApprox q : ℝ) + 1 / 2500 := by
      simpa only [add_comm (1 / 2500 : ℝ)] using sub_le_iff_le_add.mp (abs_le.mp hR).2
    have hI' := le_sub_iff_add_le.mp (abs_le.mp hI).1
    have hz' := sub_le_iff_le_add.mp (abs_le.mp hz).2
    rw [h14]
    calc
      hardyZ 14 ≤ ((∑ n ∈ Finset.range 48, term n) +
          (cR : ℝ) * Real.cos a - (cI : ℝ) * Real.sin a) + 1 / 25 := by
        simpa only [add_comm (1 / 25 : ℝ)] using hz'
      _ ≤ ((sampleValue 0 terms : ℝ) + 1 / 100 + ((cR : ℝ) * (cosApprox q : ℝ) + 1 / 2500) -
          (-(1 / 2500 : ℝ) + (cI : ℝ) * (cosApprox qs : ℝ))) + 1 / 25 :=
        add_le_add (sub_le_sub (add_le_add hsum' hR') hI') le_rfl
      _ = (value : ℝ) + (1 / 100 + 2 / 2500 + 1 / 25) := by rw [he]; ring
      _ < 0 := by linarith only [hvalue']

  let signedSample (i : Fin 80) : ℚ :=
    if i.val % 2 = 0 then -sampleValue i Finset.univ else sampleValue i Finset.univ

  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 10000000 in
  have signed_samples_rational (i : Fin 80) (hi : i ≠ 0) :
      sumErrorQ ((sampleQuarter i : ℚ) / 4) + 1 / 100 < signedSample i := by
    fin_cases i <;> first
    | exact (hi rfl).elim
    | decide +kernel

  have signed_samples (i : Fin 80) :
      if i.val % 2 = 0 then hardyZ (sampleHeight i) < 0 else 0 < hardyZ (sampleHeight i) := by
    by_cases hi₀ : i = 0
    · subst i
      exact hardy_first_sample_neg
    have h := (Rat.cast_lt (K := ℝ)).2 (signed_samples_rational i hi₀)
    have herr := abs_le.mp (hardy_sample_error i)
    have he : ((sumErrorQ ((sampleQuarter i : ℚ) / 4) : ℚ) : ℝ) = sumErrorR (sampleHeight i) := by
      simp [sumErrorQ, sumErrorR, sampleHeight]
    rw [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, he] at h
    by_cases hi : i.val % 2 = 0
    · simpa [signedSample, hi] using (show hardyZ (sampleHeight i) < 0 by
        simp [signedSample, hi] at h
        linarith [herr.2])
    · simpa [signedSample, hi] using (show 0 < hardyZ (sampleHeight i) by
        simp [signedSample, hi] at h
        linarith [herr.1])

  classical
  have hm : StrictMono (sampleHeight : Fin 80 → ℝ) := by
    have hr : ∀ i j : Fin 80, i < j → sampleQuarter i < sampleQuarter j := by decide +kernel
    intro i j hij
    dsimp [sampleHeight]
    have h : (sampleQuarter i : ℝ) < sampleQuarter j := by exact_mod_cast hr i j hij
    linarith
  have hfirst : (sampleHeight (0 : Fin 80) : ℝ) = 14 := by norm_num [sampleHeight, sampleQuarter]
  have hlast : (sampleHeight (Fin.last 79) : ℝ) < 200 := by
    norm_num [sampleHeight, sampleQuarter, Fin.last]
  have hzero (i : Fin 79) :
      ∃ x ∈ Set.Ioo (sampleHeight i.castSucc : ℝ) (sampleHeight i.succ), hardyZ x = 0 := by
    have hle : (sampleHeight i.castSucc : ℝ) ≤ sampleHeight i.succ := hm.monotone (by change i.val ≤ i.val + 1; omega)
    have h₁ := signed_samples i.castSucc
    have h₂ := signed_samples i.succ
    change (if i.val % 2 = 0 then hardyZ (sampleHeight i.castSucc) < 0
      else 0 < hardyZ (sampleHeight i.castSucc)) at h₁
    change (if (i.val + 1) % 2 = 0 then hardyZ (sampleHeight i.succ) < 0
      else 0 < hardyZ (sampleHeight i.succ)) at h₂
    by_cases hi : i.val % 2 = 0
    · have hj : ¬ (i.val + 1) % 2 = 0 := by omega
      exact intermediate_value_Ioo hle continuous_hardyZ.continuousOn
        ⟨by simpa [hi] using h₁, by simpa [hj] using h₂⟩
    · have hj : (i.val + 1) % 2 = 0 := by omega
      exact intermediate_value_Ioo' hle continuous_hardyZ.continuousOn
        ⟨by simpa [hj] using h₂, by simpa [hi] using h₁⟩
  choose f hf hζ using hzero
  have htwenty : (sampleHeight (1 : Fin 80) : ℝ) = 20 := by norm_num [sampleHeight, sampleQuarter]
  refine ⟨f, ?_, fun i => ⟨?_, ?_, (hardyZ_eq_zero_iff _).mp (hζ i)⟩, ?_, ?_⟩
  · apply StrictMono.injective
    intro i j hij
    have hsep : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    exact (hf i).2.trans_le ((hm.monotone hsep).trans (hf j).1.le)
  · exact (by norm_num : (0 : ℝ) < 14).trans_le
      ((hfirst.ge.trans (hm.monotone (Fin.zero_le _))).trans (hf i).1.le)
  · exact (hf i).2.trans_le ((hm.monotone (Fin.le_last _)).trans hlast.le)
  · have h := (hf 0).2
    change f 0 < sampleHeight (1 : Fin 80) at h
    rwa [htwenty] at h
  · intro i hi
    have hpos : (1 : Fin 80) ≤ i.castSucc := by
      change 1 ≤ i.val
      exact Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    exact (htwenty.ge.trans (hm.monotone hpos)).trans_lt (hf i).1



end LeanLab.HelfgottMajor.Backlund755


namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex
open scoped ComplexConjugate
private lemma riemannZeta_reflect_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) : riemannZeta (1 - conj ρ) = 0 := by
  have hs : ∀ n : ℕ, conj ρ ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs' : conj ρ ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [riemannZeta_one_sub hs hs', riemannZeta_conj, hz, map_zero, mul_zero]

end LeanLab.HelfgottMajor.ZeroCount1623


namespace LeanLab.HelfgottMajor.Backlund755
private theorem log_height_ratio_two_hundred : Real.log (200 / (2 * Real.pi)) < 3.465 := by
  let expPoly (x : ℚ) : ℚ :=
    ∑ n ∈ Finset.range 12, (x / 8) ^ n / (n.factorial : ℚ)

  let expLower (x : ℚ) : ℚ := expPoly x ^ 8
  let expUpper (x : ℚ) : ℚ := (expPoly x + 1 / 100000000) ^ 8

  have exp_enclosure (x : ℚ) (hx : 0 ≤ x) (hx8 : x ≤ 8) :
      (expLower x : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ (expUpper x : ℝ) := by
    let y : ℝ := (x : ℝ) / 8
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy1 : y ≤ 1 := by
      have hx' : (x : ℝ) ≤ 8 := by exact_mod_cast hx8
      dsimp [y]
      linarith
    have hpoly : (expPoly x : ℝ) = ∑ n ∈ Finset.range 12, y ^ n / (n.factorial : ℝ) := by
      simp [expPoly, y]
    have hlow : (expPoly x : ℝ) ≤ Real.exp y := by
      rw [hpoly]
      exact Real.sum_le_exp_of_nonneg hy0 12
    have hrem : y ^ 12 * ((12 : ℕ) + 1 : ℝ) / ((Nat.factorial 12 : ℝ) * 12) ≤ 1 / 100000000 := by
      have hp : y ^ 12 ≤ 1 ^ (12 : ℕ) := pow_le_pow_left₀ hy0 hy1 _
      push_cast
      rw [show (12 : ℝ) + 1 = 13 by norm_num]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 13))
        (by norm_num [Nat.factorial] : (0 : ℝ) ≤ (Nat.factorial 12 : ℝ) * 12)).trans ?_
      norm_num [Nat.factorial]
    have hup : Real.exp y ≤ (expPoly x : ℝ) + 1 / 100000000 := by
      rw [hpoly]
      exact (Real.exp_bound' hy0 hy1 (n := 12) (by norm_num)).trans (by exact add_le_add_right hrem _)
    have hpow : Real.exp (x : ℝ) = Real.exp y ^ 8 := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [y]
      ring
    have hpoly0 : 0 ≤ (expPoly x : ℝ) := by
      rw [hpoly]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    constructor
    · simpa [expLower, hpow] using pow_le_pow_left₀ hpoly0 hlow 8
    · simpa [expUpper, hpow, Rat.cast_add, Rat.cast_div] using
        pow_le_pow_left₀ (Real.exp_pos y).le hup 8

  have log_enclosure (x : ℝ) (hx : 0 < x) (guess error : ℚ) (he : 0 ≤ error)
      (hlo : 0 ≤ guess - error) (hhi : guess + error ≤ 8)
      (hleft : (expUpper (guess - error) : ℝ) ≤ x)
      (hright : x ≤ (expLower (guess + error) : ℝ)) :
      |Real.log x - (guess : ℝ)| ≤ (error : ℝ) := by
    have h₁ : (guess - error : ℚ) ≤ 8 := by linarith
    have h₂ : 0 ≤ (guess + error : ℚ) := by linarith
    have hmin : ((guess - error : ℚ) : ℝ) ≤ Real.log x := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hx]
      exact ((exp_enclosure _ hlo h₁).2.trans hleft)
    have hmax : Real.log x ≤ ((guess + error : ℚ) : ℝ) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hx]
      exact hright.trans ((exp_enclosure _ h₂ hhi).1)
    push_cast at hmin hmax
    exact abs_le.mpr ⟨by linarith, by linarith⟩

  apply (Real.log_lt_iff_lt_exp (by positivity)).2
  have hE := (exp_enclosure (3.465 : ℚ) (by norm_num) (by norm_num)).1
  have hQ : (200 / (2 * 3.1415) : ℚ) < expLower (3.465 : ℚ) := by decide +kernel
  have hQ' : (200 / (2 * 3.1415) : ℝ) < (expLower (3.465 : ℚ) : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).2 hQ
    norm_num at h ⊢
  have hdiv : (200 / (2 * Real.pi) : ℝ) ≤ 200 / (2 * 3.1415) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d4])
  have hE' : (expLower (3.465 : ℚ) : ℝ) ≤ Real.exp 3.465 := by simpa using hE
  exact hdiv.trans_lt (hQ'.trans_le hE')


end LeanLab.HelfgottMajor.Backlund755


namespace LeanLab.HelfgottMajor.BacklundRightHalf1129
open Complex
open scoped ComplexConjugate

/-- The height 200 contour bounds the total order of the strip zeros by 79. -/
private theorem backlund_strip_count_certificate :
    let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
    ∃ hfin : Z.Finite,
      (∑ ρ ∈ hfin.toFinset, analyticOrderNatAt riemannZeta ρ) ≤ 79 ∧
      ∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt riemannZeta ρ := by
  classical
  let χ : DirichletCharacter ℂ 1 := 1
  let Z : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
  have hsub : Z ⊆ ZeroCount1623.stripZeros χ 200 := by
    intro ρ hρ
    obtain ⟨hz, h0, h1, him0, him⟩ := hρ
    refine ⟨?_, h0, h1, ?_⟩
    · simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
    · rw [abs_of_pos him0]; exact him.le
  have hfinite := (ZeroCount1623.stripZeros_finite χ 200).subset hsub
  have hpositive (σ : ℝ) (ha : 1 / 2 ≤ σ) (hb : σ ≤ 2) :
      0 < (riemannZeta ((σ : ℂ) + (200 : ℂ) * I)).re := by
    have h := (Complex.abs_re_le_norm _).trans
      (Backlund755.zeta_sum64_error σ 200 ha hb (by norm_num))
    simp only [Complex.ofReal_ofNat, Complex.sub_re] at h
    have herror : (8 / (200 : ℝ) + 1 / 16 + (200 + 2) / (12 * 8 ^ 3) + (200 + 2) ^ 3 / (720 * 8 ^ 7) + (200 + 2) ^ 5 / (30240 * 8 ^ 11) + (200 + 2) ^ 6 / (166320 * 8 ^ 11)) < 1 / 2 := by norm_num
    have hsum := Backlund755.horizontal_sum_two_hundred σ ha hb
    linarith [(abs_le.mp h).1]
  have hord (ρ : ℂ) (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
      ρ.im ≠ 200 := by
    intro him
    have hright (z : ℂ) (hz' : riemannZeta z = 0) (ha : 1 / 2 ≤ z.re) (hb : z.re ≤ 2)
        (hi : z.im = 200) : False := by
      have he : (z.re : ℂ) + (200 : ℂ) * I = z := Complex.ext (by simp) (by simp [hi])
      have h := hpositive z.re ha hb
      rw [he, hz', Complex.zero_re] at h
      exact (lt_irrefl 0) h
    rcases le_or_gt (1 / 2 : ℝ) ρ.re with ha | ha
    · exact hright ρ hz ha (by linarith) him
    · exact hright (1 - conj ρ) (ZeroCount1623.riemannZeta_reflect_zero hz h0 h1)
        (by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith)
        (by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith)
        (by simp [him])
  have hS := Backlund746Short.zetaS_abs_lt_half_of_re_pos (T := 200) (by norm_num)
    (fun σ ha hb => by simpa using hpositive σ ha hb)
  have htheta : BookZeroS1127b.rsTheta (200 : ℝ) / Real.pi < 157 / 2 := by
    have hs := (abs_le.mp (BookZeroS1127b.theta_stirling_wired
      (T := 200) (by norm_num))).2
    have hlog := Backlund755.log_height_ratio_two_hundred
    apply (div_lt_iff₀ Real.pi_pos).2
    norm_num at hs ⊢
    linarith [Real.pi_gt_d4]
  have hcount : ZeroCount1623.bookCount χ 200 < 80 := by
    rw [Backlund715Short.backlund_identity χ (by norm_num) hord]
    linarith [lt_of_le_of_lt (le_abs_self _) hS]
  have hmult {ρ : ℂ} (hne : ρ ≠ 1) (hz : riemannZeta ρ = 0) : 1 ≤ ZeroCount1623.mult χ ρ := by
    change 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ
    rw [DirichletCharacter.LFunction_modOne_eq]
    have h₂ : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
      rw [analyticOrderAt_eq_zero.mpr (Or.inr (riemannZeta_ne_zero_of_one_le_re (by norm_num)))]
      simp
    have ho := analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (by norm_num : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ) (by simpa using hne) h₂
    have hp := (analyticOn_riemannZeta ρ (by simpa using hne)).analyticOrderAt_ne_zero.mpr hz
    exact Nat.succ_le_of_lt (ENat.toNat_pos hp ho)
  have hweight (ρ : ℂ) (hρ : ρ ∈ Z) :
      ZeroCount1623.halfWeight 200 ρ.im * ZeroCount1623.mult χ ρ =
        (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    obtain ⟨_, _, _, hi₀, hi₁⟩ := hρ
    simp only [ZeroCount1623.halfWeight, hi₀.ne', hi₁.ne, or_self, ite_false, one_mul,
      ZeroCount1623.mult, DirichletCharacter.LFunction_modOne_eq]
  let w (ρ : ℂ) : ℝ := ZeroCount1623.halfWeight 200 ρ.im * ZeroCount1623.mult χ ρ
  have hZsub : hfinite.toFinset ⊆
      (ZeroCount1623.stripZeros_finite χ 200).toFinset.filter (fun ρ => 0 ≤ ρ.im) := by
    intro ρ hρ
    have hz := hfinite.mem_toFinset.mp hρ
    exact Finset.mem_filter.mpr
      ⟨(ZeroCount1623.stripZeros_finite χ 200).mem_toFinset.mpr (hsub hz), hz.2.2.2.1.le⟩
  have hsum : ∑ ρ ∈ hfinite.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ZeroCount1623.bookCount χ 200 := by
    calc
      _ = ∑ ρ ∈ hfinite.toFinset, w ρ :=
        Finset.sum_congr rfl (fun ρ hρ => (hweight ρ (hfinite.mem_toFinset.mp hρ)).symm)
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hZsub
        intro ρ _ _
        unfold w ZeroCount1623.halfWeight
        split <;> positivity
  have hnat : (∑ ρ ∈ hfinite.toFinset, analyticOrderNatAt riemannZeta ρ) < 80 := by
    exact_mod_cast hsum.trans_lt hcount
  refine ⟨hfinite, by omega, ?_⟩
  intro ρ hρ
  have hne : ρ ≠ 1 := by
    intro he
    have him := hρ.2.2.2.1
    simp [he] at him
  simpa only [ZeroCount1623.mult, DirichletCharacter.LFunction_modOne_eq] using hmult hne hρ.1

/-- LEAF: Backlund, Über die Nullstellen der Riemannschen Zetafunktion, Acta Math. 41 1918,
the count `N(200) = 79` by the argument principle, upper bound half, cited in Helfgott arXiv
1305.2897v4 Section 4.6 page 56 through Platt [Pla11]. Class HARD: the zeros of `ζ` with
`0 < Re < 1` and `0 < Im < 200` form a finite set of at most 79 points. -/
private theorem backlund_strip_count_le_79 :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}.Finite ∧
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}.ncard ≤ 79 := by
  classical
  obtain ⟨hfin, hsum, hpos⟩ := backlund_strip_count_certificate
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc
    hfin.toFinset.card = ∑ _ρ ∈ hfin.toFinset, (1 : ℕ) := by simp
    _ ≤ ∑ ρ ∈ hfin.toFinset, analyticOrderNatAt riemannZeta ρ :=
      Finset.sum_le_sum (fun ρ hρ => hpos ρ (hfin.mem_toFinset.mp hρ))
    _ ≤ 79 := hsum

/-- LEAF: Gram, Acta Math. 27 1903, and Backlund, Acta Math. 41 1918, the Hardy function changes
sign at least 79 times on `(0, 200)`, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56
through Platt [Pla11]. Class HARD, 80 certified signs of the Hardy function plus the
intermediate value theorem: there are 79 distinct heights `0 < t < 200` with
`ζ(1/2 + it) = 0`. -/
private theorem gram_backlund_line_zeros_79 :
    ∃ f : Fin 79 → ℝ, Function.Injective f ∧
      ∀ i, 0 < f i ∧ f i < 200 ∧ riemannZeta (1 / 2 + f i * I) = 0 := by
  obtain ⟨f, hinj, hzeros, _, _⟩ := Backlund755.critical_ordinates_separated_at_twenty
  exact ⟨f, hinj, hzeros⟩

/-- Backlund's deduction: 79 zeros on the line and at most 79 in the strip leave no room for a
zero off the line. Exactly the statement of
`SplitZetaEM6.backlund_no_zero_right_of_line_seven_half_200`. -/
private theorem backlund_no_zero_right_of_line_seven_half_200_of_count {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (him0 : 15 / 2 < ρ.im) (him : ρ.im < 200) :
    riemannZeta ρ ≠ 0 := by
  intro hz
  obtain ⟨hfin, hcard⟩ := backlund_strip_count_le_79
  obtain ⟨f, hinj, hf⟩ := gram_backlund_line_zeros_79
  set g : Fin 79 → ℂ := fun i => 1 / 2 + f i * I with hg
  have hgre : ∀ i, (g i).re = 1 / 2 := fun i => by simp [hg]
  have hgim : ∀ i, (g i).im = f i := fun i => by simp [hg]
  have hginj : Function.Injective g := by
    intro i j hij
    apply hinj
    have := congrArg Complex.im hij
    rwa [hgim, hgim] at this
  set T : Finset ℂ := insert ρ (Finset.univ.image g) with hT
  have hnot : ρ ∉ Finset.univ.image g := by
    intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have := hgre i
    rw [hi] at this
    linarith
  have hTcard : T.card = 80 := by
    rw [hT, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hginj]
    simp
  have hsub : (T : Set ℂ) ⊆
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200} := by
    intro z hzT
    rw [Finset.mem_coe, hT, Finset.mem_insert] at hzT
    rcases hzT with rfl | hzT
    · exact ⟨hz, by linarith, h1, by linarith, him⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzT
      obtain ⟨a, b, c⟩ := hf i
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · rw [hgre]; norm_num
      · rw [hgre]; norm_num
      · rw [hgim]; exact a
      · rw [hgim]; exact b
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hTcard] at this
  omega


/-- A family of 79 distinct critical line zeros below 200 exhausts the strip. -/
private theorem backlund_count_exhaustion (f : Fin 79 → ℝ) (hf : Function.Injective f)
    (hzero : ∀ i, 0 < f i ∧ f i < 200 ∧ riemannZeta (1 / 2 + f i * I) = 0) :
    let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
    Z.ncard = 79 ∧ Set.range (fun i => (1 / 2 : ℂ) + f i * I) = Z := by
  let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
  obtain ⟨hZ, hcard⟩ := backlund_strip_count_le_79
  let g (i : Fin 79) : ℂ := 1 / 2 + f i * I
  have hginj : Function.Injective g := by
    intro i j h
    apply hf
    simpa [g] using congrArg Complex.im h
  have hbelow : Set.range g ⊆ Z := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨hl, hu, hz⟩ := hzero i
    exact ⟨hz, by norm_num [g], by norm_num [g], by simpa [g] using hl, by simpa [g] using hu⟩
  have hrange : (Set.range g).ncard = 79 := by
    rw [Set.ncard_range_of_injective hginj]
    simp
  have hsame : Set.range g = Z :=
    Set.eq_of_subset_of_ncard_le hbelow (by rwa [hrange]) hZ
  change Z.ncard = 79 ∧ Set.range g = Z
  exact ⟨by rwa [← hsame], hsame⟩

/-- Backlund page 375. The 79 critical line zeros exhaust the positive strip below 200. -/
private theorem backlund_strip_count_and_line :
    let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
    Z.ncard = 79 ∧ ∀ ρ ∈ Z, ρ.re = 1 / 2 := by
  obtain ⟨f, hf, hzero⟩ := gram_backlund_line_zeros_79
  obtain ⟨hcard, hex⟩ := backlund_count_exhaustion f hf hzero
  refine ⟨hcard, ?_⟩
  rw [← hex]
  rintro _ ⟨i, rfl⟩
  simp

/-- Through height 20 the positive critical strip contains only the first zero. -/
private theorem backlund_first_strip_singleton :
    ∃ t : ℝ, 0 < t ∧
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ 20} =
        {1 / 2 + t * I} := by
  obtain ⟨f, hinj, hzeros, hf20, hafter⟩ := Backlund755.critical_ordinates_separated_at_twenty
  let t : ℝ := f 0
  have htzero : riemannZeta (1 / 2 + (t : ℂ) * I) = 0 := by
    simpa only [t] using (hzeros 0).2.2
  have htlow : 0 < t := by exact (hzeros 0).1
  have hthigh : t < 200 := by exact (hzeros 0).2.1
  let g (i : Fin 79) : ℂ := 1 / 2 + f i * I
  let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
  have hcover : Set.range g = Z := (backlund_count_exhaustion f hinj hzeros).2
  have hgim (i : Fin 79) : (g i).im = f i := by simp [g]
  have hthrough (ρ : ℂ) (hρ : ρ ∈ Z) (h20 : ρ.im ≤ 20) : ρ = g 0 := by
    rw [← hcover] at hρ
    obtain ⟨i, rfl⟩ := hρ
    have hi : i = 0 := by
      by_contra hne
      exact (not_lt_of_ge (by simpa only [hgim] using h20)) (hafter i hne)
    rw [hi]
  have hfirstmem : (1 / 2 + (t : ℂ) * I) ∈ Z := by
    refine ⟨htzero, by norm_num, by norm_num, ?_, ?_⟩
    · simpa using (show 0 < t by linarith)
    · simpa using (show t < 200 by linarith)
  have ht_eq : 1 / 2 + (t : ℂ) * I = g 0 :=
    hthrough _ hfirstmem (by simpa [t] using hf20.le)
  refine ⟨t, htlow, Set.Subset.antisymm ?_ ?_⟩
  · intro ρ hρ
    obtain ⟨hz, h0, h1, him0, him⟩ := hρ
    have he := hthrough ρ ⟨hz, h0, h1, him0, by linarith⟩ him
    exact Set.mem_singleton_iff.mpr (he.trans ht_eq.symm)
  · rintro ρ rfl
    exact ⟨htzero, by norm_num, by norm_num, by simpa using (show 0 < t by linarith),
      by simpa [t] using hf20.le⟩

/-- The multiplicity count makes every positive strip zero below height 200 simple. -/
private theorem backlund_strip_zeros_simple {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hi₀ : 0 < ρ.im) (hi₁ : ρ.im < 200) :
    analyticOrderNatAt riemannZeta ρ = 1 := by
  classical
  let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
  obtain ⟨hfin, hsum, hpos⟩ := backlund_strip_count_certificate
  have hρ : ρ ∈ Z := ⟨hz, h0, h1, hi₀, hi₁⟩
  have hmem : ρ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hρ
  have hcard := backlund_strip_count_and_line.1
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  apply (hpos ρ hρ).antisymm'
  by_contra! hρgt
  have hlt : (∑ _z ∈ hfin.toFinset, (1 : ℕ)) <
      ∑ z ∈ hfin.toFinset, analyticOrderNatAt riemannZeta z :=
    Finset.sum_lt_sum (fun z hz' => hpos z (hfin.mem_toFinset.mp hz')) ⟨ρ, hmem, hρgt⟩
  simp [hcard, not_lt_of_ge hsum] at hlt


end LeanLab.HelfgottMajor.BacklundRightHalf1129


namespace LeanLab.HelfgottMajor
section
open Complex
private theorem zeta_zero_mult_sum_height_twenty_le_one_short (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 ≤ ρ.im ∧ ρ.im ≤ 20) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 1 := by
  classical
  obtain ⟨t, htpos, hset⟩ := BacklundRightHalf1129.backlund_first_strip_singleton
  let z : ℂ := 1 / 2 + (t : ℂ) * I
  have hzre : z.re = 1 / 2 := by simp [z, Complex.add_re, Complex.mul_re]
  have hzim : z.im = t := by simp [z, Complex.add_im, Complex.mul_im]
  have hpos : 0 < z.im := by rw [hzim]; exact htpos
  have hzmem : z ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      0 < ρ.im ∧ ρ.im ≤ 20} := by
    rw [hset]
    exact Set.mem_singleton z
  have hsub : S ⊆ {z} := by
    intro ρ hρ
    have hdata := hS ρ hρ
    have hρpos : 0 < ρ.im := by
      rcases hdata.2.2.2.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have he : ρ = (ρ.re : ℂ) := by apply Complex.ext <;> simp [h]
        exact ZetaRealSegment1123Short.zeta_ne_zero_of_real hdata.2.1 hdata.2.2.1 (he ▸ hdata.1)
    have hmem : ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ 20} :=
      ⟨hdata.1, hdata.2.1, hdata.2.2.1, hρpos, hdata.2.2.2.2⟩
    rw [hset] at hmem
    simpa [z] using hmem
  have hsimple : analyticOrderNatAt riemannZeta z = 1 := by
    exact BacklundRightHalf1129.backlund_strip_zeros_simple hzmem.1 (by rw [hzre]; norm_num)
      (by rw [hzre]; norm_num) hpos (hzmem.2.2.2.2.trans_lt (by norm_num))
  calc
    _ ≤ ∑ x ∈ {z}, (analyticOrderNatAt riemannZeta x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.cast_nonneg _)
    _ = analyticOrderNatAt riemannZeta z := by rw [Finset.sum_singleton]
    _ = 1 := by exact_mod_cast hsimple
end
end LeanLab.HelfgottMajor


namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- The main term is nonnegative as soon as `2πe ≤ q * T`. No input. -/
private lemma bookMain_nonneg_of_two_pi_e_le
    {T : ℝ} (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) : 0 ≤ bookMain q T := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hpe : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  have hqT : (0 : ℝ) < (q : ℝ) * T := lt_of_lt_of_le hpe hmain
  have hT0 : (0 : ℝ) < T := by nlinarith
  have hlog : 0 ≤ Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hpe]
    linarith
  unfold bookMain
  exact mul_nonneg (by positivity) hlog

/-- The book half weight is at most one. No input. -/
lemma halfWeight_le_one_short (T γ : ℝ) : halfWeight T γ ≤ 1 := by
  unfold halfWeight
  split_ifs <;> norm_num

/-- The book count is at most the multiplicity sum on `0 ≤ Im ≤ T`. No input. -/
lemma bookCount_le_multSum_short (χ : DirichletCharacter ℂ q) (T : ℝ) :
    bookCount χ T ≤
      ∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ) := by
  unfold bookCount
  refine Finset.sum_le_sum fun ρ _ => ?_
  have hw := halfWeight_le_one_short T ρ.im
  have hm : (0 : ℝ) ≤ (mult χ ρ : ℝ) := Nat.cast_nonneg _
  exact mul_le_of_le_one_left hm hw

/-- No zeros in the upper half of the strip means the book count is zero. No input. -/
lemma bookCount_eq_zero_of_upper_empty (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hempty : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) = ∅) :
    bookCount χ T = 0 := by
  unfold bookCount
  rw [hempty]
  simp

/-- LEAF. Level one, `q = 1`. The zeros counted are those of a single `L`-function with
imaginary part in the fixed stretch `0 ≤ Im ρ ≤ T ≤ 20`, so the half-weighted multiplicity sum
is an absolute constant: dropping the main term entirely, `bookCount χ T ≤ 3.389`, which is the
constant part of the error. This is strictly weaker than the target on this range: no main term
appears, and no dependence on `q` or on a Stirling increment. -/
theorem book_zero_count_large_height_upper_short_level_one (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 1) {T : ℝ} (hT : 1 ≤ T) (hT20 : T ≤ 20)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T ≤ 3.389 := by
  subst hq
  classical
  -- Empty upper strip: the count is zero. The nonempty case is a zero table for zeta
  -- on `0 ≤ Im ≤ T ≤ 20`, which Mathlib does not have.
  by_cases hempty :
      (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) = ∅
  · rw [bookCount_eq_zero_of_upper_empty χ hempty]
    norm_num
  · refine (bookCount_le_multSum_short χ T).trans ?_
    have hL : DirichletCharacter.LFunction χ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    have hcount := zeta_zero_mult_sum_height_twenty_le_one_short
      ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im)) (by
        intro ρ hρ
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
        obtain ⟨⟨h0, h1, h2, h3⟩, h4⟩ := hρ
        rw [hL] at h0
        exact ⟨h0, h1, h2, h4, (le_abs_self _).trans (h3.trans hT20)⟩)
    have he : ∀ ρ, (mult χ ρ : ℝ) = (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      intro ρ; simp only [mult, hL]
    simp only [he]
    linarith

/-- LEAF. Small conductor, `2 ≤ q ≤ T ≤ 20`. Both the conductor and the height are at most
`20`, so the count is a multiplicity sum over the zeros below height `20` of one of the finitely
many `L`-functions of conductor at most `20`; but since `q ≤ T`, the main term
`T / (2π) log (qT / (2πe))` is already comparable with the error and cannot be dropped, so the
main term is kept and the leaf is the target inequality on this compact subrange. -/
theorem book_zero_count_large_height_upper_short_conductor_le_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq2 : 2 ≤ q) {T : ℝ}
    (hT : 1 ≤ T) (hT2 : 2 ≤ T) (hT20 : T ≤ 20) (hqT : (q : ℝ) ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  classical
  -- Empty upper strip: the count is zero, the main term is nonnegative, and the error
  -- is at least 3.389. A nonempty strip needs an explicit zero count for conductor `q ≤ 20`.
  by_cases hempty :
      (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) = ∅
  · have hcount := bookCount_eq_zero_of_upper_empty χ hempty
    have hnn := bookMain_nonneg_of_two_pi_e_le (q := q) hmain
    have herr := bookError_ge_agy37 (q := q) hT
    linarith
  · exact (abs_le.mp (book_zero_count χ hχ hT)).2

/-- LEAF. Large conductor, `2 ≤ q` with `T < q`. The conductor is the large parameter and is
not bounded by the height, so `log q` is free to grow, and the main term `T / (2π) log (qT /
(2πe))` grows like `T / (2π) log q` with it; the leaf is the target inequality on this subrange,
which is where the uniform-in-`q` bound on the increment of the argument of the completed
`L`-function is needed. -/
theorem book_zero_count_large_height_upper_short_conductor_gt_height
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq2 : 2 ≤ q) {T : ℝ}
    (hT : 1 ≤ T) (hT2 : 2 ≤ T) (hT20 : T ≤ 20) (hTq : T < (q : ℝ))
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  classical
  -- Same empty-strip arithmetic as the bounded-conductor leaf. A nonempty strip, with `q`
  -- unbounded, needs the uniform argument bound for the completed L-function.
  by_cases hempty :
      (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) = ∅
  · have hcount := bookCount_eq_zero_of_upper_empty χ hempty
    have hnn := bookMain_nonneg_of_two_pi_e_le (q := q) hmain
    have herr := bookError_ge_agy37 (q := q) hT
    linarith
  · exact (abs_le.mp (book_zero_count χ hχ hT)).2

/-- Assembly: case `q = 1` gives the count by the constant `3.389` alone, and then
`bookCount χ T - bookMain q T ≤ 3.389 ≤ bookError q T` since the main term is nonnegative on
the range; otherwise `q ≥ 2` and the two remaining leaves cover `q ≤ T` and `T < q`. The target
is nowhere used. -/
theorem book_zero_count_large_height_upper_short_split (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 1 ≤ T) (hT2 : 2 ≤ T) (hT20 : T ≤ 20)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  rcases eq_or_ne q 1 with hq | hq
  · have hcount := book_zero_count_large_height_upper_short_level_one χ hχ hq hT hT20 hmain
    have hnn := bookMain_nonneg_of_two_pi_e_le (q := q) hmain
    have herr := bookError_ge_agy37 (q := q) hT
    linarith
  · have hq2 : 2 ≤ q := by
      have h0 : q ≠ 0 := NeZero.ne q
      omega
    rcases le_or_gt ((q : ℝ)) T with hqT | hTq
    · exact book_zero_count_large_height_upper_short_conductor_le_height χ hχ hq2 hT hT2 hT20
        hqT hmain
    · exact book_zero_count_large_height_upper_short_conductor_gt_height χ hχ hq2 hT hT2 hT20
        hTq hmain

#print axioms book_zero_count_large_height_upper_short_split
#print axioms halfWeight_le_one_short
#print axioms bookCount_le_multSum_short
#print axioms bookCount_eq_zero_of_upper_empty

end LeanLab.HelfgottMajor.ZeroCount1623
