import LeanLab.HelfgottMajor.BookZeroS1127
import LeanLab.HelfgottMajor.Prep1122BinetSplit
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
import LeanLab.PNTPort.ZetaZeros.LogDerivZero
import Mathlib

/-!
# Split of `BookZeroS1127.book_362_weak`, book display 3.62, burst-20261127, S1

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, the derivation of
display 3.62: the argument principle on the contour C gives N of T as one over 2 pi times the
change of argument of s times s minus 1, of pi to the minus s over 2, of Gamma of s over 2 and of
zeta; the first two are 2 pi and minus T log pi, the Gamma part is Stirling 3.41, the zeta part is
S of T. Written with the Riemann Siegel theta function, theta of T = Im log Gamma of 1/4 + iT/2
minus T/2 log pi, this is N of T = theta of T over pi + 1 + S of T.

Two LEAFs:
* `backlund_362`, the argument principle step, the exact identity, HARD.
* `theta_stirling`, the Stirling step, HARD, stated with the classical coefficient 1/48 and a
  remainder 0.002 over T cubed; mpmath gives the remainder as 0.0012 over T cubed from T = 14 on.
`book_362_weak` is PROVED from them as `book_362_weak_of`.

PROOF OF `theta_stirling`, burst S1, this chat: the split of `theta_stirling` into `theta_limit`
and `digamma_line`, assembled as `theta_stirling_of`, is transplanted verbatim from
`LeanLab/HelfgottMajor/BookZeroS1127c.lean` (same paper, sorry-free, on main), together with its
Binet formula input `Prep1122BinetSplit.binet_formula` (sorry-free, imports Mathlib only). The one
import `LeanLab.HelfgottMajor.Prep1122BinetSplit` is the single import exception of the unit;
`theta_stirling` then follows from `theta_stirling_of`. `backlund_362` is untouched and open.

PROGRESS ON `backlund_362`, burst S1-04 second pass: the argument principle on a
rectangle in the residue form `rect_logDeriv_eq_sum_mult` (proved in
`HelfgottMajor/SPLIT_strip_count_at_one_le_explicit.lean`, its two LEAFs unused) is transplanted
here as private lemmas, together with `analytic_xi`/`xi_eq_completed` for
`xi = s(s-1) Lambda(s)/2`, and the logarithmic derivative of the completed gamma factor
(`logDeriv_GammaR`). Two further imports, each with a sorry-free Mathlib-only closure:
`LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles` and `LeanLab.PNTPort.ZetaZeros.LogDerivZero`.

PROOF OF `backlund_362`, written on branch `omos/HelfgottMajor-BookZeroS1127b-c` and carried here
unchanged: the rectangle runs from -1 - iT to 2 + iT, the functional equation of zeta reflects its
left edge onto its right edge, and the argument principle on `xi` gives the count with the
multiplicity, twice `bookCount` by the conjugation pairing; the gamma factor of the reflection
supplies theta of T and the pole of zeta at 1 supplies the constant one. The verifying chat
compiled this file and read `#print axioms` for `backlund_362`, `theta_stirling` and
`book_362_weak_of`: propext, Classical.choice, Quot.sound, no `sorryAx`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127b
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroS1127
open Complex

/-- The Riemann Siegel theta function, theta of T = Im log Gamma of 1/4 + iT/2 minus T/2 log pi
with the branch continuous from theta of 0 = 0, written as the integral of its derivative, one half
of the real part of the digamma function at 1/4 + it/2, minus one half log pi. Book Part I page 73
uses it through 2 Im log Gamma of iT/2 + 1/4, the Gamma part of the change of argument on C. -/
noncomputable def rsTheta (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2) -
    T / 2 * Real.log Real.pi

/-! ### Argument principle on a rectangle, and the completed xi function

Transplanted verbatim (as private lemmas) from
`LeanLab/HelfgottMajor/SPLIT_strip_count_at_one_le_explicit.lean`, where these four
theorems are proved; that file's own two LEAFs (`border_zero_free`,
`border_norm_logDeriv_le`) are not used here. `analyticAt_xi`, `xi_eq_completed` and
`logDeriv_GammaR` are written in this chat. No `def` is introduced: `xi` is always written out as
`fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2`. -/

section ArgumentPrinciple
open Real MeasureTheory Set Filter
open scoped Topology Interval
open LeanLab.PNTPort.ZetaZeros (tendsto_mul_logDeriv)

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

/-! ### The completed xi function, written out (no `def`) -/

/-- `xi s = s(s-1) Lambda s / 2` in the entire form `s(s-1) Lambda_0 s / 2 + 1/2` that
`completedRiemannZeta_eq` gives; analytic everywhere. -/
private theorem analyticAt_xi (u : ℂ) :
    AnalyticAt ℂ (fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) u := by
  have h0 : AnalyticAt ℂ completedRiemannZeta₀ u := differentiable_completedZeta₀.analyticAt u
  have hid : AnalyticAt ℂ (fun s : ℂ => s) u := analyticAt_id
  have hone : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) u := analyticAt_const
  have h1 : AnalyticAt ℂ (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s + 1) u :=
    ((hid.mul (hid.sub hone)).mul h0).add hone
  exact h1.div_const (c := 2)

/-- Off `0` and `1` the entire form is `s(s-1) Lambda s / 2`. -/
private theorem xi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 = s * (s - 1) * completedRiemannZeta s / 2 := by
  rw [completedRiemannZeta_eq]
  have h10 : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp
  ring

/-- The logarithmic derivative of the completed gamma factor `π^(-s/2) Gamma(s/2)`. -/
private theorem logDeriv_GammaR {s : ℂ} (hs : 0 < (s / 2).re) :
    logDeriv Complex.Gammaℝ s
      = -(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpiC : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) := by
    rw [← Complex.ofReal_log (le_of_lt Real.pi_pos)]
  have hcpow_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; exact Or.inl hpi
  have h1 : HasDerivAt (fun u : ℂ => -u / 2) (-1 / 2 : ℂ) s := by
    simpa using ((hasDerivAt_id s).neg : HasDerivAt (fun u : ℂ => -u) (-1) s).div_const (2 : ℂ)
  have hd1 : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) s :=
    (h1.const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi)).differentiableAt
  have hA : logDeriv (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) s
      = -(Real.log Real.pi : ℂ) / 2 := by
    have hd := h1.const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi)
    rw [logDeriv_apply, hd.deriv, hpiC]
    field_simp
  have hg : DifferentiableAt ℂ (fun u : ℂ => u / 2) s := by fun_prop
  have hd2 : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
    refine Complex.differentiableAt_Gamma _ (fun m h => ?_)
    have hr : (s / 2).re = -(m : ℝ) := by
      have := congrArg Complex.re h
      simpa using this
    rw [hr] at hs
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hdg : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) s := hd2.comp s hg
  have hB : logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) s
      = Complex.digamma (s / 2) / 2 := by
    have hcomp := logDeriv_comp (f := Complex.Gamma) (g := fun u : ℂ => u / 2) hd2 hg
    simp only [Function.comp_def] at hcomp
    have hderiv : deriv (fun u : ℂ => u / 2) s = 1 / 2 :=
      ((hasDerivAt_id s).div_const (2 : ℂ)).deriv
    rw [hcomp, hderiv, Complex.digamma_def]
    ring
  have hne2 : (fun u : ℂ => Complex.Gamma (u / 2)) s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hs
  have hprod : Complex.Gammaℝ
      = (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) * (fun u : ℂ => Complex.Gamma (u / 2)) := by
    funext u
    exact Complex.Gammaℝ_def u
  rw [hprod, logDeriv_mul s hcpow_ne hne2 hd1 hdg, hA, hB]

end ArgumentPrinciple

section BookZeroS1127bHelpers

/-! ### Conjugation and functional-equation symmetries of xi -/

open Real Filter Topology MeasureTheory
open scoped ComplexConjugate

set_option maxHeartbeats 1000000 in
private theorem deriv_conj_conj' (f : ℂ → ℂ) (p : ℂ) :
    deriv (fun z => conj (f (conj z))) (conj p) = conj (deriv f p) := by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  · rfl
  simp

private theorem conj_two : conj (2 : ℂ) = 2 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]

private theorem cpow_pi_conj (s : ℂ) :
    conj ((Real.pi : ℂ) ^ (-(conj s) / 2)) = (Real.pi : ℂ) ^ (-s / 2) := by
  have hpi : (Real.pi : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact fun h => Real.pi_ne_zero h.symm
  have hexp : -(conj s) / 2 = conj (-(s / 2)) := by
    rw [map_neg, map_div₀, conj_two]; ring
  have key := congrArg conj (Complex.cpow_conj (x := (Real.pi : ℂ)) (n := -(s / 2)) hpi)
  simp only [Complex.conj_ofReal, conj_conj] at key
  rw [hexp, key, show -(s / 2) = -s / 2 by ring]

private theorem GammaR_conj (s : ℂ) : conj (Complex.Gammaℝ (conj s)) = Complex.Gammaℝ s := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
  congr 1
  · exact cpow_pi_conj s
  · have h : conj s / 2 = conj (s / 2) := by rw [map_div₀, conj_two]
    rw [h, Complex.Gamma_conj, conj_conj]

private theorem zeta_conj' (s : ℂ) : conj (riemannZeta (conj s)) = riemannZeta s := by
  rw [riemannZeta_conj, conj_conj]

set_option maxHeartbeats 1000000 in
private theorem completedRiemannZeta₀_conj {s : ℂ} (hs : 0 < s.re) :
    conj (completedRiemannZeta₀ (conj s)) = completedRiemannZeta₀ s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hc0 : conj s ≠ 0 := by simpa using hs0
  have hΓ : Complex.Gammaℝ (conj s) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using hs)
  have hΓs : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hL : completedRiemannZeta₀ (conj s)
      = completedRiemannZeta (conj s) + 1 / conj s + 1 / (1 - conj s) := by
    have h := completedRiemannZeta_eq (conj s)
    rw [h]; ring
  have hLs : completedRiemannZeta₀ s
      = completedRiemannZeta s + 1 / s + 1 / (1 - s) := by
    have h := completedRiemannZeta_eq s
    rw [h]; ring
  have hLam : completedRiemannZeta (conj s) = riemannZeta (conj s) * Complex.Gammaℝ (conj s) := by
    rw [riemannZeta_def_of_ne_zero hc0]
    exact (div_mul_cancel₀ _ hΓ).symm
  have hLams : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0]
    exact (div_mul_cancel₀ _ hΓs).symm
  rw [hL, hLs, hLam, hLams, map_add, map_add, map_mul, zeta_conj', GammaR_conj]
  simp [map_div₀]

private theorem xi_conj {s : ℂ} (hs : 0 < s.re) :
    conj ((conj s * (conj s - 1) * completedRiemannZeta₀ (conj s) + 1) / 2)
      = (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 := by
  simp only [map_div₀, map_add, map_mul, map_sub, map_one, conj_conj, conj_two,
    completedRiemannZeta₀_conj hs]

set_option maxHeartbeats 1000000 in
private theorem deriv_xi_conj {s : ℂ} (hs : 0 < s.re) :
    deriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (conj s)
      = conj (deriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s) := by
  rw [← deriv_conj_conj' (f := fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 (conj s) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hs)
  filter_upwards [hopen] with z hz
  exact (xi_conj hz).symm

private theorem xi_one_sub (s : ℂ) :
    ((1 - s) * ((1 - s) - 1) * completedRiemannZeta₀ (1 - s) + 1) / 2
      = (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 := by
  rw [completedRiemannZeta₀_one_sub]; ring

set_option maxHeartbeats 1000000 in
private theorem deriv_xi_one_sub (s : ℂ) :
    deriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (1 - s)
      = - deriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s := by
  have hd : ∀ z : ℂ, DifferentiableAt ℂ
      (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) z :=
    fun z => (analyticAt_xi z).differentiableAt
  have h1 : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      (deriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (1 - s)) (1 - s) :=
    (hd (1 - s)).hasDerivAt
  have h3 := h2.comp s h1
  simp only [Function.comp_def] at h3
  have hfun : (fun z : ℂ => ((1 - z) * ((1 - z) - 1) * completedRiemannZeta₀ (1 - z) + 1) / 2)
      = (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) := by
    funext z; exact xi_one_sub z
  rw [hfun] at h3
  have h4 : deriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s
      = deriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (1 - s) * (-1) := h3.deriv
  rw [h4]; ring

private theorem logDeriv_xi_one_sub (s : ℂ) :
    logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (1 - s)
      = - logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s := by
  rw [logDeriv_apply, logDeriv_apply, deriv_xi_one_sub, neg_div, xi_one_sub]

private theorem logDeriv_xi_conj {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (conj s)
      = conj (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s) := by
  have h1 := xi_conj (s := s) hs
  have h2 : (conj s * (conj s - 1) * completedRiemannZeta₀ (conj s) + 1) / 2
      = conj ((s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) := by
    rw [← h1, conj_conj]
  rw [logDeriv_apply, logDeriv_apply, deriv_xi_conj hs, h2]
  conv_rhs => rw [map_div₀]

/-! ### The product form of xi and its logarithmic derivative -/

set_option maxHeartbeats 1000000 in
private theorem xi_eq_prod {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
      = s * (s - 1) * Complex.Gammaℝ s * riemannZeta s / 2 := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  rw [xi_eq_completed h0 h1, riemannZeta_def_of_ne_zero h0]
  field_simp

set_option maxHeartbeats 1000000 in
private theorem differentiableAt_GammaR {s : ℂ} (hs : Complex.Gammaℝ s ≠ 0) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hinv : DifferentiableAt ℂ (fun z => (Complex.Gammaℝ z)⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv.differentiableAt
  have h := hinv.inv (inv_ne_zero hs)
  have h' : (fun z => (Complex.Gammaℝ z)⁻¹)⁻¹ = Complex.Gammaℝ := by
    funext z; exact inv_inv _
  rwa [h'] at h

set_option maxHeartbeats 2000000 in
private theorem logDeriv_xi_split {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s
      = 1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2
        + Complex.digamma (s / 2) / 2 + logDeriv riemannZeta s := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hne1 : s * (s - 1) ≠ 0 := mul_ne_zero h0 h1'
  have hne2 : s * (s - 1) * Complex.Gammaℝ s ≠ 0 := mul_ne_zero hne1 hΓ
  have hne3 : s * (s - 1) * Complex.Gammaℝ s * riemannZeta s ≠ 0 := mul_ne_zero hne2 hz
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
  have hdΓ : DifferentiableAt ℂ Complex.Gammaℝ s := differentiableAt_GammaR hΓ
  have hdζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta h1
  have h2re : (s / 2).re = s.re / 2 := by simp [Complex.div_re]
  have hev : (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      =ᶠ[𝓝 s] (fun z => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z / 2) := by
    have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1, hopen] with z hz0 hz1 hzr
    exact xi_eq_prod hzr hz1
  rw [(logDeriv_congr_nhds hev).self_of_nhds]
  have e1 : logDeriv (fun z : ℂ => z * (z - 1)) s = 1 / s + 1 / (s - 1) := by
    rw [show (fun z : ℂ => z * (z - 1)) = (fun z : ℂ => z) * (fun z : ℂ => z - 1) from rfl,
      logDeriv_mul s h0 h1' hd1 hd2]
    congr 1
    · rw [logDeriv_apply]; simp
    · rw [logDeriv_apply]; simp
  have e2 : logDeriv (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z) s
      = (1 / s + 1 / (s - 1))
        + (-(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2) := by
    have h := logDeriv_mul (f := fun z : ℂ => z * (z - 1)) (g := Complex.Gammaℝ) s hne1 hΓ
      (hd1.mul hd2) hdΓ
    rw [e1, logDeriv_GammaR (by rw [h2re]; linarith)] at h
    rw [show ((fun z : ℂ => z * (z - 1)) * Complex.Gammaℝ)
      = (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z) from rfl] at h
    exact h
  have e3 : logDeriv (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z) s
      = (1 / s + 1 / (s - 1) + (-(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2))
        + logDeriv riemannZeta s := by
    have h := logDeriv_mul (f := fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z) (g := riemannZeta) s
      hne2 hz ((hd1.mul hd2).mul hdΓ) hdζ
    rw [e2] at h
    rw [show ((fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z) * riemannZeta)
      = (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z) from rfl] at h
    exact h
  have e4 : logDeriv (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z / 2) s
      = logDeriv (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z) s := by
    have h := logDeriv_div (f := fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z)
      (g := fun _ : ℂ => (2 : ℂ)) s hne3 (by norm_num)
      (((hd1.mul hd2).mul hdΓ).mul hdζ) (differentiableAt_const (c := (2 : ℂ)))
    simp only [logDeriv_const, Pi.zero_apply, sub_zero] at h
    rw [show ((fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z) / (fun _ : ℂ => (2 : ℂ)))
      = (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z / 2) from rfl] at h
    exact h
  rw [e4, e3]
  ring

/-! ### Elementary real integrals: arctan antiderivatives -/

private theorem hasDerivAt_arctan_shift {c d y : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.arctan ((y - d) / c)) (c / ((y - d) ^ 2 + c ^ 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => (y - d) / c) (1 / c) y := by
    simpa using ((hasDerivAt_id y).sub_const d).div_const c
  have h2 := (Real.hasDerivAt_arctan ((y - d) / c)).comp y h1
  have h3 : 1 / (1 + ((y - d) / c) ^ 2) * (1 / c) = c / ((y - d) ^ 2 + c ^ 2) := by
    field_simp
    ring
  rw [h3] at h2
  exact h2

private theorem integral_const_div_sq_add {a b c d k : ℝ} (hc : 0 < c) :
    ∫ y in a..b, k / ((y - d) ^ 2 + c ^ 2)
      = k / c * (Real.arctan ((b - d) / c) - Real.arctan ((a - d) / c)) := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => k / c * Real.arctan ((y - d) / c))
        (k / ((y - d) ^ 2 + c ^ 2)) y := by
    intro y _
    have h := (hasDerivAt_arctan_shift (c := c) (d := d) (y := y) hcne).const_mul (k / c)
    have h3 : k / c * (c / ((y - d) ^ 2 + c ^ 2)) = k / ((y - d) ^ 2 + c ^ 2) := by
      field_simp
    rw [h3] at h
    exact h
  have hcont : Continuous (fun y : ℝ => k / ((y - d) ^ 2 + c ^ 2)) :=
    continuous_const.div (by fun_prop) (fun y => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  ring

/-! ### Pointwise real and imaginary parts on the two segments -/

private theorem re_inv_two_add_I (y : ℝ) :
    (1 / ((2 : ℂ) + (y : ℂ) * I)).re = 2 / ((2 : ℝ) ^ 2 + y ^ 2) := by
  rw [Complex.div_re, Complex.normSq_apply]
  simp
  ring

private theorem re_inv_one_add_I (y : ℝ) :
    (1 / ((1 : ℂ) + (y : ℂ) * I)).re = 1 / ((1 : ℝ) ^ 2 + y ^ 2) := by
  rw [Complex.div_re, Complex.normSq_apply]
  simp
  ring

private theorem im_inv_x_add_TI (x T : ℝ) :
    (1 / ((x : ℂ) + (T : ℂ) * I)).im = -(T / ((x : ℝ) ^ 2 + T ^ 2)) := by
  rw [Complex.div_im, Complex.normSq_apply]
  simp
  ring

private theorem im_inv_x_sub_one_add_TI (x T : ℝ) :
    (1 / (((x : ℂ) - 1) + (T : ℂ) * I)).im = -(T / ((x - 1) ^ 2 + T ^ 2)) := by
  rw [Complex.div_im, Complex.normSq_apply]
  simp
  ring

/-! ### The four evaluations -/

private theorem integral_re_two_add_I {T : ℝ} (hT : 0 < T) :
    ∫ y in (0 : ℝ)..T, (1 / ((2 : ℂ) + (y : ℂ) * I)).re = Real.arctan (T / 2) := by
  simp_rw [re_inv_two_add_I]
  rw [show (fun y : ℝ => 2 / ((2 : ℝ) ^ 2 + y ^ 2)) = (fun y => 2 / ((y - 0) ^ 2 + 2 ^ 2)) by
    funext y; ring_nf]
  rw [integral_const_div_sq_add (c := 2) (d := 0) (k := 2) (a := 0) (b := T) (by norm_num)]
  norm_num

private theorem integral_re_one_add_I (T : ℝ) :
    ∫ y in (0 : ℝ)..T, (1 / ((1 : ℂ) + (y : ℂ) * I)).re = Real.arctan T := by
  simp_rw [re_inv_one_add_I]
  rw [show (fun y : ℝ => 1 / ((1 : ℝ) ^ 2 + y ^ 2)) = (fun y => 1 / ((y - 0) ^ 2 + 1 ^ 2)) by
    funext y; ring_nf]
  rw [integral_const_div_sq_add (c := 1) (d := 0) (k := 1) (a := 0) (b := T) (by norm_num)]
  norm_num

private theorem integral_im_x_add_TI {T : ℝ} (hT : 0 < T) :
    ∫ x in (1 / 2 : ℝ)..2, (1 / ((x : ℂ) + (T : ℂ) * I)).im
      = -(Real.arctan (2 / T) - Real.arctan ((1 / 2) / T)) := by
  simp_rw [im_inv_x_add_TI]
  rw [show (fun x : ℝ => -(T / ((x : ℝ) ^ 2 + T ^ 2)))
      = (fun x => (-T) / ((x - 0) ^ 2 + T ^ 2)) by funext x; ring_nf]
  rw [integral_const_div_sq_add (c := T) (d := 0) (k := -T) (a := 1 / 2) (b := 2) hT]
  field_simp
  ring

private theorem integral_im_x_sub_one_add_TI {T : ℝ} (hT : 0 < T) :
    ∫ x in (1 / 2 : ℝ)..2, (1 / (((x : ℂ) - 1) + (T : ℂ) * I)).im
      = -(Real.arctan (1 / T) - Real.arctan ((1 / 2 - 1) / T)) := by
  simp_rw [im_inv_x_sub_one_add_TI]
  rw [show (fun x : ℝ => -(T / ((x - 1) ^ 2 + T ^ 2)))
      = (fun x => (-T) / ((x - 1) ^ 2 + T ^ 2)) by funext x; ring_nf]
  rw [integral_const_div_sq_add (c := T) (d := 1) (k := -T) (a := 1 / 2) (b := 2) hT]
  field_simp
  ring

/-! ### Pulling real and imaginary parts out of interval integrals -/

private theorem integral_im_eq {F : ℝ → ℂ} (hF : Continuous F) {a b : ℝ} :
    ∫ y in a..b, (F y).im = (∫ y in a..b, F y).im := by
  have h := Complex.imCLM.intervalIntegral_comp_comm (f := F) (μ := volume) (a := a) (b := b)
    (hF.intervalIntegrable a b)
  simpa using h

private theorem integral_re_eq {F : ℝ → ℂ} (hF : Continuous F) {a b : ℝ} :
    ∫ y in a..b, (F y).re = (∫ y in a..b, F y).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (f := F) (μ := volume) (a := a) (b := b)
    (hF.intervalIntegrable a b)
  simpa using h

/-! ### The digamma function is real on the positive real axis -/

private theorem deriv_Gamma_ofReal_im (x : ℝ) : (deriv Complex.Gamma (x : ℂ)).im = 0 := by
  have hfun : (fun z : ℂ => conj (Complex.Gamma (conj z))) = Complex.Gamma := by
    funext z
    rw [Complex.Gamma_conj, conj_conj]
  have hd : deriv (fun z : ℂ => conj (Complex.Gamma (conj z))) (x : ℂ)
      = conj (deriv Complex.Gamma (x : ℂ)) := by
    have h := deriv_conj_conj' (f := Complex.Gamma) (p := (x : ℂ))
    simpa using h
  rw [hfun] at hd
  have h := congrArg Complex.im hd
  simp only [Complex.conj_im] at h
  linarith

private theorem digamma_ofReal_im {x : ℝ} (hx : 0 < x) :
    (Complex.digamma (x : ℂ)).im = 0 := by
  have hG : (Complex.Gamma (x : ℂ)).im = 0 := by
    rw [Complex.Gamma_ofReal]; simp
  rw [Complex.digamma_def, logDeriv_apply, Complex.div_im, deriv_Gamma_ofReal_im x, hG]
  simp

private theorem logDeriv_Gamma_half {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) s = Complex.digamma (s / 2) / 2 := by
  have hs2 : 0 < (s / 2).re := by
    have h : (s / 2).re = s.re / 2 := by simp [Complex.div_re]
    rw [h]; linarith
  have hg : DifferentiableAt ℂ (fun u : ℂ => u / 2) s := by fun_prop
  have hd2 : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
    refine Complex.differentiableAt_Gamma _ (fun m h => ?_)
    have hr : (s / 2).re = -(m : ℝ) := by
      have := congrArg Complex.re h
      simpa using this
    rw [hr] at hs2
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hcomp := logDeriv_comp (f := Complex.Gamma) (g := fun u : ℂ => u / 2) hd2 hg
  simp only [Function.comp_def] at hcomp
  have hderiv : deriv (fun u : ℂ => u / 2) s = 1 / 2 :=
    ((hasDerivAt_id s).div_const (2 : ℂ)).deriv
  rw [hcomp, hderiv, Complex.digamma_def]
  ring

/-! ### Pulling parts out of an interval integral -/

private theorem integral_im_on {F : ℝ → ℂ} {a b : ℝ} (hF : ContinuousOn F (Set.uIcc a b)) :
    ∫ y in a..b, (F y).im = (∫ y in a..b, F y).im := by
  have h := Complex.imCLM.intervalIntegral_comp_comm (f := F) (μ := volume) (a := a) (b := b)
    hF.intervalIntegrable
  simpa using h

private theorem integral_re_on {F : ℝ → ℂ} {a b : ℝ} (hF : ContinuousOn F (Set.uIcc a b)) :
    ∫ y in a..b, (F y).re = (∫ y in a..b, F y).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (f := F) (μ := volume) (a := a) (b := b)
    hF.intervalIntegrable
  simpa using h

private theorem continuous_const_add_mul_I (c : ℝ) :
    Continuous (fun y : ℝ => (c : ℂ) + (y : ℂ) * I) := by
  apply Continuous.const_add
  exact Complex.continuous_ofReal.mul continuous_const

private theorem continuous_mul_I_const_add (c : ℝ) :
    Continuous (fun y : ℝ => (y : ℂ) + (c : ℂ) * I) := by
  apply Continuous.add
  · exact Complex.continuous_ofReal
  · exact continuous_const


/-! ### Supplement: the Γ-box identity `P - Q = L` -/

open Real Filter Topology MeasureTheory
open scoped ComplexConjugate Interval

/-- `logDeriv Γ(·/2) = logDeriv Γ (·/2) / 2`. -/
private lemma logDeriv_gamma_half' {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) s = logDeriv Complex.Gamma (s / 2) / 2 := by
  have hs2 : 0 < (s / 2).re := by
    have h : (s / 2).re = s.re / 2 := by simp [Complex.div_re]
    rw [h]; linarith
  rw [logDeriv_Gamma_half hs, Complex.digamma_def, logDeriv_apply]

private lemma logDeriv_gamma_half_re {s : ℂ} (hs : 0 < s.re) :
    (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) s).re
      = (logDeriv Complex.Gamma (s / 2)).re / 2 := by
  rw [logDeriv_gamma_half' hs]
  simp

private lemma logDeriv_gamma_half_im {s : ℂ} (hs : 0 < s.re) :
    (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) s).im
      = (logDeriv Complex.Gamma (s / 2)).im / 2 := by
  rw [logDeriv_gamma_half' hs]
  simp

private lemma half_re_pos {s : ℂ} (hs : 0 < s.re) : 0 < (s / 2).re := by
  have h : (s / 2).re = s.re / 2 := by simp [Complex.div_re]
  rw [h]; linarith

private lemma differentiableAt_gamma_half {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) s := by
  have h2 : DifferentiableAt ℂ Complex.Gamma (s / 2) :=
    Complex.differentiableAt_Gamma _ (fun m h => by
      have hr : (s / 2).re = -(m : ℝ) := by
        have := congrArg Complex.re h; simpa using this
      have h' := half_re_pos hs
      rw [hr] at h'
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)
  exact h2.comp s (by fun_prop)

private lemma gamma_half_ne_zero {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (half_re_pos hs)

/-- `logDeriv Γ(·/2)` is continuous on the open right half plane. -/
private lemma contOn_logDeriv_gamma_half :
    ContinuousOn (logDeriv (fun u : ℂ => Complex.Gamma (u / 2))) {s : ℂ | 0 < s.re} := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (fun u : ℂ => Complex.Gamma (u / 2)) {s : ℂ | 0 < s.re} :=
    fun s hs => (differentiableAt_gamma_half hs).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ (fun u : ℂ => Complex.Gamma (u / 2)) {s : ℂ | 0 < s.re} :=
    hdiff.analyticOnNhd hU
  have hcd : ContinuousOn (deriv (fun u : ℂ => Complex.Gamma (u / 2)))
      {s : ℂ | 0 < s.re} := ha.deriv.continuousOn
  have hcg : ContinuousOn (fun u : ℂ => Complex.Gamma (u / 2)) {s : ℂ | 0 < s.re} :=
    hdiff.continuousOn
  have hne : ∀ s ∈ {s : ℂ | 0 < s.re}, (fun u : ℂ => Complex.Gamma (u / 2)) s ≠ 0 :=
    fun s hs => gamma_half_ne_zero hs
  have h := hcd.div hcg hne
  have hfun : logDeriv (fun u : ℂ => Complex.Gamma (u / 2))
      = (deriv (fun u : ℂ => Complex.Gamma (u / 2))) / (fun u : ℂ => Complex.Gamma (u / 2)) := by
    funext x; rw [logDeriv_apply, Pi.div_apply]
  rw [hfun]; exact h

/-- Continuity along a vertical line of positive real part. -/
private lemma continuous_logDeriv_gamma_half_vert (x : ℝ) (hx : 0 < x) :
    Continuous (fun y : ℝ =>
      logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((x : ℂ) + (y : ℂ) * I)) := by
  have hmem : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ {s : ℂ | 0 < s.re} := by
    intro y; simpa using hx
  have hc : Continuous (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I)) := by fun_prop
  have := contOn_logDeriv_gamma_half.comp_continuous hc hmem
  simpa only [Function.comp_def] using this

/-- Continuity along the segment `[1/2,2]` at height `y`. -/
private lemma continuousOn_logDeriv_gamma_half_horiz (y : ℝ) :
    ContinuousOn (fun x : ℝ =>
        logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((x : ℂ) + (y : ℂ) * I))
      (Set.uIcc (1 / 2 : ℝ) 2) := by
  have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc (1 / 2 : ℝ) 2) := by
    fun_prop
  refine ContinuousOn.comp contOn_logDeriv_gamma_half hc ?_
  intro x hx
  have h1 : (1 / 2 : ℝ) ≤ x := by
    rcases Set.mem_uIcc.mp hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · linarith
  simpa using (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) h1)

set_option maxHeartbeats 2000000 in
/-- **The Γ-box**: the argument principle for `Γ(·/2)` on `[1/2,2] × [0,T]` gives zero. -/
private theorem gamma_box_core {T : ℝ} (hT : 0 < T) :
    RectangleIntegral (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)))
      (⟨1 / 2, 0⟩ : ℂ) (⟨2, T⟩ : ℂ) = 0 := by
  classical
  have han : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) s := by
    intro s hs
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ (fun u : ℂ => Complex.Gamma (u / 2)) {z : ℂ | 0 < z.re} :=
      fun z hz => (differentiableAt_gamma_half hz).differentiableWithinAt
    exact hd.analyticOnNhd hU s hs
  have hmem : ∀ u ∈ Complex.Rectangle (⟨1 / 2, 0⟩ : ℂ) (⟨2, T⟩ : ℂ), 0 < u.re := by
    intro u hu
    rw [mem_Rect (by norm_num) hT.le] at hu
    linarith [hu.1]
  have hfin : (Complex.Rectangle (⟨1 / 2, 0⟩ : ℂ) (⟨2, T⟩ : ℂ)
      ∩ {u | Complex.Gamma (u / 2) = 0}).Finite := by
    refine Set.finite_empty.subset ?_
    intro u hu
    exact absurd hu.2 (gamma_half_ne_zero (hmem u hu.1))
  have hmain := rect_logDeriv_eq_sum_mult (f := fun u : ℂ => Complex.Gamma (u / 2))
    (z := (⟨1 / 2, 0⟩ : ℂ)) (w := (⟨2, T⟩ : ℂ)) (by norm_num) hT.le
    (fun u hu => han u (hmem u hu))
    (fun u hu => by
      have h0 := (han u (hmem u hu)).analyticOrderAt_eq_zero.mpr (gamma_half_ne_zero (hmem u hu))
      rw [h0]; exact ENat.natCast_ne_top 0)
    (fun u hu => gamma_half_ne_zero (hmem u (rectangleBorder_subset_rectangle _ _ hu)))
    hfin
  have hsum0 : (∑ ρ ∈ hfin.toFinset,
      (analyticOrderNatAt (fun u : ℂ => Complex.Gamma (u / 2)) ρ : ℂ)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro ρ hρ
    exact absurd (hfin.mem_toFinset.mp hρ).2
      (gamma_half_ne_zero (hmem ρ (hfin.mem_toFinset.mp hρ).1))
  rw [hsum0] at hmain
  have hsc : (1 / (2 * (Real.pi : ℂ) * I)) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    exact div_ne_zero one_ne_zero h2
  simp only [RectangleIntegral', smul_eq_mul] at hmain
  exact (mul_eq_zero.mp hmain).resolve_left hsc

private lemma logDeriv_Gamma_ofReal_im {y : ℝ} (hy : 0 < y) :
    (logDeriv Complex.Gamma ((y : ℝ) : ℂ)).im = 0 := by
  rw [show logDeriv Complex.Gamma = Complex.digamma from Complex.digamma_def.symm]
  exact digamma_ofReal_im hy

set_option maxHeartbeats 2000000 in
/-- Imaginary part of the Γ-box identity: the three open edges cancel. -/
private theorem gamma_box_im {T : ℝ} (hT : 0 < T) :
    (∫ y in (0 : ℝ)..T,
        (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((2 : ℂ) + (y : ℂ) * I)).re)
      - (∫ x in (1 / 2 : ℝ)..2,
        (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((x : ℂ) + (T : ℂ) * I)).im)
      - (∫ y in (0 : ℝ)..T,
        (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((((1 / 2 : ℝ)) : ℂ) + (y : ℂ) * I)).re) = 0 := by
  have hcore := congrArg Complex.im (gamma_box_core hT)
  simp only [RectangleIntegral, Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, Complex.zero_im]
    at hcore
  have hbot : (HIntegral (logDeriv (fun u : ℂ => Complex.Gamma (u / 2))) (1 / 2) 2 0).im = 0 := by
    rw [HIntegral]
    rw [← integral_im_on (continuousOn_logDeriv_gamma_half_horiz 0)]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      have hx0 : (0 : ℝ) < x := by
        rcases Set.mem_uIcc.mp hx with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · linarith
      have harg : ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = (x : ℂ) := by simp
      show (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im
        = (0 : ℝ)
      rw [harg, logDeriv_gamma_half_im (s := (x : ℂ)) (by simpa using hx0)]
      rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring]
      rw [logDeriv_Gamma_ofReal_im (by linarith)]
      norm_num
  have htop : (HIntegral (logDeriv (fun u : ℂ => Complex.Gamma (u / 2))) (1 / 2) 2 T).im
      = ∫ x in (1 / 2 : ℝ)..2,
        (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((x : ℂ) + (T : ℂ) * I)).im := by
    rw [HIntegral]
    exact (integral_im_on (continuousOn_logDeriv_gamma_half_horiz T)).symm
  have hright : (VIntegral (logDeriv (fun u : ℂ => Complex.Gamma (u / 2))) 2 0 T).im
      = ∫ y in (0 : ℝ)..T,
        (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((2 : ℂ) + (y : ℂ) * I)).re := by
    rw [VIntegral, smul_eq_mul, Complex.I_mul_im]
    exact (integral_re_on (continuous_logDeriv_gamma_half_vert 2 (by norm_num)).continuousOn).symm
  have hleft : (VIntegral (logDeriv (fun u : ℂ => Complex.Gamma (u / 2))) (1 / 2) 0 T).im
      = ∫ y in (0 : ℝ)..T,
        (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((((1 / 2 : ℝ)) : ℂ) + (y : ℂ) * I)).re := by
    rw [VIntegral, smul_eq_mul, Complex.I_mul_im]
    exact (integral_re_on (continuous_logDeriv_gamma_half_vert (1 / 2) (by norm_num)).continuousOn).symm
  rw [hbot, htop, hright, hleft] at hcore
  linarith

set_option maxHeartbeats 1000000 in
/-- **The Γ-box identity** `P - Q = L` in the shape used by `rsTheta`. -/
private theorem gamma_box {T : ℝ} (hT : 0 < T) :
    (∫ y in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 + (y / 2 : ℝ) * I)).re / 2)
      - (∫ x in (1 / 2 : ℝ)..2,
        (logDeriv Complex.Gamma (((x : ℂ) + (T : ℂ) * I) / 2)).im / 2)
      = ∫ y in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (y / 2 : ℝ) * I)).re / 2 := by
  have hcore := gamma_box_im hT
  have hP : (∫ y in (0 : ℝ)..T,
        (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((2 : ℂ) + (y : ℂ) * I)).re)
      = ∫ y in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 + (y / 2 : ℝ) * I)).re / 2 := by
    apply intervalIntegral.integral_congr
    intro y _
    show (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((2 : ℂ) + (y : ℂ) * I)).re
      = (logDeriv Complex.Gamma (1 + (y / 2 : ℝ) * I)).re / 2
    rw [logDeriv_gamma_half_re (s := (2 : ℂ) + (y : ℂ) * I) (by simp)]
    rw [show ((2 : ℂ) + (y : ℂ) * I) / 2 = 1 + ((y / 2 : ℝ) : ℂ) * I by push_cast; ring]
  have hQ : (∫ x in (1 / 2 : ℝ)..2,
        (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((x : ℂ) + (T : ℂ) * I)).im)
      = ∫ x in (1 / 2 : ℝ)..2,
        (logDeriv Complex.Gamma (((x : ℂ) + (T : ℂ) * I) / 2)).im / 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : (0 : ℝ) < x := by
      rcases Set.mem_uIcc.mp hx with ⟨h, _⟩ | ⟨h, _⟩
      · linarith
      · linarith
    show (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((x : ℂ) + (T : ℂ) * I)).im
      = (logDeriv Complex.Gamma (((x : ℂ) + (T : ℂ) * I) / 2)).im / 2
    exact logDeriv_gamma_half_im (s := (x : ℂ) + (T : ℂ) * I) (by simpa using hx0)
  have hL : (∫ y in (0 : ℝ)..T,
        (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((((1 / 2 : ℝ)) : ℂ) + (y : ℂ) * I)).re)
      = ∫ y in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (y / 2 : ℝ) * I)).re / 2 := by
    apply intervalIntegral.integral_congr
    intro y _
    show (logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) ((((1 / 2 : ℝ)) : ℂ) + (y : ℂ) * I)).re
      = (logDeriv Complex.Gamma (1 / 4 + (y / 2 : ℝ) * I)).re / 2
    rw [logDeriv_gamma_half_re (s := (((1 / 2 : ℝ)) : ℂ) + (y : ℂ) * I) (by simp)]
    rw [show ((((1 / 2 : ℝ)) : ℂ) + (y : ℂ) * I) / 2 = 1 / 4 + ((y / 2 : ℝ) : ℂ) * I by
      push_cast; ring]
  rw [hP, hQ, hL] at hcore
  linarith

/-! ### Vanishing orders: `xi` vs `zeta`, and conjugation -/

private theorem analyticOrderAt_xi_ne_top (u : ℂ) :
    analyticOrderAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) u ≠ ⊤ := by
  intro htop
  have hev : ∀ᶠ z in 𝓝 u, (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2 = 0 :=
    analyticOrderAt_eq_top.mp htop
  have hEq : Set.EqOn (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ => analyticAt_xi z) isPreconnected_univ (Set.mem_univ u) hev
  have h1 := hEq (Set.mem_univ (1 : ℂ))
  norm_num at h1

private theorem iteratedDeriv_conj_conj'' (n : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv n (fun z => conj (f (conj z))) = fun z => conj (iteratedDeriv n f (conj z)) := by
  induction n with
  | zero => funext z; simp
  | succ n ih =>
    funext z
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    simpa using deriv_conj_conj' (iteratedDeriv n f) (conj z)

private theorem eventuallyEq_iteratedDeriv_eq {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedDeriv n f x = iteratedDeriv n g x := by
  induction n generalizing f g with
  | zero => simpa using h.eq_of_nhds
  | succ n ih => rw [iteratedDeriv_succ', iteratedDeriv_succ']; exact ih h.deriv

private theorem iteratedDeriv_xi_conj (n : ℕ) {ρ : ℂ} (hρ : 0 < ρ.re) :
    iteratedDeriv n (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (conj ρ)
      = conj (iteratedDeriv n (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ) := by
  have hloc : (fun z => conj ((fun w => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) (conj z)))
      =ᶠ[𝓝 (conj ρ)] (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) := by
    have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 (conj ρ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hρ)
    filter_upwards [hopen] with z hz
    exact xi_conj hz
  rw [← eventuallyEq_iteratedDeriv_eq hloc n]
  rw [congrFun (iteratedDeriv_conj_conj'' n
    (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (conj ρ)]
  simp

private theorem analyticOrderNatAt_xi_conj {ρ : ℂ} (hρ : 0 < ρ.re) :
    analyticOrderNatAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (conj ρ)
      = analyticOrderNatAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ := by
  set F : ℂ → ℂ := fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2 with hF
  have han : ∀ u : ℂ, AnalyticAt ℂ F u := fun u =>
    (analyticAt_xi u : AnalyticAt ℂ (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) u)
  have htop : ∀ u : ℂ, analyticOrderAt F u ≠ ⊤ := fun u => analyticOrderAt_xi_ne_top u
  set m : ℕ := analyticOrderNatAt F ρ with hm
  have hcast : (m : ℕ∞) = analyticOrderAt F ρ := Nat.cast_analyticOrderNatAt (htop ρ)
  have horder : analyticOrderAt F ρ
      = m := hcast.symm
  have hcast' : analyticOrderAt F (conj ρ) = (m : ℕ∞) := by
    refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf := han (conj ρ))).mpr ⟨?_, ?_⟩
    · intro k hk
      rw [iteratedDeriv_xi_conj k hρ]
      rw [((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf := han ρ)).mp horder).1 k hk]
      simp
    · rw [iteratedDeriv_xi_conj m hρ]
      intro h0
      refine ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf := han ρ)).mp horder).2 ?_
      simpa only [map_zero, Complex.conj_conj, hF] using congrArg conj h0
  have hfin : analyticOrderNatAt F (conj ρ) = m := by
    rw [analyticOrderNatAt, hcast']
    simp
  rw [hfin, hm]

/-- The `L` function of the (unique) character modulo one is the Riemann zeta function. -/
private lemma LFunction_one_eq_zeta {χ : DirichletCharacter ℂ 1} {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction χ s = riemannZeta s := by
  have hχ : χ = 1 := Subsingleton.elim χ 1
  subst hχ
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 1) (s := s) hs
  simpa using h

private lemma stripZeros_one (χ : DirichletCharacter ℂ 1) (T : ℝ) :
    stripZeros χ T = {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} := by
  ext ρ
  simp only [stripZeros, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h3; simp at h3
    exact ⟨by rw [LFunction_one_eq_zeta hρ1] at h1; exact h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h3; simp at h3
    exact ⟨by rw [LFunction_one_eq_zeta hρ1]; exact h1, h2, h3, h4⟩

/-- `Gammaℝ` is analytic on the open right half plane. -/
private lemma analyticAt_GammaR {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Complex.Gammaℝ s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} := by
    intro z hz
    exact (differentiableAt_GammaR (Complex.Gammaℝ_ne_zero_of_re_pos hz)).differentiableWithinAt
  exact hd.analyticOnNhd hU s hs

/-- `zeta` is analytic away from its pole. -/
private lemma analyticAt_riemannZeta' {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  have hU : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
  have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := by
    intro z hz
    exact (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact hd.analyticOnNhd hU s hs

/-- At a zero of `zeta` in the critical strip the order of `xi` is the order of `zeta`. -/
private lemma analyticOrderNatAt_xi_eq_zeta {ρ : ℂ} (h1 : 0 < ρ.re) (h2 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    analyticOrderNatAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ
      = analyticOrderNatAt riemannZeta ρ := by
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h2; simp at h2
  have hev : (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      =ᶠ[𝓝 ρ] (fun z => (z * (z - 1) * Complex.Gammaℝ z / 2) * riemannZeta z) := by
    have hopen1 : {z : ℂ | 0 < z.re} ∈ 𝓝 ρ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1
    filter_upwards [hopen1, isOpen_ne.mem_nhds hρ1] with z hzr hz1
    rw [xi_eq_prod hzr hz1]
    ring
  have hanGR : AnalyticAt ℂ Complex.Gammaℝ ρ := analyticAt_GammaR h1
  have hc : AnalyticAt ℂ (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z / 2) ρ :=
    ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hanGR).div_const (c := 2)
  have hcne : (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z / 2) ρ ≠ 0 := by
    have h0 : ρ ≠ 0 := by intro h; rw [h] at h1; simp at h1
    have hΓ : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h1
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr hρ1)) hΓ) two_ne_zero
  have hcz : analyticOrderAt (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z / 2) ρ = 0 :=
    hc.analyticOrderAt_eq_zero.mpr hcne
  have hζ : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta' hρ1
  have hord : analyticOrderAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ
      = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_congr hev]
    rw [show (fun z : ℂ => (z * (z - 1) * Complex.Gammaℝ z / 2) * riemannZeta z)
      = ((fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z / 2) * riemannZeta) from rfl]
    rw [analyticOrderAt_mul hc hζ, hcz, zero_add]
  rw [analyticOrderNatAt, analyticOrderNatAt, hord]

/-! ### The count: `xi` zeros in the box against `bookCount` -/

private lemma xi_apply_one_sub (s : ℂ) :
    (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
      = ((1 - s) * ((1 - s) - 1) * completedRiemannZeta₀ (1 - s) + 1) / 2 :=
  (xi_one_sub s).symm

private lemma xi_ne_zero_of_one_le_re {u : ℂ} (hu : 1 ≤ u.re) :
    (u * (u - 1) * completedRiemannZeta₀ u + 1) / 2 ≠ 0 := by
  rcases eq_or_ne u 1 with h | h
  · subst h; norm_num
  · have hu0 : 0 < u.re := lt_of_lt_of_le zero_lt_one hu
    rw [xi_eq_prod hu0 h]
    have h0 : u ≠ 0 := by intro hh; rw [hh] at hu0; simp at hu0
    have h1 : u - 1 ≠ 0 := sub_ne_zero.mpr h
    have hΓ : Complex.Gammaℝ u ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hu0
    have hζ : riemannZeta u ≠ 0 := riemannZeta_ne_zero_of_one_le_re hu
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) hΓ) hζ) two_ne_zero

private lemma xi_ne_zero_of_re_le_zero {u : ℂ} (hu : u.re ≤ 0) :
    (u * (u - 1) * completedRiemannZeta₀ u + 1) / 2 ≠ 0 := by
  rw [xi_apply_one_sub]
  refine xi_ne_zero_of_one_le_re ?_
  have h : ((1 : ℂ) - u).re = 1 - u.re := by simp
  rw [h]; linarith

private lemma xi_zero_of_strip_zero {ρ : ℂ} (h1 : 0 < ρ.re) (h2 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) :
    (ρ * (ρ - 1) * completedRiemannZeta₀ ρ + 1) / 2 = 0 := by
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h2; simp at h2
  rw [xi_eq_prod h1 hρ1, hz, mul_zero, zero_div]

private lemma mem_rect_of_strip {T : ℝ} {ρ : ℂ} (h1 : 0 < ρ.re) (h2 : ρ.re < 1)
    (hT : 0 ≤ T) (him : |ρ.im| ≤ T) :
    ρ ∈ Complex.Rectangle (⟨-1, -T⟩ : ℂ) (⟨2, T⟩ : ℂ) := by
  rw [mem_Rect (by norm_num) (by linarith)]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · linarith [neg_abs_le ρ.im]
  · linarith [le_abs_self ρ.im]

private lemma rect_zero_set {T : ℝ} (hT : 0 < T) (χ : DirichletCharacter ℂ 1) :
    (Complex.Rectangle (⟨-1, -T⟩ : ℂ) (⟨2, T⟩ : ℂ)
        ∩ {u | (u * (u - 1) * completedRiemannZeta₀ u + 1) / 2 = 0})
      = {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} := by
  ext u
  constructor
  · rintro ⟨huR, hzero⟩
    simp only [Set.mem_setOf_eq] at hzero
    rw [mem_Rect (by norm_num) (by linarith)] at huR
    obtain ⟨h1, h2, h3, h4⟩ := huR
    have huIm : |u.im| ≤ T := abs_le.mpr ⟨h3, h4⟩
    have hre0 : 0 < u.re := by
      rcases lt_trichotomy u.re 0 with h | h | h
      · exact absurd hzero (xi_ne_zero_of_re_le_zero h.le)
      · exfalso
        have h2 : ((1 : ℂ) - u).re = 1 := by
          have h3 : ((1 : ℂ) - u).re = 1 - u.re := by simp
          rw [h3, h]; norm_num
        refine xi_ne_zero_of_one_le_re (u := 1 - u) (le_of_eq h2.symm) ?_
        rw [← xi_apply_one_sub u]
        exact hzero
      · exact h
    have hre1 : u.re < 1 := by
      rcases lt_or_ge u.re 1 with h' | h'
      · exact h'
      · exact absurd hzero (xi_ne_zero_of_one_le_re h')
    have hζ : riemannZeta u = 0 := by
      have hneq : u ≠ 1 := by intro h; rw [h] at hre1; simp at hre1
      have h0 : u ≠ 0 := by intro h; rw [h] at hre0; simp at hre0
      have hΓ : Complex.Gammaℝ u ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre0
      rw [xi_eq_prod hre0 hneq] at hzero
      rcases mul_eq_zero.mp hzero with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · rcases mul_eq_zero.mp h'' with h3' | h3'
          · rcases mul_eq_zero.mp h3' with h4' | h4'
            · exact absurd h4' h0
            · exact absurd h4' (sub_ne_zero.mpr hneq)
          · exact absurd h3' hΓ
        · exact h''
      · exact absurd h' (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0))
    exact ⟨hζ, hre0, hre1, huIm⟩
  · rintro ⟨hz, h1, h2, him⟩
    exact ⟨mem_rect_of_strip h1 h2 hT.le him, xi_zero_of_strip_zero h1 h2 hz⟩

private lemma strip_finite (χ : DirichletCharacter ℂ 1) (T : ℝ) :
    ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} : Set ℂ).Finite := by
  have h := stripZeros_finite χ T
  rwa [stripZeros_one χ T] at h


private lemma mult_eq_order_xi {χ : DirichletCharacter ℂ 1} {ρ : ℂ} (h1 : 0 < ρ.re)
    (h2 : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    (mult χ ρ : ℝ)
      = (analyticOrderNatAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ) := by
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h2; simp at h2
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 ρ] riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds hρ1] with z hz'
    exact LFunction_one_eq_zeta hz'
  have hnat : mult χ ρ = analyticOrderNatAt riemannZeta ρ := by
    simp only [mult, analyticOrderNatAt, analyticOrderAt_congr hev]
  rw [hnat, analyticOrderNatAt_xi_eq_zeta h1 h2 hz]

set_option maxHeartbeats 2000000 in
/-- The zeros of `xi` in the box `[-1,2] × [-T,T]`, counted with multiplicity, are twice
`bookCount`. -/
private theorem rect_count_eq {χ : DirichletCharacter ℂ 1} {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (hfin : (Complex.Rectangle (⟨-1, -T⟩ : ℂ) (⟨2, T⟩ : ℂ)
        ∩ {u | (u * (u - 1) * completedRiemannZeta₀ u + 1) / 2 = 0}).Finite) :
    ∑ ρ ∈ hfin.toFinset,
        (analyticOrderNatAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ)
      = 2 * bookCount χ T := by
  classical
  have hT0 : (0 : ℝ) < T := by linarith
  have hset := rect_zero_set hT0 χ
  have hS := strip_finite χ T
  have hP : hfin.toFinset = hS.toFinset := by
    apply Finset.coe_inj.mp
    rw [hfin.coe_toFinset, hS.coe_toFinset, hset]
  have hQ : (stripZeros_finite χ T).toFinset = hS.toFinset := by
    apply Finset.coe_inj.mp
    rw [(stripZeros_finite χ T).coe_toFinset, hS.coe_toFinset, stripZeros_one χ T]
  set P := hS.toFinset with hPdef
  have hPmem : ∀ ρ : ℂ, ρ ∈ P ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ρ
    rw [hPdef]
    exact hS.mem_toFinset
  set Sp := P.filter (fun ρ : ℂ => 0 < ρ.im) with hSp
  set Sz := P.filter (fun ρ : ℂ => ρ.im = 0) with hSz
  set Sn := P.filter (fun ρ : ℂ => ρ.im < 0) with hSn
  have hsplit : P = Sp ∪ Sz ∪ Sn := by
    rw [hSp, hSz, hSn]
    ext ρ
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy ρ.im 0 with h' | h' | h'
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inl (Or.inl ⟨h, h'⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hSp_mem : ∀ ρ, ρ ∈ Sp ↔ ρ ∈ P ∧ 0 < ρ.im := by
    intro ρ; rw [hSp]; simp
  have hSz_mem : ∀ ρ, ρ ∈ Sz ↔ ρ ∈ P ∧ ρ.im = 0 := by
    intro ρ; rw [hSz]; simp
  have hSn_mem : ∀ ρ, ρ ∈ Sn ↔ ρ ∈ P ∧ ρ.im < 0 := by
    intro ρ; rw [hSn]; simp
  have hdisjB : Disjoint Sp Sz := by
    refine Finset.disjoint_left.mpr ?_
    intro ρ h1 h2
    rw [hSp_mem] at h1
    rw [hSz_mem] at h2
    rw [h2.2] at h1
    exact lt_irrefl _ h1.2
  have hdisjA : Disjoint (Sp ∪ Sz) Sn := by
    refine Finset.disjoint_left.mpr ?_
    intro ρ h1 h2
    rw [hSn_mem] at h2
    rw [Finset.mem_union] at h1
    rcases h1 with h | h
    · rw [hSp_mem] at h
      exact absurd h2.2 (not_lt.mpr h.2.le)
    · rw [hSz_mem] at h
      rw [h.2] at h2
      exact lt_irrefl _ h2.2
  have hmem_conj : ∀ ρ : ℂ, conj ρ ∈ P ↔ ρ ∈ P := by
    intro ρ
    simp only [hPmem, Complex.conj_re, Complex.conj_im, abs_neg]
    constructor
    · rintro ⟨hz, h1, h2, h4⟩
      refine ⟨?_, h1, h2, h4⟩
      have hc : riemannZeta ρ = conj (riemannZeta (conj ρ)) := by
        rw [riemannZeta_conj]; simp
      rw [hc, hz]; simp
    · rintro ⟨hz, h1, h2, h4⟩
      exact ⟨by rw [riemannZeta_conj ρ, hz]; simp, h1, h2, h4⟩
  have hconj_pt : ∀ ρ ∈ Sp,
      (analyticOrderNatAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) (conj ρ) : ℝ)
        = (analyticOrderNatAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ) := by
    intro ρ hρ
    rw [hSp, Finset.mem_filter] at hρ
    have hre : 0 < ρ.re := (hPmem ρ).mp hρ.1 |>.2.1
    rw [analyticOrderNatAt_xi_conj hre]
  have hSn_eq : Sn = Sp.image conj := by
    ext w
    simp only [Finset.mem_image, hSn_mem, hSp_mem]
    constructor
    · intro ⟨hwP, hwneg⟩
      refine ⟨conj w, ⟨(hmem_conj w).mpr hwP, ?_⟩, by simp⟩
      simpa using hwneg
    · rintro ⟨v, ⟨hvP, hvpos⟩, rfl⟩
      exact ⟨(hmem_conj v).mpr hvP, by simpa using hvpos⟩
  have hSn_sum : Sn.sum (fun ρ => (analyticOrderNatAt
        (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ))
      = Sp.sum (fun ρ => (analyticOrderNatAt
        (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ)) := by
    rw [hSn_eq, Finset.sum_image]
    · exact Finset.sum_congr rfl (fun ρ hρ => hconj_pt ρ hρ)
    · intro x _ y _ hxy
      simpa using congrArg conj hxy
  have horder : ∀ ρ ∈ P, (analyticOrderNatAt
        (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ) = (mult χ ρ : ℝ) := by
    intro ρ hρ
    have hmem := (hPmem ρ).mp hρ
    exact (mult_eq_order_xi hmem.2.1 hmem.2.2.1 hmem.1).symm
  have hw_sp : ∀ ρ ∈ Sp, halfWeight T ρ.im = 1 := by
    intro ρ hρ
    rw [hSp, Finset.mem_filter] at hρ
    have hmem := (hPmem ρ).mp hρ.1
    have hne0 : ρ.im ≠ 0 := ne_of_gt hρ.2
    have hneT : ρ.im ≠ T := hord ρ hmem.1 hmem.2.1 hmem.2.2.1
    simp [halfWeight, hne0, hneT]
  have hw_sz : ∀ ρ ∈ Sz, halfWeight T ρ.im = 1 / 2 := by
    intro ρ hρ
    rw [hSz, Finset.mem_filter] at hρ
    simp [halfWeight, hρ.2]
  have hbookfilter : P.filter (fun ρ : ℂ => 0 ≤ ρ.im) = Sp ∪ Sz := by
    rw [hSp, hSz]
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨h, h0⟩
      rcases lt_or_eq_of_le h0 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'.symm⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h, h'.le⟩
      · exact ⟨h, by rw [h']⟩
  have hsum : P.sum (fun ρ => (analyticOrderNatAt
        (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ))
      = Sp.sum (fun ρ => (analyticOrderNatAt
          (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ))
        + Sz.sum (fun ρ => (analyticOrderNatAt
          (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ))
        + Sn.sum (fun ρ => (analyticOrderNatAt
          (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ)) := by
    rw [hsplit, Finset.sum_union hdisjA, Finset.sum_union hdisjB]
    try ring
  have hLHS : (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt
        (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ))
      = 2 * Sp.sum (fun ρ => (analyticOrderNatAt
          (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ))
        + Sz.sum (fun ρ => (analyticOrderNatAt
          (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ)) := by
    rw [hP, hsum, hSn_sum]
    try ring
  have hRHS : 2 * bookCount χ T = 2 * Sp.sum (fun ρ => (analyticOrderNatAt
          (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ))
        + Sz.sum (fun ρ => (analyticOrderNatAt
          (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ)) := by
    have hb : bookCount χ T
        = ∑ ρ ∈ Sp ∪ Sz, halfWeight T ρ.im * (mult χ ρ : ℝ) := by
      rw [bookCount, hQ, hbookfilter]
    rw [hb, Finset.sum_union hdisjB]
    have hsp : ∑ ρ ∈ Sp, halfWeight T ρ.im * (mult χ ρ : ℝ)
        = Sp.sum (fun ρ => (analyticOrderNatAt
            (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      rw [hw_sp ρ hρ, one_mul]
      exact (horder ρ ((hSp_mem ρ).mp hρ).1).symm
    have hsz : ∑ ρ ∈ Sz, halfWeight T ρ.im * (mult χ ρ : ℝ)
        = (1 / 2) * Sz.sum (fun ρ => (analyticOrderNatAt
            (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      rw [hw_sz ρ hρ]
      have hordρ := horder ρ ((hSz_mem ρ).mp hρ).1
      rw [← hordρ]; try ring
    rw [hsp, hsz]
    ring
  rw [hLHS, hRHS]

/-! ### The `xi` box: continuity, the border, and the four edges -/

private lemma continuousOn_logDeriv_xi :
    ContinuousOn (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2))
      {z : ℂ | (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2 ≠ 0} := by
  have ha : AnalyticOnNhd ℂ (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) Set.univ :=
    fun z _ => analyticAt_xi z
  have hcd : Continuous (deriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) := by
    have h := ha.deriv.continuousOn
    rwa [continuousOn_univ] at h
  have hcg : Continuous (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) := by
    have h := ha.continuousOn
    rwa [continuousOn_univ] at h
  have hfun : logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      = (deriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2))
        / (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) := by
    funext x; rw [logDeriv_apply, Pi.div_apply]
  rw [hfun]
  exact hcd.continuousOn.div hcg.continuousOn (fun x hx => hx)

private lemma xi_ne_zero_on_rect {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    {u : ℂ} (hrect : u ∈ Complex.Rectangle (⟨-1, -T⟩ : ℂ) (⟨2, T⟩ : ℂ))
    (hcond : u.im = T ∨ u.im = -T ∨ u.re = 2 ∨ u.re = -1) :
    (u * (u - 1) * completedRiemannZeta₀ u + 1) / 2 ≠ 0 := by
  intro hzero
  obtain ⟨hz, h1, h2, him⟩ := (rect_zero_set hT (1 : DirichletCharacter ℂ 1)).le ⟨hrect, hzero⟩
  rcases hcond with h | h | h | h
  · exact hord u hz h1 h2 h
  · refine hord (conj u) ?_ ?_ ?_ (by simp [h])
    · have hc : riemannZeta (conj u) = conj (riemannZeta u) := riemannZeta_conj u
      rw [hc, hz]; simp
    · simpa using h1
    · simpa using h2
  · rw [h] at h2; norm_num at h2
  · rw [h] at h1; norm_num at h1

private lemma add_conj_eq (w : ℂ) : w + conj w = 2 * (w.re : ℂ) := by
  apply Complex.ext
  · simp [Complex.add_re, Complex.conj_re]; ring
  · simp [Complex.add_im, Complex.conj_im]

private lemma sub_conj_eq (w : ℂ) : w - conj w = 2 * I * (w.im : ℂ) := by
  apply Complex.ext
  · simp [Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  · simp [Complex.sub_im, Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; try ring

private lemma integral_conj' {F : ℝ → ℂ} (hF : Continuous F) (a b : ℝ) :
    (∫ x in a..b, conj (F x)) = conj (∫ x in a..b, F x) := by
  have h := ContinuousLinearMap.intervalIntegral_comp_comm
    (L := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap) (f := F) (a := a) (b := b)
    (μ := volume) (hF.intervalIntegrable (μ := volume) a b)
  simpa using h

private lemma integral_conj_on {F : ℝ → ℂ} {a b : ℝ} (hF : ContinuousOn F (Set.uIcc a b)) :
    (∫ x in a..b, conj (F x)) = conj (∫ x in a..b, F x) := by
  have h := ContinuousLinearMap.intervalIntegral_comp_comm
    (L := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap) (f := F) (a := a) (b := b)
    (μ := volume) (hF.intervalIntegrable (μ := volume))
  simpa using h

private lemma xi_logDeriv_sub (x y : ℝ) (hx : 0 < x) :
    logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ((x : ℂ) - (y : ℂ) * I)
      = conj (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          ((x : ℂ) + (y : ℂ) * I)) := by
  have hconj : conj ((x : ℂ) + (y : ℂ) * I) = (x : ℂ) - (y : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    · simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  have h := logDeriv_xi_conj (s := (x : ℂ) + (y : ℂ) * I) (by simpa using hx)
  rw [hconj] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- The bottom edge is minus the top edge, by `s ↦ 1 - s`. -/
private theorem H_bot_eq {T : ℝ} :
    HIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (-1) 2 (-T)
      = - HIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2))
          (-1) 2 T := by
  rw [HIntegral, HIntegral]
  have hpt : ∀ x : ℝ, logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      ((x : ℂ) + ((-T : ℝ) : ℂ) * I)
      = - logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((1 - x : ℝ) : ℂ) + (T : ℂ) * I) := by
    intro x
    have h1 : ((x : ℂ) + ((-T : ℝ) : ℂ) * I) = 1 - (((1 - x : ℝ) : ℂ) + (T : ℂ) * I) := by
      push_cast; ring
    rw [h1, logDeriv_xi_one_sub]
  rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_neg]
  congr 1
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun y : ℝ => logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      ((y : ℂ) + (T : ℂ) * I)) (a := (-1 : ℝ)) (b := (2 : ℝ)) (d := 1)
  rw [show (1 : ℝ) - 2 = -1 by norm_num, show (1 : ℝ) - (-1) = 2 by norm_num] at hcomp
  exact hcomp

set_option maxHeartbeats 4000000 in
/-- The top edge, halved: `H(-1,2,T) = 2 i Im ∫_{1/2}^2`. -/
private theorem H_top_eq {T : ℝ}
    (hcont : ContinuousOn (fun x : ℝ =>
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          ((x : ℂ) + (T : ℂ) * I)) (Set.uIcc (-1 : ℝ) (1 / 2)))
    (hcont' : ContinuousOn (fun x : ℝ =>
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          ((x : ℂ) + (T : ℂ) * I)) (Set.uIcc (1 / 2 : ℝ) 2)) :
    HIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (-1) 2 T
      = 2 * I * ((∫ x in (1 / 2 : ℝ)..2,
          (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            ((x : ℂ) + (T : ℂ) * I)).im : ℝ) : ℂ) := by
  rw [HIntegral]
  have hsplit : (∫ x in (-1 : ℝ)..2,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ((x : ℂ) + (T : ℂ) * I))
      = (∫ x in (-1 : ℝ)..(1 / 2),
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            ((x : ℂ) + (T : ℂ) * I))
        + ∫ x in (1 / 2 : ℝ)..2,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            ((x : ℂ) + (T : ℂ) * I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume))
      (hcont'.intervalIntegrable (μ := volume))).symm
  rw [hsplit]
  have hleft : (∫ x in (-1 : ℝ)..(1 / 2),
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ((x : ℂ) + (T : ℂ) * I))
      = - conj (∫ x in (1 / 2 : ℝ)..2,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            ((x : ℂ) + (T : ℂ) * I)) := by
    have hsub : (∫ x in (-1 : ℝ)..(1 / 2),
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            ((x : ℂ) + (T : ℂ) * I))
        = ∫ y in (1 / 2 : ℝ)..2,
            logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
              (((1 - y : ℝ) : ℂ) + (T : ℂ) * I) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun y : ℝ => logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((1 - y : ℝ) : ℂ) + (T : ℂ) * I)) (a := (-1 : ℝ)) (b := (1 / 2 : ℝ)) (d := 1)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - (-1) = 2 by norm_num] at hcomp
      have hsimp : ∀ x : ℝ, (1 : ℝ) - (1 - x) = x := fun x => by ring
      simpa only [hsimp] using hcomp
    rw [hsub]
    have hpt : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 2,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((1 - y : ℝ) : ℂ) + (T : ℂ) * I)
          = - conj (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
              ((y : ℂ) + (T : ℂ) * I)) := by
      intro y hy
      have hy0 : (0 : ℝ) < y := by
        rcases Set.mem_uIcc.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have h1 : (((1 - y : ℝ) : ℂ) + (T : ℂ) * I) = 1 - ((y : ℂ) - (T : ℂ) * I) := by
        push_cast; ring
      rw [h1, logDeriv_xi_one_sub, xi_logDeriv_sub y T hy0]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_neg,
      integral_conj_on hcont']
  rw [hleft,
    show -(conj (∫ x in (1 / 2 : ℝ)..2,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ((x : ℂ) + (T : ℂ) * I)))
      + (∫ x in (1 / 2 : ℝ)..2,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ((x : ℂ) + (T : ℂ) * I))
      = (∫ x in (1 / 2 : ℝ)..2,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ((x : ℂ) + (T : ℂ) * I))
        - conj (∫ x in (1 / 2 : ℝ)..2,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ((x : ℂ) + (T : ℂ) * I))
      from by ring, sub_conj_eq]
  congr 1
  rw [integral_im_on hcont']

set_option maxHeartbeats 4000000 in
/-- The vertical edges: `V(2) - V(-1) = 4 i Re ∫_0^T`. -/
private theorem V_diff_eq {T : ℝ}
    (hc2 : Continuous (fun y : ℝ =>
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((2 : ℝ) : ℂ) + (y : ℂ) * I))) :
    VIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) 2 (-T) T
      - VIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (-1) (-T) T
      = 4 * I * ((∫ y in (0 : ℝ)..T,
          (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re : ℝ) : ℂ) := by
  rw [VIntegral, VIntegral, smul_eq_mul, smul_eq_mul]
  have hneg_fun : (fun y : ℝ => logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
        (((2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I))
      = fun y : ℝ => conj (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    funext y
    have h2 : (((2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) = ((2 : ℝ) : ℂ) - (y : ℂ) * I := by
      push_cast; ring
    rw [h2, xi_logDeriv_sub 2 y (by norm_num)]
  have hA : (∫ y in (-T)..T,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((2 : ℝ) : ℂ) + (y : ℂ) * I))
      = (∫ y in (0 : ℝ)..T,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I))
        + conj (∫ y in (0 : ℝ)..T,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hsplit : (∫ y in (-T)..T,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I))
        = (∫ y in (-T)..0,
            logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
              (((2 : ℝ) : ℂ) + (y : ℂ) * I))
          + ∫ y in (0 : ℝ)..T,
              logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
                (((2 : ℝ) : ℂ) + (y : ℂ) * I) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc2.intervalIntegrable (μ := volume) (-T) 0)
        (hc2.intervalIntegrable (μ := volume) 0 T)).symm
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ => logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
        (((2 : ℝ) : ℂ) + (y : ℂ) * I)) (a := (0 : ℝ)) (b := T)
    simp only [neg_zero] at hcomp
    have hneg : (∫ y in (-T)..0,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I))
        = conj (∫ y in (0 : ℝ)..T,
            logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
              (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [← hcomp, hneg_fun, integral_conj' hc2 0 T]
    rw [hsplit, hneg]
    ring
  have hB : (∫ y in (-T)..T,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((-1 : ℝ) : ℂ) + (y : ℂ) * I))
      = - ((∫ y in (0 : ℝ)..T,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I))
        + conj (∫ y in (0 : ℝ)..T,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I))) := by
    have hpt : ∀ y : ℝ,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((-1 : ℝ) : ℂ) + (y : ℂ) * I)
          = - conj (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
              (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      intro y
      have h1 : (((-1 : ℝ) : ℂ) + (y : ℂ) * I) = 1 - (((2 : ℝ) : ℂ) - (y : ℂ) * I) := by
        push_cast; ring
      rw [h1, logDeriv_xi_one_sub, xi_logDeriv_sub 2 y (by norm_num)]
    have hcongr : (∫ y in (-T)..T,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((-1 : ℝ) : ℂ) + (y : ℂ) * I))
        = ∫ y in (-T)..T,
          (- conj (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I))) := by
      apply intervalIntegral.integral_congr
      intro y _
      exact hpt y
    rw [hcongr, intervalIntegral.integral_neg, integral_conj' hc2 (-T) T, hA, map_add,
      Complex.conj_conj]
    ring
  have hI : I * (∫ y in (-T)..T,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((2 : ℝ) : ℂ) + (y : ℂ) * I))
      - I * (∫ y in (-T)..T,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((-1 : ℝ) : ℂ) + (y : ℂ) * I))
      = I * ((∫ y in (-T)..T,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((2 : ℝ) : ℂ) + (y : ℂ) * I))
        - (∫ y in (-T)..T,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((-1 : ℝ) : ℂ) + (y : ℂ) * I))) := by ring
  rw [hI, hA, hB]
  have hfour : ((∫ y in (0 : ℝ)..T,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((2 : ℝ) : ℂ) + (y : ℂ) * I))
        + conj (∫ y in (0 : ℝ)..T,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I)))
      - -((∫ y in (0 : ℝ)..T,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((2 : ℝ) : ℂ) + (y : ℂ) * I))
        + conj (∫ y in (0 : ℝ)..T,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I)))
      = 4 * ((∫ y in (0 : ℝ)..T,
          logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
            (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re : ℂ) := by
    rw [add_conj_eq]
    ring
  rw [hfour]
  have him : (∫ y in (0 : ℝ)..T,
      (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
        (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re)
      = (∫ y in (0 : ℝ)..T,
        logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
          (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re :=
    integral_re_on hc2.continuousOn
  rw [← him]
  ring

set_option maxHeartbeats 4000000 in
/-- The `xi` box integral is `4 i` times the difference of the two open edges. -/
private theorem xi_rect_eq {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    RectangleIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2))
        (⟨-1, -T⟩ : ℂ) (⟨2, T⟩ : ℂ)
      = 4 * I * (((∫ y in (0 : ℝ)..T,
            (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
              (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re : ℝ) : ℂ)
          - ((∫ x in (1 / 2 : ℝ)..2,
            (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
              ((x : ℂ) + (T : ℂ) * I)).im : ℝ) : ℂ)) := by
  classical
  have hT0 : (0 : ℝ) < T := by linarith
  have hne_top : ∀ x : ℝ, -1 ≤ x → x ≤ 2 →
      (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
        ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro x h1 h2
    refine xi_ne_zero_on_rect hT0 hord ?_ (Or.inl (by simp))
    rw [mem_Rect (by norm_num) (by linarith)]
    exact ⟨by simpa using h1, by simpa using h2, by simp [hT0.le], by simp⟩
  have hne2 : ∀ y : ℝ, (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      (((2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 := by
    intro y
    refine xi_ne_zero_of_one_le_re ?_
    simp
  have hne1 : ∀ y : ℝ, (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      (((-1 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 := by
    intro y
    refine xi_ne_zero_of_re_le_zero ?_
    simp
  have hcont1 : ContinuousOn (fun x : ℝ =>
      logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ((x : ℂ) + (T : ℂ) * I))
      (Set.uIcc (-1 : ℝ) (1 / 2)) := by
    have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I)) (Set.uIcc (-1 : ℝ) (1 / 2)) := by
      fun_prop
    have h := continuousOn_logDeriv_xi.comp hc (fun x hx => by
      have h1 : (-1 : ℝ) ≤ x := by
        rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
      have h2 : x ≤ 2 := by
        rcases Set.mem_uIcc.mp hx with ⟨_, b⟩ | ⟨_, b⟩ <;> linarith
      exact hne_top x h1 h2)
    simpa only [Function.comp_def] using h
  have hcont2 : ContinuousOn (fun x : ℝ =>
      logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ((x : ℂ) + (T : ℂ) * I))
      (Set.uIcc (1 / 2 : ℝ) 2) := by
    have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I)) (Set.uIcc (1 / 2 : ℝ) 2) := by
      fun_prop
    have h := continuousOn_logDeriv_xi.comp hc (fun x hx => by
      have h1 : (-1 : ℝ) ≤ x := by
        rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
      have h2 : x ≤ 2 := by
        rcases Set.mem_uIcc.mp hx with ⟨_, b⟩ | ⟨_, b⟩ <;> linarith
      exact hne_top x h1 h2)
    simpa only [Function.comp_def] using h
  have hcontv : Continuous (fun y : ℝ =>
      logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
        (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hc : Continuous (fun y : ℝ => (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by fun_prop
    have h := continuousOn_logDeriv_xi.comp_continuous hc (fun y => hne2 y)
    simpa only [Function.comp_def] using h
  have hbot := H_bot_eq (T := T)
  have htop := H_top_eq hcont1 hcont2
  have hvert := V_diff_eq (T := T) hcontv
  simp only [RectangleIntegral]
  rw [show HIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (-1) 2 (-T)
        - HIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (-1) 2 T
        + VIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) 2 (-T) T
        - VIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (-1) (-T) T
      = (HIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (-1) 2 (-T)
          - HIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (-1) 2 T)
        + (VIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) 2 (-T) T
          - VIntegral (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)) (-1) (-T) T)
      from by ring]
  rw [hbot, htop, hvert]
  ring

private lemma sum5_re (a b c d e : ℂ) :
    (a + b - c + d + e).re = a.re + b.re - c.re + d.re + e.re := by
  simp [Complex.add_re, Complex.sub_re]

private lemma sum5_im (a b c d e : ℂ) :
    (a + b - c + d + e).im = a.im + b.im - c.im + d.im + e.im := by
  simp [Complex.add_im, Complex.sub_im]

private lemma integral_five {f1 f2 f3 f4 f5 : ℝ → ℝ} {a b : ℝ}
    (h1 : IntervalIntegrable f1 volume a b) (h2 : IntervalIntegrable f2 volume a b)
    (h3 : IntervalIntegrable f3 volume a b) (h4 : IntervalIntegrable f4 volume a b)
    (h5 : IntervalIntegrable f5 volume a b) :
    (∫ x in a..b, (f1 x + f2 x + f3 x + f4 x + f5 x))
      = (∫ x in a..b, f1 x) + (∫ x in a..b, f2 x) + (∫ x in a..b, f3 x)
        + (∫ x in a..b, f4 x) + (∫ x in a..b, f5 x) := by
  have h12 : IntervalIntegrable (fun x => f1 x + f2 x) volume a b := h1.add h2
  have h123 : IntervalIntegrable (fun x => f1 x + f2 x + f3 x) volume a b := h12.add h3
  have h1234 : IntervalIntegrable (fun x => f1 x + f2 x + f3 x + f4 x) volume a b := h123.add h4
  rw [intervalIntegral.integral_add h1234 h5, intervalIntegral.integral_add h123 h4,
    intervalIntegral.integral_add h12 h3, intervalIntegral.integral_add h1 h2]

private lemma continuousAt_logDeriv_zeta {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s := by
  have ha : AnalyticAt ℂ riemannZeta s := analyticAt_riemannZeta' hs
  have hcd : ContinuousAt (deriv riemannZeta) s := ha.deriv.continuousAt
  have hcg : ContinuousAt riemannZeta s := ha.continuousAt
  have hfun : logDeriv riemannZeta = deriv riemannZeta / riemannZeta := by
    funext x; rw [logDeriv_apply, Pi.div_apply]
  rw [hfun]
  exact hcd.div hcg hz

private lemma continuous_logDeriv_zeta_two (y : ℝ) :
    ContinuousAt (fun y : ℝ => logDeriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)) y := by
  refine (continuousAt_logDeriv_zeta ?_ ?_).comp (by fun_prop)
  · intro h
    have h2 := congrArg Complex.re h
    simp at h2
  exact riemannZeta_ne_zero_of_one_le_re (by simp : (1 : ℝ) ≤ ((((2 : ℝ) : ℂ) + (y : ℂ) * I)).re)

private lemma continuous_re_logDeriv_zeta_two :
    Continuous (fun y : ℝ => (logDeriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re) :=
  Complex.continuous_re.comp (continuous_iff_continuousAt.mpr continuous_logDeriv_zeta_two)

private lemma continuous_im_logDeriv_zeta_two :
    Continuous (fun y : ℝ => (logDeriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)).im) :=
  Complex.continuous_im.comp (continuous_iff_continuousAt.mpr continuous_logDeriv_zeta_two)

private lemma continuous_inv_add_I (c : ℝ) (hc : c ≠ 0) :
    Continuous (fun y : ℝ => 1 / (((c : ℝ) : ℂ) + (y : ℂ) * I)) := by
  refine Continuous.div continuous_const ?_ ?_
  · fun_prop
  · intro y h
    have h2 := congrArg Complex.re h
    simp at h2
    exact hc h2

private lemma continuous_logDeriv_Gamma_one_add :
    Continuous (fun y : ℝ => logDeriv Complex.Gamma (1 + (y / 2 : ℝ) * I)) := by
  have hc : Continuous (fun y : ℝ => (1 : ℂ) + (y / 2 : ℝ) * I) := by fun_prop
  have hne : ∀ y : ℝ, ((1 : ℂ) + (y / 2 : ℝ) * I) ∈ {z : ℂ | 0 < z.re} := by
    intro y; simpa using (by norm_num : (0:ℝ) < 1)
  have hg : ContinuousOn (logDeriv Complex.Gamma) {z : ℂ | 0 < z.re} := by
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
      intro z hz
      exact (Complex.differentiableAt_Gamma z (fun m h => by
        have hz' : 0 < z.re := hz
        have hr : z.re = -(m : ℝ) := by have := congrArg Complex.re h; simpa using this
        rw [hr] at hz'
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith)).differentiableWithinAt
    have ha : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hd.analyticOnNhd hU
    have hcd : ContinuousOn (deriv Complex.Gamma) {z : ℂ | 0 < z.re} := ha.deriv.continuousOn
    have hcg : ContinuousOn Complex.Gamma {z : ℂ | 0 < z.re} := hd.continuousOn
    have hfun : logDeriv Complex.Gamma = deriv Complex.Gamma / Complex.Gamma := by
      funext x; rw [logDeriv_apply, Pi.div_apply]
    rw [hfun]
    exact hcd.div hcg (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)
  have h := hg.comp_continuous hc hne
  simpa only [Function.comp_def] using h

private lemma continuousOn_logDeriv_Gamma :
    ContinuousOn (logDeriv Complex.Gamma) {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    exact (Complex.differentiableAt_Gamma z (fun m h => by
      have hz' : 0 < z.re := hz
      have hr : z.re = -(m : ℝ) := by have := congrArg Complex.re h; simpa using this
      rw [hr] at hz'
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hd.analyticOnNhd hU
  have hcd : ContinuousOn (deriv Complex.Gamma) {z : ℂ | 0 < z.re} := ha.deriv.continuousOn
  have hcg : ContinuousOn Complex.Gamma {z : ℂ | 0 < z.re} := hd.continuousOn
  have hfun : logDeriv Complex.Gamma = deriv Complex.Gamma / Complex.Gamma := by
    funext x; rw [logDeriv_apply, Pi.div_apply]
  rw [hfun]
  exact hcd.div hcg (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)

set_option maxHeartbeats 4000000 in
/-- The right edge of the box, in real form. -/
private theorem ReX_eval {T : ℝ} (hT : 14 ≤ T) :
    (∫ y in (0 : ℝ)..T, (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
        (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re)
      = Real.arctan (T / 2) + Real.arctan T - T / 2 * Real.log Real.pi
        + (∫ y in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 + (y / 2 : ℝ) * I)).re / 2)
        + (∫ y in (0 : ℝ)..T, (logDeriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hpt : ∀ y ∈ Set.uIcc (0 : ℝ) T,
      (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
        (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re
      = (1 / (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re
        + (1 / (((1 : ℝ) : ℂ) + (y : ℂ) * I)).re
        + (-(Real.log Real.pi) / 2)
        + (logDeriv Complex.Gamma (1 + (y / 2 : ℝ) * I)).re / 2
        + (logDeriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re := by
    intro y _
    have hzne : riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp)
    have hne1 : (((2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 1 := by
      intro h; have h2 := congrArg Complex.re h; simp at h2
    have hsplit := logDeriv_xi_split (s := (((2 : ℝ) : ℂ) + (y : ℂ) * I)) (by simp) hne1 hzne
    rw [hsplit, sum5_re]
    have e1 : (1 / ((((2 : ℝ) : ℂ) + (y : ℂ) * I) - 1)) = 1 / (((1 : ℝ) : ℂ) + (y : ℂ) * I) := by
      congr 1; push_cast; ring
    rw [e1]
    have e2 : ((Real.log Real.pi : ℂ) / 2).re = (Real.log Real.pi) / 2 := by
      simp [Complex.div_re, Complex.normSq_apply]
    rw [e2]
    have e3 : (Complex.digamma ((((2 : ℝ) : ℂ) + (y : ℂ) * I) / 2) / 2).re
        = (logDeriv Complex.Gamma (1 + (y / 2 : ℝ) * I)).re / 2 := by
      have h2 : ((((2 : ℝ) : ℂ) + (y : ℂ) * I) / 2) = (1 + (y / 2 : ℝ) * I) := by
        push_cast; ring
      rw [h2, show Complex.digamma = logDeriv Complex.Gamma from Complex.digamma_def]
      simp
    rw [e3]
    ring
  rw [intervalIntegral.integral_congr hpt]
  have i1 : IntervalIntegrable (fun y : ℝ => (1 / (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re)
      volume (0 : ℝ) T :=
    (Complex.continuous_re.comp (continuous_inv_add_I 2 (by norm_num))).intervalIntegrable 0 T
  have i2 : IntervalIntegrable (fun y : ℝ => (1 / (((1 : ℝ) : ℂ) + (y : ℂ) * I)).re)
      volume (0 : ℝ) T :=
    (Complex.continuous_re.comp (continuous_inv_add_I 1 (by norm_num))).intervalIntegrable 0 T
  have i3 : IntervalIntegrable (fun _ : ℝ => -(Real.log Real.pi) / 2) volume (0 : ℝ) T :=
    intervalIntegrable_const
  have i4 : IntervalIntegrable (fun y : ℝ =>
      (logDeriv Complex.Gamma (1 + (y / 2 : ℝ) * I)).re / 2) volume (0 : ℝ) T :=
    ((Complex.continuous_re.comp continuous_logDeriv_Gamma_one_add).div_const 2).intervalIntegrable 0 T
  have i5 : IntervalIntegrable (fun y : ℝ =>
      (logDeriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re) volume (0 : ℝ) T :=
    continuous_re_logDeriv_zeta_two.intervalIntegrable 0 T
  rw [integral_five i1 i2 i3 i4 i5]
  rw [show (∫ y in (0 : ℝ)..T, (1 / (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re) = Real.arctan (T / 2)
    from by simpa using integral_re_two_add_I (T := T) hT0]
  rw [show (∫ y in (0 : ℝ)..T, (1 / (((1 : ℝ) : ℂ) + (y : ℂ) * I)).re) = Real.arctan T
    from by simpa using integral_re_one_add_I (T := T)]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

set_option maxHeartbeats 4000000 in
/-- The top edge of the box, in real form. -/
private theorem ImK_eval {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    (∫ x in (1 / 2 : ℝ)..2, (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
        ((x : ℂ) + (T : ℂ) * I)).im)
      = - Real.arctan (2 / T) - Real.arctan (1 / T)
        + (∫ x in (1 / 2 : ℝ)..2,
            (logDeriv Complex.Gamma (((x : ℂ) + (T : ℂ) * I) / 2)).im / 2)
        + (∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hpt : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 2,
      (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
        ((x : ℂ) + (T : ℂ) * I)).im
      = (1 / ((x : ℂ) + (T : ℂ) * I)).im
        + (1 / (((x : ℂ) - 1) + (T : ℂ) * I)).im
        + 0
        + (logDeriv Complex.Gamma (((x : ℂ) + (T : ℂ) * I) / 2)).im / 2
        + (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im := by
    intro x hx
    have hx1 : (1 / 2 : ℝ) ≤ x := by
      rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
    have hx2 : x ≤ 2 := by
      rcases Set.mem_uIcc.mp hx with ⟨_, b⟩ | ⟨_, b⟩ <;> linarith
    have hzne : riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
      rcases lt_or_ge x 1 with h | h
      · intro hzero
        exact hord ((x : ℂ) + (T : ℂ) * I) hzero (by simpa using (by linarith : (0:ℝ) < x))
          (by simpa using h) (by simp)
      · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h)
    have hne1 : ((x : ℂ) + (T : ℂ) * I) ≠ 1 := by
      intro h
      have h2 := congrArg Complex.im h
      simp at h2
      linarith
    have hsplit := logDeriv_xi_split (s := ((x : ℂ) + (T : ℂ) * I))
      (by simpa using (by linarith : (0:ℝ) < x)) hne1 hzne
    rw [hsplit, sum5_im]
    have e1 : (1 / (((x : ℂ) + (T : ℂ) * I) - 1)) = 1 / (((x : ℂ) - 1) + (T : ℂ) * I) := by
      congr 1; ring
    rw [e1]
    have e2 : ((Real.log Real.pi : ℂ) / 2).im = 0 := by simp
    rw [e2]
    have e3 : (Complex.digamma (((x : ℂ) + (T : ℂ) * I) / 2) / 2).im
        = (logDeriv Complex.Gamma (((x : ℂ) + (T : ℂ) * I) / 2)).im / 2 := by
      rw [show Complex.digamma = logDeriv Complex.Gamma from Complex.digamma_def]
      simp
    rw [e3]
    ring
  rw [intervalIntegral.integral_congr hpt]
  have cf1 : Continuous (fun x : ℝ => (1 / ((x : ℂ) + (T : ℂ) * I)).im) := by
    refine Complex.continuous_im.comp (Continuous.div continuous_const ?_ ?_)
    · fun_prop
    · intro x h
      have h2 := congrArg Complex.im h
      simp at h2
      linarith
  have cf2 : Continuous (fun x : ℝ => (1 / (((x : ℂ) - 1) + (T : ℂ) * I)).im) := by
    refine Complex.continuous_im.comp (Continuous.div continuous_const ?_ ?_)
    · fun_prop
    · intro x h
      have h2 := congrArg Complex.im h
      simp at h2
      linarith
  have cf4 : ContinuousOn (fun x : ℝ =>
      (logDeriv Complex.Gamma (((x : ℂ) + (T : ℂ) * I) / 2)).im) (Set.uIcc (1 / 2 : ℝ) 2) := by
    have hc : ContinuousOn (fun x : ℝ => (((x : ℂ) + (T : ℂ) * I) / 2))
        (Set.uIcc (1 / 2 : ℝ) 2) := by fun_prop
    have hmem : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 2, (((x : ℂ) + (T : ℂ) * I) / 2) ∈ {z : ℂ | 0 < z.re} := by
      intro x hx
      have hx1 : (1 / 2 : ℝ) ≤ x := by
        rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
      have hre : (((x : ℂ) + (T : ℂ) * I) / 2).re = x / 2 := by
        simp [Complex.div_re, Complex.normSq_apply]
      simp only [Set.mem_setOf_eq]
      rw [hre]
      linarith
    exact Complex.continuous_im.comp_continuousOn (continuousOn_logDeriv_Gamma.comp hc hmem)
  have cf5 : ContinuousOn (fun x : ℝ =>
      (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) (Set.uIcc (1 / 2 : ℝ) 2) := by
    have hS : ContinuousOn (logDeriv riemannZeta) {z : ℂ | z ≠ 1 ∧ riemannZeta z ≠ 0} :=
      fun z hz => (continuousAt_logDeriv_zeta hz.1 hz.2).continuousWithinAt
    have hmaps : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 2,
        ((x : ℂ) + (T : ℂ) * I) ∈ {z : ℂ | z ≠ 1 ∧ riemannZeta z ≠ 0} := by
      intro x hx
      have hx1 : (1 / 2 : ℝ) ≤ x := by
        rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
      refine ⟨?_, ?_⟩
      · intro h
        have h2 := congrArg Complex.im h
        simp at h2
        linarith
      · rcases lt_or_ge x 1 with h | h
        · intro hzero
          exact hord ((x : ℂ) + (T : ℂ) * I) hzero (by simpa using (by linarith : (0:ℝ) < x))
            (by simpa using h) (by simp)
        · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h)
    have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I)) (Set.uIcc (1 / 2 : ℝ) 2) := by
      fun_prop
    exact Complex.continuous_im.comp_continuousOn (hS.comp hc hmaps)
  have i1 : IntervalIntegrable (fun x : ℝ => (1 / ((x : ℂ) + (T : ℂ) * I)).im)
      volume (1 / 2 : ℝ) 2 := cf1.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => (1 / (((x : ℂ) - 1) + (T : ℂ) * I)).im)
      volume (1 / 2 : ℝ) 2 := cf2.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (1 / 2 : ℝ) 2 :=
    intervalIntegrable_const
  have i4 : IntervalIntegrable (fun x : ℝ =>
      (logDeriv Complex.Gamma (((x : ℂ) + (T : ℂ) * I) / 2)).im / 2)
      volume (1 / 2 : ℝ) 2 := cf4.div_const 2 |>.intervalIntegrable (μ := volume)
  have i5 : IntervalIntegrable (fun x : ℝ =>
      (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) volume (1 / 2 : ℝ) 2 :=
    cf5.intervalIntegrable (μ := volume)
  rw [integral_five i1 i2 i3 i4 i5]
  rw [show (∫ x in (1 / 2 : ℝ)..2, (1 / ((x : ℂ) + (T : ℂ) * I)).im)
      = -(Real.arctan (2 / T) - Real.arctan ((1 / 2) / T))
      from by simpa using integral_im_x_add_TI (T := T) hT0]
  rw [show (∫ x in (1 / 2 : ℝ)..2, (1 / (((x : ℂ) - 1) + (T : ℂ) * I)).im)
      = -(Real.arctan (1 / T) - Real.arctan ((1 / 2 - 1) / T))
      from by simpa using integral_im_x_sub_one_add_TI (T := T) hT0]
  rw [intervalIntegral.integral_zero]
  have hodd : Real.arctan ((1 / 2 - 1) / T) = - Real.arctan ((1 / 2) / T) := by
    rw [show (1 / 2 - 1 : ℝ) / T = -((1 / 2) / T) by ring, Real.arctan_neg]
  rw [hodd]
  ring

private lemma arctan_pair {T : ℝ} (hT : 0 < T) :
    Real.arctan (T / 2) + Real.arctan T + Real.arctan (2 / T) + Real.arctan (1 / T)
      = Real.pi := by
  have h2 : Real.arctan (2 / T) = Real.pi / 2 - Real.arctan (T / 2) := by
    have he : (2 / T : ℝ) = (T / 2)⁻¹ := by field_simp
    rw [he]
    exact Real.arctan_inv_of_pos (by linarith)
  have h1 : Real.arctan (1 / T) = Real.pi / 2 - Real.arctan T := by
    have he : (1 / T : ℝ) = T⁻¹ := by norm_num
    rw [he]
    exact Real.arctan_inv_of_pos hT
  rw [h2, h1]
  ring

private lemma arctan_two_div {T : ℝ} (hT : 0 < T) :
    Real.arctan (2 / T) = Real.pi / 2 - Real.arctan (T / 2) := by
  have he : (2 / T : ℝ) = (T / 2)⁻¹ := by field_simp
  rw [he]
  exact Real.arctan_inv_of_pos (by linarith)

private lemma arctan_one_div {T : ℝ} (hT : 0 < T) :
    Real.arctan (1 / T) = Real.pi / 2 - Real.arctan T := by
  have he : (1 / T : ℝ) = T⁻¹ := by norm_num
  rw [he]
  exact Real.arctan_inv_of_pos hT

private lemma gamma_box_P {T : ℝ} (hT : 0 < T) :
    (∫ y in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 + (y / 2 : ℝ) * I)).re / 2)
      = (∫ x in (1 / 2 : ℝ)..2,
          (logDeriv Complex.Gamma (((x : ℂ) + (T : ℂ) * I) / 2)).im / 2)
        + (∫ y in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (y / 2 : ℝ) * I)).re / 2) := by
  have h := gamma_box hT
  linarith

private lemma mul_div_self_pi (x : ℝ) : Real.pi * (x / Real.pi) = x := by
  field_simp

private lemma continuous_logDeriv_zeta_two' :
    Continuous (fun y : ℝ => logDeriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)) :=
  continuous_iff_continuousAt.mpr continuous_logDeriv_zeta_two

private lemma continuousOn_im_logDeriv_zeta_seg {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ContinuousOn (fun x : ℝ => (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im)
      (Set.uIcc (1 / 2 : ℝ) 2) := by
  have hS : ContinuousOn (logDeriv riemannZeta) {z : ℂ | z ≠ 1 ∧ riemannZeta z ≠ 0} :=
    fun z hz => (continuousAt_logDeriv_zeta hz.1 hz.2).continuousWithinAt
  have hmaps : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 2,
      ((x : ℂ) + (T : ℂ) * I) ∈ {z : ℂ | z ≠ 1 ∧ riemannZeta z ≠ 0} := by
    intro x hx
    have hx1 : (1 / 2 : ℝ) ≤ x := by
      rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
    refine ⟨?_, ?_⟩
    · intro h
      have h2 := congrArg Complex.im h
      simp at h2
      linarith
    · rcases lt_or_ge x 1 with h | h
      · intro hzero
        exact hord ((x : ℂ) + (T : ℂ) * I) hzero (by simpa using (by linarith : (0:ℝ) < x))
          (by simpa using h) (by simp)
      · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h)
  have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I)) (Set.uIcc (1 / 2 : ℝ) 2) := by
    fun_prop
  exact Complex.continuous_im.comp_continuousOn (hS.comp hc hmaps)

set_option maxHeartbeats 4000000 in
private theorem zetaS_eval {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    Real.pi * zetaS T
      = (∫ y in (0 : ℝ)..T, (logDeriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re)
        - (∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im) := by
  have hpi := Real.pi_pos
  unfold zetaS
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  have hcontA : Continuous (fun t : ℝ =>
      logDeriv riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I) * I) :=
    continuous_logDeriv_zeta_two'.mul continuous_const
  have hcontA' : ContinuousOn (fun t : ℝ =>
      logDeriv riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I) * I) (Set.uIcc (0 : ℝ) T) :=
    hcontA.continuousOn
  have hcontB := continuousOn_im_logDeriv_zeta_seg hT hord
  have hB : ContinuousOn (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I))
      (Set.uIcc (1 / 2 : ℝ) 2) := by
    have hS : ContinuousOn (logDeriv riemannZeta) {z : ℂ | z ≠ 1 ∧ riemannZeta z ≠ 0} :=
      fun z hz => (continuousAt_logDeriv_zeta hz.1 hz.2).continuousWithinAt
    have hmaps : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 2,
        ((x : ℂ) + (T : ℂ) * I) ∈ {z : ℂ | z ≠ 1 ∧ riemannZeta z ≠ 0} := by
      intro x hx
      have hx1 : (1 / 2 : ℝ) ≤ x := by
        rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
      refine ⟨?_, ?_⟩
      · intro h
        have h2 := congrArg Complex.im h
        simp at h2
        linarith
      · rcases lt_or_ge x 1 with h | h
        · intro hzero
          exact hord ((x : ℂ) + (T : ℂ) * I) hzero (by simpa using (by linarith : (0:ℝ) < x))
            (by simpa using h) (by simp)
        · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h)
    have hc : ContinuousOn (fun x : ℝ => ((x : ℂ) + (T : ℂ) * I)) (Set.uIcc (1 / 2 : ℝ) 2) := by
      fun_prop
    exact hS.comp hc hmaps
  have hA : (∫ t in (0 : ℝ)..T,
        logDeriv riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I) * I).im
      = ∫ t in (0 : ℝ)..T, (logDeriv riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by
    rw [← integral_im_on hcontA']
    apply intervalIntegral.integral_congr
    intro t _
    exact Complex.mul_I_im _
  have hB' : (∫ σ in (1 / 2 : ℝ)..2,
        logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im
      = ∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im :=
    (integral_im_on hB).symm
  rw [Complex.sub_im, hA, hB']
  exact mul_div_self_pi _

private lemma zetaS_R {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    (∫ y in (0 : ℝ)..T, (logDeriv riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re)
      = (∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im)
        + Real.pi * zetaS T := by
  have h := zetaS_eval hT hord
  linarith


end BookZeroS1127bHelpers


/-- PROVED: Helfgott book Part I, page 73, the argument principle step of display 3.62: off
ordinates, N of T = theta of T over pi + 1 + S of T, exact. Class HARD: argument principle on a
rectangle, the functional equation of zeta, and the reflection symmetry that turns the book's
contour C into the one sided path of `zetaS`. The count is the one sided `bookCount` for chi
modulo 1, whose L function is zeta; zeta has no zero of the strip at height 0, so the half weight
there plays no role. Checked with mpmath at T = 20: S of T = -0.3778 both ways.
The residue sum of the rectangle from -1 - iT to 2 + iT is twice `bookCount` in this file, the
factor two being the conjugation pairing of the strip zeros, so a zero on the real axis would be
counted once and weighted one half, as `bookCount` does; no use of a zero free real axis is made. -/
theorem backlund_362 (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    bookCount χ T = rsTheta T / Real.pi + 1 + zetaS T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hb : ∀ u ∈ RectangleBorder (⟨-1, -T⟩ : ℂ) (⟨2, T⟩ : ℂ),
      (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) u ≠ 0 := by
    intro u hu
    have hrect := rectangleBorder_subset_rectangle (⟨-1, -T⟩ : ℂ) (⟨2, T⟩ : ℂ) hu
    have hcond : u.im = T ∨ u.im = -T ∨ u.re = 2 ∨ u.re = -1 := by
      have hu' := hu
      simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
        Set.mem_uIcc] at hu'
      rcases hu' with ((⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩) | ⟨h, _⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    exact xi_ne_zero_on_rect hT0 hord hrect hcond
  have hfin : (Complex.Rectangle (⟨-1, -T⟩ : ℂ) (⟨2, T⟩ : ℂ)
      ∩ {u | (u * (u - 1) * completedRiemannZeta₀ u + 1) / 2 = 0}).Finite := by
    rw [rect_zero_set hT0 χ]
    exact strip_finite χ T
  have harg := rect_logDeriv_eq_sum_mult
    (f := fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
    (z := (⟨-1, -T⟩ : ℂ)) (w := (⟨2, T⟩ : ℂ)) (by norm_num) (by linarith)
    (fun u _ => analyticAt_xi u) (fun u _ => analyticOrderAt_xi_ne_top u) hb hfin
  have hrecti := xi_rect_eq hT hord
  have hcount := rect_count_eq (χ := χ) hT hord hfin
  set X : ℝ := ∫ y in (0 : ℝ)..T,
    (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      (((2 : ℝ) : ℂ) + (y : ℂ) * I)).re with hXdef
  set Y : ℝ := ∫ x in (1 / 2 : ℝ)..2,
    (logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      ((x : ℂ) + (T : ℂ) * I)).im with hYdef
  have hXY : bookCount χ T = (X - Y) / Real.pi := by
    have harg2 := harg
    simp only [RectangleIntegral', smul_eq_mul] at harg2
    rw [hrecti] at harg2
    have hR : (∑ ρ ∈ hfin.toFinset,
        (analyticOrderNatAt (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) ρ : ℂ))
        = ((2 * bookCount χ T : ℝ) : ℂ) := by
      rw [← hcount]
      push_cast
      ring
    rw [hR] at harg2
    have hcast : (1 / (2 * (Real.pi : ℂ) * I)) * (4 * I * ((X : ℂ) - (Y : ℂ)))
        = ((2 / Real.pi * (X - Y) : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [hcast] at harg2
    have h2 : 2 / Real.pi * (X - Y) = 2 * bookCount χ T := by
      exact_mod_cast harg2
    field_simp at h2 ⊢
    linarith
  rw [hXY, hXdef, hYdef, ReX_eval hT, ImK_eval hT hord, gamma_box_P hT0,
    arctan_two_div hT0, arctan_one_div hT0, rsTheta, zetaS_R hT0 hord]
  field_simp
  ring


open Filter Topology

/-- The path 1/4 + it/2 avoids the poles of Gamma. -/
lemma path_ne (t : ℝ) : ∀ m : ℕ, (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ -m := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The integrand of `rsTheta` is continuous. -/
lemma cont_f : Continuous (fun t : ℝ => (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2) := by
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
lemma theta_hasDerivAt (t : ℝ) : HasDerivAt rsTheta
    ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 - Real.log Real.pi / 2) t := by
  have h1 := (cont_f.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 : HasDerivAt (fun T : ℝ => T / 2 * Real.log Real.pi) (Real.log Real.pi / 2) t := by
    have := ((hasDerivAt_id t).div_const 2).mul_const (Real.log Real.pi)
    convert this using 1; simp; ring
  exact h1.sub h2

/-- The derivative of the Stirling main term with the 1/48 T term. -/
lemma theta0_hasDerivAt {t : ℝ} (ht : 0 < t) :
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
lemma cube_hasDerivAt {t : ℝ} (ht : 0 < t) (c : ℝ) :
    HasDerivAt (fun T : ℝ => c / T ^ 3) (-(3 * c) / t ^ 4) t := by
  have := ((hasDerivAt_pow 3 t).inv (by positivity)).const_mul c
  convert this using 1
  · funext T; simp [div_eq_mul_inv]
  · field_simp; ring

/-- The point `1/4 + i x/2` of the vertical line of the book: its real part. -/
private lemma zc_re (x : ℝ) : (1 / 4 + ((x / 2 : ℝ) : ℂ) * I).re = 1 / 4 := by simp

/-- Its positive real part, so Gamma is analytic there. -/
private lemma zc_re_pos (x : ℝ) : 0 < (1 / 4 + ((x / 2 : ℝ) : ℂ) * I).re := by
  rw [zc_re]; norm_num

/-- The point is nonzero. -/
private lemma zc_ne_zero (x : ℝ) : (1 / 4 + ((x / 2 : ℝ) : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [zc_re] at this
  simp at this

/-- The squared norm of the point. -/
private lemma zc_normSq (x : ℝ) :
    Complex.normSq (1 / 4 + ((x / 2 : ℝ) : ℂ) * I) = 1 / 16 + x ^ 2 / 4 := by
  rw [Complex.normSq_apply]
  simp
  ring

/-- The norm of the point, `sqrt (x^2 + 1/4) / 2`. -/
private lemma zc_norm (x : ℝ) :
    ‖(1 / 4 + ((x / 2 : ℝ) : ℂ) * I)‖ = Real.sqrt (x ^ 2 + 1 / 4) / 2 := by
  rw [Complex.norm_def, zc_normSq,
    show (1 : ℝ) / 16 + x ^ 2 / 4 = (x ^ 2 + 1 / 4) / 4 by ring,
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- The real part of the reciprocal, `4 / (1 + 4 x^2)`. -/
private lemma zc_inv_re (x : ℝ) :
    (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)).re = 4 / (1 + 4 * x ^ 2) := by
  have hz := zc_ne_zero x
  have hone : (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)) = (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)⁻¹ := by
    simp
  rw [hone, Complex.inv_re, zc_re, zc_normSq]
  have : (1 : ℝ) / 16 + x ^ 2 / 4 = (1 + 4 * x ^ 2) / 16 := by ring
  rw [this]
  field_simp
  norm_num

/-- The integral of the real part of the reciprocal over the vertical line. -/
private lemma integral_zc_inv_re (T : ℝ) :
    ∫ x in (0 : ℝ)..T, (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)).re = 2 * Real.arctan (2 * T) := by
  have hpt : ∀ x : ℝ, (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)).re = 4 / (1 + 4 * x ^ 2) := zc_inv_re
  have hd : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => 2 * Real.arctan (2 * y)) (4 / (1 + 4 * x ^ 2)) x := by
    intro x
    have h2 : HasDerivAt (fun y : ℝ => (2 : ℝ) * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun y : ℝ => Real.arctan ((fun z : ℝ => (2 : ℝ) * z) y))
        (1 / (1 + (2 * x) ^ 2) * 2) x := h2.arctan
    refine (h3.const_mul (2 : ℝ)).congr_deriv ?_
    field_simp
    ring
  have hcont : Continuous (fun x : ℝ => 4 / (1 + 4 * x ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  rw [show (fun x : ℝ => (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)).re) = fun x => 4 / (1 + 4 * x ^ 2)
    from funext hpt]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable 0 T)]
  simp

/-- The integral of `log ‖1/4 + i x/2‖ / 2`, the real part of the logarithm, over the
vertical line. -/
private lemma integral_zc_log (T : ℝ) :
    ∫ x in (0 : ℝ)..T, Real.log ‖(1 / 4 + ((x / 2 : ℝ) : ℂ) * I)‖ / 2 =
      (T * Real.log (T ^ 2 + 1 / 4) - 2 * T + Real.arctan (2 * T) - 2 * (T * Real.log 2)) / 4 := by
  set F : ℝ → ℝ := fun x =>
    (x * Real.log (x ^ 2 + 1 / 4) - 2 * x + Real.arctan (2 * x) - 2 * (x * Real.log 2)) / 4 with hF
  have hpt : ∀ x : ℝ, Real.log ‖(1 / 4 + ((x / 2 : ℝ) : ℂ) * I)‖ / 2 =
      (Real.log (x ^ 2 + 1 / 4) - 2 * Real.log 2) / 4 := by
    intro x
    have h1 : (0 : ℝ) < x ^ 2 + 1 / 4 := by positivity
    have hs : Real.sqrt (x ^ 2 + 1 / 4) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    rw [zc_norm, Real.log_div hs (by norm_num : (2 : ℝ) ≠ 0), Real.log_sqrt h1.le]
    ring
  have hd : ∀ x : ℝ, 0 < x ^ 2 + 1 / 4 →
      HasDerivAt F ((Real.log (x ^ 2 + 1 / 4) - 2 * Real.log 2) / 4) x := by
    intro x hx
    rw [hF]
    have hx0 : x ^ 2 + 1 / 4 ≠ 0 := hx.ne'
    have hx1 : (1 : ℝ) + 4 * x ^ 2 ≠ 0 := by positivity
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 + 1 / 4) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_add ((1 : ℝ) / 4)
      simpa using h
    have h1 : HasDerivAt (fun y : ℝ => y * Real.log (y ^ 2 + 1 / 4))
        (Real.log (x ^ 2 + 1 / 4) + x * (2 * x / (x ^ 2 + 1 / 4))) x := by
      have h := (hasDerivAt_id' x).mul (hsq.log hx0)
      convert h using 1
      all_goals first | (funext y; simp [Pi.mul_apply]) | (simp) | (ring)
    have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun y : ℝ => Real.arctan (2 * y)) (1 / (1 + (2 * x) ^ 2) * 2) x :=
      h2y.arctan
    have h4 : HasDerivAt (fun y : ℝ => y * Real.log 2) (Real.log 2) x := by
      have h := (hasDerivAt_id' x).mul_const (Real.log 2)
      convert h using 1
      all_goals first | (funext y; simp [Pi.mul_apply]) | (simp) | (ring)
    have h5 : HasDerivAt (fun y : ℝ => y * Real.log (y ^ 2 + 1 / 4) - 2 * y +
        Real.arctan (2 * y) - 2 * (y * Real.log 2))
        (Real.log (x ^ 2 + 1 / 4) + x * (2 * x / (x ^ 2 + 1 / 4)) - 2 + (1 / (1 + (2 * x) ^ 2) * 2) -
          2 * Real.log 2) x := by
      have h := ((h1.sub h2y).add h3).sub (h4.const_mul 2)
      convert h using 1
      all_goals first | (funext y; simp [Pi.mul_apply]) | (simp) | (ring)
    refine (h5.div_const 4).congr_deriv ?_
    field_simp
    ring
  have hcont : Continuous (fun x : ℝ => (Real.log (x ^ 2 + 1 / 4) - 2 * Real.log 2) / 4) := by
    have h1 : Continuous (fun x : ℝ => Real.log (x ^ 2 + 1 / 4)) :=
      (by fun_prop : Continuous fun x : ℝ => x ^ 2 + 1 / 4).log (fun x => by positivity)
    exact (h1.sub continuous_const).div_const 4
  rw [show (fun x : ℝ => Real.log ‖(1 / 4 + ((x / 2 : ℝ) : ℂ) * I)‖ / 2) =
      fun x => (Real.log (x ^ 2 + 1 / 4) - 2 * Real.log 2) / 4 from funext hpt]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x (by positivity)) (hcont.intervalIntegrable 0 T)]
  rw [hF]
  simp
  try ring

/-- The square of `1/4 + i s/2`, expanded. -/
private lemma zc_sq_complex (s : ℝ) : (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2 =
    ((1 / 16 - s ^ 2 / 4 : ℝ) : ℂ) + ((s / 4 : ℝ) : ℂ) * I := by
  apply Complex.ext <;>
    simp [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

/-- The real part of the square of `1/4 + i s/2`. -/
private lemma zc_sq_re (s : ℝ) : ((1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2).re = 1 / 16 - s ^ 2 / 4 := by
  rw [zc_sq_complex]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, sub_zero]
  ring

/-- The imaginary part of the square of `1/4 + i s/2`. -/
private lemma zc_sq_im (s : ℝ) : ((1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2).im = s / 4 := by
  rw [zc_sq_complex]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, zero_mul, add_zero]
  ring

/-- `u^2 + (1/4 + i s/2)^2` never vanishes for `u > 0`. -/
private lemma zc_quad_ne_zero (u s : ℝ) (hu : 0 < u) :
    ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) ≠ 0 := by
  have hfac : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) =
      (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4) * (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4) := by
    apply Complex.ext <;>
      simp [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  rw [hfac]
  refine mul_ne_zero ?_ ?_
  · intro h
    have := congrArg Complex.im h
    simp at this
  · intro h
    have := congrArg Complex.im h
    simp at this

/-- The real part of `1/(u^2 + (1/4 + i s/2)^2)`, in partial fractions: `u > 0`. -/
private lemma zc_quad_re (u s : ℝ) (hu : 0 < u) :
    (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re =
      (1 / u) * ((s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
        (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4)) := by
  have hu2 : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hw_re : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2).re =
      u ^ 2 + 1 / 16 - s ^ 2 / 4 := by
    rw [Complex.add_re, hu2, zc_sq_re, Complex.ofReal_re]
    ring
  have hw_im : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2).im = s / 4 := by
    rw [Complex.add_im, hu2, zc_sq_im, Complex.ofReal_im, zero_add]
  have hone : (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) =
      (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2))⁻¹ := by simp
  have hns : Complex.normSq ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) =
      (u ^ 2 + 1 / 16 - s ^ 2 / 4) ^ 2 + (s / 4) ^ 2 := by
    rw [Complex.normSq_apply, hw_re, hw_im]
    ring
  set A : ℝ := u ^ 2 + 1 / 16 - s ^ 2 / 4 with hA
  set P : ℝ := (u + s / 2) ^ 2 + 1 / 16 with hP
  set Q : ℝ := (u - s / 2) ^ 2 + 1 / 16 with hQ
  have hPne : P ≠ 0 := by rw [hP]; positivity
  have hQne : Q ≠ 0 := by rw [hQ]; positivity
  have hu0 : u ≠ 0 := hu.ne'
  have hAne : A ^ 2 + (s / 4) ^ 2 ≠ 0 := by
    intro h
    have hfac : A ^ 2 + (s / 4) ^ 2 = P * Q := by rw [hA, hP, hQ]; ring
    rw [hfac] at h
    have hpos : 0 < P * Q := by rw [hP, hQ]; positivity
    linarith
  have hPQ : A ^ 2 + (s / 4) ^ 2 = P * Q := by rw [hA, hP, hQ]; ring
  have hcore : (s + 2 * u) * Q - (s - 2 * u) * P = 4 * u * A := by rw [hA, hP, hQ]; ring
  have hP2 : (s + 2 * u) ^ 2 + 1 / 4 = 4 * P := by rw [hP]; ring
  have hQ2 : (s - 2 * u) ^ 2 + 1 / 4 = 4 * Q := by rw [hQ]; ring
  rw [hone, Complex.inv_re, hw_re, hns, hPQ, hP2, hQ2]
  field_simp
  ring

/-- `u / (e ^ (2 pi u) - 1) ≤ e ^ (-u)`: the Planck factor decays at least like `e ^ (-u)`. -/
private lemma inv_expm1_le_exp_neg (u : ℝ) (hu : 0 < u) :
    u / (Real.exp (2 * Real.pi * u) - 1) ≤ Real.exp (-u) := by
  have hpi := Real.pi_pos
  have hE : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
  have hpos : 0 < Real.exp (2 * Real.pi * u) - 1 := by linarith
  have hsum : Real.exp (2*Real.pi*u) - 1 = (Real.exp (Real.pi*u) - 1) * (Real.exp (Real.pi*u) + 1) := by
    have hm : Real.exp (2*Real.pi*u) = Real.exp (Real.pi*u) * Real.exp (Real.pi*u) := by
      rw [← Real.exp_add]; ring_nf
    rw [hm]; ring
  have hp1 : Real.pi * u ≤ Real.exp (Real.pi*u) - 1 := by
    have := Real.add_one_le_exp (Real.pi*u); linarith
  have hp2 : 0 < Real.exp (Real.pi*u) := Real.exp_pos _
  have h3 : Real.pi * u * Real.exp (Real.pi*u) ≤ Real.exp (2*Real.pi*u) - 1 := by
    rw [hsum]
    nlinarith [hp1, hp2]
  rw [div_le_iff₀ hpos]
  have he : Real.exp (-u) * Real.exp (Real.pi*u) = Real.exp ((Real.pi-1)*u) := by
    rw [← Real.exp_add]; ring_nf
  have h6 : Real.exp (-u) * (Real.pi * u * Real.exp (Real.pi*u)) =
      Real.pi * u * Real.exp ((Real.pi - 1) * u) := by
    calc Real.exp (-u) * (Real.pi * u * Real.exp (Real.pi*u))
        = Real.pi * u * (Real.exp (-u) * Real.exp (Real.pi*u)) := by ring
      _ = Real.pi * u * Real.exp ((Real.pi-1)*u) := by rw [he]
  have h7 : 1 ≤ Real.exp ((Real.pi-1)*u) := Real.one_le_exp (by nlinarith [Real.pi_gt_three])
  have h9 : u ≤ Real.pi * u * Real.exp ((Real.pi-1)*u) := by
    have h1 : u ≤ Real.pi * u := by
      have := mul_le_mul_of_nonneg_left (le_of_lt Real.pi_gt_three) hu.le
      linarith
    have h2 : Real.pi * u * 1 ≤ Real.pi * u * Real.exp ((Real.pi-1)*u) :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    linarith
  have h8 : u ≤ Real.exp (-u) * (Real.exp (2*Real.pi*u) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-u)).le
    rw [h6] at hmul
    linarith
  exact h8

/-- `u^2 + (1/4 + i s/2)^2` has norm at least `1/16`. -/
private lemma zc_quad_norm_ge (u s : ℝ) :
    (1 : ℝ) / 16 ≤ ‖(u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2‖ := by
  have hfac : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) =
      (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4) * (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4) := by
    apply Complex.ext <;>
      simp [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  have h1 : (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4).im = 1 / 4 := by
    simp [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im]
  have h2 : (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4).im = -1 / 4 := by
    simp [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im]
    norm_num
  rw [hfac, norm_mul]
  have hb1 : (1 : ℝ) / 4 ≤ ‖((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4‖ := by
    have := Complex.abs_im_le_norm (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4)
    rw [h1, abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at this
    linarith
  have hb2 : (1 : ℝ) / 4 ≤ ‖((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4‖ := by
    have := Complex.abs_im_le_norm (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4)
    have h3 : |(-1/4 : ℝ)| = 1/4 := by norm_num
    rw [h2, h3] at this
    linarith
  nlinarith [hb1, hb2]

/-- `u^2 + (1/4 + i s/2)^2` never vanishes. -/
private lemma zc_quad_ne_zero' (u s : ℝ) :
    ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) ≠ 0 := by
  have hfac : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) =
      (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4) * (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4) := by
    apply Complex.ext <;>
      simp [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  rw [hfac]
  refine mul_ne_zero ?_ ?_
  · intro h
    have := congrArg Complex.im h
    simp at this
  · intro h
    have := congrArg Complex.im h
    simp at this

/-- The real part of `1/(u^2 + (1/4 + i s/2)^2)` is a continuous function of `(u, s)`. -/
private lemma quad_cont :
    Continuous (fun p : ℝ × ℝ =>
      (1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re) := by
  have hz : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)) := by
    fun_prop
  exact Complex.continuous_re.comp (continuous_const.div hz (fun p => zc_quad_ne_zero' p.1 p.2))

/-- The Binet integrand of the digamma function is integrable on the half line. -/
private lemma J_integrable (s : ℝ) :
    MeasureTheory.Integrable (fun u : ℝ => (u : ℂ) /
      (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
  have hbase : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-u))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro u _
    simp only [neg_one_mul]
  have hg : MeasureTheory.Integrable (fun u : ℝ => 16 * Real.exp (-u))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := hbase.const_mul 16
  refine MeasureTheory.Integrable.mono' hg ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) /
        (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1))) (Set.Ioi (0:ℝ)) := by
      apply ContinuousOn.div
      · exact Complex.continuous_ofReal.continuousOn
      · apply ContinuousOn.mul
        · have hz : Continuous (fun u : ℝ => ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) := by
            fun_prop
          exact hz.continuousOn
        · exact (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
            continuous_const |>.continuousOn
      · intro u hu
        refine mul_ne_zero (zc_quad_ne_zero' u s) ?_
        have hpos : (0:ℝ) < Real.exp (2 * Real.pi * u) - 1 := by
          have h : 1 < Real.exp (2 * Real.pi * u) :=
            Real.one_lt_exp_iff.mpr (by
              have hu' : (0:ℝ) < u := hu
              positivity)
          linarith
        have h2 : ((Real.exp (2 * Real.pi * u) : ℂ) - 1) =
            ((Real.exp (2 * Real.pi * u) - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [h2]
        exact_mod_cast ne_of_gt hpos
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0:ℝ) < u := hu
    have hpos : (0:ℝ) < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hc := inv_expm1_le_exp_neg u hu'
    have hr : ‖(1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2))‖ ≤ 16 := by
      set w : ℂ := (u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2 with hw
      have hw16 : (1:ℝ)/16 ≤ ‖w‖ := by rw [hw]; exact zc_quad_norm_ge u s
      have hone : (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) = w⁻¹ := by
        rw [hw]; simp
      rw [hone, norm_inv, ← one_div, div_le_iff₀ (by positivity : (0:ℝ) < ‖w‖)]
      nlinarith
    have hfac : (u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * u) : ℂ) - 1)) =
        ((u / (Real.exp (2 * Real.pi * u) - 1) : ℝ) : ℂ) *
          (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) := by
      have hE : ((Real.exp (2 * Real.pi * u) : ℂ) - 1) =
          ((Real.exp (2 * Real.pi * u) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hE]
      push_cast
      field_simp
    rw [hfac, norm_mul]
    have hcl : ‖((u / (Real.exp (2 * Real.pi * u) - 1) : ℝ) : ℂ)‖ =
        u / (Real.exp (2 * Real.pi * u) - 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hu' hpos)]
    rw [hcl]
    calc u / (Real.exp (2 * Real.pi * u) - 1) *
        ‖(1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2))‖ ≤
        Real.exp (-u) * 16 := by
          apply mul_le_mul hc hr (norm_nonneg _) (le_of_lt (Real.exp_pos _))
      _ = 16 * Real.exp (-u) := by ring

/-- The real part of the Binet integral of the digamma function, as an integral of real parts. -/
private lemma J_re (s : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
      ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re
      = ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re := by
  have hri := integral_re (𝕜 := ℂ) (J_integrable s)
  simp only [RCLike.re_eq_complex_re] at hri
  rw [← hri]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  have hE : ((Real.exp (2 * Real.pi * u) : ℂ) - 1) =
      ((Real.exp (2 * Real.pi * u) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hE]
  have hsplit : (u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
      ((Real.exp (2 * Real.pi * u) - 1 : ℝ) : ℂ)) =
      ((u / (Real.exp (2 * Real.pi * u) - 1) : ℝ) : ℂ) *
        (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) := by
    have hpos : (0:ℝ) < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by
        have hu' : (0:ℝ) < u := hu
        positivity)
      linarith
    push_cast
    field_simp
  rw [hsplit, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The Binet integrand is integrable on the product of the vertical line and the line of
integration. -/
private lemma quad_integrable (T : ℝ) :
    MeasureTheory.Integrable (Function.uncurry fun u s =>
      (u / (Real.exp (2 * Real.pi * u) - 1)) *
        (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re)
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) T))) := by
  rw [MeasureTheory.Measure.prod_restrict]
  have hbase : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-u))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro u _
    simp only [neg_one_mul]
  have hconst : MeasureTheory.Integrable (fun _ : ℝ => (16:ℝ))
      (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) :=
    MeasureTheory.integrableOn_const (s := Set.Ioc (0:ℝ) T) (C := (16:ℝ)) (by simp) (by simp)
  have hmul := hbase.mul_prod hconst
  rw [MeasureTheory.Measure.prod_restrict] at hmul
  refine MeasureTheory.Integrable.mono' hmul ?_ ?_
  · have hcont1 : ContinuousOn (fun p : ℝ × ℝ => p.1 / (Real.exp (2 * Real.pi * p.1) - 1))
        (Set.Ioi (0:ℝ) ×ˢ Set.Ioc (0:ℝ) T) := by
      apply ContinuousOn.div
      · exact continuous_fst.continuousOn
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).sub
          continuous_const |>.continuousOn
      · intro p hp
        have hp1 : 0 < p.1 := hp.1
        have h : 1 < Real.exp (2 * Real.pi * p.1) :=
          Real.one_lt_exp_iff.mpr (by positivity)
        have h2 : 0 < Real.exp (2 * Real.pi * p.1) - 1 := by linarith
        exact ne_of_gt h2
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ =>
        (1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re)
        (Set.Ioi (0:ℝ) ×ˢ Set.Ioc (0:ℝ) T) :=
      quad_cont.comp_continuousOn continuousOn_id
    have hcont := hcont1.mul hcont2
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)
  · filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)]
      with p hp
    obtain ⟨hu1, hu2⟩ := hp
    have hu1' : (0:ℝ) < p.1 := hu1
    have hpos1 : (0:ℝ) < 2 * Real.pi * p.1 := by positivity
    have hexp : 0 < Real.exp (2 * Real.pi * p.1) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * p.1) := Real.one_lt_exp_iff.mpr hpos1
      linarith
    have hc0 : 0 ≤ p.1 / (Real.exp (2 * Real.pi * p.1) - 1) :=
      div_nonneg (le_of_lt hu1') (le_of_lt hexp)
    have hc : p.1 / (Real.exp (2 * Real.pi * p.1) - 1) ≤ Real.exp (-p.1) :=
      inv_expm1_le_exp_neg p.1 hu1'
    have hr : |(1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re| ≤ 16 := by
      set w : ℂ := (p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2 with hw
      have hw16 : (1:ℝ)/16 ≤ ‖w‖ := by rw [hw]; exact zc_quad_norm_ge p.1 p.2
      have hone : (1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)) = w⁻¹ := by
        rw [hw]; simp
      calc |(1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re|
          = |(w⁻¹).re| := by rw [hone]
        _ ≤ ‖w⁻¹‖ := Complex.abs_re_le_norm _
        _ = 1 / ‖w‖ := by rw [norm_inv, one_div]
        _ ≤ 16 := by
            rw [div_le_iff₀ (by positivity : (0:ℝ) < ‖w‖)]
            nlinarith
    show ‖(p.1 / (Real.exp (2 * Real.pi * p.1) - 1)) *
      (1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re‖ ≤
      Real.exp (-p.1) * 16
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul hc hr (abs_nonneg _) (le_of_lt (Real.exp_pos _))

/-- The integral over the vertical line of `1/(u^2 + (1/4 + i s/2)^2)`, `u > 0`. -/
private lemma zc_integral_quad_re (u T : ℝ) (hu : 0 < u) :
    ∫ s in (0 : ℝ)..T, (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re =
      (1 / (2 * u)) * Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) := by
  set F : ℝ → ℝ := fun y =>
    (1 / (2 * u)) * (Real.log ((y + 2 * u) ^ 2 + 1 / 4) - Real.log ((y - 2 * u) ^ 2 + 1 / 4))
    with hF
  have hd : ∀ s : ℝ, HasDerivAt F
      ((1 / u) * ((s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
        (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4))) s := by
    intro s
    rw [hF]
    have hspos : (0 : ℝ) < (s + 2 * u) ^ 2 + 1 / 4 := by positivity
    have hsneg : (0 : ℝ) < (s - 2 * u) ^ 2 + 1 / 4 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => (y + 2 * u) ^ 2 + 1 / 4) (2 * (s + 2 * u)) s := by
      have h := (((hasDerivAt_id' s).add_const (2 * u)).pow 2).const_add (1 / 4)
      convert h using 1
      all_goals first | (funext y; simp only [Pi.pow_apply]; ring) | (ring)
    have h2 : HasDerivAt (fun y : ℝ => (y - 2 * u) ^ 2 + 1 / 4) (2 * (s - 2 * u)) s := by
      have h := (((hasDerivAt_id' s).sub_const (2 * u)).pow 2).const_add (1 / 4)
      convert h using 1
      all_goals first | (funext y; simp only [Pi.pow_apply]; ring) | (ring)
    have h3 : HasDerivAt (fun y : ℝ => Real.log ((y + 2 * u) ^ 2 + 1 / 4))
        (2 * (s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4)) s := h1.log hspos.ne'
    have h4 : HasDerivAt (fun y : ℝ => Real.log ((y - 2 * u) ^ 2 + 1 / 4))
        (2 * (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4)) s := h2.log hsneg.ne'
    have h5 : HasDerivAt (fun y : ℝ => Real.log ((y + 2 * u) ^ 2 + 1 / 4) -
        Real.log ((y - 2 * u) ^ 2 + 1 / 4))
        (2 * (s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
          2 * (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4)) s := h3.sub h4
    have h6 := h5.const_mul (1 / (2 * u))
    refine h6.congr_deriv ?_
    have hu0 : u ≠ 0 := hu.ne'
    have hP : (s + 2 * u) ^ 2 + 1 / 4 ≠ 0 := hspos.ne'
    have hQ : (s - 2 * u) ^ 2 + 1 / 4 ≠ 0 := hsneg.ne'
    field_simp
    try ring
  have hcont : Continuous (fun s : ℝ => (1 / u) * ((s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
      (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4))) := by
    have hP : ∀ s : ℝ, (s + 2 * u) ^ 2 + 1 / 4 ≠ 0 := fun s => by positivity
    have hQ : ∀ s : ℝ, (s - 2 * u) ^ 2 + 1 / 4 ≠ 0 := fun s => by positivity
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_congr (g := fun s => (1 / u) * ((s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
        (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4))) (fun s _ => zc_quad_re u s hu)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hcont.intervalIntegrable 0 T)]
  have h0 : ((0 : ℝ) + 2 * u) ^ 2 + 1 / 4 = ((0 : ℝ) - 2 * u) ^ 2 + 1 / 4 := by ring
  have hpos : (0 : ℝ) < (T - 2 * u) ^ 2 + 1 / 4 := by positivity
  rw [hF]
  simp only [h0, sub_self, mul_zero]
  rw [← Real.log_div (by positivity : (0:ℝ) < (T + 2 * u) ^ 2 + 1 / 4).ne' hpos.ne']
  ring

/-- Binet's second formula for the digamma function, differentiated form, on the vertical line:
the real part of `digamma (1/4 + i s/2)`, half of it, is the real part of the logarithm minus
a quarter of the real part of the reciprocal minus the Binet integral. -/
private lemma binet_pointwise (s : ℝ) (hs : 0 < s) :
    (logDeriv Complex.Gamma (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re / 2 =
      Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2 -
        (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re -
        (∫ u in Set.Ioi (0 : ℝ),
          ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
            ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re := by
  set z : ℂ := 1 / 4 + ((s / 2 : ℝ) : ℂ) * I with hz
  have hzre : 0 < z.re := by rw [hz]; exact zc_re_pos s
  have hbin := Prep1122BinetSplit.binet_formula z hzre
  have hre : (digamma z).re = (Complex.log z).re - (1 / (2 * z)).re -
      2 * (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re := by
    rw [hbin]
    simp [Complex.sub_re, Complex.mul_re]
  have h2 : (1 / (2 * z)).re = (1 / 2) * (1 / z).re := by
    have hone : (1 / (2 * z) : ℂ) = (1 / 2) * (1 / z) := by field_simp; try ring
    rw [hone, Complex.mul_re]
    norm_num
  have hlog : (Complex.log z).re = Real.log ‖z‖ := Complex.log_re z
  have hdg : digamma z = logDeriv Complex.Gamma z := by rw [Complex.digamma_def]
  rw [hz] at hdg ⊢
  rw [hdg, hlog] at hre
  rw [hre, h2]
  ring

/-- Fubini for the Binet integral: integrating `Re 1/(u^2 + z_s^2)` in `s` first. -/
private lemma quad_swap (T : ℝ) (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re
      = ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := by
  set F : ℝ → ℝ → ℝ := fun u s => (u / (Real.exp (2 * Real.pi * u) - 1)) *
      (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re with hF
  have hInt : MeasureTheory.Integrable (Function.uncurry F)
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) T))) := by
    rw [hF]
    exact quad_integrable T
  have hswap := MeasureTheory.integral_integral_swap (μ := MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))
    (ν := MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) (f := F) hInt
  have hL : ∫ s in (0 : ℝ)..T, (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re
      = ∫ s, (∫ u, F u s ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))))
          ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) := by
    rw [intervalIntegral.integral_of_le hT]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with s
    exact J_re s
  have hinner : ∀ u, u ∈ Set.Ioi (0:ℝ) → ∫ s, F u s ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T))
      = (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := by
    intro u hu
    have hq := zc_integral_quad_re u T hu
    have hstep : (∫ s, F u s ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)))
        = (u / (Real.exp (2 * Real.pi * u) - 1)) *
            ∫ s in (0:ℝ)..T, (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re := by
      rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_const_mul]
    rw [hstep, hq]
    ring
  have hR : ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
        (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u))
      = ∫ u, (∫ s, F u s ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)))
          ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hinner u hu).symm
  calc ∫ s in (0 : ℝ)..T, (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re
      = ∫ s, (∫ u, F u s ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))))
          ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) := hL
    _ = ∫ u, (∫ s, F u s ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)))
          ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := hswap.symm
    _ = ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := hR.symm

/-- The difference between `rsTheta` and its Stirling main term: the exact identity behind the
limit, with the Binet integral on the right. -/
private lemma theta_diff_eq (T : ℝ) (hT : 0 < T) :
    rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) =
      T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) - (1 / 4) * Real.arctan (2 * T) + Real.pi / 8 -
        ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := by
  have hpi := Real.pi_pos
  have hcongr : ∫ s in (0:ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re / 2
      = ∫ s in (0:ℝ)..T, (Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2 -
          (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re -
          (∫ u in Set.Ioi (0 : ℝ),
            ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
              ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    have hs1 : (0:ℝ) < s := by
      have h' := hs.1
      rw [min_eq_left hT.le] at h'
      exact h'
    exact binet_pointwise s hs1
  have hcont1 : Continuous (fun s : ℝ => Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2) := by
    have h1 : Continuous (fun s : ℝ => Real.log (s ^ 2 + 1 / 4)) :=
      (by fun_prop : Continuous fun s : ℝ => s ^ 2 + 1 / 4).log (fun s => by positivity)
    have h2 : (fun s : ℝ => Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2) =
        fun s => (Real.log (s ^ 2 + 1 / 4) - 2 * Real.log 2) / 4 := by
      funext s
      have hs : (0:ℝ) < s ^ 2 + 1 / 4 := by positivity
      rw [zc_norm, Real.log_div (Real.sqrt_pos.2 hs).ne' (by norm_num : (2:ℝ) ≠ 0),
        Real.log_sqrt hs.le]
      ring
    rw [h2]
    exact (h1.sub continuous_const).div_const 4
  have hcont2 : Continuous (fun s : ℝ => (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re) := by
    have h2 : (fun s : ℝ => (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re) =
        fun s => (1/4) * (4 / (1 + 4 * s ^ 2)) := by
      funext s
      rw [zc_inv_re]
    rw [h2]
    exact continuous_const.mul (continuous_const.div (by fun_prop) (fun s => by positivity))
  have hInt3 : IntervalIntegrable
      (fun s : ℝ => (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re) MeasureTheory.volume 0 T := by
    have h := MeasureTheory.Integrable.integral_prod_right (quad_integrable T)
    have h2 : MeasureTheory.Integrable
        (fun s : ℝ => (∫ u in Set.Ioi (0 : ℝ),
          ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
            ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re)
        (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) := by
      refine h.congr ?_
      filter_upwards with s
      simp only [Function.uncurry_apply_pair]
      exact (J_re s).symm
    constructor
    · exact h2
    · rw [show Set.Ioc T (0:ℝ) = ∅ from Set.Ioc_eq_empty (by linarith)]
      exact MeasureTheory.integrableOn_empty
  have hA : IntervalIntegrable (fun s : ℝ => Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2)
      MeasureTheory.volume 0 T := hcont1.intervalIntegrable 0 T
  have hB : IntervalIntegrable
      (fun s : ℝ => (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re) MeasureTheory.volume 0 T :=
    hcont2.intervalIntegrable 0 T
  rw [rsTheta, hcongr,
    intervalIntegral.integral_sub (hA.sub hB) hInt3,
    intervalIntegral.integral_sub hA hB,
    integral_zc_log T, intervalIntegral.integral_const_mul, integral_zc_inv_re T,
    quad_swap T hT.le]
  set JI : ℝ := ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
      (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) with hJI
  have hlog1 : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div hT.ne' (by positivity)
  have hlog2 : Real.log (T ^ 2 + 1 / 4) = 2 * Real.log T + Real.log (1 + 1 / (4 * T ^ 2)) := by
    have h1 : T ^ 2 + 1 / 4 = T ^ 2 * (1 + 1 / (4 * T ^ 2)) := by
      field_simp
      try ring
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlog3 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) hpi.ne'
  rw [hlog1, hlog2, hlog3]
  ring

/-- The Binet integral of the Stirling error tends to zero. -/
private lemma MI_tendsto :
    Tendsto (fun T : ℝ => ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
      (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)))
      atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  set f : ℝ → ℝ → ℝ := fun T u => (u / (Real.exp (2 * Real.pi * u) - 1)) *
      (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) with hf
  have hform : ∀ (T u : ℝ), 0 < u → f T u =
      (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) *
        Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) := by
    intro T u hu
    have hE : Real.exp (2 * Real.pi * u) - 1 ≠ 0 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    rw [hf]
    simp only
    field_simp
  have hrpos : ∀ (T u : ℝ), 0 < u → 0 < ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) := by
    intro T u hu
    apply div_pos (by positivity) (by positivity)
  have hratio1 : ∀ (T u : ℝ), 0 < T → 0 < u →
      1 ≤ ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) := by
    intro T u hT hu
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (T - 2 * u), mul_pos hT hu]
  -- region one: u ≤ T/4
  have hb1 : ∀ (T : ℝ), 0 < T → ∀ u, 0 < u → u ≤ T / 4 → f T u ≤ (16 / T) * Real.exp (-u) := by
    intro T hT u hu hu4
    have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hden2 : (T / 2) ^ 2 ≤ (T - 2 * u) ^ 2 := by nlinarith
    have hx0 : 0 ≤ 8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4) := by positivity
    have hsq : T ^ 2 ≤ 4 * (T - 2 * u) ^ 2 + 1 := by nlinarith [sq_nonneg (T - 2 * u)]
    have hkey : Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) ≤
        8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4) := by
      have hone : ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) =
          1 + 8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4) := by
        field_simp
        ring
      rw [hone]
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + 8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4))
      linarith
    have hb : 8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4) ≤ 32 * u / T := by
      rw [div_le_div_iff₀ (by positivity) hT]
      nlinarith [hsq, mul_pos hT hu]
    have hstep : f T u ≤ (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (32 * u / T) := by
      rw [hform T u hu]
      have h1 : (0:ℝ) < 1 / (2 * (Real.exp (2 * Real.pi * u) - 1)) := by positivity
      calc (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) *
            Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4))
          ≤ (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4)) := by
            exact mul_le_mul_of_nonneg_left hkey h1.le
        _ ≤ (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (32 * u / T) := by
            exact mul_le_mul_of_nonneg_left hb h1.le
    have hbound : (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (32 * u / T) ≤
        (16 / T) * Real.exp (-u) := by
      have hc : u / (Real.exp (2 * Real.pi * u) - 1) ≤ Real.exp (-u) := inv_expm1_le_exp_neg u hu
      have hc0 : 0 ≤ u / (Real.exp (2 * Real.pi * u) - 1) := div_nonneg hu.le hE.le
      have hkey2 : (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (32 * u / T) =
          (16 / T) * (u / (Real.exp (2 * Real.pi * u) - 1)) := by
        field_simp
        ring
      rw [hkey2]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  -- region two: u > T/4
  have hb2 : ∀ (T : ℝ), 4 ≤ T → ∀ u, T / 4 < u → f T u ≤ 145 * Real.exp (-Real.pi * u) := by
    intro T hT u hu
    have hu1 : 1 < u := by linarith
    have hu0 : 0 < u := by linarith
    have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    -- ratio ≤ 145 u^2
    have hratio : ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) ≤ 145 * u ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : T + 2 * u ≤ 6 * u := by linarith
      have h3 : (T + 2 * u) ^ 2 ≤ 36 * u ^ 2 := by nlinarith [h1, hu0]
      have hu2 : 1 < u ^ 2 := by nlinarith [hu1, hu0]
      have hA : 36 * u ^ 2 + 1 / 4 ≤ 145 * u ^ 2 * ((T - 2 * u) ^ 2 + 1 / 4) := by
        have hB : (1:ℝ) / 4 ≤ (T - 2 * u) ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (T - 2 * u)]
        have hC : 145 * u ^ 2 * (1 / 4) ≤ 145 * u ^ 2 * ((T - 2 * u) ^ 2 + 1 / 4) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
        have hD : 36 * u ^ 2 + 1 / 4 ≤ 145 * u ^ 2 * (1 / 4) := by nlinarith [hu2]
        linarith
      linarith
    have hlog : Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) ≤ 145 * u ^ 2 := by
      have hpos := hrpos T u hu0
      calc Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4))
          ≤ ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) - 1 :=
            Real.log_le_sub_one_of_pos hpos
        _ ≤ 145 * u ^ 2 := by linarith
    have hpl : 1 / (2 * (Real.exp (2 * Real.pi * u) - 1)) ≤ Real.exp (-2 * Real.pi * u) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 2 ≤ Real.exp (2 * Real.pi * u) := by
        have : Real.exp (Real.pi * u) ≥ 2 := by
          calc (2:ℝ) ≤ Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
            _ ≤ Real.exp (Real.pi * u) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, hu1])
        have hsq : Real.exp (2 * Real.pi * u) = Real.exp (Real.pi * u) * Real.exp (Real.pi * u) := by
          rw [← Real.exp_add]; ring_nf
        rw [hsq]; nlinarith [Real.exp_pos (Real.pi * u)]
      have he : Real.exp (-2 * Real.pi * u) * Real.exp (2 * Real.pi * u) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-2 * Real.pi * u)]
    have hfin : Real.exp (-2 * Real.pi * u) * (145 * u ^ 2) ≤ 145 * Real.exp (-Real.pi * u) := by
      have hu2 : u ^ 2 ≤ Real.exp (Real.pi * u) := by
        have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have h2 : u ^ 2 ≤ Real.exp u * Real.exp u := by nlinarith [Real.exp_pos u]
        have h3 : Real.exp u * Real.exp u = Real.exp (2 * u) := by rw [← Real.exp_add]; ring_nf
        have h4 : Real.exp (2 * u) ≤ Real.exp (Real.pi * u) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, hu0])
        linarith
      have he : Real.exp (-2 * Real.pi * u) * Real.exp (Real.pi * u) = Real.exp (-Real.pi * u) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp (-2 * Real.pi * u) * (145 * u ^ 2)
          = 145 * (Real.exp (-2 * Real.pi * u) * u ^ 2) := by ring
        _ ≤ 145 * (Real.exp (-2 * Real.pi * u) * Real.exp (Real.pi * u)) := by
            have := Real.exp_pos (-2 * Real.pi * u)
            nlinarith
        _ = 145 * Real.exp (-Real.pi * u) := by rw [he]
    rw [hform T u hu0]
    have h1 : (0:ℝ) < Real.exp (-2 * Real.pi * u) := Real.exp_pos _
    have hlg0 : 0 ≤ Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) :=
      Real.log_nonneg (hratio1 T u (by linarith) hu0)
    calc (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) *
          Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4))
        ≤ Real.exp (-2 * Real.pi * u) * (145 * u ^ 2) :=
          mul_le_mul hpl hlog hlg0 h1.le
      _ ≤ 145 * Real.exp (-Real.pi * u) := hfin
  -- integrability of the two pieces
  have hInt1 : ∀ T : ℝ, 0 < T → MeasureTheory.IntegrableOn (f T) (Set.Ioc (0:ℝ) (T/4)) := by
    intro T hT
    have hbase : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioc (0:ℝ) (T/4)) := by
      have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
      refine h.mono_set Set.Ioc_subset_Ioi_self |>.congr_fun ?_ measurableSet_Ioc
      intro u _
      simp only [neg_one_mul]
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => (16 / T) * Real.exp (-u)) (Set.Ioc (0:ℝ) (T/4)) :=
      MeasureTheory.Integrable.const_mul hbase (16 / T)
    refine MeasureTheory.Integrable.mono' hdom ?_ ?_
    · apply Measurable.aestronglyMeasurable
      rw [hf]
      measurability
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have h := hb1 T hT u hu0 hu.2
      have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
        have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
        linarith
      have h0 : 0 ≤ f T u := by
        rw [hform T u hu0]
        exact mul_nonneg (by positivity) (Real.log_nonneg (hratio1 T u hT hu0))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h
  have hInt2 : ∀ T : ℝ, 4 ≤ T → MeasureTheory.IntegrableOn (f T) (Set.Ioi (T/4)) := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => 145 * Real.exp (-Real.pi * u)) (Set.Ioi (T/4)) := by
      have h := integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith : -Real.pi < 0) (T/4)
      have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * u)) (Set.Ioi (T/4)) := by
        refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
        intro u _
        simp only
        try ring_nf
      exact MeasureTheory.Integrable.const_mul h1 145
    refine MeasureTheory.Integrable.mono' hdom ?_ ?_
    · apply Measurable.aestronglyMeasurable
      rw [hf]
      measurability
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu4 : T / 4 < u := hu
      have hu0 : 0 < u := by linarith
      have h := hb2 T hT u hu4
      have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
        have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
        linarith
      have h0 : 0 ≤ f T u := by
        rw [hform T u hu0]
        exact mul_nonneg (by positivity) (Real.log_nonneg (hratio1 T u hT0 hu0))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h
  -- the squeeze
  have hmain : ∀ T : ℝ, 4 ≤ T → (∫ u in Set.Ioi (0:ℝ), f T u) ≤
      16 / T + 145 * Real.exp (-Real.pi * (T/4)) / Real.pi := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hdisj : Disjoint (Set.Ioc (0:ℝ) (T/4)) (Set.Ioi (T/4)) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact absurd hx.2 (not_le.mpr hx')
    have hunion : Set.Ioi (0:ℝ) = Set.Ioc (0:ℝ) (T/4) ∪ Set.Ioi (T/4) := by
      ext x
      constructor
      · intro hx
        have hx' : (0:ℝ) < x := hx
        by_cases h : x ≤ T/4
        · exact Set.mem_union_left _ (Set.mem_Ioc.mpr ⟨hx', h⟩)
        · exact Set.mem_union_right _ (Set.mem_Ioi.mpr (by linarith))
      · intro hx
        rw [Set.mem_union] at hx
        rcases hx with h | h
        · exact Set.mem_Ioi.mpr (Set.mem_Ioc.mp h).1
        · exact Set.mem_Ioi.mpr (by have := Set.mem_Ioi.mp h; linarith)
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi (hInt1 T hT0) (hInt2 T hT)]
    have hI1 : ∫ u in Set.Ioc (0:ℝ) (T/4), f T u ≤ ∫ u in Set.Ioc (0:ℝ) (T/4), (16 / T) * Real.exp (-u) := by
      have hdom1 : MeasureTheory.IntegrableOn (fun u : ℝ => (16 / T) * Real.exp (-u)) (Set.Ioc (0:ℝ) (T/4)) := by
        have hbase : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioc (0:ℝ) (T/4)) := by
          have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
          refine MeasureTheory.IntegrableOn.congr_fun (h.mono_set Set.Ioc_subset_Ioi_self) ?_ measurableSet_Ioc
          intro u _
          simp only [neg_one_mul]
        exact MeasureTheory.Integrable.const_mul hbase (16 / T)
      apply MeasureTheory.integral_mono_ae
        (μ := MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) (T/4)))
      · exact hInt1 T hT0
      · exact hdom1
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        exact hb1 T hT0 u hu.1 hu.2
    have hdom1' : MeasureTheory.IntegrableOn (fun u : ℝ => (16 / T) * Real.exp (-u)) (Set.Ioi (0:ℝ)) := by
      have hbase : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi (0:ℝ)) := by
        have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
        refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
        intro u _
        simp only [neg_one_mul]
      exact MeasureTheory.Integrable.const_mul hbase (16 / T)
    have hdom2 : MeasureTheory.IntegrableOn (fun u : ℝ => 145 * Real.exp (-Real.pi * u)) (Set.Ioi (T/4)) := by
      have h := integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith : -Real.pi < 0) (T/4)
      have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * u)) (Set.Ioi (T/4)) := by
        refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
        intro u _
        simp only
        try ring_nf
      exact MeasureTheory.Integrable.const_mul h1 145
    have hI2 : ∫ u in Set.Ioc (0:ℝ) (T/4), (16 / T) * Real.exp (-u) ≤ 16 / T := by
      have hexp : ∫ u in Set.Ioi (0:ℝ), Real.exp (-u) = 1 := by
        have h := integral_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
        simpa using h
      have hfull : ∫ u in Set.Ioi (0:ℝ), (16 / T) * Real.exp (-u) = 16 / T := by
        rw [MeasureTheory.integral_const_mul, hexp, mul_one]
      calc ∫ u in Set.Ioc (0:ℝ) (T/4), (16 / T) * Real.exp (-u)
          ≤ ∫ u in Set.Ioi (0:ℝ), (16 / T) * Real.exp (-u) := by
            apply MeasureTheory.setIntegral_mono_set hdom1' ?_ ?_
            · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _
              positivity
            · filter_upwards with x hx
              exact Set.Ioc_subset_Ioi_self hx
        _ = 16 / T := hfull
    have hI3 : ∫ u in Set.Ioi (T/4), f T u ≤ ∫ u in Set.Ioi (T/4), 145 * Real.exp (-Real.pi * u) := by
      apply MeasureTheory.integral_mono_ae (μ := MeasureTheory.volume.restrict (Set.Ioi (T/4)))
      · exact hInt2 T hT
      · exact hdom2
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        exact hb2 T hT u hu
    have hI4 : ∫ u in Set.Ioi (T/4), 145 * Real.exp (-Real.pi * u) =
        145 * Real.exp (-Real.pi * (T/4)) / Real.pi := by
      rw [MeasureTheory.integral_const_mul,
        integral_exp_mul_Ioi (a := -Real.pi) (by linarith : -Real.pi < 0) (T/4)]
      field_simp
      try ring
    linarith
  -- conclude
  have hlim : Tendsto (fun T : ℝ => 16 / T + 145 * Real.exp (-Real.pi * (T/4)) / Real.pi)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 16 / T) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (16:ℝ))).div_atTop tendsto_id
      simpa using this
    have h2 : Tendsto (fun T : ℝ => 145 * Real.exp (-Real.pi * (T/4)) / Real.pi) atTop (𝓝 0) := by
      have hlin : Tendsto (fun T : ℝ => (-Real.pi / 4) * T) atTop atBot := by
        rw [tendsto_atBot]
        intro b
        filter_upwards [eventually_ge_atTop (4 * (-b) / Real.pi)] with T hT
        have hb : -Real.pi / 4 * (4 * (-b) / Real.pi) = b := by
          field_simp
          try ring
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hT (le_of_lt (by linarith : (0:ℝ) < Real.pi/4))]
      have h3 : Tendsto (fun T : ℝ => Real.exp (-Real.pi * (T/4))) atTop (𝓝 0) := by
        have hcomp := Real.tendsto_exp_atBot.comp hlin
        refine hcomp.congr' (Eventually.of_forall fun T => ?_)
        simp only [Function.comp_apply]
        rw [show (-Real.pi / 4) * T = -Real.pi * (T / 4) from by ring]
      have h4 := (h3.const_mul (145:ℝ)).div_const Real.pi
      simpa using h4
    simpa using h1.add h2
  refine squeeze_zero' (g := fun T : ℝ => 16 / T + 145 * Real.exp (-Real.pi * (T/4)) / Real.pi)
    ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with T hT
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro u hu
    have hu0 : (0:ℝ) < u := hu
    have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    apply mul_nonneg
    · exact div_nonneg (le_of_lt hu0) (le_of_lt hE)
    · exact div_nonneg (Real.log_nonneg (hratio1 T u (by linarith) hu0)) (by positivity)
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with T hT
    exact hmain T hT

/-- LEAF: Helfgott book Part I, page 73, Stirling 3.41 for log Gamma of iT/2 + 1/4, main part:
theta of T minus T/2 log of T over 2 pi + T/2 + pi/8 tends to 0 as T tends to infinity. Class HARD:
Stirling with its constant for complex log Gamma on a vertical line. -/
theorem theta_limit : Tendsto (fun T : ℝ => rsTheta T -
    (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) atTop (𝓝 0) := by
  have hA : Tendsto (fun T : ℝ => T / 4 * Real.log (1 + 1 / (4 * T ^ 2))) atTop (𝓝 0) := by
    have hg : Tendsto (fun T : ℝ => 1 / (16 * T)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 / 16 : ℝ))).div_atTop tendsto_id
      refine h.congr (fun T => ?_)
      show (1 / 16 : ℝ) / T = 1 / (16 * T)
      field_simp
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      have h1 : (1:ℝ) ≤ 1 + 1 / (4 * T ^ 2) := by
        have h2 : (0:ℝ) < 1 / (4 * T ^ 2) := by positivity
        linarith
      exact mul_nonneg (by positivity) (Real.log_nonneg h1)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      have h1 : (0:ℝ) < 1 + 1 / (4 * T ^ 2) := by positivity
      have h2 : Real.log (1 + 1 / (4 * T ^ 2)) ≤ 1 / (4 * T ^ 2) := by
        have h3 := Real.log_le_sub_one_of_pos h1
        linarith
      calc T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) ≤ T / 4 * (1 / (4 * T ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / (16 * T) := by
            field_simp
            ring
  have hB : Tendsto (fun T : ℝ => -(1 / 4) * Real.arctan (2 * T) + Real.pi / 8) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_id
    have harct : Tendsto (fun T : ℝ => Real.arctan (2 * T)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.comp h2).mono_right nhdsWithin_le_nhds
    have h3 := (harct.const_mul (-(1 / 4))).add_const (Real.pi / 8)
    have hc : -(1 / 4 : ℝ) * (Real.pi / 2) + Real.pi / 8 = 0 := by ring
    rw [hc] at h3
    refine h3.congr (fun T => ?_)
    show -(1 / 4) * Real.arctan (2 * T) + Real.pi / 8 = -(1 / 4) * Real.arctan (2 * T) + Real.pi / 8
    rfl
  have hlim : Tendsto (fun T : ℝ => T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) -
      (1 / 4) * Real.arctan (2 * T) + Real.pi / 8 -
        ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)))
      atTop (𝓝 0) := by
    have h1 : (fun T : ℝ => T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) -
        (1 / 4) * Real.arctan (2 * T) + Real.pi / 8 -
          ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
            (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u))) =
        fun T : ℝ => (T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) +
          (-(1 / 4) * Real.arctan (2 * T) + Real.pi / 8)) -
          ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
            (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := by
      funext T; ring
    rw [h1]
    simpa using (hA.add hB).sub MI_tendsto
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (theta_diff_eq T hT).symm

/-- The Planck factor `1/(e^(2 pi u) - 1)` as a geometric series, for `u > 0`. -/
private lemma expm1_inv_eq_tsum (u : ℝ) (hu : 0 < u) :
    1 / (Real.exp (2 * Real.pi * u) - 1)
      = ∑' n : ℕ, Real.exp (-(2 * Real.pi * u) * ((n : ℝ) + 1)) := by
  set ξ : ℝ := Real.exp (-(2 * Real.pi * u)) with hξ
  have hξ0 : 0 < ξ := Real.exp_pos _
  have hξ1 : ξ < 1 := by rw [hξ, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hgeo : HasSum (fun n : ℕ => ξ ^ n) (1 - ξ)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos hξ0]; exact hξ1)
  have hmul : HasSum (fun n : ℕ => ξ * ξ ^ n) (ξ * (1 - ξ)⁻¹) := hgeo.mul_left ξ
  have hkey : ∀ n : ℕ, ξ * ξ ^ n = Real.exp (-(2 * Real.pi * u) * ((n : ℝ) + 1)) := by
    intro n
    rw [hξ, ← Real.exp_nat_mul (-(2 * Real.pi * u)) n, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hval : ξ * (1 - ξ)⁻¹ = 1 / (Real.exp (2 * Real.pi * u) - 1) := by
    rw [hξ, Real.exp_neg]
    field_simp
    try ring
  have htsum := hmul.tsum_eq
  rw [hval] at htsum
  rw [← htsum]
  exact tsum_congr hkey

set_option maxHeartbeats 1000000 in
/-- The `m`-th moment of the Planck factor, as a series, for `m ≥ 1`. -/
private lemma moment_nat {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in Set.Ioi (0:ℝ), u ^ m / (Real.exp (2 * Real.pi * u) - 1)
      = (Nat.factorial m : ℝ) * ∑' n : ℕ, (1 / (2 * Real.pi * ((n : ℝ) + 1))) ^ (m + 1) := by
  have hpi := Real.pi_pos
  set F : ℕ → ℝ → ℝ := fun n u => u ^ m * Real.exp (-(2 * Real.pi * u) * ((n : ℝ) + 1)) with hF
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (F n)
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    intro n
    have hb : (0:ℝ) < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) (s := (m:ℝ))
      (b := 2 * Real.pi * ((n:ℝ)+1)) (by linarith : (-1:ℝ) < (m:ℝ)) one_pos hb
    refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
    intro u _
    simp only [Real.rpow_one, Real.rpow_natCast]
    congr 1
    ring
  have hF_val : ∀ n : ℕ, ∫ u in Set.Ioi (0:ℝ), F n u
      = (1 / (2 * Real.pi * ((n : ℝ) + 1))) ^ (m + 1) * (Nat.factorial m : ℝ) := by
    intro n
    have hb : (0:ℝ) < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m:ℝ)+1) (r := 2 * Real.pi * ((n:ℝ)+1))
      (by positivity) hb
    have hright : (1 / (2 * Real.pi * ((n:ℝ)+1))) ^ ((m:ℝ)+1) =
        (1 / (2 * Real.pi * ((n:ℝ)+1))) ^ (m+1) := by
      rw [show (m:ℝ)+1 = ((m+1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hgam : Real.Gamma ((m:ℝ)+1) = (Nat.factorial m : ℝ) := by
      rw [show (m:ℝ)+1 = ((m:ℕ):ℝ)+1 by ring, Real.Gamma_nat_eq_factorial]
      try norm_num
    rw [hright, hgam] at h
    rw [hF]
    simp only
    calc ∫ u in Set.Ioi (0:ℝ), u ^ m * Real.exp (-(2 * Real.pi * u) * ((n : ℝ) + 1))
        = ∫ u in Set.Ioi (0:ℝ), u ^ ((m:ℝ)+1-1) *
            Real.exp (-((2 * Real.pi * ((n:ℝ)+1)) * u)) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          have h1 : u ^ ((m:ℝ)+1-1) = u ^ m := by
            rw [show (m:ℝ)+1-1 = (m:ℝ) by ring, Real.rpow_natCast]
          rw [h1]
          congr 2
          ring
      _ = (1 / (2 * Real.pi * ((n : ℝ) + 1))) ^ (m + 1) * (Nat.factorial m : ℝ) := h
  have hnorm : ∀ n : ℕ, ∫ u, ‖F n u‖ ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))
      = (1 / (2 * Real.pi * ((n : ℝ) + 1))) ^ (m + 1) * (Nat.factorial m : ℝ) := by
    intro n
    rw [← hF_val n]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    rw [hF]
    simp only
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hu) m) (Real.exp_pos _).le)
  have hshift : Summable (fun n : ℕ => 1 / (((n:ℝ) + 1) ^ (m + 1))) := by
    have h0 : Summable (fun n : ℕ => 1 / |(n:ℝ) + 1| ^ ((m:ℝ) + 1)) :=
      (Real.summable_one_div_nat_add_rpow 1 ((m:ℝ)+1)).mpr (by
        have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
        linarith)
    refine h0.congr (fun n => ?_)
    have hpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [abs_of_pos hpos]
    rw [show ((m:ℝ)+1) = ((m+1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hbase : ∀ n : ℕ, (1 / (2 * Real.pi * ((n : ℝ) + 1))) ^ (m + 1)
      = (1 / ((2 * Real.pi) ^ (m + 1))) * (1 / (((n:ℝ) + 1) ^ (m + 1))) := by
    intro n
    set A : ℝ := (2 * Real.pi) ^ (m + 1) with hA
    set B : ℝ := ((n:ℝ) + 1) ^ (m + 1) with hB
    have hb : (2 * Real.pi * ((n : ℝ) + 1)) ^ (m + 1) = A * B := by
      rw [show (2 * Real.pi * ((n : ℝ) + 1)) = (2 * Real.pi) * ((n:ℝ) + 1) from by ring,
        mul_pow, hA, hB]
    rw [one_div_pow, hb, one_div, mul_inv]
    simp only [one_div]
  have hF_sum : Summable (fun n : ℕ => ∫ u, ‖F n u‖
      ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) := by
    have h1 : Summable (fun n : ℕ => ((Nat.factorial m : ℝ) *
        (1 / ((2 * Real.pi) ^ (m + 1)))) * (1 / (((n:ℝ) + 1) ^ (m + 1)))) :=
      hshift.mul_left ((Nat.factorial m : ℝ) * (1 / ((2 * Real.pi) ^ (m + 1))))
    refine h1.congr (fun n => ?_)
    rw [hnorm n, hbase n]
    ring
  have hpt : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))),
      u ^ m / (Real.exp (2 * Real.pi * u) - 1) = ∑' n : ℕ, F n u := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    rw [hF]
    simp only
    have hmul : u ^ m / (Real.exp (2 * Real.pi * u) - 1) =
        u ^ m * (1 / (Real.exp (2 * Real.pi * u) - 1)) := by ring
    rw [hmul, expm1_inv_eq_tsum u hu, tsum_mul_left]
  rw [MeasureTheory.integral_congr_ae hpt,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hstep : ∀ n : ℕ, ∫ u, F n u ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))
      = (Nat.factorial m : ℝ) * (1 / (2 * Real.pi * ((n : ℝ) + 1))) ^ (m + 1) := by
    intro n
    rw [hF_val n]
    ring
  rw [funext hstep, tsum_mul_left]

/-- The shifted `p`-series at `p = 2`, summed. -/
private lemma tsum_one_div_sq_shift : ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := by
  have h2 : HasSum (fun n : ℕ => 1 / ((n:ℝ) ^ 2)) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have h4 := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / ((n:ℝ) ^ 2)) 1).mpr (by simpa using h2)
  rw [← h4.tsum_eq]
  exact tsum_congr (fun n => by push_cast; ring_nf)

/-- The shifted `p`-series at `p = 2` is summable. -/
private lemma summable_one_div_sq_shift : Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2)) := by
  have h2 : HasSum (fun n : ℕ => 1 / ((n:ℝ) ^ 2)) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have h4 := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / ((n:ℝ) ^ 2)) 1).mpr (by simpa using h2)
  refine h4.summable.congr (fun n => ?_)
  push_cast
  ring_nf

/-- The shifted `p`-series at `p = 4`, summed. -/
private lemma tsum_one_div_four_shift : ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 4) = Real.pi ^ 4 / 90 := by
  have h2 : HasSum (fun n : ℕ => 1 / ((n:ℝ) ^ 4)) (Real.pi ^ 4 / 90) := hasSum_zeta_four
  have h4 := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / ((n:ℝ) ^ 4)) 1).mpr (by simpa using h2)
  rw [← h4.tsum_eq]
  exact tsum_congr (fun n => by push_cast; ring_nf)

/-- `∫ u/(e^(2 pi u) - 1) = 1/24`. -/
private lemma moment_one :
    ∫ u in Set.Ioi (0:ℝ), u / (Real.exp (2 * Real.pi * u) - 1) = 1 / 24 := by
  have h := moment_nat (m := 1) le_rfl
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [h]
  have hsplit : ∀ n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 2 =
      (1 / (4 * Real.pi ^ 2)) * (1 / (((n:ℝ) + 1) ^ 2)) := by
    intro n
    rw [one_div_pow, show (2 * Real.pi * ((n:ℝ) + 1)) = (2 * Real.pi) * ((n:ℝ) + 1) from by ring,
      mul_pow]
    field_simp
    ring
  rw [show (∑' n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 2)
      = ∑' n : ℕ, (1 / (4 * Real.pi ^ 2)) * (1 / (((n:ℝ) + 1) ^ 2)) from tsum_congr hsplit]
  rw [tsum_mul_left, tsum_one_div_sq_shift]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- `∫ u^3/(e^(2 pi u) - 1) = 1/240`. -/
private lemma moment_three :
    ∫ u in Set.Ioi (0:ℝ), u ^ 3 / (Real.exp (2 * Real.pi * u) - 1) = 1 / 240 := by
  have h := moment_nat (m := 3) (by norm_num)
  have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hf] at h
  rw [h]
  have hsplit : ∀ n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 4 =
      (1 / (16 * Real.pi ^ 4)) * (1 / (((n:ℝ) + 1) ^ 4)) := by
    intro n
    rw [one_div_pow, show (2 * Real.pi * ((n:ℝ) + 1)) = (2 * Real.pi) * ((n:ℝ) + 1) from by ring,
      mul_pow]
    field_simp
    ring
  rw [show (∑' n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 4)
      = ∑' n : ℕ, (1 / (16 * Real.pi ^ 4)) * (1 / (((n:ℝ) + 1) ^ 4)) from tsum_congr hsplit]
  rw [tsum_mul_left, tsum_one_div_four_shift]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- `∫ u^5/(e^(2 pi u) - 1) ≤ 1/100`. -/
private lemma moment_five_le :
    ∫ u in Set.Ioi (0:ℝ), u ^ 5 / (Real.exp (2 * Real.pi * u) - 1) ≤ 1 / 100 := by
  have h := moment_nat (m := 5) (by norm_num)
  have hf : (Nat.factorial 5 : ℝ) = 120 := by norm_num
  rw [hf] at h
  rw [h]
  have hle : ∀ n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 6 ≤
      (1 / (64 * Real.pi ^ 6)) * (1 / (((n:ℝ) + 1) ^ 2)) := by
    intro n
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have hn : (1 : ℝ) ≤ (n:ℝ) + 1 := by linarith
    have h2 : ((n:ℝ) + 1) ^ 2 ≤ ((n:ℝ) + 1) ^ 6 := pow_le_pow_right₀ hn (by norm_num)
    have hpos : (0:ℝ) < ((n:ℝ) + 1) ^ 2 := by positivity
    rw [one_div_pow, show (2 * Real.pi * ((n:ℝ) + 1)) = (2 * Real.pi) * ((n:ℝ) + 1) from by ring,
      mul_pow, show (2 * Real.pi) ^ 6 = 64 * Real.pi ^ 6 from by ring]
    rw [show (1 / (64 * Real.pi ^ 6) * (1 / ((↑n + 1) ^ 2))) =
      1 / (64 * Real.pi ^ 6 * (↑n + 1) ^ 2) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 64 * Real.pi ^ 6 * (↑n + 1) ^ 2 ≤ 64 * Real.pi ^ 6 * (↑n + 1) ^ 6 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hsum : Summable (fun n : ℕ => (1 / (64 * Real.pi ^ 6)) * (1 / (((n:ℝ) + 1) ^ 2))) :=
    summable_one_div_sq_shift.mul_left _
  have hsum' : Summable (fun n : ℕ => (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 6) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle hsum
  have hle2 : ∑' n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 6 ≤
      ∑' n : ℕ, (1 / (64 * Real.pi ^ 6)) * (1 / (((n:ℝ) + 1) ^ 2)) :=
    hsum'.tsum_le_tsum hle hsum
  rw [tsum_mul_left, tsum_one_div_sq_shift] at hle2
  have hb : (0:ℝ) ≤ ∑' n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 6 := tsum_nonneg (fun n => by positivity)
  have hkey : (120:ℝ) * ((1 / (64 * Real.pi ^ 6)) * (Real.pi ^ 2 / 6)) ≤ 1 / 100 := by
    have hp : (3:ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (81:ℝ) < Real.pi ^ 4 := by nlinarith [sq_nonneg (Real.pi^2), sq_nonneg (Real.pi - 3)]
    rw [show (120:ℝ) * ((1 / (64 * Real.pi ^ 6)) * (Real.pi ^ 2 / 6)) = 5 / (16 * Real.pi ^ 4) by
      field_simp
      ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 100)]
    nlinarith
  nlinarith [hle2, hb, hkey]

/-- `∫ u^7/(e^(2 pi u) - 1) ≤ 1/100`. -/
private lemma moment_seven_le :
    ∫ u in Set.Ioi (0:ℝ), u ^ 7 / (Real.exp (2 * Real.pi * u) - 1) ≤ 1 / 100 := by
  have h := moment_nat (m := 7) (by norm_num)
  have hf : (Nat.factorial 7 : ℝ) = 5040 := by norm_num
  rw [hf] at h
  rw [h]
  have hle : ∀ n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 8 ≤
      (1 / (256 * Real.pi ^ 8)) * (1 / (((n:ℝ) + 1) ^ 2)) := by
    intro n
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have hn : (1 : ℝ) ≤ (n:ℝ) + 1 := by linarith
    have h2 : ((n:ℝ) + 1) ^ 2 ≤ ((n:ℝ) + 1) ^ 8 := pow_le_pow_right₀ hn (by norm_num)
    have hpos : (0:ℝ) < ((n:ℝ) + 1) ^ 2 := by positivity
    rw [one_div_pow, show (2 * Real.pi * ((n:ℝ) + 1)) = (2 * Real.pi) * ((n:ℝ) + 1) from by ring,
      mul_pow, show (2 * Real.pi) ^ 8 = 256 * Real.pi ^ 8 from by ring]
    rw [show (1 / (256 * Real.pi ^ 8) * (1 / ((↑n + 1) ^ 2))) =
      1 / (256 * Real.pi ^ 8 * (↑n + 1) ^ 2) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 256 * Real.pi ^ 8 * (↑n + 1) ^ 2 ≤ 256 * Real.pi ^ 8 * (↑n + 1) ^ 8 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hsum : Summable (fun n : ℕ => (1 / (256 * Real.pi ^ 8)) * (1 / (((n:ℝ) + 1) ^ 2))) :=
    summable_one_div_sq_shift.mul_left _
  have hsum' : Summable (fun n : ℕ => (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 8) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle hsum
  have hle2 : ∑' n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 8 ≤
      ∑' n : ℕ, (1 / (256 * Real.pi ^ 8)) * (1 / (((n:ℝ) + 1) ^ 2)) :=
    hsum'.tsum_le_tsum hle hsum
  rw [tsum_mul_left, tsum_one_div_sq_shift] at hle2
  have hb : (0:ℝ) ≤ ∑' n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 8 := tsum_nonneg (fun n => by positivity)
  have hkey : (5040:ℝ) * ((1 / (256 * Real.pi ^ 8)) * (Real.pi ^ 2 / 6)) ≤ 1 / 100 := by
    have hp : (3:ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (81:ℝ) < Real.pi ^ 4 := by nlinarith [sq_nonneg (Real.pi^2), sq_nonneg (Real.pi - 3)]
    rw [show (5040:ℝ) * ((1 / (256 * Real.pi ^ 8)) * (Real.pi ^ 2 / 6)) = 105 / (32 * Real.pi ^ 6) by
      field_simp
      ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 100)]
    nlinarith [hp]
  nlinarith [hle2, hb, hkey]
/-! ## Part 1: Bernoulli values, zeta at 6, 8, 10, and the moments of the Planck factor -/

private lemma B2 : bernoulli 2 = (1 / 6 : ℚ) := by rw [bernoulli_two]; norm_num
private lemma B4 : bernoulli 4 = (-1 / 30 : ℚ) := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (4 : ℕ) ≠ 1)]; exact bernoulli'_four
private lemma B6 : bernoulli 6 = (1 / 42 : ℚ) := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [bernoulli_zero, bernoulli_one, B2, B4, bernoulli_eq_zero_of_odd, Nat.choose] at h
  linarith
private lemma B8 : bernoulli 8 = (-1 / 30 : ℚ) := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [bernoulli_zero, bernoulli_one, B2, B4, B6, bernoulli_eq_zero_of_odd, Nat.choose] at h
  linarith
private lemma B10 : bernoulli 10 = (5 / 66 : ℚ) := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [bernoulli_zero, bernoulli_one, B2, B4, B6, B8, bernoulli_eq_zero_of_odd, Nat.choose] at h
  linarith

private lemma zeta_six : HasSum (fun n : ℕ => 1 / ((n:ℝ) ^ 6)) (Real.pi ^ 6 / 945) := by
  have hh := hasSum_zeta_nat (k := 3) (by norm_num)
  simp only [show (2 * 3 : ℕ) = 6 from rfl, show (2 * 3 - 1 : ℕ) = 5 from rfl,
    show (3 + 1 : ℕ) = 4 from rfl] at hh
  rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num,
    show bernoulli 6 = ((1/42 : ℚ) : ℝ) by rw [B6]] at hh
  have hv : ((-1:ℝ)^4 * 2^5 * Real.pi^6 * ((1/42 : ℚ) : ℝ) / 720) = Real.pi^6 / 945 := by
    push_cast
    field_simp
    norm_num
  rw [hv] at hh; exact hh

private lemma zeta_eight : HasSum (fun n : ℕ => 1 / ((n:ℝ) ^ 8)) (Real.pi ^ 8 / 9450) := by
  have hh := hasSum_zeta_nat (k := 4) (by norm_num)
  simp only [show (2 * 4 : ℕ) = 8 from rfl, show (2 * 4 - 1 : ℕ) = 7 from rfl,
    show (4 + 1 : ℕ) = 5 from rfl] at hh
  rw [show (Nat.factorial 8 : ℝ) = 40320 by norm_num,
    show bernoulli 8 = ((-1/30 : ℚ) : ℝ) by rw [B8]] at hh
  have hv : ((-1:ℝ)^5 * 2^7 * Real.pi^8 * ((-1/30 : ℚ) : ℝ) / 40320) = Real.pi^8 / 9450 := by
    push_cast
    field_simp
    norm_num
  rw [hv] at hh; exact hh

private lemma zeta_ten : HasSum (fun n : ℕ => 1 / ((n:ℝ) ^ 10)) (Real.pi ^ 10 / 93555) := by
  have hh := hasSum_zeta_nat (k := 5) (by norm_num)
  simp only [show (2 * 5 : ℕ) = 10 from rfl, show (2 * 5 - 1 : ℕ) = 9 from rfl,
    show (5 + 1 : ℕ) = 6 from rfl] at hh
  rw [show (Nat.factorial 10 : ℝ) = 3628800 by norm_num,
    show bernoulli 10 = ((5/66 : ℚ) : ℝ) by rw [B10]] at hh
  have hv : ((-1:ℝ)^6 * 2^9 * Real.pi^10 * ((5/66 : ℚ) : ℝ) / 3628800) = Real.pi^10 / 93555 := by
    push_cast
    field_simp
    norm_num
  rw [hv] at hh; exact hh

private lemma tsum_one_div_six_shift : ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 6) = Real.pi ^ 6 / 945 := by
  have h2 : HasSum (fun n : ℕ => 1 / ((n:ℝ) ^ 6)) (Real.pi ^ 6 / 945) := zeta_six
  have h4 := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / ((n:ℝ) ^ 6)) 1).mpr (by simpa using h2)
  rw [← h4.tsum_eq]
  exact tsum_congr (fun n => by push_cast; ring_nf)

private lemma tsum_one_div_eight_shift : ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 8) = Real.pi ^ 8 / 9450 := by
  have h2 : HasSum (fun n : ℕ => 1 / ((n:ℝ) ^ 8)) (Real.pi ^ 8 / 9450) := zeta_eight
  have h4 := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / ((n:ℝ) ^ 8)) 1).mpr (by simpa using h2)
  rw [← h4.tsum_eq]
  exact tsum_congr (fun n => by push_cast; ring_nf)

private lemma tsum_one_div_ten_shift : ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 10) = Real.pi ^ 10 / 93555 := by
  have h2 : HasSum (fun n : ℕ => 1 / ((n:ℝ) ^ 10)) (Real.pi ^ 10 / 93555) := zeta_ten
  have h4 := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / ((n:ℝ) ^ 10)) 1).mpr (by simpa using h2)
  rw [← h4.tsum_eq]
  exact tsum_congr (fun n => by push_cast; ring_nf)

/-- `∫ u^5/(e^(2 pi u) - 1) = 1/504`. -/
private lemma moment_five :
    ∫ u in Set.Ioi (0:ℝ), u ^ 5 / (Real.exp (2 * Real.pi * u) - 1) = 1 / 504 := by
  have h := moment_nat (m := 5) (by norm_num)
  rw [show (Nat.factorial 5 : ℝ) = 120 by norm_num] at h
  rw [h]
  have hsplit : ∀ n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 6 =
      (1 / (64 * Real.pi ^ 6)) * (1 / (((n:ℝ) + 1) ^ 6)) := by
    intro n
    rw [one_div_pow, show (2 * Real.pi * ((n:ℝ) + 1)) = (2 * Real.pi) * ((n:ℝ) + 1) from by ring,
      mul_pow]
    field_simp
    ring
  rw [show (∑' n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 6)
      = ∑' n : ℕ, (1 / (64 * Real.pi ^ 6)) * (1 / (((n:ℝ) + 1) ^ 6)) from tsum_congr hsplit]
  rw [tsum_mul_left, tsum_one_div_six_shift]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- `∫ u^7/(e^(2 pi u) - 1) = 1/480`. -/
private lemma moment_seven :
    ∫ u in Set.Ioi (0:ℝ), u ^ 7 / (Real.exp (2 * Real.pi * u) - 1) = 1 / 480 := by
  have h := moment_nat (m := 7) (by norm_num)
  rw [show (Nat.factorial 7 : ℝ) = 5040 by norm_num] at h
  rw [h]
  have hsplit : ∀ n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 8 =
      (1 / (256 * Real.pi ^ 8)) * (1 / (((n:ℝ) + 1) ^ 8)) := by
    intro n
    rw [one_div_pow, show (2 * Real.pi * ((n:ℝ) + 1)) = (2 * Real.pi) * ((n:ℝ) + 1) from by ring,
      mul_pow]
    field_simp
    ring
  rw [show (∑' n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 8)
      = ∑' n : ℕ, (1 / (256 * Real.pi ^ 8)) * (1 / (((n:ℝ) + 1) ^ 8)) from tsum_congr hsplit]
  rw [tsum_mul_left, tsum_one_div_eight_shift]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- `∫ u^9/(e^(2 pi u) - 1) = 1/264`. -/
private lemma moment_nine :
    ∫ u in Set.Ioi (0:ℝ), u ^ 9 / (Real.exp (2 * Real.pi * u) - 1) = 1 / 264 := by
  have h := moment_nat (m := 9) (by norm_num)
  rw [show (Nat.factorial 9 : ℝ) = 362880 by norm_num] at h
  rw [h]
  have hsplit : ∀ n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 10 =
      (1 / (1024 * Real.pi ^ 10)) * (1 / (((n:ℝ) + 1) ^ 10)) := by
    intro n
    rw [one_div_pow, show (2 * Real.pi * ((n:ℝ) + 1)) = (2 * Real.pi) * ((n:ℝ) + 1) from by ring,
      mul_pow]
    field_simp
    ring
  rw [show (∑' n : ℕ, (1 / (2 * Real.pi * ((n:ℝ) + 1))) ^ 10)
      = ∑' n : ℕ, (1 / (1024 * Real.pi ^ 10)) * (1 / (((n:ℝ) + 1) ^ 10)) from tsum_congr hsplit]
  rw [tsum_mul_left, tsum_one_div_ten_shift]
  have hpi := Real.pi_pos
  field_simp
  ring

/-! ## Part 2: the four-term expansion of the Binet integrand, for a general `Z` -/

/-- `u^m/(e^(2 pi u) - 1)` is integrable on the half line, for `m ≥ 1`. -/
private lemma planck_moment_integrable (m : ℕ) (hm : 1 ≤ m) :
    MeasureTheory.Integrable (fun u : ℝ => u ^ m / (Real.exp (2 * Real.pi * u) - 1))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hg : MeasureTheory.Integrable (fun u : ℝ => u ^ (m - 1) * Real.exp (-u))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) (s := ((m:ℝ) - 1))
      (b := 1) (by linarith) one_pos (by norm_num)
    refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
    intro u _
    simp only [Real.rpow_one]
    have h1 : u ^ ((m:ℝ) - 1) = u ^ (m - 1) := by
      rw [show ((m:ℝ) - 1) = ((m - 1 : ℕ) : ℝ) by push_cast [hm]; ring, Real.rpow_natCast]
    rw [h1]
    norm_num
  refine MeasureTheory.Integrable.mono' hg ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact (measurable_id.pow_const m).div
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub_const 1)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0:ℝ) < u := hu
    have hE : (0:ℝ) < Real.exp (2 * Real.pi * u) - 1 := by
      have : (1:ℝ) < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hup : (0:ℝ) ≤ u ^ (m - 1) := pow_nonneg (le_of_lt hu0) _
    have hb := inv_expm1_le_exp_neg u hu0
    have hm1' : u ^ m / (Real.exp (2 * Real.pi * u) - 1)
        = u ^ (m - 1) * (u / (Real.exp (2 * Real.pi * u) - 1)) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp [pow_succ]
      field_simp
    rw [hm1']
    have hl : (0:ℝ) ≤ u / (Real.exp (2 * Real.pi * u) - 1) :=
      div_nonneg (le_of_lt hu0) (le_of_lt hE)
    have hlhs : ‖u ^ (m - 1) * (u / (Real.exp (2 * Real.pi * u) - 1))‖
        = u ^ (m - 1) * (u / (Real.exp (2 * Real.pi * u) - 1)) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hup hl)]
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left hb hup

/-- `u^2 + Z^2` does not vanish when `Z` has nonzero real part. -/
private lemma zc_gen_ne_zero (u : ℝ) (Z : ℂ) (hZr : Z.re ≠ 0) : (u : ℂ) ^ 2 + Z ^ 2 ≠ 0 := by
  intro h
  have him : ((u : ℂ) ^ 2 + Z ^ 2).im = 0 := by simp [h]
  have hre : ((u : ℂ) ^ 2 + Z ^ 2).re = 0 := by simp [h]
  have h1 : ((u : ℂ) ^ 2).im = 0 := by
    simp [pow_two, Complex.mul_im]
  have h2 : ((u : ℂ) ^ 2).re = u ^ 2 := by
    simp [pow_two, Complex.mul_re]
  simp only [Complex.add_im, Complex.add_re, h1, h2, zero_add] at him hre
  have h3 : (Z ^ 2).im = 2 * Z.re * Z.im := by
    simp [pow_two, Complex.mul_im]; ring
  have h4 : (Z ^ 2).re = Z.re ^ 2 - Z.im ^ 2 := by
    simp [pow_two, Complex.mul_re]
  rw [h3] at him
  rw [h4] at hre
  have hz : Z.im = 0 := by
    rcases mul_eq_zero.mp him with h5 | h5
    · exact absurd (by linarith : Z.re = 0) hZr
    · exact h5
  rw [hz] at hre
  have hzr : Z.re = 0 := by nlinarith [sq_nonneg u, sq_nonneg Z.re]
  exact hZr hzr

/-- The four-term expansion of the reciprocal of `u^2 + Z^2`. -/
private lemma zc_inv_expand (u : ℝ) (Z : ℂ) (hZ : Z ≠ 0) (hq : (u : ℂ) ^ 2 + Z ^ 2 ≠ 0) :
    1 / ((u : ℂ) ^ 2 + Z ^ 2)
      = 1 / Z ^ 2 - ((u : ℂ) ^ 2) / Z ^ 4 + ((u : ℂ) ^ 4) / Z ^ 6
        - ((u : ℂ) ^ 6) / Z ^ 8 + ((u : ℂ) ^ 8) / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2)) := by
  have h8 : Z ^ 8 ≠ 0 := pow_ne_zero 8 hZ
  field_simp
  ring

/-- The real part of the four-term expansion. -/
private lemma zc_inv_re_expand (u : ℝ) (Z : ℂ) (hZ : Z ≠ 0) (hq : (u : ℂ) ^ 2 + Z ^ 2 ≠ 0) :
    (1 / ((u : ℂ) ^ 2 + Z ^ 2)).re
      = (1 / Z ^ 2).re - u ^ 2 * (1 / Z ^ 4).re + u ^ 4 * (1 / Z ^ 6).re
        - u ^ 6 * (1 / Z ^ 8).re + u ^ 8 * (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re := by
  have hcx : 1 / ((u : ℂ) ^ 2 + Z ^ 2)
      = 1 / Z ^ 2 - ((u^2 : ℝ) : ℂ) * (1 / Z ^ 4) + ((u^4 : ℝ) : ℂ) * (1 / Z ^ 6)
        - ((u^6 : ℝ) : ℂ) * (1 / Z ^ 8)
        + ((u^8 : ℝ) : ℂ) * (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))) := by
    have h8 : Z ^ 8 ≠ 0 := pow_ne_zero 8 hZ
    push_cast
    field_simp
    ring
  have := congrArg Complex.re hcx
  simpa only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] using this

/-- The Binet integrand, split into the four moments and the tail. -/
private lemma planck_integrand_split (u : ℝ) (Z : ℂ) (hE : (Real.exp (2 * Real.pi * u) - 1) ≠ 0)
    (hZ : Z ≠ 0) (hq : (u : ℂ) ^ 2 + Z ^ 2 ≠ 0) :
    (u / (Real.exp (2 * Real.pi * u) - 1)) * (1 / ((u : ℂ) ^ 2 + Z ^ 2)).re
      = (1 / Z ^ 2).re * (u / (Real.exp (2 * Real.pi * u) - 1))
        - (1 / Z ^ 4).re * (u ^ 3 / (Real.exp (2 * Real.pi * u) - 1))
        + (1 / Z ^ 6).re * (u ^ 5 / (Real.exp (2 * Real.pi * u) - 1))
        - (1 / Z ^ 8).re * (u ^ 7 / (Real.exp (2 * Real.pi * u) - 1))
        + (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
            (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re := by
  rw [zc_inv_re_expand u Z hZ hq]
  field_simp

/-- The tail of the Binet integral is integrable. -/
private lemma zc_rem_integrable (Z : ℂ) (hZ : Z ≠ 0) (hZr : Z.re ≠ 0)
    (h16 : ∀ u : ℝ, (1:ℝ) / 16 ≤ ‖(u : ℂ) ^ 2 + Z ^ 2‖) :
    MeasureTheory.Integrable (fun u : ℝ => (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
      (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re)
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
  have hZ8 : Z ^ 8 ≠ 0 := pow_ne_zero 8 hZ
  set C : ℝ := 16 / ‖Z‖ ^ 8 with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hbase := (planck_moment_integrable 9 (by norm_num)).const_mul C
  refine MeasureTheory.Integrable.mono' hbase ?_ ?_
  · have h1 : MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ => u ^ 9 / (Real.exp (2 * Real.pi * u) - 1))
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
      Measurable.aestronglyMeasurable
        ((measurable_id.pow_const 9).div
          ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub_const 1))
    have h2 : MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ => (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re)
        (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
      have hcont : Continuous (fun u : ℝ => (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re) := by
        refine Complex.continuous_re.comp (Continuous.div continuous_const ?_ ?_)
        · fun_prop
        · intro u
          exact mul_ne_zero hZ8 (zc_gen_ne_zero u Z hZr)
      exact hcont.aestronglyMeasurable
    exact h1.mul h2
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0:ℝ) < u := hu
    have hE : (0:ℝ) < Real.exp (2 * Real.pi * u) - 1 := by
      have : (1:ℝ) < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hq : 0 < ‖(u : ℂ) ^ 2 + Z ^ 2‖ := by have := h16 u; linarith
    have hnorm : ‖(1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re‖ ≤ C := by
      have h1 : ‖(1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re‖
          ≤ ‖1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))‖ := Complex.abs_re_le_norm _
      have h2 : ‖1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))‖
          = 1 / (‖Z‖ ^ 8 * ‖(u : ℂ) ^ 2 + Z ^ 2‖) := by
        rw [norm_div, norm_one, norm_mul, norm_pow]
      have h3 : 1 / (‖Z‖ ^ 8 * ‖(u : ℂ) ^ 2 + Z ^ 2‖) ≤ 16 / ‖Z‖ ^ 8 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := h16 u
        nlinarith [norm_nonneg Z, pow_pos (norm_pos_iff.mpr hZ) 8]
      rw [hC]; linarith
    have hup : (0:ℝ) ≤ u ^ 9 / (Real.exp (2 * Real.pi * u) - 1) :=
      div_nonneg (pow_nonneg (le_of_lt hu0) 9) (le_of_lt hE)
    have hCa : |(1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re| ≤ C := by
      rw [← Real.norm_eq_abs]; exact hnorm
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hup]
    calc (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
          |(1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re|
        ≤ (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) * C := mul_le_mul_of_nonneg_left hCa hup
      _ = C * (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) := by ring

/-- Expanding the Binet integral into the four moments plus the tail. -/
private lemma binet_integral_expansion (Z : ℂ) (hZ : Z ≠ 0) (hZr : Z.re ≠ 0)
    (h16 : ∀ u : ℝ, (1:ℝ) / 16 ≤ ‖(u : ℂ) ^ 2 + Z ^ 2‖) :
    (∫ u in Set.Ioi (0:ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
        (1 / ((u : ℂ) ^ 2 + Z ^ 2)).re)
      = (1 / 24) * (1 / Z ^ 2).re - (1 / 240) * (1 / Z ^ 4).re
        + (1 / 504) * (1 / Z ^ 6).re - (1 / 480) * (1 / Z ^ 8).re
        + ∫ u in Set.Ioi (0:ℝ), (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
            (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re := by
  set F1 : ℝ → ℝ := fun u => (1 / Z ^ 2).re * (u / (Real.exp (2 * Real.pi * u) - 1)) with hF1
  set F2 : ℝ → ℝ := fun u => (1 / Z ^ 4).re * (u ^ 3 / (Real.exp (2 * Real.pi * u) - 1)) with hF2
  set F3 : ℝ → ℝ := fun u => (1 / Z ^ 6).re * (u ^ 5 / (Real.exp (2 * Real.pi * u) - 1)) with hF3
  set F4 : ℝ → ℝ := fun u => (1 / Z ^ 8).re * (u ^ 7 / (Real.exp (2 * Real.pi * u) - 1)) with hF4
  set F5 : ℝ → ℝ := fun u => (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
    (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re with hF5
  have hE : ∀ u : ℝ, 0 < u → (Real.exp (2 * Real.pi * u) - 1) ≠ 0 := by
    intro u hu
    have : (1:ℝ) < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
    intro h; linarith
  have hq : ∀ u : ℝ, 0 < u → (u : ℂ) ^ 2 + Z ^ 2 ≠ 0 := fun u _ => zc_gen_ne_zero u Z hZr
  have i1 : MeasureTheory.Integrable F1 (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    rw [hF1]
    have h := (planck_moment_integrable 1 le_rfl).const_mul (1 / Z ^ 2).re
    simpa [pow_one] using h
  have i2 : MeasureTheory.Integrable F2 (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    rw [hF2]; exact (planck_moment_integrable 3 (by norm_num)).const_mul _
  have i3 : MeasureTheory.Integrable F3 (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    rw [hF3]; exact (planck_moment_integrable 5 (by norm_num)).const_mul _
  have i4 : MeasureTheory.Integrable F4 (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    rw [hF4]; exact (planck_moment_integrable 7 (by norm_num)).const_mul _
  have i5 : MeasureTheory.Integrable F5 (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    zc_rem_integrable Z hZ hZr h16
  have hcongr : (∫ u in Set.Ioi (0:ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
        (1 / ((u : ℂ) ^ 2 + Z ^ 2)).re)
      = ∫ u in Set.Ioi (0:ℝ), ((F1 u - F2 u) + (F3 u - F4 u)) + F5 u := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hp := planck_integrand_split u Z (hE u hu) hZ (hq u hu)
    simp only []
    rw [hp]
    simp only [hF1, hF2, hF3, hF4, hF5]
    ring
  rw [hcongr]
  have e1 : ∫ u in Set.Ioi (0:ℝ), F1 u = (1 / Z ^ 2).re * (1 / 24) := by
    rw [hF1, MeasureTheory.integral_const_mul, moment_one]
  have e2 : ∫ u in Set.Ioi (0:ℝ), F2 u = (1 / Z ^ 4).re * (1 / 240) := by
    rw [hF2, MeasureTheory.integral_const_mul, moment_three]
  have e3 : ∫ u in Set.Ioi (0:ℝ), F3 u = (1 / Z ^ 6).re * (1 / 504) := by
    rw [hF3, MeasureTheory.integral_const_mul, moment_five]
  have e4 : ∫ u in Set.Ioi (0:ℝ), F4 u = (1 / Z ^ 8).re * (1 / 480) := by
    rw [hF4, MeasureTheory.integral_const_mul, moment_seven]
  have s1 : ∫ u in Set.Ioi (0:ℝ), F1 u - F2 u = (∫ u in Set.Ioi (0:ℝ), F1 u) -
      ∫ u in Set.Ioi (0:ℝ), F2 u := MeasureTheory.integral_sub i1 i2
  have s2 : ∫ u in Set.Ioi (0:ℝ), F3 u - F4 u = (∫ u in Set.Ioi (0:ℝ), F3 u) -
      ∫ u in Set.Ioi (0:ℝ), F4 u := MeasureTheory.integral_sub i3 i4
  have s3 : ∫ u in Set.Ioi (0:ℝ), (F1 u - F2 u) + (F3 u - F4 u)
      = (∫ u in Set.Ioi (0:ℝ), F1 u - F2 u) + ∫ u in Set.Ioi (0:ℝ), F3 u - F4 u :=
    MeasureTheory.integral_add (i1.sub i2) (i3.sub i4)
  have s4 : ∫ u in Set.Ioi (0:ℝ), ((F1 u - F2 u) + (F3 u - F4 u)) + F5 u
      = (∫ u in Set.Ioi (0:ℝ), (F1 u - F2 u) + (F3 u - F4 u)) + ∫ u in Set.Ioi (0:ℝ), F5 u :=
    MeasureTheory.integral_add ((i1.sub i2).add (i3.sub i4)) i5
  rw [s4, s3, s1, s2, e1, e2, e3, e4]
  ring

/-- Bound on the tail of the Binet integral. -/
private lemma binet_tail_bound (Z : ℂ) (hZ : Z ≠ 0) (hZr : Z.re ≠ 0) (t : ℝ) (ht : 0 < t)
    (h16 : ∀ u : ℝ, (1:ℝ) / 16 ≤ ‖(u : ℂ) ^ 2 + Z ^ 2‖)
    (hZnorm : t ^ 8 / 256 ≤ ‖Z‖ ^ 8)
    (him : ∀ u : ℝ, t / 4 ≤ ‖(u : ℂ) ^ 2 + Z ^ 2‖) :
    |∫ u in Set.Ioi (0:ℝ), (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
        (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re| ≤ (256 / t ^ 8) * (4 / t) * (1 / 264) := by
  have hZ8 : Z ^ 8 ≠ 0 := pow_ne_zero 8 hZ
  have hZn : (0:ℝ) < ‖Z‖ := norm_pos_iff.mpr hZ
  set F : ℝ → ℝ := fun u => (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
    (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re with hF
  set G : ℝ → ℝ := fun u => (1 / ‖Z‖ ^ 8) * (4 / t) * (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1))
    with hG
  have hFi : MeasureTheory.Integrable F (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) :=
    zc_rem_integrable Z hZ hZr h16
  have hGi : MeasureTheory.Integrable G (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    rw [hG]; exact (planck_moment_integrable 9 (by norm_num)).const_mul _
  have hle : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))), ‖F u‖ ≤ G u := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0:ℝ) < u := hu
    have hE : (0:ℝ) < Real.exp (2 * Real.pi * u) - 1 := by
      have : (1:ℝ) < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hq : 0 < ‖(u : ℂ) ^ 2 + Z ^ 2‖ := by have := h16 u; linarith
    have hup : (0:ℝ) ≤ u ^ 9 / (Real.exp (2 * Real.pi * u) - 1) :=
      div_nonneg (pow_nonneg (le_of_lt hu0) 9) (le_of_lt hE)
    have hkey : |(1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re| ≤ (1 / ‖Z‖ ^ 8) * (4 / t) := by
      have h1 : (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2)))
          = (1 / Z ^ 8) * (1 / ((u : ℂ) ^ 2 + Z ^ 2)) := by field_simp
      have h3 : ‖1 / ((u : ℂ) ^ 2 + Z ^ 2)‖ ≤ 4 / t := by
        rw [norm_div, norm_one, div_le_div_iff₀ (by positivity) ht]
        have := him u
        nlinarith
      have h4 : ‖(1 / Z ^ 8 : ℂ)‖ = 1 / ‖Z‖ ^ 8 := by
        rw [norm_div, norm_one, norm_pow]
      have h5 : |((1 / Z ^ 8) * (1 / ((u : ℂ) ^ 2 + Z ^ 2))).re|
          ≤ ‖(1 / Z ^ 8) * (1 / ((u : ℂ) ^ 2 + Z ^ 2))‖ := Complex.abs_re_le_norm _
      rw [h1]
      calc |((1 / Z ^ 8) * (1 / ((u : ℂ) ^ 2 + Z ^ 2))).re|
          ≤ ‖(1 / Z ^ 8) * (1 / ((u : ℂ) ^ 2 + Z ^ 2))‖ := h5
        _ = ‖(1 / Z ^ 8 : ℂ)‖ * ‖1 / ((u : ℂ) ^ 2 + Z ^ 2)‖ := norm_mul _ _
        _ ≤ (1 / ‖Z‖ ^ 8) * (4 / t) := by
            rw [h4]
            exact mul_le_mul (le_refl _) h3 (norm_nonneg _) (by positivity)
    have hgoal : ‖F u‖ = (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
        |(1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re| := by
      rw [hF, Real.norm_eq_abs, abs_mul, abs_of_nonneg hup]
    rw [hgoal, hG]
    show (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
        |(1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re|
      ≤ (1 / ‖Z‖ ^ 8) * (4 / t) * (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1))
    calc (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
          |(1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re|
        ≤ (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) * ((1 / ‖Z‖ ^ 8) * (4 / t)) :=
          mul_le_mul_of_nonneg_left hkey hup
      _ = (1 / ‖Z‖ ^ 8) * (4 / t) * (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) := by ring
  have hmono : ∫ u in Set.Ioi (0:ℝ), ‖F u‖ ≤ ∫ u in Set.Ioi (0:ℝ), G u :=
    MeasureTheory.integral_mono_ae hFi.norm hGi hle
  have hval : ∫ u in Set.Ioi (0:ℝ), G u = (1 / ‖Z‖ ^ 8) * (4 / t) * (1 / 264) := by
    rw [hG, MeasureTheory.integral_const_mul, moment_nine]
  have habs : |∫ u in Set.Ioi (0:ℝ), F u| ≤ ∫ u in Set.Ioi (0:ℝ), ‖F u‖ := by
    have h := MeasureTheory.abs_integral_le_integral_abs
      (μ := MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) (f := F)
    simpa only [Real.norm_eq_abs] using h
  have hstep : (1 / ‖Z‖ ^ 8) * (4 / t) * (1 / 264) ≤ (256 / t ^ 8) * (4 / t) * (1 / 264) := by
    have h1 : (1:ℝ) / ‖Z‖ ^ 8 ≤ 256 / t ^ 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : (0:ℝ) ≤ (4 / t) * (1 / 264) :=
      mul_nonneg (div_nonneg (by norm_num) ht.le) (by norm_num)
    calc (1 / ‖Z‖ ^ 8) * (4 / t) * (1 / 264) = (1 / ‖Z‖ ^ 8) * ((4 / t) * (1 / 264)) := by ring
      _ ≤ (256 / t ^ 8) * ((4 / t) * (1 / 264)) := mul_le_mul_of_nonneg_right h1 h2
      _ = (256 / t ^ 8) * (4 / t) * (1 / 264) := by ring
  rw [hF] at habs ⊢
  exact le_trans (le_trans habs (le_trans hmono (le_of_eq hval))) hstep

/-! ## Part 4: the real parts of the negative even powers of `Z` -/

private lemma zc_inv_sq_re (t : ℝ) (ht : 0 < t) :
    (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2).re
      = (1 / 16 - t ^ 2 / 4) / (t ^ 2 / 4 + 1 / 16) ^ 2 := by
  have hns : Complex.normSq ((1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2)
      = (t ^ 2 / 4 + 1 / 16) ^ 2 := by
    rw [Complex.normSq_apply, zc_sq_re t, zc_sq_im t]
    ring
  rw [one_div, Complex.inv_re, hns, zc_sq_re t]

private lemma zc_inv_sq_im (t : ℝ) (ht : 0 < t) :
    (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2).im
      = -(t / 4) / (t ^ 2 / 4 + 1 / 16) ^ 2 := by
  have hns : Complex.normSq ((1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2)
      = (t ^ 2 / 4 + 1 / 16) ^ 2 := by
    rw [Complex.normSq_apply, zc_sq_re t, zc_sq_im t]
    ring
  rw [one_div, Complex.inv_im, hns, zc_sq_im t]

private lemma zc_inv_four_re (t : ℝ) (ht : 0 < t) :
    (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 4).re
      = ((1 / 16 - t ^ 2 / 4) ^ 2 - t ^ 2 / 16) / (t ^ 2 / 4 + 1 / 16) ^ 4 := by
  have hz : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 := zc_ne_zero t
  have hp : (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 4)
      = (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) ^ 2 := by
    field_simp <;> ring
  rw [hp, pow_two, Complex.mul_re, zc_inv_sq_re t ht, zc_inv_sq_im t ht]
  field_simp <;> ring

private lemma zc_inv_four_im (t : ℝ) (ht : 0 < t) :
    (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 4).im
      = -(t / 2) * (1 / 16 - t ^ 2 / 4) / (t ^ 2 / 4 + 1 / 16) ^ 4 := by
  have hz : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 := zc_ne_zero t
  have hp : (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 4)
      = (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) ^ 2 := by
    field_simp <;> ring
  rw [hp, pow_two, Complex.mul_im, zc_inv_sq_re t ht, zc_inv_sq_im t ht]
  field_simp <;> ring

private lemma zc_inv_six_re (t : ℝ) (ht : 0 < t) :
    (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 6).re
      = ((1 / 16 - t ^ 2 / 4) ^ 3 - 3 * (1 / 16 - t ^ 2 / 4) * (t ^ 2 / 16)) /
        (t ^ 2 / 4 + 1 / 16) ^ 6 := by
  have hz : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 := zc_ne_zero t
  have hp : (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 6)
      = (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 4) *
        (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) := by
    field_simp <;> ring
  rw [hp, Complex.mul_re, zc_inv_four_re t ht, zc_inv_four_im t ht, zc_inv_sq_re t ht,
    zc_inv_sq_im t ht]
  field_simp <;> ring

private lemma zc_inv_eight_re (t : ℝ) (ht : 0 < t) :
    (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 8).re
      = ((1 / 16 - t ^ 2 / 4) ^ 4 - 6 * (1 / 16 - t ^ 2 / 4) ^ 2 * (t ^ 2 / 16)
          + (t ^ 2 / 16) ^ 2) / (t ^ 2 / 4 + 1 / 16) ^ 8 := by
  have hz : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 := zc_ne_zero t
  have hp : (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 8)
      = (1 / (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 4) ^ 2 := by
    field_simp <;> ring
  rw [hp, pow_two, Complex.mul_re, zc_inv_four_re t ht, zc_inv_four_im t ht]
  field_simp <;> ring

/-! ## Part 5: two-sided bounds for `log (1 + y)` -/

private lemma log_lower_bound {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  have hderiv : ∀ x : ℝ, -1 < x → HasDerivAt (fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2)
      (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      have hx1 : (0:ℝ) < 1 + x := by linarith
      have h := ((hasDerivAt_id x).const_add (1:ℝ)).log hx1.ne'
      simpa using h
    have h2 : HasDerivAt (fun x : ℝ => x) (1:ℝ) x := hasDerivAt_id x
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const 2
      convert h using 1
      ring
    have h4 := (h1.sub h2).add h3
    have hx1 : (0:ℝ) < 1 + x := by linarith
    refine h4.congr_deriv ?_
    field_simp <;> ring
  have hcont : ∀ x ∈ Set.Ici (0:ℝ),
      ContinuousWithinAt (fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2) (Set.Ici 0) x := by
    intro x hx
    have hx0 : (0:ℝ) ≤ x := hx
    exact ((hderiv x (by linarith)).continuousAt).continuousWithinAt
  have hmono : MonotoneOn (fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x ^ 2 / (1 + x))
      (convex_Ici 0) hcont ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0:ℝ) < x := hx
      exact (hderiv x (by linarith : -1 < x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0:ℝ) < x := hx
      have h1 : (0:ℝ) < 1 + x := by linarith
      positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [] at h
  have h0 : Real.log (1 + (0:ℝ)) - 0 + 0 ^ 2 / 2 = 0 := by norm_num
  rw [h0] at h
  linarith

private lemma log_upper_bound {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
  have hderiv : ∀ x : ℝ, -1 < x →
      HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)) (x ^ 3 / (1 + x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      have hx1 : (0:ℝ) < 1 + x := by linarith
      have h := ((hasDerivAt_id x).const_add (1:ℝ)).log hx1.ne'
      simpa using h
    have h2 : HasDerivAt (fun x : ℝ => x) (1:ℝ) x := hasDerivAt_id x
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const 2
      convert h using 1
      ring
    have h4 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).div_const 3
      convert h using 1
      ring
    have h5 := ((h2.sub h3).add h4).sub h1
    have hx1 : (0:ℝ) < 1 + x := by linarith
    refine h5.congr_deriv ?_
    field_simp <;> ring
  have hcont : ∀ x ∈ Set.Ici (0:ℝ),
      ContinuousWithinAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (Set.Ici 0) x := by
    intro x hx
    have hx0 : (0:ℝ) ≤ x := hx
    exact ((hderiv x (by linarith)).continuousAt).continuousWithinAt
  have hmono : MonotoneOn (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
      (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x ^ 3 / (1 + x))
      (convex_Ici 0) hcont ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0:ℝ) < x := hx
      exact (hderiv x (by linarith : -1 < x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0:ℝ) < x := hx
      have h1 : (0:ℝ) < 1 + x := by linarith
      positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [] at h
  have h0 : (0:ℝ) - 0 ^ 2 / 2 + 0 ^ 3 / 3 - Real.log (1 + (0:ℝ)) = 0 := by norm_num
  rw [h0] at h
  linarith

private lemma log_sandwich {S : ℝ} (hS : 0 < S) :
    -1 / (384 * S ^ 3) ≤
        (1 / 2) * Real.log (1 + 1 / (4 * S)) - (1 / (8 * S) - 1 / (64 * S ^ 2) + 1 / (384 * S ^ 3))
      ∧ (1 / 2) * Real.log (1 + 1 / (4 * S)) - (1 / (8 * S) - 1 / (64 * S ^ 2) + 1 / (384 * S ^ 3))
        ≤ 0 := by
  have hy : 0 ≤ 1 / (4 * S) := by positivity
  have hlo := log_lower_bound hy
  have hup := log_upper_bound hy
  constructor
  · have h1 : (1 / 2) * (1 / (4 * S) - (1 / (4 * S)) ^ 2 / 2)
        ≤ (1 / 2) * Real.log (1 + 1 / (4 * S)) :=
      mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 1/2)
    have h2 : (1 / 2) * (1 / (4 * S) - (1 / (4 * S)) ^ 2 / 2)
        = 1 / (8 * S) - 1 / (64 * S ^ 2) := by
      field_simp <;> ring
    rw [h2] at h1
    have hsub := sub_le_sub_right h1 (1 / (8 * S) - 1 / (64 * S ^ 2) + 1 / (384 * S ^ 3))
    have he : (1 / (8 * S) - 1 / (64 * S ^ 2)) - (1 / (8 * S) - 1 / (64 * S ^ 2) + 1 / (384 * S ^ 3))
        = -1 / (384 * S ^ 3) := by ring
    linarith
  · have h1 : (1 / 2) * Real.log (1 + 1 / (4 * S))
        ≤ (1 / 2) * ((1 / (4 * S)) - (1 / (4 * S)) ^ 2 / 2 + (1 / (4 * S)) ^ 3 / 3) :=
      mul_le_mul_of_nonneg_left hup (by norm_num : (0:ℝ) ≤ 1/2)
    have h2 : (1 / 2) * ((1 / (4 * S)) - (1 / (4 * S)) ^ 2 / 2 + (1 / (4 * S)) ^ 3 / 3)
        = 1 / (8 * S) - 1 / (64 * S ^ 2) + 1 / (384 * S ^ 3) := by
      field_simp <;> ring
    rw [h2] at h1
    have hsub := sub_le_sub_left h1 (1 / (8 * S) - 1 / (64 * S ^ 2) + 1 / (384 * S ^ 3))
    have he : (1 / (8 * S) - 1 / (64 * S ^ 2) + 1 / (384 * S ^ 3))
        - (1 / (8 * S) - 1 / (64 * S ^ 2) + 1 / (384 * S ^ 3)) = 0 := by ring
    linarith

/-! ## Part 6: the rational bound on the algebraic part -/

set_option maxHeartbeats 2000000 in
private lemma K_ident {S : ℝ} (hS : 0 < S) :
    (S / 8 - 1 / 64 + 1 / (384 * S) - 2 * S ^ 2 / (1 + 4 * S) + S / 24
      - (S ^ 2 / 12) * ((1 / 16 - S / 4) / (S / 4 + 1 / 16) ^ 2)
      + (S ^ 2 / 120) * (((1 / 16 - S / 4) ^ 2 - S / 16) / (S / 4 + 1 / 16) ^ 4)
      - (S ^ 2 / 252) * (((1 / 16 - S / 4) ^ 3 - 3 * (1 / 16 - S / 4) * (S / 16)) /
          (S / 4 + 1 / 16) ^ 6)
      + (S ^ 2 / 240) * (((1 / 16 - S / 4) ^ 4 - 6 * (1 / 16 - S / 4) ^ 2 * (S / 16)
          + (S / 16) ^ 2) / (S / 4 + 1 / 16) ^ 8))
      = -7 / 960 + (-10158080 * S ^ 8 - 29949952 * S ^ 7 - 20555988992 * S ^ 6
          + 12443906048 * S ^ 5 - 1199379968 * S ^ 4 + 10747136 * S ^ 3 + 43008 * S ^ 2
          + 3024 * S + 105) /
        (2642411520 * S ^ 9 + 5284823040 * S ^ 8 + 4624220160 * S ^ 7 + 2312110080 * S ^ 6
          + 722534400 * S ^ 5 + 144506880 * S ^ 4 + 18063360 * S ^ 3 + 1290240 * S ^ 2
          + 40320 * S) := by
  have h4 : (0:ℝ) < 1 + 4 * S := by linarith
  have hB : (0:ℝ) < S / 4 + 1 / 16 := by linarith
  field_simp
  ring

set_option maxHeartbeats 1000000 in
private lemma K_nonpos {S : ℝ} (hS : 196 ≤ S) :
    -10158080 * S ^ 8 - 29949952 * S ^ 7 - 20555988992 * S ^ 6
        + 12443906048 * S ^ 5 - 1199379968 * S ^ 4 + 10747136 * S ^ 3 + 43008 * S ^ 2
        + 3024 * S + 105 ≤ 0 := by
  have hu : (0:ℝ) ≤ S - 196 := by linarith
  have hQ : (-10158080 * S ^ 8 - 29949952 * S ^ 7 - 20555988992 * S ^ 6
        + 12443906048 * S ^ 5 - 1199379968 * S ^ 4 + 10747136 * S ^ 3 + 43008 * S ^ 2
        + 3024 * S + 105)
      = -(10158080 * (S - 196) ^ 8 + 15957819392 * (S - 196) ^ 7
          + 10988165758976 * (S - 196) ^ 6 + 4331518330474496 * (S - 196) ^ 5
          + 1069108643308656128 * (S - 196) ^ 4 + 169180982905241428736 * (S - 196) ^ 3
          + 16761270613378399632384 * (S - 196) ^ 2
          + 950482800278332032894000 * (S - 196)
          + 23618430063684189010474071) := by
    ring
  rw [hQ]
  have hpos : (0:ℝ) ≤ 10158080 * (S - 196) ^ 8 + 15957819392 * (S - 196) ^ 7
          + 10988165758976 * (S - 196) ^ 6 + 4331518330474496 * (S - 196) ^ 5
          + 1069108643308656128 * (S - 196) ^ 4 + 169180982905241428736 * (S - 196) ^ 3
          + 16761270613378399632384 * (S - 196) ^ 2
          + 950482800278332032894000 * (S - 196)
          + 23618430063684189010474071 := by positivity
  linarith

set_option maxHeartbeats 1000000 in
private lemma K_lower {S : ℝ} (hS : 196 ≤ S) :
    -(-10158080 * S ^ 8 - 29949952 * S ^ 7 - 20555988992 * S ^ 6
        + 12443906048 * S ^ 5 - 1199379968 * S ^ 4 + 10747136 * S ^ 3 + 43008 * S ^ 2
        + 3024 * S + 105)
      ≤ (1 / 400) * (2642411520 * S ^ 9 + 5284823040 * S ^ 8 + 4624220160 * S ^ 7
        + 2312110080 * S ^ 6 + 722534400 * S ^ 5 + 144506880 * S ^ 4 + 18063360 * S ^ 3
        + 1290240 * S ^ 2 + 40320 * S) := by
  have hu : (0:ℝ) ≤ S - 196 := by linarith
  have hR : (2642411520 * S ^ 9 + 5284823040 * S ^ 8 + 4624220160 * S ^ 7
        + 2312110080 * S ^ 6 + 722534400 * S ^ 5 + 144506880 * S ^ 4 + 18063360 * S ^ 3
        + 1290240 * S ^ 2 + 40320 * S)
      + 400 * (-10158080 * S ^ 8 - 29949952 * S ^ 7 - 20555988992 * S ^ 6
        + 12443906048 * S ^ 5 - 1199379968 * S ^ 4 + 10747136 * S ^ 3 + 43008 * S ^ 2
        + 3024 * S + 105)
      = (2642411520 * (S - 196) ^ 9 + 4662435512320 * (S - 196) ^ 8
          + 3656299813273600 * (S - 196) ^ 7 + 1672570833770905600 * (S - 196) ^ 6
          + 491854385106819481600 * (S - 196) ^ 5 + 96425085292012089548800 * (S - 196) ^ 4
          + 12602098112258685636505600 * (S - 196) ^ 3
          + 1058762730817228423507046400 * (S - 196) ^ 2
          + 51886886880072244704992400000 * (S - 196)
          + 1130103843622570144282810371600) := by
    ring
  have hpos : (0:ℝ) ≤ 2642411520 * (S - 196) ^ 9 + 4662435512320 * (S - 196) ^ 8
          + 3656299813273600 * (S - 196) ^ 7 + 1672570833770905600 * (S - 196) ^ 6
          + 491854385106819481600 * (S - 196) ^ 5 + 96425085292012089548800 * (S - 196) ^ 4
          + 12602098112258685636505600 * (S - 196) ^ 3
          + 1058762730817228423507046400 * (S - 196) ^ 2
          + 51886886880072244704992400000 * (S - 196)
          + 1130103843622570144282810371600 := by positivity
  linarith

set_option maxHeartbeats 1200000 in
/-- The algebraic part is bounded by `7/960 + 1/400`. -/
private lemma K_abs_bound {S : ℝ} (hS : 196 ≤ S) :
    |S / 8 - 1 / 64 + 1 / (384 * S) - 2 * S ^ 2 / (1 + 4 * S) + S / 24
      - (S ^ 2 / 12) * ((1 / 16 - S / 4) / (S / 4 + 1 / 16) ^ 2)
      + (S ^ 2 / 120) * (((1 / 16 - S / 4) ^ 2 - S / 16) / (S / 4 + 1 / 16) ^ 4)
      - (S ^ 2 / 252) * (((1 / 16 - S / 4) ^ 3 - 3 * (1 / 16 - S / 4) * (S / 16)) /
          (S / 4 + 1 / 16) ^ 6)
      + (S ^ 2 / 240) * (((1 / 16 - S / 4) ^ 4 - 6 * (1 / 16 - S / 4) ^ 2 * (S / 16)
          + (S / 16) ^ 2) / (S / 4 + 1 / 16) ^ 8)| ≤ 7 / 960 + 1 / 400 := by
  have hS0 : (0:ℝ) < S := by linarith
  have hD : (0:ℝ) < 2642411520 * S ^ 9 + 5284823040 * S ^ 8 + 4624220160 * S ^ 7
        + 2312110080 * S ^ 6 + 722534400 * S ^ 5 + 144506880 * S ^ 4 + 18063360 * S ^ 3
        + 1290240 * S ^ 2 + 40320 * S := by positivity
  rw [K_ident hS0]
  have h1 := K_nonpos hS
  have h2 := K_lower hS
  have h3 : (-10158080 * S ^ 8 - 29949952 * S ^ 7 - 20555988992 * S ^ 6
        + 12443906048 * S ^ 5 - 1199379968 * S ^ 4 + 10747136 * S ^ 3 + 43008 * S ^ 2
        + 3024 * S + 105) /
        (2642411520 * S ^ 9 + 5284823040 * S ^ 8 + 4624220160 * S ^ 7
        + 2312110080 * S ^ 6 + 722534400 * S ^ 5 + 144506880 * S ^ 4 + 18063360 * S ^ 3
        + 1290240 * S ^ 2 + 40320 * S) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hD.le
  have h4 : -(1 / 400) ≤ (-10158080 * S ^ 8 - 29949952 * S ^ 7 - 20555988992 * S ^ 6
        + 12443906048 * S ^ 5 - 1199379968 * S ^ 4 + 10747136 * S ^ 3 + 43008 * S ^ 2
        + 3024 * S + 105) /
        (2642411520 * S ^ 9 + 5284823040 * S ^ 8 + 4624220160 * S ^ 7
        + 2312110080 * S ^ 6 + 722534400 * S ^ 5 + 144506880 * S ^ 4 + 18063360 * S ^ 3
        + 1290240 * S ^ 2 + 40320 * S) := by
    rw [le_div_iff₀ hD]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ## Part 7: assembly -/

set_option maxHeartbeats 800000 in
/-- `‖Z‖ = (t/2) * sqrt (1 + 1/(4 t^2))`. -/
private lemma zc_norm_log (t : ℝ) (ht : 0 < t) :
    ‖1 / 4 + ((t / 2 : ℝ) : ℂ) * I‖ = (t / 2) * Real.sqrt (1 + 1 / (4 * t ^ 2)) := by
  have h1 : (0:ℝ) < t ^ 2 / 4 + 1 / 16 := by positivity
  have h2 : (0:ℝ) < t / 2 := by linarith
  rw [zc_norm t,
    show t ^ 2 + 1 / 4 = 4 * (t ^ 2 / 4 + 1 / 16) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show Real.sqrt (4:ℝ) = 2 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h3 : Real.sqrt (t ^ 2 / 4 + 1 / 16) = (t / 2) * Real.sqrt (1 + 1 / (4 * t ^ 2)) := by
    rw [show t ^ 2 / 4 + 1 / 16 = (t / 2) ^ 2 * (1 + 1 / (4 * t ^ 2)) by
        field_simp
        ring,
      Real.sqrt_mul (by positivity : (0:ℝ) ≤ (t / 2) ^ 2),
      Real.sqrt_sq (le_of_lt h2)]
  rw [h3]
  ring

set_option maxHeartbeats 4000000 in
/-- LEAF: Helfgott book Part I, page 73, Stirling 3.41 differentiated, for digamma at 1/4 + it/2:
the real part is log of t/2 minus 1 over 24 t squared up to 0.01 over t to the 4, t at least 14.
Class MEDIUM: an explicit consequence of the Binet formula `Prep1122BinetSplit.binet_formula`.
mpmath: remainder times t to the 4 is -0.007311 at t = 14, -0.007301 at t = 20. -/
theorem digamma_line {t : ℝ} (ht : 14 ≤ t) :
    |(logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (t / 2) +
      1 / (24 * t ^ 2)| ≤ 0.01 / t ^ 4 := by
  have ht0 : 0 < t := by linarith
  set Z : ℂ := 1 / 4 + ((t / 2 : ℝ) : ℂ) * I with hZ
  have hZne : Z ≠ 0 := by rw [hZ]; exact zc_ne_zero t
  have hZr : Z.re ≠ 0 := by
    rw [hZ]
    have h := zc_re t
    rw [h]
    norm_num
  have h16 : ∀ u : ℝ, (1:ℝ) / 16 ≤ ‖(u : ℂ) ^ 2 + Z ^ 2‖ := by
    intro u; rw [hZ]; exact zc_quad_norm_ge u t
  have him : ∀ u : ℝ, t / 4 ≤ ‖(u : ℂ) ^ 2 + Z ^ 2‖ := by
    intro u
    have hsq : ((u : ℂ) ^ 2).im = 0 := by simp [pow_two, Complex.mul_im]
    have h1 : ((u : ℂ) ^ 2 + Z ^ 2).im = t / 4 := by
      rw [hZ, Complex.add_im, zc_sq_im, hsq, zero_add]
    have h2 := Complex.abs_im_le_norm ((u : ℂ) ^ 2 + Z ^ 2)
    rw [h1, abs_of_pos (by linarith : (0:ℝ) < t / 4)] at h2
    linarith
  set R : ℝ := ∫ u in Set.Ioi (0:ℝ), (u ^ 9 / (Real.exp (2 * Real.pi * u) - 1)) *
    (1 / (Z ^ 8 * ((u : ℂ) ^ 2 + Z ^ 2))).re with hR
  have hZnorm : t ^ 8 / 256 ≤ ‖Z‖ ^ 8 := by
    have hns : ‖Z‖ ^ 2 = t ^ 2 / 4 + 1 / 16 := by
      rw [hZ, zc_norm t]
      have h2 : (0:ℝ) < t ^ 2 + 1 / 4 := by positivity
      rw [show (Real.sqrt (t ^ 2 + 1 / 4) / 2) ^ 2 = (t ^ 2 + 1 / 4) / 4 by
        rw [div_pow, Real.sq_sqrt (le_of_lt h2)]
        norm_num]
      ring
    calc t ^ 8 / 256 ≤ (t ^ 2 / 4 + 1 / 16) ^ 4 := by
          rw [div_le_iff₀ (by norm_num : (0:ℝ) < 256)]
          nlinarith [ht, sq_nonneg t, pow_pos ht0 2, pow_pos ht0 4,
            sq_nonneg (t ^ 2 / 4 + 1 / 16)]
      _ = (‖Z‖ ^ 2) ^ 4 := by rw [hns]
      _ = ‖Z‖ ^ 8 := by ring
  have hRbound : |R| ≤ (256 / t ^ 8) * (4 / t) * (1 / 264) := by
    rw [hR]
    exact binet_tail_bound Z hZne hZr t ht0 h16 hZnorm him
  have hbinet := binet_pointwise t ht0
  rw [← hZ] at hbinet
  have hJre := J_re t
  rw [← hZ] at hJre
  have hJexp := binet_integral_expansion Z hZne hZr h16
  have hJtot : (∫ u in Set.Ioi (0:ℝ), ((u : ℂ) / (((u : ℂ) ^ 2 + Z ^ 2) *
      ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re
      = (1 / 24) * (1 / Z ^ 2).re - (1 / 240) * (1 / Z ^ 4).re
        + (1 / 504) * (1 / Z ^ 6).re - (1 / 480) * (1 / Z ^ 8).re + R := by
    rw [hJre, hJexp]
  have hinv : (1 / Z).re = 4 / (1 + 4 * t ^ 2) := by
    rw [hZ]; exact zc_inv_re t
  have hlogn : Real.log ‖Z‖ = Real.log (t / 2) + (1 / 2) * Real.log (1 + 1 / (4 * t ^ 2)) := by
    have h := zc_norm_log t ht0
    rw [← hZ] at h
    rw [h]
    have h1 : (0:ℝ) < t / 2 := by linarith
    have h2 : (0:ℝ) < 1 + 1 / (4 * t ^ 2) := by positivity
    rw [Real.log_mul (ne_of_gt h1) (ne_of_gt (Real.sqrt_pos.mpr h2)), Real.log_sqrt (le_of_lt h2)]
    ring
  set Bt : ℝ := (1 / 2) * Real.log (1 + 1 / (4 * t ^ 2)) - 2 / (1 + 4 * t ^ 2)
    + 1 / (24 * t ^ 2) - (1 / 12) * (1 / Z ^ 2).re + (1 / 120) * (1 / Z ^ 4).re
    - (1 / 252) * (1 / Z ^ 6).re + (1 / 240) * (1 / Z ^ 8).re with hBt
  have hAeq : (logDeriv Complex.Gamma Z).re - Real.log (t / 2) + 1 / (24 * t ^ 2)
      = Bt - 2 * R := by
    have h2 := hbinet
    rw [hJtot, hlogn, hinv] at h2
    rw [hBt]
    linear_combination 2 * h2
  have hc2 := zc_inv_sq_re t ht0
  have hc4 := zc_inv_four_re t ht0
  have hc6 := zc_inv_six_re t ht0
  have hc8 := zc_inv_eight_re t ht0
  set Kb : ℝ := t ^ 2 / 8 - 1 / 64 + 1 / (384 * t ^ 2) - 2 * (t ^ 2) ^ 2 / (1 + 4 * t ^ 2)
      + t ^ 2 / 24
      - ((t ^ 2) ^ 2 / 12) * ((1 / 16 - t ^ 2 / 4) / (t ^ 2 / 4 + 1 / 16) ^ 2)
      + ((t ^ 2) ^ 2 / 120) * (((1 / 16 - t ^ 2 / 4) ^ 2 - t ^ 2 / 16) /
          (t ^ 2 / 4 + 1 / 16) ^ 4)
      - ((t ^ 2) ^ 2 / 252) * (((1 / 16 - t ^ 2 / 4) ^ 3
          - 3 * (1 / 16 - t ^ 2 / 4) * (t ^ 2 / 16)) / (t ^ 2 / 4 + 1 / 16) ^ 6)
      + ((t ^ 2) ^ 2 / 240) * (((1 / 16 - t ^ 2 / 4) ^ 4
          - 6 * (1 / 16 - t ^ 2 / 4) ^ 2 * (t ^ 2 / 16) + (t ^ 2 / 16) ^ 2) /
          (t ^ 2 / 4 + 1 / 16) ^ 8) with hKb
  set Lc : ℝ := (t ^ 2) ^ 2 * ((1 / 2) * Real.log (1 + 1 / (4 * t ^ 2))
      - (1 / (8 * t ^ 2) - 1 / (64 * (t ^ 2) ^ 2) + 1 / (384 * (t ^ 2) ^ 3))) with hLc
  have hKeyp : Bt * (t ^ 2) ^ 2 = Kb + Lc := by
    rw [hBt, hKb, hLc, hc2, hc4, hc6, hc8]
    field_simp
    ring
  have hKb_bound : |Kb| ≤ 7 / 960 + 1 / 400 := by
    rw [hKb]
    exact K_abs_bound (S := t ^ 2) (by nlinarith [ht])
  have hL := log_sandwich (S := t ^ 2) (by positivity : (0:ℝ) < t ^ 2)
  have hLc_abs : |Lc| ≤ 1 / (384 * t ^ 2) := by
    rw [hLc, abs_le]
    constructor
    · have e2 : (t ^ 2) ^ 2 * (-1 / (384 * (t ^ 2) ^ 3)) = -(1 / (384 * t ^ 2)) := by
        field_simp <;> ring
      rw [← e2]
      exact mul_le_mul_of_nonneg_left hL.1 (by positivity)
    · have h0 := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ (t ^ 2) ^ 2) hL.2
      have h1 : (0:ℝ) < 1 / (384 * t ^ 2) := by positivity
      linarith
  have hfin : (7 / 960 : ℝ) + 1 / 400 + 1 / (384 * 196) + 2048 / (264 * 14 ^ 5) < 0.01 := by
    norm_num
  have hstep1 : 1 / (384 * t ^ 2) ≤ 1 / (384 * 196) := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 384 * 196)
    nlinarith [ht]
  have hstep2 : |2 * (R * t ^ 4)| ≤ 2048 / (264 * 14 ^ 5) := by
    have e2 : 2 * (R * t ^ 4) = 2 * t ^ 4 * R := by ring
    rw [e2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * t ^ 4)]
    have h2 : 2 * t ^ 4 * |R| ≤ 2 * t ^ 4 * ((256 / t ^ 8) * (4 / t) * (1 / 264)) :=
      mul_le_mul_of_nonneg_left hRbound (by positivity)
    have h1 : 2 * t ^ 4 * ((256 / t ^ 8) * (4 / t) * (1 / 264)) = 2048 / (264 * t ^ 5) := by
      field_simp
      ring
    rw [h1] at h2
    refine le_trans h2 ?_
    have h3 : (14:ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 14) ht 5
    have h4 : (0:ℝ) < 264 * 14 ^ 5 := by norm_num
    have h5 : 264 * (14:ℝ) ^ 5 ≤ 264 * t ^ 5 := by nlinarith
    have h6 : 1 / (264 * t ^ 5) ≤ 1 / (264 * 14 ^ 5) := one_div_le_one_div_of_le h4 h5
    calc 2048 / (264 * t ^ 5) = 2048 * (1 / (264 * t ^ 5)) := by ring
      _ ≤ 2048 * (1 / (264 * 14 ^ 5)) := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ = 2048 / (264 * 14 ^ 5) := by ring
  have hmain : |(Bt - 2 * R) * t ^ 4| ≤ 7 / 960 + 1 / 400 + 1 / (384 * 196)
      + 2048 / (264 * 14 ^ 5) := by
    have e : (Bt - 2 * R) * t ^ 4 = Bt * (t ^ 2) ^ 2 - 2 * (R * t ^ 4) := by ring
    rw [e, hKeyp]
    have htri : |Kb + Lc - 2 * (R * t ^ 4)| ≤ |Kb| + |Lc| + |2 * (R * t ^ 4)| := by
      have h1 : |Kb + Lc - 2 * (R * t ^ 4)| ≤ |Kb + Lc| + |-(2 * (R * t ^ 4))| :=
        abs_add_le (Kb + Lc) (-(2 * (R * t ^ 4)))
      have h2 : |Kb + Lc| ≤ |Kb| + |Lc| := abs_add_le Kb Lc
      have h3 : |-(2 * (R * t ^ 4))| = |2 * (R * t ^ 4)| := abs_neg _
      linarith
    linarith
  rw [le_div_iff₀ (by positivity : (0:ℝ) < t ^ 4)]
  have habs : |(logDeriv Complex.Gamma Z).re - Real.log (t / 2) + 1 / (24 * t ^ 2)| * t ^ 4
      = |((logDeriv Complex.Gamma Z).re - Real.log (t / 2) + 1 / (24 * t ^ 2)) * t ^ 4| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < t ^ 4)]
  rw [habs, hAeq]
  linarith

/-- Twin of `BookZeroS1127b.theta_stirling`, PROVED from `theta_limit` and `digamma_line`. -/
theorem theta_stirling_of {T : ℝ} (hT : 14 ≤ T) :
    |rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) - 1 / (48 * T)| ≤
      0.002 / T ^ 3 := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun t => rsTheta t -
    (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t)) with hg
  set g' : ℝ → ℝ := fun t =>
    ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 - Real.log Real.pi / 2) -
      (Real.log (t / (2 * Real.pi)) / 2 - 1 / (48 * t ^ 2)) with hg'
  have hgd : ∀ t, 0 < t → HasDerivAt g (g' t) t := fun t ht =>
    (theta_hasDerivAt t).sub (theta0_hasDerivAt ht)
  have hgb : ∀ t, 14 ≤ t → |g' t| ≤ 0.005 / t ^ 4 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hd := digamma_line ht
    have hlog : Real.log (t / (2 * Real.pi)) + Real.log Real.pi = Real.log (t / 2) := by
      rw [← Real.log_mul (by positivity) hpi.ne']
      congr 1; field_simp
    have e : g' t = ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re -
        Real.log (t / 2) + 1 / (24 * t ^ 2)) / 2 := by
      rw [hg']; simp only
      rw [← hlog]; field_simp; ring
    rw [e, abs_div, abs_two]
    have : 0.01 / t ^ 4 / 2 = 0.005 / t ^ 4 := by ring
    linarith [div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2)]
  have hglim : Tendsto g atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => 1 / (48 * t)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1 / 48 : ℝ))).mul tendsto_inv_atTop_zero
      simp only [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun t => ?_)
      field_simp
    have := theta_limit.sub h2
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [hg]; ring
  have hc3 : Tendsto (fun t : ℝ => 0.002 / t ^ 3) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (0.002 : ℝ))).mul
      ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).inv_tendsto_atTop)
    simp only [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [div_eq_mul_inv, Pi.inv_apply]
  have hD : interior (Set.Ici (14 : ℝ)) = Set.Ioi 14 := interior_Ici
  -- the upper function is monotone
  have hmono : MonotoneOn (fun t => g t - 0.002 / t ^ 3) (Set.Ici 14) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => g' t - (-(3 * 0.002) / t ^ 4))
      (convex_Ici 14) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by have := Set.mem_Ici.mp ht; linarith
      exact ((hgd t ht0).sub (cube_hasDerivAt ht0 0.002)).continuousAt.continuousWithinAt
    · intro t ht
      rw [hD] at ht
      have ht0 : 0 < t := by have := Set.mem_Ioi.mp ht; linarith
      exact ((hgd t ht0).sub (cube_hasDerivAt ht0 0.002)).hasDerivWithinAt
    · intro t ht
      rw [hD] at ht
      have ht14 : 14 ≤ t := (Set.mem_Ioi.mp ht).le
      have := (abs_le.mp (hgb t ht14)).1
      have e : -(3 * 0.002) / t ^ 4 = -(0.006 / t ^ 4) := by ring
      have e2 : -(0.005 / t ^ 4) ≥ -(0.006 / t ^ 4) := by
        have : 0 < t ^ 4 := by positivity
        have : 0.005 / t ^ 4 ≤ 0.006 / t ^ 4 := div_le_div_of_nonneg_right (by norm_num) this.le
        linarith
      rw [e]; linarith
  have hanti : AntitoneOn (fun t => g t + 0.002 / t ^ 3) (Set.Ici 14) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => g' t + (-(3 * 0.002) / t ^ 4))
      (convex_Ici 14) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by have := Set.mem_Ici.mp ht; linarith
      exact ((hgd t ht0).add (cube_hasDerivAt ht0 0.002)).continuousAt.continuousWithinAt
    · intro t ht
      rw [hD] at ht
      have ht0 : 0 < t := by have := Set.mem_Ioi.mp ht; linarith
      exact ((hgd t ht0).add (cube_hasDerivAt ht0 0.002)).hasDerivWithinAt
    · intro t ht
      rw [hD] at ht
      have ht14 : 14 ≤ t := (Set.mem_Ioi.mp ht).le
      have := (abs_le.mp (hgb t ht14)).2
      have e : -(3 * 0.002) / t ^ 4 = -(0.006 / t ^ 4) := by ring
      have e2 : 0.005 / t ^ 4 ≤ 0.006 / t ^ 4 := by
        have : 0 < t ^ 4 := by positivity
        exact div_le_div_of_nonneg_right (by norm_num) this.le
      rw [e]; linarith
  have hup : g T - 0.002 / T ^ 3 ≤ 0 := by
    have hl : Tendsto (fun t => g t - 0.002 / t ^ 3) atTop (𝓝 0) := by
      simpa using hglim.sub hc3
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop T] with X hX
    exact hmono (Set.mem_Ici.mpr hT) (Set.mem_Ici.mpr (hT.trans hX)) hX
  have hlo : 0 ≤ g T + 0.002 / T ^ 3 := by
    have hl : Tendsto (fun t => g t + 0.002 / t ^ 3) atTop (𝓝 0) := by
      simpa using hglim.add hc3
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop T] with X hX
    exact hanti (Set.mem_Ici.mpr hT) (Set.mem_Ici.mpr (hT.trans hX)) hX
  have e : rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) -
      1 / (48 * T) = g T := by simp only [hg]; ring
  rw [e, abs_le]
  constructor <;> linarith

/-- LEAF: Helfgott book Part I, page 73, the Stirling step of display 3.62, Stirling 3.41 applied
to log Gamma of iT/2 + 1/4: theta of T = T/2 log of T over 2 pi - T/2 - pi/8 + 1 over 48 T, up to
0.002 over T cubed, for T at least 14. Class HARD: Stirling with explicit remainder for complex
log Gamma. QUESTION book-362: the page prints 5 over 24 T for the doubled term, that is 5/48 in
display 3.62; the classical value, used here, is 1 over 24 T, that is 1/48. mpmath: the remainder
times T cubed is 0.0012172 at T = 14 and 0.0012153 at T = 100. -/
theorem theta_stirling {T : ℝ} (hT : 14 ≤ T) :
    |rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) - 1 / (48 * T)| ≤
      0.002 / T ^ 3 :=
  theta_stirling_of hT

/-- Twin of `BookZeroS1127.book_362_weak`, PROVED from `backlund_362` and `theta_stirling`. -/
theorem book_362_weak_of (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T| ≤
      5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hT0 : 0 < T := by linarith
  have hb := backlund_362 χ hT hord
  have hs := theta_stirling hT
  have hmain : bookMain 1 T = (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2) / Real.pi := by
    unfold bookMain
    rw [Nat.cast_one, one_mul,
      show T / (2 * Real.pi * Real.exp 1) = T / (2 * Real.pi) / Real.exp 1 by rw [div_div],
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    field_simp
  set D := rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) -
    1 / (48 * T) with hD
  have hval : bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T =
      (D + 1 / (48 * T)) / Real.pi := by
    rw [hb, hmain, hD]
    field_simp
    ring
  rw [hval, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
  have h1 : (5 / (48 * Real.pi * T) + 0.068 / T ^ 3) * Real.pi =
      5 / (48 * T) + 0.068 * Real.pi / T ^ 3 := by
    field_simp
  rw [h1]
  have hT3 : 0 < T ^ 3 := by positivity
  have h2 : 0.002 / T ^ 3 ≤ 0.068 * Real.pi / T ^ 3 :=
    div_le_div_of_nonneg_right (by nlinarith) hT3.le
  have h3 : 1 / (48 * T) ≤ 5 / (48 * T) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h4 : 0 ≤ 1 / (48 * T) := by positivity
  calc |D + 1 / (48 * T)| ≤ |D| + |1 / (48 * T)| := abs_add_le _ _
    _ = |D| + 1 / (48 * T) := by rw [abs_of_nonneg h4]
    _ ≤ 5 / (48 * T) + 0.068 * Real.pi / T ^ 3 := by linarith

end LeanLab.HelfgottMajor.BookZeroS1127b
