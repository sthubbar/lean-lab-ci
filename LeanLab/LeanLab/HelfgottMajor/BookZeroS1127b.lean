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

PROGRESS ON `backlund_362`, burst S1-04 second pass, this chat: the argument principle on a
rectangle in the residue form `rect_logDeriv_eq_sum_mult` (proved in
`HelfgottMajor/SPLIT_strip_count_at_one_le_explicit.lean`, its two LEAFs unused) is transplanted
here as private lemmas, together with `analytic_xi`/`xi_eq_completed` for
`xi = s(s-1) Lambda(s)/2`, and the logarithmic derivative of the completed gamma factor
(`logDeriv_GammaR`). Two further imports, each with a sorry-free Mathlib-only closure:
`LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles` and `LeanLab.PNTPort.ZetaZeros.LogDerivZero`.
`backlund_362` itself is untouched and still open.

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

/-- LEAF: Helfgott book Part I, page 73, the argument principle step of display 3.62: off
ordinates, N of T = theta of T over pi + 1 + S of T, exact. Class HARD: argument principle on a
rectangle, the functional equation of zeta, and the reflection symmetry that turns the book's
contour C into the one sided path of `zetaS`. The count is the one sided `bookCount` for chi
modulo 1, whose L function is zeta; zeta has no zero of the strip at height 0, so the half weight
there plays no role. Checked with mpmath at T = 20: S of T = -0.3778 both ways. -/
theorem backlund_362 (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    bookCount χ T = rsTheta T / Real.pi + 1 + zetaS T := by
  sorry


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
