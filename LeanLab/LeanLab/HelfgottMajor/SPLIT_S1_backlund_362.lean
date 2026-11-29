import LeanLab.HelfgottMajor.BookZeroS1127b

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
  sorry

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
