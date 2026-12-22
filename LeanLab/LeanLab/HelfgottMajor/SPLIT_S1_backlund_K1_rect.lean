import LeanLab.HelfgottMajor.SPLIT_S1_backlund_K1
import LeanLab.PNTPort.StrongPNT.ZetaBounds
import LeanLab.PNTPort.ZetaZeros.Sym

/-!
# Split of `SplitS1BacklundK1.backlund_K1_rect`, the argument principle for xi on a rectangle

burst-20261129, session S1, unit S1-04, step backlund362-K1rect-p4.

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, display 3.62, as
cited by the parent file `SPLIT_S1_backlund_K1`; the classical proof is the argument principle,
Ahlfors, Complex analysis, chapter 5, section 3.2, and Titchmarsh, The theory of the Riemann zeta
function, section 9.3. WAITING COPY: neither classical source has a copy in papers/, the steps
below are the textbook proof read from memory of those sections.

xi of s = s times s - 1 over 2 times pi to the -s/2 times Gamma of s/2 times zeta of s, written
inline through the local notation `ξ`, which is not a definition. The integral around the
rectangle R with vertices -1, 2, 2 + iT, -1 + iT, counterclockwise, is written edge by edge as in
the parent statement, through the local notation `rectInt[g, T]`.

Note on the Lean xi: with Mathlib's junk values Gamma 0 = 0 and zeta 1 finite, the inline xi
vanishes at s = 0 and s = 1, both on the bottom edge of R; the true xi is entire and equals the
inline one off those two points. The factorization LEAF therefore asks equality only off 0 and 1,
which changes no edge integral.

Route, Ahlfors chapter 5 section 3.2:
1. `xi_rect_factor`, LEAF MEDIUM: the zeros of xi near R are the zeta zeros of the strip with
   height strictly between 0 and T, finitely many, and xi is the product of the s - rho to their
   orders times a holomorphic zero free h on an open set U containing R.
2. `xi_rect_logDeriv_split`, PROVED from `xi_logDeriv_factor`, PROVED, logDeriv of the product
   is the sum of m over s - rho plus logDeriv h, and `rect_integral_split`, PROVED by
   `edge_split`, that identity integrated edge by edge.
3. `rect_cauchy_logDeriv`, PROVED: Cauchy, the integral of logDeriv h around R is 0, from
   Mathlib `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`.
4. `rect_inv_sub`, PROVED: the integral of 1 over s - rho around R is 2 pi i for rho inside, edge
   by edge with the principal logarithm, the left edge with the branch log of rho - s.
5. `rect_count`, PROVED from `zeta_ne_zero_of_real`, LEAF MEDIUM, zeta has no zero on the real
   segment 0 to 1: the sum of the orders over the zeros inside R is bookCount, there being no
   zero at height 0 and none at height T.
`backlund_K1_rect_of` is PROVED from them, the parent statement character for character, and
checked against the parent by type_of% rfl.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitS1BacklundK1Rect
open LeanLab.HelfgottMajor.ZeroCount1623
open Complex

/-- The integral of g counterclockwise around the rectangle with vertices -1, 2, 2 + iT,
-1 + iT, edge by edge as in the parent statement. A notation, not a definition. -/
local notation "rectInt[" g ", " T "]" =>
  ((∫ σ in (-1 : ℝ)..2, g (σ : ℂ)) + (∫ t in (0 : ℝ)..T, g (2 + (t : ℂ) * I) * I) -
    (∫ σ in (-1 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * I)) - ∫ t in (0 : ℝ)..T, g (-1 + (t : ℂ) * I) * I)

/-- The inline xi of the parent statement. A notation, not a definition. -/
local notation "ξ" => (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)

/-- LEAF: Helfgott book Part I, page 73, display 3.62, the argument principle step, Ahlfors
chapter 5 section 3.2 and Titchmarsh section 9.3: the factorization of xi near the rectangle R.
The zeros of the entire xi on an open U containing R are the zeta zeros of the strip with
0 < Im rho < T, a finite set; xi is the product of s - rho to the order of zeta at rho times h,
h holomorphic and zero free on U, asked off s = 0 and s = 1 where the inline xi has junk values.
Class MEDIUM: zeros in a compact set are finite, xi is zero free off the strip and at height T. -/
theorem xi_rect_factor {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) ∧
      ∃ U : Set ℂ, IsOpen U ∧
        (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) ∧
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ s ∈ U, h s ≠ 0) ∧
          ∀ s ∈ U, s ≠ 0 → s ≠ 1 →
            ξ s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) * h s := by
  sorry

/-- Helfgott book Part I, page 73, display 3.62, the argument principle step, Ahlfors chapter 5
section 3.2: from xi = product of s - rho to the m of rho times h near s, logDeriv xi at s is the
sum of m of rho over s - rho plus logDeriv h at s, for s in U off 0, 1 and the zeros. PROVED. -/
lemma xi_logDeriv_factor (Z : Finset ℂ) (m : ℂ → ℕ) (U : Set ℂ) (hU : IsOpen U) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h U) (hh0 : ∀ s ∈ U, h s ≠ 0)
    (hfac : ∀ s ∈ U, s ≠ 0 → s ≠ 1 → ξ s = (∏ ρ ∈ Z, (s - ρ) ^ m ρ) * h s)
    (s : ℂ) (hs : s ∈ U) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsZ : s ∉ Z) :
    logDeriv ξ s = ∑ ρ ∈ Z, (m ρ : ℂ) * (1 / (s - ρ)) + logDeriv h s := by
  have hev : ξ =ᶠ[nhds s] ((∏ ρ ∈ Z, fun z : ℂ => (z - ρ) ^ m ρ) * h) := by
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
lemma edge_split (γ : ℝ → ℂ) (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b) (c : ℂ)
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
theorem rect_integral_split {T : ℝ} (hT : 14 ≤ T) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, -1 < ρ.re ∧ ρ.re < 2 ∧ 0 < ρ.im ∧ ρ.im < T)
    (U : Set ℂ) (hU : IsOpen U)
    (hRU : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h U) (hh0 : ∀ s ∈ U, h s ≠ 0)
    (hpt : ∀ s ∈ U, s ≠ 0 → s ≠ 1 → s ∉ Z →
      logDeriv ξ s = ∑ ρ ∈ Z, (m ρ : ℂ) * (1 / (s - ρ)) + logDeriv h s) :
    rectInt[logDeriv ξ, T] =
      ∑ ρ ∈ Z, (m ρ : ℂ) * rectInt[(fun s : ℂ => 1 / (s - ρ)), T] + rectInt[logDeriv h, T] := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have eb := edge_split (fun σ : ℝ => (σ : ℂ)) continuous_ofReal (by norm_num : (-1 : ℝ) ≤ 2) 1
    Z m U hU h hh hh0 (logDeriv ξ)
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
    Z m U hU h hh hh0 (logDeriv ξ)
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
    Z m U hU h hh hh0 (logDeriv ξ)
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
    Z m U hU h hh hh0 (logDeriv ξ)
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
theorem xi_rect_logDeriv_split {T : ℝ} (hT : 14 ≤ T) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, -1 < ρ.re ∧ ρ.re < 2 ∧ 0 < ρ.im ∧ ρ.im < T)
    (U : Set ℂ) (hU : IsOpen U)
    (hRU : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h U) (hh0 : ∀ s ∈ U, h s ≠ 0)
    (hfac : ∀ s ∈ U, s ≠ 0 → s ≠ 1 → ξ s = (∏ ρ ∈ Z, (s - ρ) ^ m ρ) * h s) :
    rectInt[logDeriv ξ, T] =
      ∑ ρ ∈ Z, (m ρ : ℂ) * rectInt[(fun s : ℂ => 1 / (s - ρ)), T] + rectInt[logDeriv h, T] :=
  rect_integral_split hT Z m hZ U hU hRU h hh hh0
    (xi_logDeriv_factor Z m U hU h hh hh0 hfac)

/-- Helfgott book Part I, page 73, display 3.62, the argument principle step, Ahlfors
chapter 5 section 3.2: Cauchy's theorem for the rectangle R, the integral of logDeriv h around R
vanishes when h is holomorphic and zero free on an open set containing R, since h'/h is then
holomorphic there. PROVED, by Mathlib `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
applied to deriv h / h, after rewriting the edges. -/
theorem rect_cauchy_logDeriv (T : ℝ) (hT : 0 ≤ T) (U : Set ℂ) (hU : IsOpen U)
    (hRU : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h U) (hh0 : ∀ s ∈ U, h s ≠ 0) :
    rectInt[logDeriv h, T] = 0 := by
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
lemma integral_div_eq_log_sub (c d : ℂ) {a b : ℝ} (hab : a ≤ b)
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
lemma integral_div_eq_log_neg_sub (c d : ℂ) {a b : ℝ} (hab : a ≤ b)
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
lemma log_sub_log_neg_of_im_pos (A : ℂ) (h : 0 < A.im) :
    log A - log (-A) = (Real.pi : ℂ) * I := by
  rw [Complex.ext_iff, sub_re, sub_im, log_re, log_re, log_im, log_im, norm_neg,
    arg_neg_eq_arg_sub_pi_of_im_pos h]
  simp

/-- log A - log of -A is - pi i in the lower half plane. Proved, no input. -/
lemma log_sub_log_neg_of_im_neg (A : ℂ) (h : A.im < 0) :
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
theorem rect_inv_sub (T : ℝ) (ρ : ℂ) (h1 : -1 < ρ.re) (h2 : ρ.re < 2) (h3 : 0 < ρ.im)
    (h4 : ρ.im < T) :
    rectInt[(fun s : ℂ => 1 / (s - ρ)), T] = 2 * Real.pi * I := by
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

/-- LEAF: Helfgott book Part I, page 73, display 3.62, the count of zeros inside the rectangle,
Titchmarsh section 9.3, which uses that zeta has no zero on the real segment 0 < sigma < 1: the
classical alternating series, 1 - 2^(1 - s) times zeta of s is the sum of (-1)^(n-1) n^(-s) for
Re s > 0, Titchmarsh chapter 2, is positive at real sigma in 0 to 1, its terms alternating and
decreasing, while 1 - 2^(1 - sigma) is negative. WAITING COPY: Titchmarsh not in papers/.
Class MEDIUM: the eta continuation identity is not in Mathlib. -/
theorem zeta_ne_zero_of_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta (σ : ℂ) ≠ 0 := by
  have key : ∀ s : ℝ, 0 < s → s < 1 → riemannZeta (s : ℂ) ≠ 0 := by
    intro s h0 h1
    have hf (r : ℝ) (hrhalf : 1 / 2 ≤ r) (hr1 : r < 1) : riemannZeta (r : ℂ) ≠ 0 := by
      have hrpos : 0 < r := by linarith
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      have hrone : (r : ℂ) ≠ 1 := by
        intro h
        have hh := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.one_re] at hh
        linarith
      intro hz
      let I : ℂ := ∫ x in Set.Ioi (1 : ℝ),
        (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((r : ℂ) + 1)
      have he := Zeta0EqZeta (N := 1) (by norm_num) (s := (r : ℂ))
        (by simpa using hrpos) hrone
      rw [hz] at he
      norm_num [riemannZeta0, Finset.sum_range_succ, Complex.zero_cpow hrne] at he
      change (1 : ℂ) + -1 / (1 - (r : ℂ)) + -(1 / 2) + (r : ℂ) * I = 0 at he
      have hid : 1 / (1 - (r : ℂ)) = (1 / 2 : ℂ) + (r : ℂ) * I := by
        linear_combination -he
      have hb := ZetaBnd_aux1b 1 (by norm_num) (σ := r) (t := 0) hrpos
      simp only [Nat.cast_one, Complex.ofReal_zero, zero_mul, add_zero, Real.one_rpow] at hb
      change ‖I‖ ≤ 1 / r at hb
      have hm : r * ‖I‖ ≤ 1 := by
        have hh := (le_div_iff₀ hrpos).mp hb
        nlinarith
      have hn : ‖(1 : ℂ) / (1 - (r : ℂ))‖ ≤ 1 / 2 + r * ‖I‖ := by
        rw [hid]
        calc
          ‖(1 / 2 : ℂ) + (r : ℂ) * I‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(r : ℂ) * I‖ := norm_add_le _ _
          _ = 1 / 2 + r * ‖I‖ := by
            rw [norm_mul]
            norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
      have hn' : (1 : ℝ) / (1 - r) ≤ 1 / 2 + r * ‖I‖ := by
        simpa only [norm_div, norm_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1)] using hn
      have htwo : (2 : ℝ) ≤ 1 / (1 - r) := by
        rw [le_div_iff₀ (sub_pos.mpr hr1)]
        linarith
      linarith
    by_cases hs : 1 / 2 ≤ s
    · exact hf s hs h1
    · intro hz
      have hh := LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero
        (ρ := (s : ℂ)) (by simpa using h0) (by simpa using h1) hz
      exact hf (1 - s) (by linarith) (by linarith) (by simpa using hh)
  exact key σ h0 h1

/-- Helfgott book Part I, page 73, display 3.62, the count of zeros inside the rectangle,
Titchmarsh section 9.3: for chi mod 1, L of s and chi is zeta, the strip zeros with height from 0
to T counted by bookCount have no member at height 0, by `zeta_ne_zero_of_real`, and none at
height T by hypothesis, so every weight is 1 and bookCount is the sum of the orders of zeta over
the zeros with 0 < Im rho < T. PROVED from the LEAF `zeta_ne_zero_of_real`. -/
theorem rect_count (χ : DirichletCharacter ℂ 1) {T : ℝ}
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

/-- Twin of `SplitS1BacklundK1.backlund_K1_rect`, PROVED from the two LEAFs `xi_rect_factor` and
`zeta_ne_zero_of_real` through the proved `xi_rect_logDeriv_split`, `rect_cauchy_logDeriv`,
`rect_inv_sub` and `rect_count`. -/
theorem backlund_K1_rect_of (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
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
  obtain ⟨Z, hZ, U, hU, hRU, h, hh, hh0, hfac⟩ := xi_rect_factor hT hord
  have hZ' : ∀ ρ ∈ Z, -1 < ρ.re ∧ ρ.re < 2 ∧ 0 < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    obtain ⟨-, a, b, c, d⟩ := (hZ ρ).1 hρ
    exact ⟨by linarith, by linarith, c, d⟩
  rw [xi_rect_logDeriv_split hT Z (fun ρ => analyticOrderNatAt riemannZeta ρ) hZ' U hU hRU h hh
    hh0 hfac, rect_cauchy_logDeriv T (by linarith) U hU hRU h hh hh0, add_zero]
  have hsum : ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) *
      rectInt[(fun s : ℂ => 1 / (s - ρ)), T] =
      ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * (2 * Real.pi * I) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨a, b, c, d⟩ := hZ' ρ hρ
    rw [rect_inv_sub T ρ a b c d]
  rw [hsum, ← Finset.sum_mul, ← rect_count χ hord Z hZ, ← Nat.cast_sum, ← Nat.cast_sum]
  simp [Complex.mul_im]
  ring

example : type_of% @backlund_K1_rect_of =
    type_of% @LeanLab.HelfgottMajor.SplitS1BacklundK1.backlund_K1_rect := rfl

end LeanLab.HelfgottMajor.SplitS1BacklundK1Rect
