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
  sorry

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
