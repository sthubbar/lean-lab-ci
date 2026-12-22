import LeanLab.HelfgottMajor.S16XiRectFactor

/-!
# S16Backlund362Wired: the argument principle step of book display 3.62, with no open input

FABLE RESET BURST fable-20261129, session S16, step xi-rect-factor-p5.

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, the derivation of
display 3.62; classical form in Titchmarsh, The theory of the Riemann zeta function, section
9.3. WAITING COPY for Titchmarsh.

Target: the HARD LEAF `BookZeroS1127b.backlund_362`, off ordinates and for T at least 14,
N of T = theta of T over pi + 1 + S of T, exact, with `bookCount` for chi modulo 1, `rsTheta` and
`zetaS`. Session S1 split it on unmerged branches:
* `SplitS1Backlund362.backlund_362_of` proves it from the LEAF `backlund_K1`;
* `SplitS1BacklundK1.backlund_K1_of` proves `backlund_K1` from the LEAFs `backlund_K1_rect` and
  `backlund_K1_sym`;
* `backlund_K1_rect` is PROVED with no open input in `S16XiRectFactor.backlund_K1_rect_wired`;
* `backlund_K1_sym` is PROVED by session S1 on the sibling branch
  claude/HelfgottMajor-backlund362-K1sym-p4, inside its version of `SPLIT_S1_backlund_K1.lean`,
  which this branch does not carry, since its parent branch K1rect-p4 has the other version of
  that file.

The LEAFs cannot be closed in place. As session S1 did in `SPLIT_S1_theta_limit_wired`, this file
repeats the proofs word for word with the proved twins in place of the LEAFs:
* the helpers `k1sym_*` and `backlund_K1_sym` are the text of session S1 from the branch
  claude/HelfgottMajor-backlund362-K1sym-p4, unchanged, credit to that step;
* `backlund_K1_wired` is the proof of `backlund_K1_of`;
* `backlund_362_wired` is the proof of `backlund_362_of`.
So `backlund_362_wired` has the statement of `BookZeroS1127b.backlund_362`, checked by rfl, and
no sorry in its dependencies. When the branch K1sym-p4 is merged the `k1sym_*` copies here are
duplicates of its text and can be retired by the reviewer.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16Backlund362Wired
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.BookZeroS1127b LeanLab.HelfgottMajor.SplitS1Backlund362
open Complex
open scoped ComplexConjugate

/-! ### The symmetry step, text of session S1 from branch backlund362-K1sym-p4 -/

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

/-- PROVED by session S1 in step backlund362-K1sym-p4, text unchanged: Helfgott book Part I, page 73,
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

/-! ### Wiring -/

/-- PROVED, no open input: the statement of the HARD LEAF `SplitS1Backlund362.backlund_K1`,
Helfgott book Part I, page 73, display 3.62, Titchmarsh section 9.3: pi times the count is the
imaginary part of the integral of the logarithmic derivative of xi along L. Same proof as
`SplitS1BacklundK1.backlund_K1_of`, from `S16XiRectFactor.backlund_K1_rect_wired` and
`backlund_K1_sym` above. -/
theorem backlund_K1_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    Real.pi * bookCount χ T =
      ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
          Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)
            ((σ : ℂ) + (T : ℂ) * I)).im := by
  have h1 := S16XiRectFactor.backlund_K1_rect_wired χ hT hord
  have h2 := backlund_K1_sym hT hord
  linarith

example : type_of% @backlund_K1_wired =
    type_of% @LeanLab.HelfgottMajor.SplitS1Backlund362.backlund_K1 := rfl

/-- PROVED, no open input: the statement of the HARD LEAF `BookZeroS1127b.backlund_362`, Helfgott
book Part I, page 73, the argument principle step of display 3.62: off ordinates and for T at
least 14, N of T = theta of T over pi + 1 + S of T. Same proof as
`SplitS1Backlund362.backlund_362_of`, with `backlund_K1_wired` in place of the LEAF. -/
theorem backlund_362_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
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
  have hK1 := backlund_K1_wired χ hT hord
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

example : type_of% @backlund_362_wired =
    type_of% @LeanLab.HelfgottMajor.BookZeroS1127b.backlund_362 := rfl

end LeanLab.HelfgottMajor.S16Backlund362Wired

#print axioms LeanLab.HelfgottMajor.S16Backlund362Wired.backlund_K1_sym
#print axioms LeanLab.HelfgottMajor.S16Backlund362Wired.backlund_K1_wired
#print axioms LeanLab.HelfgottMajor.S16Backlund362Wired.backlund_362_wired
