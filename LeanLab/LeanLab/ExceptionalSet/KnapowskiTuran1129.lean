import LeanLab.ExceptionalSet.KnapowskiSplit1129

/-!
Knapowski 1962, sections 2 to 6, the LEAF `leaf_knapowski_display64_1129`,
split. PARTIAL and COARSE split, said plainly: the integral `J_r`, lemma (i),
lemma (iii) and displays (3.6), (4.2), (5.1), (6.1), (6.2) are NOT formalized
one by one. They stay inside one coarse LEAF,
`leaf_knapowski_sections3to6_1129`, and no Lean definition of `J_r` is given.

Source read on the rendered page images, pages 169, 170 and 175:
S. Knapowski, On Linnik's theorem concerning exceptional L-zeros,
Publ. Math. Debrecen 9 (1962) 168 to 178.

Contents.
* `leaf_turan_second_main1129`, LEAF HARD: Turan's second main theorem in the
  improved form of Sos and Turan, displays (1.5), (1.6) page 169, as printed,
  constant 23. The lab has only the special case `g = M` with constant `1/50`,
  `LeanLab.Linnik.Decomp1532b.turan_power_sum_lower_bound`. Not used by the
  assembly below, because the objects it is applied to in (6.1) are not yet
  defined in Lean.
* `turan_display61_1129`, PROVED, CONDITIONAL ON the Turan statement taken as
  a hypothesis: the parameter choice `g = c₁₂ λ'`, `M = c₉ λ'` of display
  (6.1) page 175, with the base `c₉ / (23 c₁₃)`, `c₁₃ = c₁₂ + c₉`.
* `Display63_1129`, a statement: display (6.3) page 175 in the primed
  variables of lemma (i) page 170.
* `primePowSum_mono1129`, `display64_of_display63_1129`, PROVED: the step from
  (6.3) to (6.4) on page 175, with `c₃₁ = c₂₇ / 2`, `c₃₂ = 2 c₂₈`,
  `c₃₃ = 2 c₂₉`.
* `log_compare1129`, PROVED: the remark `log kU' ≤ 2 log kU`,
  `log kU ≤ 2 log kU'` after (6.3), for `k ≥ (1 + 2 e^(5α))^2`.
* `leaf_knapowski_lemma_i_1129`, LEAF MEDIUM: lemma (i) page 170.
* `leaf_knapowski_lemma_iii_1129`, LEAF HARD: lemma (iii) page 171, display
  (2.5), the zero count. Not used by the assembly, like the Turan LEAF.
* `leaf_knapowski_sections3to6_1129`, LEAF HARD, coarse: lemma (iii) and
  displays (3.6), (4.2), (5.1), (6.1), (6.2), (6.3) for a zero as in lemma (i).
* `display63_of_pieces1129`, `knapowski_display64_of_pieces1129`,
  `knapowski_display64_of_lemma_i_and_sections1129`, PROVED: the last has
  conclusion `type_of%` of the parent LEAF and takes the two LEAFs above as
  hypotheses.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

/-- LEAF: Knapowski 1962 page 169, displays (1.5) and (1.6), Turan's second
main theorem in the improved form cited there to Sos and Turan, reference [6],
original form theorem X of Turan's book, reference [7]. Class HARD. As printed:
if `|z₁| ≥ |z₂| ≥ ... ≥ |z_N|` are arbitrary complex, `g > 0` arbitrary and
`N ≤ M`, then there is an integer `κ` with `g ≤ κ ≤ g + M` and
`|z₁^κ + ... + z_N^κ| ≥ (M / (23 (g + M)))^M |z₁|^κ`.
Here `g` and `M` are real, as in the use at display (6.1) where
`M = c₉ λ'`, and `N ≥ 1` so that `z₁` exists.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_turan_second_main1129 {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (hz : Antitone fun i => ‖z i‖) (g M : ℝ) (hg : 0 < g) (hNM : (N : ℝ) ≤ M) :
    ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖ := by
  sorry

/-- Knapowski 1962 page 175, display (6.1): the parameter choice
`g = c₁₂ λ'`, `M = c₉ λ'` in (1.6) gives the base `c₉ / (23 c₁₃)` with
`c₁₃ = c₁₂ + c₉` and exponent `c₉ λ'`. CONDITIONAL ON the Turan statement,
taken as a hypothesis.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem turan_display61_1129 (hT : type_of% @leaf_turan_second_main1129)
    {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ) (hz : Antitone fun i => ‖z i‖)
    (c₉ c₁₂ lam : ℝ) (h9 : 0 < c₉) (h12 : 0 < c₁₂) (hlam : 0 < lam)
    (hNM : (N : ℝ) ≤ c₉ * lam) :
    ∃ κ : ℕ, c₁₂ * lam ≤ κ ∧ (κ : ℝ) ≤ (c₁₂ + c₉) * lam ∧
      (c₉ / (23 * (c₁₂ + c₉))) ^ (c₉ * lam) * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖ := by
  obtain ⟨κ, h1, h2, h3⟩ := hT hN z hz (c₁₂ * lam) (c₉ * lam) (by positivity) hNM
  refine ⟨κ, h1, by linarith, ?_⟩
  have e : c₉ * lam / (23 * (c₁₂ * lam + c₉ * lam)) = c₉ / (23 * (c₁₂ + c₉)) := by
    field_simp
  rwa [e] at h3

/-- Knapowski 1962 display (6.3) page 175, as a statement, in the primed
variables of lemma (i) page 170 display (2.3). Same standing hypotheses as the
parent LEAF. There is a zero `ρ' = β' + i γ'` of
`f(s) = L(s, χ) L(s + δ₁, χ χ₁)` with `β₀ ≤ β' ≤ 1`, and with `X' = k U'`,
`U' = 1 + |γ'|`, `λ' = (1 - β') log X'`, the prime power sum over
`X'^c₂₇ ≤ p^m ≤ X'^c₂₈`, `c₂₇ ≥ 12`, exceeds `exp (- c₂₉ λ')`. The two
logarithm comparisons are the printed remark after (6.3). A definition only so
that the two assembly steps can name it; it is PROVED from the pieces in
`display63_of_pieces1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
def Display63_1129 : Prop := ∃ c₀ a b c K : ℝ,
    0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∃ ρ' : ℂ,
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
            ρ₀.re ≤ ρ'.re ∧ ρ'.re ≤ 1 ∧
            Real.log (m * (1 + |ρ'.im|)) ≤ 2 * Real.log (m * (1 + |ρ₀.im|)) ∧
            Real.log (m * (1 + |ρ₀.im|)) ≤ 2 * Real.log (m * (1 + |ρ'.im|)) ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|))

/-- Knapowski 1962 page 175, between (6.3) and (6.4): the summands
`(1 + χ₁(n) n^(-δ₁)) / n` are nonnegative, so the sum over
`X'^a ≤ n ≤ X'^b` is at most the sum over `X^(a/2) ≤ n ≤ X^(2b)` when
`log X ≤ 2 log X'` and `log X' ≤ 2 log X`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem primePowSum_mono1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {δ a b X X' : ℝ}
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 < X) (hX' : 0 < X')
    (h1 : Real.log X' ≤ 2 * Real.log X) (h2 : Real.log X ≤ 2 * Real.log X') :
    primePowSum1129 χ₁ δ a b X' ≤ primePowSum1129 χ₁ δ (a / 2) (2 * b) X := by
  unfold primePowSum1129
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨⟨le_trans (Nat.ceil_mono ?_) hn.1.1, le_trans hn.1.2 (Nat.floor_mono ?_)⟩, hn.2⟩
    · rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX']
      apply Real.exp_le_exp.2
      nlinarith
    · rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX']
      apply Real.exp_le_exp.2
      nlinarith
  · intro n hn _
    rw [Finset.mem_filter] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2.one_lt.le
    have hn0 : (0 : ℝ) < n := by linarith
    have hpow : (n : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hpow0 : 0 ≤ (n : ℝ) ^ (-δ) := Real.rpow_nonneg hn0.le _
    have hre : |(χ₁ ((n : ℕ) : ZMod m)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ₁ _)
    have hlow : -1 ≤ (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ) := by
      have := (abs_le.1 hre).1
      nlinarith
    exact div_nonneg (by linarith) hn0.le

/-- Knapowski 1962 page 175: display (6.3) gives display (6.4), with
`c₃₁ = c₂₇ / 2 ≥ 6`, `c₃₂ = 2 c₂₈` and `c₃₃ = 2 c₂₉`, from `δ' ≤ δ`,
`log kU' ≤ 2 log kU` and `log kU ≤ 2 log kU'`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display64_of_display63_1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    {δ₁ a b c β₀ β' γ₀ γ' : ℝ} (hδ : 0 ≤ δ₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hβ : β₀ ≤ β') (hβ1 : β' ≤ 1)
    (h1 : Real.log (m * (1 + |γ'|)) ≤ 2 * Real.log (m * (1 + |γ₀|)))
    (h2 : Real.log (m * (1 + |γ₀|)) ≤ 2 * Real.log (m * (1 + |γ'|)))
    (h63 : Real.exp (-(c * ((1 - β') * Real.log (m * (1 + |γ'|))))) <
      primePowSum1129 χ₁ δ₁ a b (m * (1 + |γ'|))) :
    Real.exp (-(2 * c * ((1 - β₀) * Real.log (m * (1 + |γ₀|))))) <
      primePowSum1129 χ₁ δ₁ (a / 2) (2 * b) (m * (1 + |γ₀|)) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hX : (1 : ℝ) ≤ m * (1 + |γ₀|) := by nlinarith [abs_nonneg γ₀]
  have hX' : (1 : ℝ) ≤ m * (1 + |γ'|) := by nlinarith [abs_nonneg γ']
  have hL : 0 ≤ Real.log (m * (1 + |γ₀|)) := Real.log_nonneg hX
  have hL' : 0 ≤ Real.log (m * (1 + |γ'|)) := Real.log_nonneg hX'
  have hmono := primePowSum_mono1129 χ₁ hδ ha hb (by linarith : (0:ℝ) < m * (1 + |γ₀|))
    (by linarith : (0:ℝ) < m * (1 + |γ'|)) h1 h2
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h63 hmono)
  apply Real.exp_le_exp.2
  have e1 : (1 - β') * Real.log (m * (1 + |γ'|)) ≤ (1 - β₀) * Real.log (m * (1 + |γ'|)) :=
    mul_le_mul_of_nonneg_right (by linarith) hL'
  have e2 : (1 - β₀) * Real.log (m * (1 + |γ'|)) ≤
      (1 - β₀) * (2 * Real.log (m * (1 + |γ₀|))) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

/-- Knapowski 1962 page 175, the remark after (6.3): owing to
`|U' - U| ≤ c₃₀ λ ≤ c₃₀ log kU` one has `log kU' ≤ 2 log kU` and
`log kU ≤ 2 log kU'`, for `k` large. Here `λ ≤ (1/2) log kU` and the
threshold is `k ≥ (1 + 2 E)^2`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem log_compare1129 {E m U U' : ℝ} (hE : 0 ≤ E) (hm : (1 + 2 * E) ^ 2 ≤ m)
    (hU : 1 ≤ U) (hU' : 1 ≤ U') (h : |U' - U| ≤ E * (1 / 2 * Real.log (m * U))) :
    Real.log (m * U') ≤ 2 * Real.log (m * U) ∧ Real.log (m * U) ≤ 2 * Real.log (m * U') := by
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  have hX : (1 : ℝ) ≤ m * U := by nlinarith
  have hX' : (1 : ℝ) ≤ m * U' := by nlinarith
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have hs0 : 0 ≤ Real.sqrt (m * U) := Real.sqrt_nonneg _
    have hss : Real.sqrt (m * U) ^ 2 = m * U := Real.sq_sqrt (by linarith)
    have hs : 1 + 2 * E ≤ Real.sqrt (m * U) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have hlog : Real.log (m * U) ≤ 2 * (Real.sqrt (m * U) - 1) := by
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < m * U))
      rw [Real.log_sqrt (by linarith)] at h3
      linarith
    have hU'le : U' ≤ U + E * (Real.sqrt (m * U) - 1) := by nlinarith
    have key : m * U' ≤ (m * U) ^ 2 := by
      have a1 : m * U' ≤ m * U + m * (E * (Real.sqrt (m * U) - 1)) := by nlinarith
      have a2 : m * (E * (Real.sqrt (m * U) - 1)) ≤ (m * U) * (E * Real.sqrt (m * U)) := by
        have b1 : E * (Real.sqrt (m * U) - 1) ≤ E * Real.sqrt (m * U) := by nlinarith
        have b2 : 0 ≤ E * Real.sqrt (m * U) := by positivity
        have b3 : m ≤ m * U := by nlinarith
        have b4 : 0 ≤ E * (Real.sqrt (m * U) - 1) := by nlinarith
        nlinarith
      have a3 : 1 + E * Real.sqrt (m * U) ≤ m * U := by nlinarith
      nlinarith
    have := Real.log_le_log (by linarith : (0:ℝ) < m * U') key
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  · have key : m * U ≤ (m * U') ^ 2 := by
      by_contra hcon
      rw [not_le] at hcon
      have hUgt : m * U' ^ 2 < U := by
        have : m * (m * U' ^ 2) < m * U := by nlinarith
        exact lt_of_mul_lt_mul_left this (by linarith)
      have hmU : m < U := by nlinarith
      set u := Real.sqrt U with hu
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have huu : u ^ 2 = U := Real.sq_sqrt (by linarith)
      have hupos : 0 < u := Real.sqrt_pos.2 (by linarith)
      have hlogu : Real.log U ≤ 2 * (u - 1) := by
        have h3 := Real.log_le_sub_one_of_pos hupos
        rw [hu, Real.log_sqrt (by linarith)] at h3
        rw [hu]
        linarith
      have hL : Real.log (m * U) ≤ 2 * Real.log U := by
        have := Real.log_le_log (by linarith : (0:ℝ) < m * U)
          (by nlinarith : m * U ≤ U ^ 2)
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      have hU'u : U' < u := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      have hUle : U ≤ U' + E * (2 * (u - 1)) := by nlinarith
      have hu1 : 1 + 2 * E < u := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      nlinarith
    have := Real.log_le_log (by linarith : (0:ℝ) < m * U) key
    rwa [Real.log_pow, Nat.cast_ofNat] at this

/-- Knapowski 1962 page 170: zeros of `f(s) = L(s, χ) L(s + δ₁, χ χ₁)` with
`χ ≠ 1` and `β₁ < 1` have real part below 1. PROVED from Mathlib.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem f_re_lt_one1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ : χ ≠ 1) (s : ℂ)
    (hf : χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) = 0) :
    s.re < 1 := by
  by_contra h
  push_neg at h
  have h1 : χ.LFunction s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) h
  have hre : 1 ≤ (s + ((1 - β₁ : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hne1 : s + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at this
    linarith
  have h2 := LFunction_ne_zero_of_one_le_re (χ * χ₁) (.inr hne1) hre
  exact mul_ne_zero h1 h2 hf

/-- LEAF: Knapowski 1962 page 170, lemma (i), displays (2.3) and (2.4).
Class MEDIUM. For `α > 1` there is a zero `ρ' = β' + i γ'` of
`f(s) = L(s, χ) L(s + δ₁, χ χ₁)` with `β' ≥ β₀`, `|γ' - γ₀| ≤ e^(5α) λ`, and
`f(s) ≠ 0` for `β' + 1 / (α log kU) ≤ σ ≤ 2`, `|t - γ'| ≤ e^(4α)`.
Lean detail, not in the print: the point `s = β₁` is excluded from the zeros
throughout, because for `χ = χ₁` the Lean product vanishes there, the pole of
the second factor having a finite value in Mathlib, while the printed `f` does
not. The printed proof is a finite iteration over rectangles.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_lemma_i_1129 (α : ℝ) (hα : 1 < α) (m : ℕ) [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ₁ : χ₁ ≠ 1)
    (hquad : χ₁ * χ₁ = 1) (hz : χ₁.LFunction (β₁ : ℂ) = 0) (hχ : χ ≠ 1)
    (ρ₀ : ℂ) (hre : 1 / 2 ≤ ρ₀.re) (hne : ρ₀ ≠ (β₁ : ℂ))
    (hf : χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0) :
    ∃ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re ≤ ρ'.re ∧
      |ρ'.im - ρ₀.im| ≤
        Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) ∧
      ∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
        |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
        χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0 := by
  set L := Real.log (m * (1 + |ρ₀.im|)) with hLdef
  set f : ℂ → ℂ := fun s =>
    χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) with hfdef
  have hm2 : (2 : ℝ) ≤ m := by
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hχ₁ (DirichletCharacter.level_one χ₁)
    have : 2 ≤ m := by
      have := NeZero.ne m
      omega
    exact_mod_cast this
  have hLpos : 0 < L := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ 1 + |ρ₀.im| := by linarith [abs_nonneg ρ₀.im]
    nlinarith
  have hαpos : 0 < α := by linarith
  set δ := 1 / (α * L) with hδdef
  have hδpos : 0 < δ := by positivity
  set E := Real.exp (4 * α) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  have hβ0 : ρ₀.re < 1 := f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ₀ hf
  set X := (1 - ρ₀.re) * α * L with hXdef
  have hXnn : 0 ≤ X := by
    have : 0 < 1 - ρ₀.re := by linarith
    positivity
  have hαE : α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have h5 : Real.exp (5 * α) = Real.exp α * E := by
    rw [hEdef, ← Real.exp_add]; ring_nf
  by_contra H
  push_neg at H
  have step : ∀ n : ℕ, (n : ℝ) < X + 1 → ∃ ρ : ℂ, ρ ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ * (χ * χ₁).LFunction (ρ + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re + n * δ ≤ ρ.re ∧ |ρ.im - ρ₀.im| ≤ n * E := by
    intro n
    induction n with
    | zero => intro _; exact ⟨ρ₀, hne, hf, by simp, by simp⟩
    | succ n ih =>
      intro hn
      push_cast at hn
      obtain ⟨ρ, hρne, hρf, hρre, hρim⟩ := ih (by linarith)
      have hnX : (n : ℝ) < X := by linarith
      have hshift : |ρ.im - ρ₀.im| ≤
          Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) := by
        refine hρim.trans ?_
        rw [h5, ← hLdef]
        have : (n : ℝ) * E ≤ X * E := by nlinarith
        refine this.trans ?_
        rw [hXdef]
        have h1 : 0 ≤ (1 - ρ₀.re) * L := by
          have : 0 < 1 - ρ₀.re := by linarith
          positivity
        have : (1 - ρ₀.re) * α * L * E = α * E * ((1 - ρ₀.re) * L) := by ring
        rw [this]
        have : Real.exp α * E * ((1 - ρ₀.re) * L) =
            (Real.exp α * E) * ((1 - ρ₀.re) * L) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_right _ h1
        exact mul_le_mul_of_nonneg_right hαE hEpos.le
      have hn0 : (0 : ℝ) ≤ n * δ := by positivity
      obtain ⟨s, hs1, _hs2, hs3, hs4, hs5⟩ :=
        H ρ hρne hρf (by linarith) hshift
      refine ⟨s, hs4, hs5, ?_, ?_⟩
      · have h' : ρ.re + δ ≤ s.re := hs1
        have : ρ₀.re + ((n : ℝ) + 1) * δ = ρ₀.re + n * δ + δ := by ring
        push_cast
        linarith
      · have h' : |s.im - ρ.im| ≤ E := hs3
        have := abs_sub_le s.im ρ.im ρ₀.im
        have : ((n : ℝ) + 1) * E = n * E + E := by ring
        push_cast
        linarith
  obtain ⟨ρ, _, hρf, hρre, _⟩ := step ⌈X⌉₊ (Nat.ceil_lt_add_one hXnn)
  have hc : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hXδ : X * δ = 1 - ρ₀.re := by
    rw [hXdef, hδdef]; field_simp
  have : 1 ≤ ρ.re := by
    have : X * δ ≤ (⌈X⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right hc hδpos.le
    linarith
  have := f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ hρf
  linarith

/-- LEAF: Knapowski 1962 page 171, lemma (iii), display (2.5). Class HARD.
For the square `Q(t₀, ω)`: `t₀ - ω ≤ t ≤ t₀ + ω`, `1 - 2ω ≤ σ ≤ 1`,
`0 < ω ≤ 1`, the number of zeros of `f(s)` in `Q` is below
`c₉ ω log k(|t₀| + 1)`. The print cites Prachar Satz 6.9 for small `ω` and
the approximate formula for `f'/f`, Prachar page 350. Stated for `k` large, as
the print allows on page 170, with `≤`, for any finite set of distinct zeros,
so without multiplicity, and with the point `β₁` excluded as in lemma (i).
Not used by the assembly of this file: it is an input of the coarse LEAF
`leaf_knapowski_sections3to6_1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_lemma_iii_1129 : ∃ c₀ c₉ K : ℝ, 0 < c₀ ∧ 0 < c₉ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ (ω t₀ : ℝ), 0 < ω → ω ≤ 1 → ∀ S : Finset ℂ,
          (∀ s ∈ S, s ≠ (β₁ : ℂ) ∧
            χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
            |s.im - t₀| ≤ ω ∧ 1 - 2 * ω ≤ s.re ∧ s.re ≤ 1) →
          (S.card : ℝ) ≤ c₉ * ω * Real.log (m * (|t₀| + 1)) := by
  sorry

/-- LEAF: Knapowski 1962 pages 171 to 175, lemma (iii) display (2.5), the
integral `J_r` of section 3 with (3.6), the residue evaluation (4.1), (4.2),
the far zeros (5.1), Turan (1.6) in (6.1), then (6.2) and (6.3). Class HARD.
Coarse: these displays are not split further here. For a suitable fixed
`α > 1` and every zero `ρ'` with the properties (2.3), (2.4) of lemma (i),
display (6.3) holds in the primed variables with `c₂₇ ≥ 12`. The conclusion
`β' ≤ 1` is the silent `δ' ≥ 0` of the print. The point `β₁` is excluded as
in lemma (i).
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_sections3to6_1129 : ∃ α c₀ a b c K : ℝ,
    1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ρ'.re ≤ 1 ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)) := by
  sorry

/-- Display (6.3) in the form `Display63_1129` from lemma (i)
and the coarse sections 3 to 6 LEAF, both taken as hypotheses. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display63_of_pieces1129
    (hi : type_of% @leaf_knapowski_lemma_i_1129)
    (h36 : type_of% @leaf_knapowski_sections3to6_1129) :
    Display63_1129 := by
  obtain ⟨α, c₀, a, b, c, K, hα, hc₀, ha, hab, hc, h⟩ := h36
  refine ⟨c₀, a, b, c, max K ((1 + 2 * Real.exp (5 * α)) ^ 2), hc₀, ha, hab, hc, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨ρ', hne', hf', hβ', hγ, hfree⟩ :=
    hi α hα m χ₁ χ β₁ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨hle1, hS⟩ := h m hm0 χ₁ χ β₁ ((le_max_left _ _).trans hK) hβ hβ1 hχ₁ hquad hz hχ
    ρ₀ hre hne hf ρ' hne' hf' hβ' hγ hfree
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hL : 0 ≤ Real.log (m * (1 + |ρ₀.im|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg ρ₀.im])
  have hE : 0 ≤ Real.exp (5 * α) := (Real.exp_pos _).le
  have hcmp : |(1 + |ρ'.im|) - (1 + |ρ₀.im|)| ≤
      Real.exp (5 * α) * (1 / 2 * Real.log (m * (1 + |ρ₀.im|))) := by
    have e1 : |(1 + |ρ'.im|) - (1 + |ρ₀.im|)| ≤ |ρ'.im - ρ₀.im| := by
      have := abs_abs_sub_abs_le_abs_sub ρ'.im ρ₀.im
      simpa using this
    have e2 : (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)) ≤
        1 / 2 * Real.log (m * (1 + |ρ₀.im|)) :=
      mul_le_mul_of_nonneg_right (by linarith) hL
    exact e1.trans (hγ.trans (mul_le_mul_of_nonneg_left e2 hE))
  obtain ⟨h1, h2⟩ := log_compare1129 hE ((le_max_right _ _).trans hK)
    (by linarith [abs_nonneg ρ₀.im]) (by linarith [abs_nonneg ρ'.im]) hcmp
  exact ⟨ρ', hf', hβ', hle1, h1, h2, hS⟩

/-- Assembly: the parent LEAF `leaf_knapowski_display64_1129` from display
(6.3), `Display63_1129`, taken as a hypothesis. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display64_of_pieces1129
    (h63 : Display63_1129) :
    type_of% @leaf_knapowski_display64_1129 := by
  obtain ⟨c₀, a, b, c, K, hc₀, ha, hab, hc, h⟩ := h63
  refine ⟨c₀, a / 2, 2 * b, 2 * c, K, hc₀, by linarith, by linarith, by linarith, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨ρ', -, hβ', hβ'1, h1, h2, hS⟩ := h m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  exact display64_of_display63_1129 χ₁ (by linarith) (by linarith) (by linarith) hc
    hβ' hβ'1 h1 h2 hS

/-- Full assembly of this file: the parent LEAF from lemma (i) and the coarse
sections 3 to 6 LEAF. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display64_of_lemma_i_and_sections1129
    (hi : type_of% @leaf_knapowski_lemma_i_1129)
    (h36 : type_of% @leaf_knapowski_sections3to6_1129) :
    type_of% @leaf_knapowski_display64_1129 :=
  knapowski_display64_of_pieces1129 (display63_of_pieces1129 hi h36)

end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
