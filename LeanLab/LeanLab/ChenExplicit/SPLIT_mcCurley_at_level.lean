/-
Split of the sealed statement mcCurley_at_level into six leaves: reality of
the zero, nonprincipality of the character, real character values, simplicity
of the zero, uniqueness of the character, and uniqueness of the zero at a
fixed character. The leaves combine directly into the sealed statement by
conjunction introduction. No existing statement is changed.
-/
import LeanLab.ChenExplicit.Decomp1552bL72PrimeSum

namespace LeanLab.ChenExplicit.L72PrimeSum

open Finset Real DirichletCharacter
open scoped Classical
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_le_log vonMangoldt_nonneg)

/-- The narrowed width is positive and at most one ninth.
This uses the cutoff ten in Bordignon page 1 Theorem 1.1. -/
theorem mcCurley_width_bounds_t13623 (q : ℕ) (t : ℝ) :
    0 < mcCurleyWidth q t ∧ mcCurleyWidth q t ≤ 1 / 9 := by
  have hten : (10 : ℝ) ≤ max (q : ℝ) (max ((q : ℝ) * |t|) 10) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hlogten : (9 : ℝ) / 10 ≤ log 10 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10)
    norm_num at h ⊢
    exact h
  have hlog : (9 : ℝ) / 10 ≤ log (max (q : ℝ) (max ((q : ℝ) * |t|) 10)) :=
    hlogten.trans (log_le_log (by norm_num) hten)
  unfold mcCurleyWidth
  constructor
  · exact one_div_pos.mpr (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The narrowed region lies strictly inside the published McCurley region.
The constant is from Bordignon page 1 Theorem 1.1. -/
theorem mcCurley_region_strict_t13623 {q : ℕ} {ρ : ℂ}
    (hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re) :
    1 - 1 / (9.6459 * log (max (q : ℝ) (max ((q : ℝ) * |ρ.im|) 10))) < ρ.re := by
  have hlog : 0 < log (max (q : ℝ) (max ((q : ℝ) * |ρ.im|) 10)) :=
    log_pos ((by norm_num : (1 : ℝ) < 10).trans_le
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hwidth :
      mcCurleyWidth q ρ.im <
        1 / (9.6459 * log (max (q : ℝ) (max ((q : ℝ) * |ρ.im|) 10))) := by
    unfold mcCurleyWidth
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

/-- Below real part one the character L function is analytic.
This is the local regularity needed for the simple-zero formulation. -/
theorem LFunction_analyticAt_of_re_lt_one_t13623 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {ρ : ℂ} (hlt : ρ.re < 1) :
    AnalyticAt ℂ χ.LFunction ρ := by
  have hρne : ρ ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.one_re] at hre
    linarith
  have hd : DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) := by
    intro z hz
    exact (χ.differentiableAt_LFunction z (.inl (by simpa using hz))).differentiableWithinAt
  exact hd.analyticOnNhd isClosed_singleton.isOpen_compl ρ (by simpa using hρne)

/-- LEAF. Reality of the zero. A zero of a character L function in the
narrowed McCurley region with real part below one has zero imaginary part.
This is the real-axis step of the classification. -/
theorem leaf_mcCurley_zero_im_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hlt : ρ.re < 1) (hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hz : χ.LFunction ρ = 0) : ρ.im = 0 := by
  have hbelow : ¬ 1 ≤ ρ.re := not_le.mpr hlt
  have hpos : 0 < ρ.re := by
    have hw := (mcCurley_width_bounds_t13623 q ρ.im).2
    linarith
  have hregion := mcCurley_region_strict_t13623 hwide
  apply Complex.conj_eq_iff_im.mp
  sorry

/-- LEAF. Nonprincipality of the character. A character whose L function
vanishes in the narrowed McCurley region with real part below one is not the
principal character. This removes the principal character case. -/
theorem leaf_mcCurley_character_ne_one_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {ρ : ℂ} (hlt : ρ.re < 1) (hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hz : χ.LFunction ρ = 0) : χ ≠ 1 := by
  have hρne : ρ ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.one_re] at hre
    linarith
  have hregion := mcCurley_region_strict_t13623 hwide
  intro hχ
  subst χ
  sorry

/-- LEAF. Real values of the character. If a character L function of modulus q
vanishes in the narrowed McCurley region below one, every value of that
character has zero imaginary part. This is the real-valuedness step. -/
theorem leaf_mcCurley_values_im_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hlt : ρ.re < 1) (hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hz : χ.LFunction ρ = 0) : ∀ a, (χ a).im = 0 := by
  have hregion := mcCurley_region_strict_t13623 hwide
  intro a
  apply Complex.conj_eq_iff_im.mp
  sorry

/-- LEAF. Simplicity of the zero. A zero in the narrowed McCurley region with
real part below one is a simple zero, so the analytic order of the L function
at that zero equals one. -/
theorem leaf_mcCurley_order_one_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hlt : ρ.re < 1) (hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hz : χ.LFunction ρ = 0) : analyticOrderAt χ.LFunction ρ = 1 := by
  have hregion := mcCurley_region_strict_t13623 hwide
  apply (LFunction_analyticAt_of_re_lt_one_t13623 (χ := χ) hlt).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
  sorry

/-- LEAF. Uniqueness across characters. Two character L functions of the same
modulus that vanish in the narrowed McCurley region below one belong to the
same character. This is the character-uniqueness step. -/
theorem leaf_mcCurley_character_unique_x4k9 {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q}
    {ρ η : ℂ} (hρlt : ρ.re < 1) (hρwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hρz : χ.LFunction ρ = 0) (hηlt : η.re < 1)
    (hηwide : 1 - mcCurleyWidth q η.im ≤ η.re) (hηz : ψ.LFunction η = 0) : ψ = χ := by
  have hρregion := mcCurley_region_strict_t13623 hρwide
  have hηregion := mcCurley_region_strict_t13623 hηwide
  sorry

/-- LEAF. Uniqueness at a fixed character. A character L function of modulus q
has at most one zero in the narrowed McCurley region with real part below one.
This is the zero-uniqueness step. -/
theorem leaf_mcCurley_zero_unique_x4k9 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {ρ η : ℂ} (hρlt : ρ.re < 1) (hρwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re)
    (hρz : χ.LFunction ρ = 0) (hηlt : η.re < 1)
    (hηwide : 1 - mcCurleyWidth q η.im ≤ η.re) (hηz : χ.LFunction η = 0) : η = ρ := by
  have hρregion := mcCurley_region_strict_t13623 hρwide
  have hηregion := mcCurley_region_strict_t13623 hηwide
  sorry

theorem mcCurley_at_level_split : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
    ρ.re < 1 → 1 - mcCurleyWidth q ρ.im ≤ ρ.re → χ.LFunction ρ = 0 →
    ρ.im = 0 ∧ χ ≠ 1 ∧ (∀ a, (χ a).im = 0) ∧ analyticOrderAt χ.LFunction ρ = 1 ∧
      ∀ (ψ : DirichletCharacter ℂ q) (η : ℂ), η.re < 1 →
        1 - mcCurleyWidth q η.im ≤ η.re → ψ.LFunction η = 0 → ψ = χ ∧ η = ρ := by
  intro q _ χ ρ hlt hwide hz
  refine ⟨leaf_mcCurley_zero_im_x4k9 hlt hwide hz,
    leaf_mcCurley_character_ne_one_x4k9 hlt hwide hz,
    leaf_mcCurley_values_im_x4k9 hlt hwide hz,
    leaf_mcCurley_order_one_x4k9 hlt hwide hz, ?_⟩
  intro ψ η hηlt hηwide hηz
  have hψχ : ψ = χ := leaf_mcCurley_character_unique_x4k9 hlt hwide hz hηlt hηwide hηz
  have hχη : χ.LFunction η = 0 := hψχ ▸ hηz
  exact ⟨hψχ, leaf_mcCurley_zero_unique_x4k9 hlt hwide hz hηlt hηwide hχη⟩

#print axioms mcCurley_width_bounds_t13623
#print axioms mcCurley_region_strict_t13623
#print axioms LFunction_analyticAt_of_re_lt_one_t13623

end LeanLab.ChenExplicit.L72PrimeSum
