import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129

/-!
Split of `leaf_deuring_heilbronn_gallagher27_1129` in
`LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129`.

The target is the quantitative Deuring Heilbronn repulsion statement of
Gallagher 1970 page 336 displays 26 and 27: a real zero close to one of a
primitive nonprincipal character forces every other zero of every primitive
character of modulus at most `T` and height at most `T` to the left of
`1 - c₂ / log T * log (e c₁ / ((1 - β) log T))`, and is simple.

The split follows the argument used by the three proved reduction theorems in
`ShortSumsSplit825`, which reduce the target to display 2.1 of Knapowski 1962
for the product `L(s, χ) * L(s + 1 - β₁, χ * χ₁)`:

* `leaf_deuring_heilbronn27_factor_chi_m6p2` is the case where the unshifted factor
  `χ.LFunction` vanishes at the competing zero `ρ₀`.
* `leaf_deuring_heilbronn27_factor_shift_m6p2` is the case where the shifted factor
  `(χ * χ₁).LFunction` vanishes at `ρ₀ + (1 - β₁)`.

The assembly `leaf_deuring_heilbronn_gallagher27_1129_split` combines the two
leaf constants and feeds the resulting product estimate to the three proved
reduction theorems. The target theorem itself is not used. The statement of
the assembly is the target statement character for character.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
  (selectedShortCoefficient731 leaf_prime_product_mv_short_sums731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
  (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula

/-- LEAF. The product formulation of Gallagher display 27 in the case where the
unshifted factor `χ.LFunction` vanishes at the competing zero `ρ₀`. For a real
nonprincipal `χ₁` modulo `m` with a real zero `β₁` close to one, and a zero
`ρ₀` of `χ.LFunction` with `1 / 2 ≤ Re ρ₀ < 1` and `ρ₀ ≠ β₁`, the gap
`1 - β₁` times the logarithmic height dominates an exponentially small
constant times `1 - β₁`. One estimate. -/
theorem leaf_deuring_heilbronn27_factor_chi_m6p2 :
    ∃ c₀ c₆ c₇ K : ℝ, 0 < c₀ ∧ 0 < c₆ ∧ 0 < c₇ ∧
      ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
        K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
          ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀.re < 1 → ρ₀ ≠ (β₁ : ℂ) →
            χ.LFunction ρ₀ = 0 →
            c₆ * Real.exp (-(c₇ * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
              (1 - β₁) * Real.log (m * (1 + |ρ₀.im|)) := by
  sorry

/-- LEAF. The product formulation of Gallagher display 27 in the case where the
shifted factor `(χ * χ₁).LFunction` vanishes at `ρ₀ + (1 - β₁)`. For a real
nonprincipal `χ₁` modulo `m` with a real zero `β₁` close to one, and a point
`ρ₀` with `1 / 2 ≤ Re ρ₀ < 1` and `ρ₀ ≠ β₁` at which the shifted factor
vanishes, the gap `1 - β₁` times the logarithmic height dominates an
exponentially small constant times `1 - β₁`. One estimate. -/
theorem leaf_deuring_heilbronn27_factor_shift_m6p2 :
    ∃ c₀ c₆ c₇ K : ℝ, 0 < c₀ ∧ 0 < c₆ ∧ 0 < c₇ ∧
      ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
        K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
          ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀.re < 1 → ρ₀ ≠ (β₁ : ℂ) →
            (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            c₆ * Real.exp (-(c₇ * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
              (1 - β₁) * Real.log (m * (1 + |ρ₀.im|)) := by
  sorry

/-- Assembly. The target statement follows from the two factor leaves above:
their constants are combined by taking the minimum of `c₀` and `c₆` and the
maximum of `c₇` and `K`, the product zero is split by `mul_eq_zero`, and the
resulting display 2.1 statement is passed through the three proved reduction
theorems of `ShortSumsSplit825`. The statement after the name is the target
statement character for character; the target theorem is not used. -/
theorem leaf_deuring_heilbronn_gallagher27_1129_split : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ.IsPrimitive → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        mult χ (β : ℂ) = 1 ∧
        ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q), (q : ℝ) ≤ T →
          ψ.IsPrimitive → ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
            ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) →
            ρ.re ≤ 1 - c₂ / Real.log T *
              Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  apply LeanLab.ExceptionalSet.UpJ200.ShortSumsSplit825.leaf_repulsion_of_single_modulus825
  apply LeanLab.ExceptionalSet.UpJ200.ShortSumsSplit825.leaf_height_of_knapowski_region825
  apply LeanLab.ExceptionalSet.UpJ200.ShortSumsSplit825.leaf_native_region_of_display21825
  obtain ⟨c₀₁, c₆₁, c₇₁, K₁, hc₀₁, hc₆₁, hc₇₁, h21₁⟩ := leaf_deuring_heilbronn27_factor_chi_m6p2
  obtain ⟨c₀₂, c₆₂, c₇₂, K₂, hc₀₂, hc₆₂, hc₇₂, h21₂⟩ := leaf_deuring_heilbronn27_factor_shift_m6p2
  refine ⟨min c₀₁ c₀₂, min c₆₁ c₆₂, max c₇₁ c₇₂, max K₁ K₂,
    lt_min hc₀₁ hc₀₂, lt_min hc₆₁ hc₆₂, lt_max_iff.mpr (Or.inl hc₇₁), ?_⟩
  intro m hm χ₁ χ β₁ hKm hβcut hβ1 hχ₁ hsq hβz hχ ρ hhalf hne hzero
  by_cases hρge : 1 ≤ ρ.re
  · exfalso
    rcases mul_eq_zero.mp hzero with hzχ | hzshift
    · exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hρge) hzχ
    · have hδ : 0 < 1 - β₁ := by linarith
      have hre : 1 ≤ (ρ + ((1 - β₁ : ℝ) : ℂ)).re := by
        rw [Complex.add_re, Complex.ofReal_re]
        linarith
      have hsne : ρ + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
        intro h
        have hre1 := congrArg Complex.re h
        simp only [Complex.one_re] at hre1
        rw [Complex.add_re, Complex.ofReal_re] at hre1
        linarith
      exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ * χ₁)
        (Or.inr hsne) hre) hzshift
  · have hρlt : ρ.re < 1 := lt_of_not_ge hρge
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm.out)
    have hg0 : 0 ≤ Real.log ((m : ℝ) * (1 + |ρ.im|)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ 1 + |ρ.im| := by linarith [abs_nonneg ρ.im]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (m : ℝ) * (1 + |ρ.im|) :=
            mul_le_mul hm1 h1 (by norm_num) (by positivity)
    have hlam : 0 ≤ (1 - ρ.re) * Real.log ((m : ℝ) * (1 + |ρ.im|)) :=
      mul_nonneg (by linarith) hg0
    have hβcut₁ : 1 - c₀₁ / Real.log m < β₁ := by
      have hminle : min c₀₁ c₀₂ ≤ c₀₁ := min_le_left _ _
      have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
      have hdiv : min c₀₁ c₀₂ / Real.log m ≤ c₀₁ / Real.log m :=
        div_le_div_of_nonneg_right hminle hlogm0
      linarith
    have hβcut₂ : 1 - c₀₂ / Real.log m < β₁ := by
      have hminle : min c₀₁ c₀₂ ≤ c₀₂ := min_le_right _ _
      have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
      have hdiv : min c₀₁ c₀₂ / Real.log m ≤ c₀₂ / Real.log m :=
        div_le_div_of_nonneg_right hminle hlogm0
      linarith
    rcases mul_eq_zero.mp hzero with hzχ | hzshift
    · have h := h21₁ m hm χ₁ χ β₁ ((le_max_left K₁ K₂).trans hKm) hβcut₁ hβ1 hχ₁ hsq hβz hχ
        ρ hhalf hρlt hne hzχ
      have hc₆le : min c₆₁ c₆₂ ≤ c₆₁ := min_le_left _ _
      have hc₇le : c₇₁ ≤ max c₇₁ c₇₂ := le_max_left _ _
      have hexp : Real.exp (-(max c₇₁ c₇₂ * ((1 - ρ.re) * Real.log ((m : ℝ) * (1 + |ρ.im|))))) ≤
          Real.exp (-(c₇₁ * ((1 - ρ.re) * Real.log ((m : ℝ) * (1 + |ρ.im|))))) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hc₇le hlam
        linarith
      have hmono : min c₆₁ c₆₂ *
          Real.exp (-(max c₇₁ c₇₂ * ((1 - ρ.re) * Real.log ((m : ℝ) * (1 + |ρ.im|))))) ≤
          c₆₁ * Real.exp (-(c₇₁ * ((1 - ρ.re) * Real.log ((m : ℝ) * (1 + |ρ.im|))))) :=
        mul_le_mul hc₆le hexp (Real.exp_pos _).le hc₆₁.le
      exact lt_of_le_of_lt hmono h
    · have h := h21₂ m hm χ₁ χ β₁ ((le_max_right K₁ K₂).trans hKm) hβcut₂ hβ1 hχ₁ hsq hβz hχ
        ρ hhalf hρlt hne hzshift
      have hc₆le : min c₆₁ c₆₂ ≤ c₆₂ := min_le_right _ _
      have hc₇le : c₇₂ ≤ max c₇₁ c₇₂ := le_max_right _ _
      have hexp : Real.exp (-(max c₇₁ c₇₂ * ((1 - ρ.re) * Real.log ((m : ℝ) * (1 + |ρ.im|))))) ≤
          Real.exp (-(c₇₂ * ((1 - ρ.re) * Real.log ((m : ℝ) * (1 + |ρ.im|))))) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hc₇le hlam
        linarith
      have hmono : min c₆₁ c₆₂ *
          Real.exp (-(max c₇₁ c₇₂ * ((1 - ρ.re) * Real.log ((m : ℝ) * (1 + |ρ.im|))))) ≤
          c₆₂ * Real.exp (-(c₇₂ * ((1 - ρ.re) * Real.log ((m : ℝ) * (1 + |ρ.im|))))) :=
        mul_le_mul hc₆le hexp (Real.exp_pos _).le hc₆₂.le
      exact lt_of_le_of_lt hmono h

end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
