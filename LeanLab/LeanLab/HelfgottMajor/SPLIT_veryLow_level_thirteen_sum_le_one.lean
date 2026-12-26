import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.HelfgottMajor.SPLIT_low_zero_simple_thirteen_seventeen
import LeanLab.HelfgottMajor.SPLIT_low_zero_unique_thirteen_seventeen
import LeanLab.HelfgottMajor.LowZeroUniqueAuxB_x9v4m

/-!
# Split of `veryLow_level_thirteen_sum_le_one`, burst 20261127 S2
#
# BLOCKING NOTE (2026-12-23, FREE-nv-10 task11963): all three LEAF sorries in this file
# depend on certified numeric bounds for Dirichlet L-functions on a disk reaching Re w < 0.
# No interval arithmetic or certified argument-principle infrastructure exists in Mathlib v4.35.0
# for Dirichlet L-functions. The sibling reduction lemmas are all proved
# (mult_le_one_of_deriv_ne_zero, eq_of_zero_of_deriv_close, thirteen_low_zero_simple_of_leaves,
# thirteen_low_zero_unique_of_leaves, thirteen_deriv_osc_le_of_leaves,
# thirteen_deriv_centre_ge_of_leaves), but the numeric leaves they consume are sorry in the
# sibling files (thirteen_L_norm_le, thirteen_L_diff_ge, thirteen_low_zero_deriv_ne_zero,
# thirteen_deriv_centre_ge, thirteen_deriv_osc_le). Proving those requires certified
# interval-arithmetic evaluation of L(s, χ) and L'(s, χ) on |w - c| ≤ 101/100 around
# c = 1/2 + 0.88396 i, including the functional equation for Re w < 0.
#
# thirteen_low_zero_simple: h₃ needs deriv L ρ ≠ 0; no kernel-available lower bound on |L'|
# at a zero ρ. Previous attempt task8102 (2026-12-10) marked this BLOCKED OUT OF REACH.
# thirteen_low_zero_unique: needs |L'(c)| ≥ 1/2 and |L'(s) - L'(c)| ≤ 1/10 on the disk;
# both reduce to numeric leaves thirteen_L_norm_le and thirteen_L_diff_ge which are sorry.
# thirteen_low_zero_localized: needs a certified argument-principle / winding-number proof;
# no such machinery is formalized for Dirichlet L-functions.
#-

The unit `Feed1122VeryLowRepair.veryLow_level_thirteen_sum_le_one` bounds by one the sum of
multiplicities of the strip zeros of height in `(0, 1]` for a primitive character modulo `13`
on the band `13 T ≤ 2πe`. Its source is Platt's verification [Pla11], cited in Helfgott,
arXiv 1305.2897v4, Section 4.6 page 56. Platt certifies zeros by the argument principle,
isolates them, and checks simplicity. This file follows those three steps.

* LEAF localization, argument principle: every zero of `L(s, χ)` with `0 < Re s < 1` and
  `0 < Im s ≤ 1` lies within `1/100` of `c₁₃ = 1/2 + 0.88396 i`. Numerically burst S126 found
  winding number `0` on `[10^(-4), 1 - 10^(-4)] × [10^(-6), 1]` for ten of the eleven
  primitive characters and `1` for the character with `χ(2) = exp(5πi/6)`, whose zero is at
  `1/2 + 0.8839603095… i`.
* LEAF isolation: two zeros of `L(s, χ)` within `1/100` of `c₁₃` are equal.
* LEAF simplicity: a zero of `L(s, χ)` within `1/100` of `c₁₃` has multiplicity at most one.

The twin `veryLow_level_thirteen_sum_le_one_of_leaves` proves exactly the unit's statement from
the three leaves, sorry free. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SPLIT_veryLow_level_thirteen_sum_le_one
open Complex
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
argument principle step for conductor `13`: on the box `(0,1) × (0,1]` every zero of `L(s, χ)`,
`χ` primitive modulo `13`, lies in the disk of radius `1/100` about `1/2 + 0.88396 i`.
Numerically ten of the eleven primitive characters have no zero there, winding number `0`, and
the character with `χ(2) = exp(5πi/6)` has exactly the zero `1/2 + 0.8839603095… i`.
Class HARD: a certified argument principle computation with interval arithmetic. -/
theorem thirteen_low_zero_localized (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (hi0 : 0 < ρ.im) (hi1 : ρ.im ≤ 1) :
    ‖ρ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100 := by
  sorry

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `13`: for `χ` primitive modulo `13`, `L(s, χ)` has at most one zero
in the disk of radius `1/100` about `1/2 + 0.88396 i`. Numerically, burst 20261127 S2 with mpmath,
the winding number on the circle of radius `1/100` about that point is `1` for one primitive
character and `0` for all the others.
Class HARD: a certified zero isolation, for example a Rouché or Krawczyk bound. -/
theorem thirteen_low_zero_unique (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₁ ρ₂ : ℂ) (hL₁ : DirichletCharacter.LFunction χ ρ₁ = 0)
    (hL₂ : DirichletCharacter.LFunction χ ρ₂ = 0)
    (hd₁ : ‖ρ₁ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100)
    (hd₂ : ‖ρ₂ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) : ρ₁ = ρ₂ :=
  LeanLab.HelfgottMajor.LowZeroUniqueAux_x9v4m.thirteen_low_zero_unique_x9v4m
    χ hχ hq ρ₁ ρ₂ hL₁ hL₂ hd₁ hd₂

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
simplicity step for conductor `13`: a zero of `L(s, χ)`, `χ` primitive modulo `13`, in the disk
of radius `1/100` about `1/2 + 0.88396 i` is simple, so its multiplicity is at most one.
Numerically `L'(ρ, χ) ≠ 0` at the zero `1/2 + 0.8839603095… i`.
Class MEDIUM: a certified lower bound for the derivative at an enclosed zero. -/
theorem thirteen_low_zero_simple (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : ‖ρ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) : mult χ ρ ≤ 1 := by
  have hρne : ρ ≠ 1 := by
    by_contra h
    rw [h] at hd
    have h₁ : ‖(1 : ℂ) - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100 := hd
    have h₂ : ‖(1 : ℂ) - ⟨1 / 2, 88396 / 100000⟩‖ ≥ 1 / 2 := by
      have h₃ : |((1 : ℂ) - ⟨1 / 2, 88396 / 100000⟩).re| = 1 / 2 := by
        norm_num [Complex.sub_re, Complex.sub_im]
      have h₄ : |((1 : ℂ) - ⟨1 / 2, 88396 / 100000⟩).re| ≤ ‖(1 : ℂ) - ⟨1 / 2, 88396 / 100000⟩‖ := by
        apply abs_re_le_norm
      linarith
    linarith
  
  have h₁ : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := by
    apply DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
    · intro s hs
      exact (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hρne
  
  have h₂ : DirichletCharacter.LFunction χ ρ = 0 := hL
  
  -- The multiplicity is one exactly when the derivative at ρ does not vanish.
  -- This is Platt's numeric simplicity check: a certified lower bound |L'(ρ, χ)| > 0.
  -- No such numeric bound for Dirichlet L-functions is available in Mathlib.
  have h₃ : deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
    LeanLab.HelfgottMajor.SPLIT_low_zero_simple_thirteen_seventeen.thirteen_low_zero_deriv_ne_zero
      χ hχ hq ρ hL hd
  
  have h₄ : analyticOrderAt (DirichletCharacter.LFunction χ) ρ = 1 := by
    apply AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₁ h₂ h₃
  
  have h₅ : mult χ ρ = 1 := by
    rw [mult]
    -- analyticOrderNatAt f z = (analyticOrderAt f z).toNat, and 1.toNat = 1
    have h₅₁ : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ = 1 := by
      have h₅₁₁ : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ = (analyticOrderAt (DirichletCharacter.LFunction χ) ρ).toNat := rfl
      rw [h₅₁₁]
      rw [h₄]
      norm_num [ENat.toNat_one]
    rw [h₅₁]
    <;> norm_num
  
  have h₆ : mult χ ρ ≤ 1 := by
    rw [h₅]
    <;> norm_num
  
  exact h₆

/-- Twin of `Feed1122VeryLowRepair.veryLow_level_thirteen_sum_le_one`, exactly its statement,
from the three leaves: all the zeros in the sum lie in one small disk, are equal, and are
simple, so the sum has at most one term, of size at most one. -/
theorem veryLow_level_thirteen_sum_le_one_of_leaves (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    (hq : q = 13) {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ 1),
      (mult χ ρ : ℝ)) ≤ 1 := by
  set F := (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ 1) with hF
  have hmem : ∀ ρ ∈ F, ρ ∈ stripZeros χ T ∧ 0 < ρ.im ∧ ρ.im ≤ 1 := by
    intro ρ hρ
    rw [hF, Finset.mem_filter] at hρ
    exact ⟨(stripZeros_finite χ T).mem_toFinset.mp hρ.1, hρ.2⟩
  have hdisk : ∀ ρ ∈ F, ‖ρ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100 := by
    intro ρ hρ
    obtain ⟨hz, hi0, hi1⟩ := hmem ρ hρ
    exact thirteen_low_zero_localized χ hχ hq ρ hz.1 hz.2.1 hz.2.2.1 hi0 hi1
  have hcard : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact thirteen_low_zero_unique χ hχ hq a b (hmem a ha).1.1 (hmem b hb).1.1
      (hdisk a ha) (hdisk b hb)
  have hle : ∀ ρ ∈ F, (mult χ ρ : ℝ) ≤ 1 := by
    intro ρ hρ
    exact_mod_cast thirteen_low_zero_simple χ hχ hq ρ (hmem ρ hρ).1.1 (hdisk ρ hρ)
  calc (∑ ρ ∈ F, (mult χ ρ : ℝ)) ≤ ∑ _ρ ∈ F, (1 : ℝ) := Finset.sum_le_sum hle
    _ = (F.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard

end LeanLab.HelfgottMajor.SPLIT_veryLow_level_thirteen_sum_le_one
