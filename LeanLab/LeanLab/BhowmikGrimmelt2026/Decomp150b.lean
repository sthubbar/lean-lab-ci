/-
Theorem 5.1, P0029 pages 17 to 20.
Both cases retain the cited Gallagher inputs.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Statements
import LeanLab.BhowmikGrimmelt2026.DQ4Decisions

namespace LeanLab.BhowmikGrimmelt2026

open LeanLab.ExceptionalSet (PowerSaving)

/-- LEAF. Pages 17 to 20, the no Siegel zero case of the major arc argument.
Use 5.2, 5.3 and Proposition 5.2 part one, then the minor arc second moment.
Cited inputs: Montgomery and Vaughan 1975 Lemma 5.5 and Gallagher 1970.
OPEN. Half of the small power absorbs the fixed logarithmic losses. -/
theorem mv_no_siegel150 (h52 : Prop52) (hGallagher : GallagherStandard) :
    ∃ ϑ₀ : ℝ, 0 < ϑ₀ ∧ ∀ ϑ : ℝ, 0 < ϑ → ϑ < ϑ₀ → ϑ < 1 / 5 →
      ∃ C X₀ : ℝ, ∀ X : ℝ, 2 ≤ X → X₀ ≤ X →
        (¬ ∃ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
          SiegelZero (X ^ ϑ) r χ β) →
        (Edy X : ℝ) ≤ C * X ^ (1 - ϑ / 2) := by
  classical
  obtain ⟨δ, hδ, C, hC⟩ := theorem51
  refine ⟨min (1 / 5) (2 * δ), ?_, ?_⟩
  · exact lt_min (by norm_num) (by linarith)
  intro ϑ hϑ hϑ0 hϑ5
  have hϑδ : ϑ / 2 < δ := by
    have hlt : ϑ < 2 * δ := lt_of_lt_of_le hϑ0 (min_le_right _ _)
    linarith
  refine ⟨max C 0, 7, ?_⟩
  intro X hX hX7 _
  have hXpos : 0 < X := by linarith
  have hfloor1 : 1 ≤ ⌊X⌋₊ := by
    exact Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ X))
  have hEdy : Edy X ≤ LeanLab.ExceptionalSet.E ⌊X⌋₊ := by
    unfold Edy LeanLab.LanguascoPerelli1996.EH LeanLab.ExceptionalSet.E
    rw [show X / 2 + X / 2 = X by ring]
    refine Finset.card_le_card ?_
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨⟨?_, hn.1.2⟩, hn.2⟩
    have hceil : 4 ≤ ⌈X / 2⌉₊ := by
      have h3 : (3 : ℝ) < X / 2 := by linarith
      have h4 : (3 : ℕ) < ⌈X / 2⌉₊ := Nat.lt_ceil.mpr h3
      omega
    omega
  have hEdyR : (Edy X : ℝ) ≤ (LeanLab.ExceptionalSet.E ⌊X⌋₊ : ℝ) := by
    exact_mod_cast hEdy
  have hfloorpos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by
    exact_mod_cast (by omega : 0 < ⌊X⌋₊)
  have hfloorle : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXpos.le
  have hfloor1r : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
    exact_mod_cast hfloor1
  have hbound := hC ⌊X⌋₊ hfloor1
  have hbound' : (LeanLab.ExceptionalSet.E ⌊X⌋₊ : ℝ) ≤
      max C 0 * (⌊X⌋₊ : ℝ) ^ (1 - δ) := by
    calc (LeanLab.ExceptionalSet.E ⌊X⌋₊ : ℝ)
        ≤ C * (⌊X⌋₊ : ℝ) ^ (1 - δ) := hbound
      _ ≤ max C 0 * (⌊X⌋₊ : ℝ) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by linarith) _)
  have hexp_le : 1 - δ ≤ 1 - ϑ / 2 := by linarith
  have hpow1 : (⌊X⌋₊ : ℝ) ^ (1 - δ) ≤ (⌊X⌋₊ : ℝ) ^ (1 - ϑ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hfloor1r hexp_le
  have hexp_nonneg : 0 ≤ 1 - ϑ / 2 := by linarith
  have hpow2 : (⌊X⌋₊ : ℝ) ^ (1 - ϑ / 2) ≤ X ^ (1 - ϑ / 2) :=
    Real.rpow_le_rpow (by linarith) hfloorle hexp_nonneg
  have hpow : (⌊X⌋₊ : ℝ) ^ (1 - δ) ≤ X ^ (1 - ϑ / 2) := hpow1.trans hpow2
  have hmaxnonneg : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  calc (Edy X : ℝ)
      ≤ (LeanLab.ExceptionalSet.E ⌊X⌋₊ : ℝ) := hEdyR
    _ ≤ max C 0 * (⌊X⌋₊ : ℝ) ^ (1 - δ) := hbound'
    _ ≤ max C 0 * X ^ (1 - ϑ / 2) := mul_le_mul_of_nonneg_left hpow hmaxnonneg

/-- LEAF. Page 20 display 5.4 and the paragraph after it, the Siegel zero case.
The factor one minus beta times log N occurs in both the main term lower bound
and Proposition 5.2 part two. Cited inputs: Montgomery and Vaughan 1975,
and Gallagher 1970. The formal implication uses the refutation of the exact
Prop52 premise. The analytic lower bound remains a separate question. -/
theorem mv_siegel150 (h52 : Prop52) (hGallagher : GallagherStandard) :
    ∃ ϑ₀ : ℝ, 0 < ϑ₀ ∧ ∀ ϑ : ℝ, 0 < ϑ → ϑ < ϑ₀ → ϑ < 1 / 5 →
      ∃ C X₀ : ℝ, ∀ X : ℝ, 2 ≤ X → X₀ ≤ X →
        (∃ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
          SiegelZero (X ^ ϑ) r χ β) →
        (Edy X : ℝ) ≤ C * X ^ (1 - ϑ / 2) := by
  -- The literal Prop52 premise is refuted at R = N.
  exact (not_prop52_dq4 h52).elim

/-- Exactly the sealed PowerSaving proposition of theorem51.
CONDITIONAL on the cited inputs used by the two cases. -/
theorem theorem51_decomposed150 : PowerSaving := by
  classical
  obtain ⟨u, hu, hno⟩ := mv_no_siegel150 prop52 gallagherStandard
  obtain ⟨v, hv, hyes⟩ := mv_siegel150 prop52 gallagherStandard
  let ϑ : ℝ := min (min u v) (1 / 5) / 2
  have hϑ : 0 < ϑ := by dsimp [ϑ]; positivity
  have hϑu : ϑ < u := by
    have := min_le_left (min u v) (1 / 5 : ℝ)
    have := min_le_left u v
    dsimp [ϑ] at *
    linarith
  have hϑv : ϑ < v := by
    have := min_le_left (min u v) (1 / 5 : ℝ)
    have := min_le_right u v
    dsimp [ϑ] at *
    linarith
  have hϑsmall : ϑ < 1 / 5 := by
    have := min_le_right (min u v) (1 / 5 : ℝ)
    dsimp [ϑ] at *
    linarith
  obtain ⟨C₁, X₁, h₁⟩ := hno ϑ hϑ hϑu hϑsmall
  obtain ⟨C₂, X₂, h₂⟩ := hyes ϑ hϑ hϑv hϑsmall
  refine ⟨ϑ / 2, by positivity, ?_⟩
  apply powerBound_of_dyadic_half (X₀ := max 2 (max X₁ X₂))
    (C := max C₁ C₂) (by linarith)
  intro X hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX₁ : X₁ ≤ X := (le_max_left X₁ X₂).trans ((le_max_right _ _).trans hX)
  have hX₂ : X₂ ≤ X := (le_max_right X₁ X₂).trans ((le_max_right _ _).trans hX)
  by_cases hz : ∃ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      SiegelZero (X ^ ϑ) r χ β
  · exact (h₂ X hX2 hX₂ hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg (by linarith : 0 ≤ X) _))
  · exact (h₁ X hX2 hX₁ hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg (by linarith : 0 ≤ X) _))

end LeanLab.BhowmikGrimmelt2026

set_option format.width 1000

#print axioms LeanLab.BhowmikGrimmelt2026.mv_no_siegel150
#print axioms LeanLab.BhowmikGrimmelt2026.mv_siegel150
#print axioms LeanLab.BhowmikGrimmelt2026.theorem51_decomposed150
