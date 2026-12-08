import LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

/-!
# Split of the Gallagher estimate used by Montgomery and Vaughan

The target has two analytic parts.  The first supplies, for each primitive character, a
constant `M r χ` that bounds the sharp prime sum in every allowed window.  The second sums
those constants over primitive characters and gives the exponential decay in `log X`.
The two parts are stated separately below.  The final leaf only combines their positive
cutoffs and thresholds.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 eC nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected
  (singularSeries NoExceptionalReal Lemma2NoExcBP SingularSeriesEvenLowerBP exp_neg_le_inv
    noExceptionalReal_of_selected_one)

/-- LEAF. The characterwise part supplies one nonnegative scale for each primitive character.
For a positive zero-free parameter it gives a positive exponent cutoff.  Below that cutoff
and above a threshold it gives a scale `M r χ` for every admissible primitive character.
The scale bounds the sharp prime sum by the stated window envelope.  This leaf contains no
sum over characters and no exponential decay estimate. -/
theorem leaf_gallagher_character_scales_F7126 :
    ∀ a : ℝ, 0 < a → ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
        NoExceptionalReal a (X ^ (6 * δ)) →
        ∃ M : (r : ℕ) → DirichletCharacter ℂ r → ℝ,
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) →
            ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
              ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
                ‖sharpSum (X ^ (6 * δ)) X χ x h‖ ≤
                  M r χ * (h + X / X ^ (6 * δ)) := by
  sorry

/-- LEAF. The aggregate part sums the character scales.  It assumes the characterwise
window bounds for an arbitrary scale function and proves that the sum of the scales over
admissible primitive characters has the required exponential decay.  It does not construct
the scale function and does not prove the characterwise window bounds. -/
theorem leaf_gallagher_scale_sum_F7126 :
    ∀ a : ℝ, 0 < a → ∃ c₃ B δ₂ : ℝ, 0 < c₃ ∧ 0 < B ∧ 0 < δ₂ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₂ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
        NoExceptionalReal a (X ^ (6 * δ)) →
        ∀ M : (r : ℕ) → DirichletCharacter ℂ r → ℝ,
          (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) →
            ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
              ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
                ‖sharpSum (X ^ (6 * δ)) X χ x h‖ ≤
                  M r χ * (h + X / X ^ (6 * δ))) →
          ∑ r ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊,
            ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 ≤
            B * Real.exp (-(c₃ * Real.log X / Real.log (X ^ (6 * δ)))) := by
  sorry

/-- LEAF. The positive exponent cutoffs and the two lower thresholds can be combined.
The new cutoff is the smaller cutoff, and the new threshold is the larger threshold.
Two elementary inequalities and one identity. -/
theorem leaf_gallagher_combine_cutoffs_F7126
    (δ₁ δ₂ X₀₁ X₀₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    0 < min δ₁ δ₂ ∧
      (max X₀₁ X₀₂ ≤ X → X₀₁ ≤ X ∧ X₀₂ ≤ X) := by
  constructor
  · exact lt_min hδ₁ hδ₂
  · intro hX
    exact ⟨le_trans (le_max_left _ _) hX, le_trans (le_max_right _ _) hX⟩

/-- Assembly of the character scale estimate and the aggregate scale estimate. -/
theorem mv_gallagher_lemma43_F7126 : ∀ a : ℝ, 0 < a → ∃ c₃ B δ₁ : ℝ, 0 < c₃ ∧ 0 < B ∧ 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      NoExceptionalReal a (X ^ (6 * δ)) →
      ∃ M : (r : ℕ) → DirichletCharacter ℂ r → ℝ,
        (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
          ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
            ‖sharpSum (X ^ (6 * δ)) X χ x h‖ ≤ M r χ * (h + X / X ^ (6 * δ))) ∧
        ∑ r ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊,
            ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 ≤
          B * Real.exp (-(c₃ * Real.log X / Real.log (X ^ (6 * δ)))) := by
  intro a ha
  obtain ⟨δa, hδa, hchar⟩ := leaf_gallagher_character_scales_F7126 a ha
  obtain ⟨c₃, B, δb, hc₃, hB, hδb, hsum⟩ := leaf_gallagher_scale_sum_F7126 a ha
  obtain ⟨hδ, hthreshold⟩ := leaf_gallagher_combine_cutoffs_F7126 δa δb 0 0 hδa hδb
  refine ⟨c₃, B, min δa δb, hc₃, hB, hδ, ?_⟩
  intro δ hδ0 hδlt
  have hδa_lt : δ < δa := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδb_lt : δ < δb := lt_of_lt_of_le hδlt (min_le_right _ _)
  obtain ⟨X₀a, hX₀a, hM⟩ := hchar δ hδ0 hδa_lt
  obtain ⟨X₀b, hX₀b, hsum'⟩ := hsum δ hδ0 hδb_lt
  refine ⟨max X₀a X₀b, ?_⟩
  intro X hX hno
  have hXa : X₀a ≤ X := le_trans (le_max_left _ _) hX
  have hXb : X₀b ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨M, hM'⟩ := hM X hXa hno
  refine ⟨M, hM', ?_⟩
  exact hsum' X hXb hno M hM'

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
