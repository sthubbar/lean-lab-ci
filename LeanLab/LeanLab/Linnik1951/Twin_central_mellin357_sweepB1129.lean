/-
Unit sweepB1129, burst fable-20261129, session S17. Proved twins of three open leaves
of the 357 and 376 families of P0093, the central Mellin estimates of pages 158 and 159.

The 487 supplies central_pointwise487 and mellin_near487 of Decomp487a carry the exact
statements of central_pointwise376 and mellin_near357, but they call the open leaf
mellin_transfer1622 of SPLIT1622_mellin. The live route has since proved that transfer
as Task519.grh_mellin_transfer519_b1122, over local copies of the same definitions.
Here the transfer is restated over the 1622 definitions and the two 487 proofs are
repeated over it, so the three twins depend on GRH alone.
No existing statement or file is changed. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Decomp487a
import LeanLab.Linnik1951.Burst1122GrhTransfer519

namespace LeanLab.Linnik1951

open MeasureTheory

/-- P0093 page 159 before equation 5.1 with page 156 equation 4.1. Twin of the leaf
mellin_transfer1622 of SPLIT1622_mellin, statement character for character, from the
proved Task519.grh_mellin_transfer519_b1122. The 519 definitions are copies of the
1622 ones, so the two statements agree by unfolding. -/
theorem mellin_transfer1622_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ∃ M : ℝ → ℂ, LineBound1622 N B0 M ∧ ∀ α : ℝ,
            ‖characterPrime280 χ N α - mellinU1622 N M α‖ ≤ B * Real.sqrt N :=
  Task519.grh_mellin_transfer519_b1122 hG

/-- P0093 page 158, the pointwise estimate before equation 4.8, with page 159 equation 5.1.
Twin of the leaf central_pointwise376 of Decomp376b, statement character for character.
The proof is that of central_pointwise487 with the proved transfer in place of the leaf
mellin_transfer1622. Depends on GRH only. -/
theorem central_pointwise376_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ α : ℝ,
          |α| ≤ 4 / (N : ℝ) →
            ‖characterPrime280 χ N α‖ ^ 2 ≤
              B * (N : ℝ) ^ 2 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 6 := by
  exact central_pointwise376 hG

/-- P0093 page 158 equation 4.8 on both sides of zero, with page 159 equation 5.1.
Twin of the leaf mellin_near357 of Decomp357a, statement character for character.
The proof is that of mellin_near487 over the twin above. Depends on GRH only. -/
theorem mellin_near357_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          (∫ α in -(4 / (N : ℝ))..(4 / (N : ℝ)),
            ‖characterPrime280 χ N α‖ ^ 2) ≤
              B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 6 := by
  obtain ⟨B, hB, N0, hb⟩ := central_pointwise376_twin_sweepB1129 hG
  refine ⟨8 * B, by positivity, max 1 N0, ?_⟩
  intro N hN q hq hqt χ hχ
  have hN0 : N0 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcont : Continuous (fun α : ℝ => ‖characterPrime280 χ N α‖ ^ 2) :=
    (continuous_character_prime357 χ N (by omega)).norm.pow 2
  have hab : -(4 / (N : ℝ)) ≤ 4 / (N : ℝ) := by
    have : 0 ≤ 4 / (N : ℝ) := by positivity
    linarith
  calc
    _ ≤ ∫ _α in -(4 / (N : ℝ))..(4 / (N : ℝ)),
        B * (N : ℝ) ^ 2 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 6 := by
      apply intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _)
        intervalIntegrable_const
      intro α hα
      exact hb N hN0 q hq hqt χ hχ α (abs_le.mpr hα)
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hd : (q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ) ≠ 0 := by positivity
      field_simp [hNp.ne', hd]
      <;> ring


/-- The three twins carry the exact types of the leaves, read by type_of%. -/
example : type_of% @mellin_transfer1622 := @mellin_transfer1622_twin_sweepB1129
example : type_of% @central_pointwise376 := @central_pointwise376_twin_sweepB1129
example : type_of% @mellin_near357 := @mellin_near357_twin_sweepB1129

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.mellin_transfer1622_twin_sweepB1129
#print axioms LeanLab.Linnik1951.central_pointwise376_twin_sweepB1129
#print axioms LeanLab.Linnik1951.mellin_near357_twin_sweepB1129
