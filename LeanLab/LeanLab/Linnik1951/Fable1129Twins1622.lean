/-
Fable reset burst 2026-11-29, session S12, continuation of S7. P0093 pages 156 to 159.
The two sorry leaves of SPLIT1622_mellin, mellin_transfer1622 and lemma2_outer1622,
have exact twins already proved on main in the Task519 namespace:
Task519.grh_mellin_transfer519_b1122 of Burst1122GrhTransfer519 and
Task519.lemma2_outer_square519_split of SPLIT_lemma2_outer_square519.
characterPrime280 and characterPrime519, mellinU1622 and mellinU519, mellinLine1622
and mellinLine519 have word for word the same bodies, and LineBound1622 is the
conjunction written inline in the Task519 statements. This file proves both leaf
statements verbatim from the twins. It also proves the exact statement of
residue_square_mean520 of Decomp520a, a sorry leaf in the closure of
linnik1951_decomposed111, from residue_square_mean520_b1122 of Burst1122RouteWiring
with its transfer hypothesis discharged by Task519.grh_mellin_transfer519_b1122. No sorry, no definition, no existing file edited.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT1622_mellin
import LeanLab.Linnik1951.Burst1122GrhTransfer519
import LeanLab.Linnik1951.SPLIT_lemma2_outer_square519
import LeanLab.Linnik1951.Burst1122RouteWiring

namespace LeanLab.Linnik1951

open MeasureTheory

/-- P0093 page 159 before equation 5.1. The exact statement of mellin_transfer1622
in SPLIT1622_mellin, proved from Task519.grh_mellin_transfer519_b1122. -/
theorem mellin_transfer1622_twin1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ∃ M : ℝ → ℂ, LineBound1622 N B0 M ∧ ∀ α : ℝ,
            ‖characterPrime280 χ N α - mellinU1622 N M α‖ ≤ B * Real.sqrt N := by
  obtain ⟨B0, hB0, B, hB, N0, h⟩ := Task519.grh_mellin_transfer519_b1122 hG
  refine ⟨B0, hB0, B, hB, N0, ?_⟩
  intro N hN q hq hqt χ hχ
  obtain ⟨M, hM, hα⟩ := h N hN q hq hqt χ hχ
  exact ⟨M, hM, hα⟩

/-- For N at least 16, the outer radius bound R at most N to the 2/7 forces
4 over N at most 1 over R, so the interval of lemma2_outer1622 is ordered. -/
theorem outer_interval_ordered1129 (N : ℕ) (hN : 16 ≤ N) (R : ℝ) (hR : 1 ≤ R)
    (hRN : R ≤ (N : ℝ) ^ (2 / 7 : ℝ)) : 4 / (N : ℝ) ≤ 1 / R := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have h27 : (N : ℝ) ^ (2 / 7 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hsq : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt N := (Real.sqrt_eq_rpow _).symm
  have h4 : (4 : ℝ) ≤ Real.sqrt N := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hN16
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNp.le
  have hR4 : 4 * R ≤ N := by
    have hRs : R ≤ Real.sqrt N := hRN.trans (h27.trans hsq.le)
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  rw [div_le_div_iff₀ hNp (by linarith)]
  linarith

/-- P0093 page 158 equations 4.4 to 4.7. The exact statement of lemma2_outer1622
in SPLIT1622_mellin, proved from Task519.lemma2_outer_square519_split. -/
theorem lemma2_outer1622_twin1129 (B0 : ℝ) (hB0 : 0 < B0) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ R : ℝ, 1 ≤ R →
      R ≤ (N : ℝ) ^ (2 / 7 : ℝ) → ∀ M : ℝ → ℂ, LineBound1622 N B0 M →
        IntervalIntegrable (fun α : ℝ => ‖mellinU1622 N M α‖ ^ 2) MeasureTheory.volume
          (4 / (N : ℝ)) (1 / R) ∧
        (∫ α in (4 / (N : ℝ))..(1 / R), ‖mellinU1622 N M α‖ ^ 2) ≤
          B * ((N : ℝ) / R * Real.log N ^ 3) * Real.log N ^ 7 := by
  obtain ⟨C, hC, N1, h⟩ := Task519.lemma2_outer_square519_split B0 hB0
  refine ⟨C, hC, max N1 16, ?_⟩
  intro N hN R hR hRN M hM
  have hN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN16 : 16 ≤ N := by have := le_max_right N1 16; omega
  obtain ⟨hint, hbd⟩ := h N hN1 R hR hRN M hM
  have hord := outer_interval_ordered1129 N hN16 R hR hRN
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hord).mpr hint, ?_⟩
  have heq : C * ((N : ℝ) / R * Real.log N ^ 3) * Real.log N ^ 7 =
      C * ((N : ℝ) / R * Real.log N ^ 10) := by ring
  rw [heq]
  exact hbd

/-- P0093 pages 159 and 160, equations 5.2 and 5.4. The exact statement of
residue_square_mean520 in Decomp520a, proved from residue_square_mean520_b1122
with the transfer hypothesis supplied by Task519.grh_mellin_transfer519_b1122. -/
theorem residue_square_mean520_twin1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))), ‖residueError520 N q a z‖ ^ 2) ≤
        C * (N : ℝ) / (N : ℝ) ^ (1 / 7 : ℝ) * Real.log N ^ 13 :=
  residue_square_mean520_b1122 hG (Task519.grh_mellin_transfer519_b1122 hG)

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.mellin_transfer1622_twin1129
#print axioms LeanLab.Linnik1951.lemma2_outer1622_twin1129
#print axioms LeanLab.Linnik1951.residue_square_mean520_twin1129
