import LeanLab.KumchevLiu2007.SPLIT_P12_lowH_minor

namespace LeanLab.KumchevLiu2007.Task768rP12

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: diagonal contribution of the short arc energy in the shorter residue
above the root scale. The weighted square sum diagonal term, the sum of the
squared rough weights over the square window divided by H, is bounded by a
constant over log X to the 3 A + 1 uniformly in the stated parameter range.
This separates the rough density and diagonal orthogonality step from the
analytic cancellation on the minor arcs. -/
theorem leaf_short_arc_diagonal_energy_le_log (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H →
          (∑ m ∈ squareWindow (windowY X ε),
            ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
              (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H ≤
            C / Real.log X ^ (3 * A + 1) := by
  sorry

/-- LEAF: lower half of the shorter residue short arc energy, for
11 / 24 ≤ epsilon ≤ 1 / 2 where the window exponent is at most 5 / 6. The
short arc integral at a minor arc point is bounded by its explicit diagonal
term plus a saving of 3 A + 1 logarithms. This is the off diagonal
cancellation estimate on the lower half, with the diagonal term kept
explicit so that it can be bounded separately. -/
theorem leaf_short_arc_energy_low_epsilon (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 1 / 2 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
            ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2) ≤
            (∑ m ∈ squareWindow (windowY X ε),
              ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
                (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H +
              C / Real.log X ^ (3 * A + 1) := by
  sorry

/-- LEAF: upper half of the shorter residue short arc energy, for
1 / 2 ≤ epsilon ≤ 5 / 6 where the window exponent is at least 5 / 6. The
short arc integral at a minor arc point is bounded by its explicit diagonal
term plus a saving of 3 A + 1 logarithms. This is the off diagonal
cancellation estimate on the upper half, with the diagonal term kept
explicit so that it can be bounded separately. -/
theorem leaf_short_arc_energy_high_epsilon (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      1 / 2 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
            ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2) ≤
            (∑ m ∈ squareWindow (windowY X ε),
              ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
                (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H +
              C / Real.log X ^ (3 * A + 1) := by
  sorry

/-- Assembly of the shorter residue short arc energy above the root scale
from the diagonal bound and the two off diagonal epsilon range estimates.
The parameter constants are the maximum of the B0 thresholds, the minimum of
the eta values, the sum of the constants and the maximum of the X0 cutoffs;
for epsilon at most one half we use the lower range leaf and otherwise the
upper range leaf, and the diagonal is absorbed with the separate diagonal
bound. -/
theorem leaf_shorter_residue_short_arc_energy_above_root_split
    (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
            ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2) ≤
              C / Real.log X ^ (3 * A + 1) := by
  obtain ⟨Bd, hBd, hdiag⟩ := leaf_short_arc_diagonal_energy_le_log A hA
  obtain ⟨Bl, hBl, hlow⟩ := leaf_short_arc_energy_low_epsilon A hA
  obtain ⟨Bh, hBh, hhigh⟩ := leaf_short_arc_energy_high_epsilon A hA
  refine ⟨max (max Bd Bl) Bh, ?_, ?_⟩
  · exact lt_of_lt_of_le hBd (le_trans (le_max_left _ _) (le_max_left _ _))
  intro B hB ε hlo hhi
  have hBd' : Bd ≤ B := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hB
  have hBl' : Bl ≤ B := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hB
  have hBh' : Bh ≤ B := (le_max_right _ _).trans hB
  by_cases hε : ε ≤ 1 / 2
  · obtain ⟨ηl, hηl, Cl, Xl, hCl, hXl, hleaf⟩ := hlow B hBl' ε hlo hε
    obtain ⟨ηd, hηd, Cd, Xd, hCd, hXd, hdcard⟩ := hdiag B hBd' ε hlo hhi
    refine ⟨min ηl ηd, lt_min hηl hηd, Cl + Cd, max Xl Xd,
      add_pos hCl hCd, le_trans hXl (le_max_left _ _), ?_⟩
    intro X H hX hlowH hHX hHY hH718 hshort hθ hroot α hα
    have hXl' : Xl ≤ X := (le_max_left _ _).trans hX
    have hXd' : Xd ≤ X := (le_max_right _ _).trans hX
    have hX2 : (2 : ℝ) ≤ X := le_trans hXl hXl'
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hY1 : (1 : ℝ) ≤ windowY X ε := by
      unfold windowY
      exact Real.one_le_rpow hX1 (by linarith)
    have hθl : H < windowY X ε ^ (2 / 3 + ηl) :=
      hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
        (by linarith [min_le_left ηl ηd]))
    have hθd : H < windowY X ε ^ (2 / 3 + ηd) :=
      hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
        (by linarith [min_le_right ηl ηd]))
    have h1 := hleaf X H hXl' hlowH hHX hHY hH718 hshort hθl hroot α hα
    have h0 := hdcard X H hXd' hlowH hHX hHY hH718 hshort hθd hroot
    calc
      (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
        ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2)
          ≤ (∑ m ∈ squareWindow (windowY X ε),
              ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
                (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H +
              Cl / Real.log X ^ (3 * A + 1) := h1
      _ ≤ Cd / Real.log X ^ (3 * A + 1) +
            Cl / Real.log X ^ (3 * A + 1) := add_le_add h0 le_rfl
      _ = (Cl + Cd) / Real.log X ^ (3 * A + 1) := by ring
  · have hε' : 1 / 2 ≤ ε := le_of_not_ge hε
    obtain ⟨ηh, hηh, Ch, Xh, hCh, hXh, hleaf⟩ := hhigh B hBh' ε hε' hhi
    obtain ⟨ηd, hηd, Cd, Xd, hCd, hXd, hdcard⟩ := hdiag B hBd' ε hlo hhi
    refine ⟨min ηh ηd, lt_min hηh hηd, Ch + Cd, max Xh Xd,
      add_pos hCh hCd, le_trans hXh (le_max_left _ _), ?_⟩
    intro X H hX hlowH hHX hHY hH718 hshort hθ hroot α hα
    have hXh' : Xh ≤ X := (le_max_left _ _).trans hX
    have hXd' : Xd ≤ X := (le_max_right _ _).trans hX
    have hX2 : (2 : ℝ) ≤ X := le_trans hXh hXh'
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hY1 : (1 : ℝ) ≤ windowY X ε := by
      unfold windowY
      exact Real.one_le_rpow hX1 (by linarith)
    have hθh : H < windowY X ε ^ (2 / 3 + ηh) :=
      hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
        (by linarith [min_le_left ηh ηd]))
    have hθd : H < windowY X ε ^ (2 / 3 + ηd) :=
      hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
        (by linarith [min_le_right ηh ηd]))
    have h1 := hleaf X H hXh' hlowH hHX hHY hH718 hshort hθh hroot α hα
    have h0 := hdcard X H hXd' hlowH hHX hHY hH718 hshort hθd hroot
    calc
      (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
        ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2)
          ≤ (∑ m ∈ squareWindow (windowY X ε),
              ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
                (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H +
              Ch / Real.log X ^ (3 * A + 1) := h1
      _ ≤ Cd / Real.log X ^ (3 * A + 1) +
            Ch / Real.log X ^ (3 * A + 1) := add_le_add h0 le_rfl
      _ = (Ch + Cd) / Real.log X ^ (3 * A + 1) := by ring

end LeanLab.KumchevLiu2007.Task768rP12
