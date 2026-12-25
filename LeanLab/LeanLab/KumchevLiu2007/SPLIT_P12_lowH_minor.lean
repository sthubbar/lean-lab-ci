/-
Kumchev and Liu 2007, P0088 pages 7, 8 and 16, job P12.
Split of Task768r.leaf_low_H_residue_minor_mean_square, the minor arc mean
square on the shorter residue below the written theta2 range for A at least two.

The leaf is split along the root of the window. Above root Y times a fixed
logarithm power the proved display 29 kernel route of Eq33RouteA and the
proved displays 30 and 31 of Eq33RouteB reduce the mean square to one short
arc energy leaf for the rough square sum centred at a minor arc point. Below
that scale the kernel route cannot work: the kernel mass of the rough square
sum averages root Y over the logarithm in beta, far above H over the
logarithm to the three A, so a method that keeps the cancellation of the
prime sum is needed. That regime is a separate leaf.

The paper verifies A2.3 only for theta2 at least two thirds plus epsilon, so
both leaves are UNWRITTEN RESIDUE, OPEN, not cited results. No paper error is
claimed. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_H_residue_below_theta_leaves

namespace LeanLab.KumchevLiu2007.Task768rP12

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 8 displays 30 and 31 in the shorter residue above the
root scale. Class HARD. UNWRITTEN RESIDUE, OPEN, not a cited result.
Short arc energy of the rough square sum over an arc of radius 1 / (2 H)
centred at a minor arc point, with saving 3 A + 1 logarithms, when H is at
least root Y times log X to the 3 A. The Gauss sum model of the rough square
sum near a / q with q above P gives energy of order 1 / q, so the leaf is
consistent with B0 at least 3 A + 1. -/
theorem leaf_shorter_residue_short_arc_energy_above_root (A : ℝ) (hA : 2 ≤ A) :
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
  sorry

/-- LEAF: P0088 pages 7, 8 and 16 in the shorter residue below the root
scale. Class HARD. UNWRITTEN RESIDUE, OPEN, not a cited result.
The minor arc mean square itself when H is below root Y times log X to the
3 A. The display 29 kernel route is refuted here, see Task889 minor mean
square below root bound and Task823.shorter_residue_bulk_obstruction, because
the kernel mass of the rough square sum averages root Y over the logarithm.
A proof must keep the cancellation of the prime sum. -/
theorem leaf_shorter_residue_minor_mean_square_below_root (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          H < Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) →
          (∑ n ∈ intervalNumbers X H,
            ‖minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- P0088 page 8 displays 29 to 31 in the shorter residue above the root
scale: the minor arc mean square from the short arc energy leaf through the
proved display 31 shift, display 30 subdivision and display 29 kernel bound.
CONDITIONAL ON the short arc energy leaf. -/
theorem shorter_residue_minor_mean_square_above_root (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H →
          (∑ n ∈ intervalNumbers X H,
            ‖minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨B0, hB0, hleaf⟩ := leaf_shorter_residue_short_arc_energy_above_root A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hlo hhi
  obtain ⟨η, hη, C, X0, hC, hX0, hG⟩ := hleaf B hB ε hlo hhi
  refine ⟨η, hη, 256 * C, max X0 64, by positivity, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ hroot
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX64 : (64 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hε0 : 0 < ε := by linarith
  -- The window lies between one and X.
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow hX1 (by linarith)
  have hYX : windowY X ε ≤ X := by
    unfold windowY
    calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  -- H is at least two since X ^ (1 / 6) is at least two for X at least 64.
  have h64 : (64 : ℝ) ^ (1 / 6 : ℝ) = 2 := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hH2 : 2 ≤ H := by
    calc (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := h64.symm
      _ ≤ (64 : ℝ) ^ (1 - ε) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ X ^ (1 - ε) := Real.rpow_le_rpow (by norm_num) hX64 (by linarith)
      _ ≤ H := hlow.le
  have hHpos : 0 < H := by linarith
  -- Logarithms.
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX64
  have hLpos : 0 < Real.log X := by linarith
  have hlogH : Real.log H ≤ Real.log X := Real.log_le_log hHpos hHX
  have hLA : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hLpos _
  have hLA1 : 0 < Real.log X ^ (3 * A + 1) := Real.rpow_pos_of_pos hLpos _
  -- The short arc energy at every minor arc point.
  set M : ℝ := C / Real.log X ^ (3 * A + 1) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hGα : ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
        ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2) ≤ M :=
    fun α hα => hG X H hX0' hlow hHX hHY hH718 hshort hθ hroot α hα
  -- Display 31: local minor mass over J gamma.
  have hloc : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      (∫ α in (majorArcs H (Real.log X ^ B))ᶜ ∩ Set.Icc (γ - 1 / H) (γ + 1 / H),
        ‖roughSum (windowY X ε) (Real.log X ^ B) α‖ ^ 2) ≤ 4 * M :=
    fun γ _ => Eq33RouteB.display31_shift _ _ H γ _ hHpos hM0 hGα
  -- Display 30: the kernel mass.
  have hmass : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      kernelMass (windowY X ε) H (Real.log X ^ B) β ≤ 8 * H * (1 + Real.log H) * (4 * M) :=
    fun β hβ => Eq33RouteB.display30_subdivision (windowY X ε) (Real.log X ^ B) H β
      (4 * M) hH2 hβ hloc
  have hK0 : 0 ≤ 8 * H * (1 + Real.log H) * (4 * M) := by
    have := Real.log_nonneg (show 1 ≤ H by linarith)
    positivity
  -- Display 29: the kernel route mean square bound.
  have hcore := Eq33RouteA.minor_mean_square_core (X := X) (Y := windowY X ε) (H := H)
    (P := Real.log X ^ B) hXpos.le (by linarith) hY1 (by linarith) hK0 hmass
  -- Absorb the logarithm of H into one power of log X.
  have hlog2 : 1 + Real.log H ≤ 2 * Real.log X := by linarith
  have hpow : Real.log X ^ (3 * A + 1) = Real.log X ^ (3 * A) * Real.log X := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
  calc
    _ ≤ 4 * windowY X ε * (8 * H * (1 + Real.log H) * (4 * M)) := hcore
    _ ≤ 4 * windowY X ε * (8 * H * (2 * Real.log X) * (4 * M)) := by
      gcongr
    _ = 256 * C * H * windowY X ε / Real.log X ^ (3 * A) := by
      rw [hMdef, hpow]
      field_simp
      ring

/-- Exact twin of Task768r.leaf_low_H_residue_minor_mean_square, assembled
from the two leaves by the case split at root Y times log X to the 3 A.
CONDITIONAL ON both leaves; no sorry of its own. -/
theorem leaf_low_H_residue_minor_mean_square_of_split :
    type_of% @Task768r.leaf_low_H_residue_minor_mean_square := by
  intro A hA
  obtain ⟨B1, hB1, ha⟩ := shorter_residue_minor_mean_square_above_root A hA
  obtain ⟨B2, hB2, hb⟩ := leaf_shorter_residue_minor_mean_square_below_root A hA
  refine ⟨max B1 B2, hB1.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hlo hhi
  obtain ⟨η1, hη1, C1, X1, hC1, hX1, ha⟩ := ha B ((le_max_left _ _).trans hB) ε hlo hhi
  obtain ⟨η2, hη2, C2, X2, hC2, hX2, hb⟩ := hb B ((le_max_right _ _).trans hB) ε hlo hhi
  refine ⟨min η1 η2, lt_min hη1 hη2, C1 + C2, max X1 X2, by positivity,
    hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hx1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hx2 : X2 ≤ X := (le_max_right _ _).trans hX
  have hX1' : 1 ≤ X := by linarith
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow hX1' (by linarith)
  have hθ1 : H < windowY X ε ^ (2 / 3 + η1) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [min_le_left η1 η2]))
  have hθ2 : H < windowY X ε ^ (2 / 3 + η2) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [min_le_right η1 η2]))
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hLA : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hLpos _
  have hYpos : 0 < windowY X ε := by linarith
  have hHpos : 0 < H := by
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < X) (1 - ε)
    linarith
  have hC2term : 0 ≤ C2 * H * windowY X ε / Real.log X ^ (3 * A) := by positivity
  have hC1term : 0 ≤ C1 * H * windowY X ε / Real.log X ^ (3 * A) := by positivity
  by_cases hroot : Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H
  · have h := ha X H hx1 hlow hHX hHY hH718 hshort hθ1 hroot
    calc
      _ ≤ C1 * H * windowY X ε / Real.log X ^ (3 * A) := h
      _ ≤ (C1 + C2) * H * windowY X ε / Real.log X ^ (3 * A) := by
        rw [show (C1 + C2) * H * windowY X ε / Real.log X ^ (3 * A) =
          C1 * H * windowY X ε / Real.log X ^ (3 * A) +
            C2 * H * windowY X ε / Real.log X ^ (3 * A) by ring]
        linarith
  · have h := hb X H hx2 hlow hHX hHY hH718 hshort hθ2 (not_le.mp hroot)
    calc
      _ ≤ C2 * H * windowY X ε / Real.log X ^ (3 * A) := h
      _ ≤ (C1 + C2) * H * windowY X ε / Real.log X ^ (3 * A) := by
        rw [show (C1 + C2) * H * windowY X ε / Real.log X ^ (3 * A) =
          C1 * H * windowY X ε / Real.log X ^ (3 * A) +
            C2 * H * windowY X ε / Real.log X ^ (3 * A) by ring]
        linarith

end LeanLab.KumchevLiu2007.Task768rP12
