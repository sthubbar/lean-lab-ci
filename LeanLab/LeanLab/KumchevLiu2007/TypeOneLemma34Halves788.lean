/-
P0088 pages 10 and 11, Lemma 3.1 in Case 1 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneSquareWindow788
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.Lemma34FirstSumCases
import LeanLab.KumchevLiu2007.SPLIT_leaf_large_cutoff_right_half
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42, Type I in Case 1. Both sealed half-window
estimates follow on their full stated H range. Use the exact clipped kernel
also when H exceeds the local integration base. -/
theorem type_one_lemma34_halves (A : ℝ) (hA : 0 < A) :
    (type_of% (Eq33RouteD.leaf_lemma31_type_one A hA)) ∧
    (type_of% (Eq33RouteD.leaf_lemma31_type_one_right A hA)) := by
  let B0 : ℝ := 2 * A + (2 ^ (2 * 5) : ℕ) + 1
  let C : ℝ := 54 + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have uniform (B : ℝ) (hB : B0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w : ℕ → ℂ, (∀ m : ℕ, ‖w m‖ ≤ 1) →
        ∀ M : ℝ, 1 ≤ M → M ≤ (windowY X ε / 4) ^ (1 / 4 : ℝ) / Real.log X ^ B →
        ∀ x : ℝ, windowY X ε / 4 ≤ x →
          quadraticEnergy (squareWindow (windowY X ε)) H α x (2 * x)
            (cofactorTypeIWeight M w) ≤ C * H ^ 2 / Real.log X ^ A := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (Eq33RouteC.log_rpow_le_eventually (A + 3) (7 / 72) 1 (by norm_num) zero_lt_one)
    refine ⟨max T (Real.exp 2), ?_, ?_⟩
    · exact (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
        (le_max_right _ _)
    intro X H hX0 hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap x hx
    let Y := windowY X ε
    have hXe := (le_max_right T (Real.exp 2)).trans hX0
    have hX1 : 1 < X := (by linarith [Real.add_one_le_exp (2 : ℝ)] : (1 : ℝ) < Real.exp 2).trans_le hXe
    have hX0' : 0 < X := zero_lt_one.trans hX1
    have hLX : 2 ≤ Real.log X := (Real.le_log_iff_exp_le hX0').2 hXe
    have hY : 1 ≤ Y := Real.one_le_rpow hX1.le (by linarith)
    have hYX : Y ≤ X := by
      have hεhi := written_range_epsilon_le hX1 hHlo hHhi
      simpa only [Y, windowY, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX1.le (show 7 / 12 + ε / 2 ≤ 1 by linarith)
    have hHX : H ≤ X := by
      calc
        H ≤ X ^ (1 - ε) := hHhi
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
        _ = X := Real.rpow_one X
    have hsY : Real.sqrt Y = X ^ (7 / 24 + ε / 4) := by
      dsimp only [Y, windowY]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0'.le]
      congr 1
      ring
    have hlogPower : Real.log X ^ (A + 3) ≤ X ^ (7 / 72 : ℝ) := by
      simpa only [one_mul] using hT X ((le_max_left _ _).trans hX0)
    have hmargin : Real.sqrt Y * Real.log X ^ (A + 3) ≤ H := by
      calc
        _ ≤ Real.sqrt Y * X ^ (7 / 72 : ℝ) :=
          mul_le_mul_of_nonneg_left hlogPower (Real.sqrt_nonneg _)
        _ = X ^ (7 / 24 + ε / 4 + 7 / 72) := by
          rw [hsY, Real.rpow_add hX0' (7 / 24 + ε / 4) (7 / 72)]
        _ ≤ H := (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)).trans hHlo
    have hMcap' : M ≤ x ^ (1 / 4 : ℝ) / Real.log X ^ B :=
      hMcap.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by linarith : 0 ≤ Y / 4) hx (by norm_num)) (by positivity))
    have hq : 0 < q := by
      exact_mod_cast (Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) B).trans hqlo
    exact type_one_square_window_energy A B X Y x H α M q a hA.le hB hLX hY hYX hx
      hmargin hHX hM hMcap' hcop hqlo.le hqhi (Eq33RouteD.display41_of_minor hq hqhi hα).le w hw
  refine ⟨⟨B0, hB0, ?_⟩, ⟨B0, hB0, ?_⟩⟩
  · intro B hB ε hε
    obtain ⟨X0, hX0, h⟩ := uniform B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap
    simpa only [quadraticEnergy, cofactorTypeIWeight,
      show 2 * (windowY X ε / 4) = windowY X ε / 2 by ring] using
      h X H hX hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap (windowY X ε / 4) le_rfl
  · intro B hB ε hε
    obtain ⟨X0, hX0, h⟩ := uniform B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap
    have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
    simpa only [quadraticEnergy, cofactorTypeIWeight,
      show 2 * (windowY X ε / 2) = windowY X ε by ring] using
      h X H hX hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap (windowY X ε / 2)
        (by linarith only [hY0])

end LeanLab.KumchevLiu2007.BlockSplit628
