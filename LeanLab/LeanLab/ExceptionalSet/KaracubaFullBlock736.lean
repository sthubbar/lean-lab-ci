import LeanLab.ExceptionalSet.SmallCaseRepair1122
import LeanLab.ExceptionalSet.SPLIT_s5_S5_16d_full_block

/-!
Karacuba 1971, page 248, the complete block in the small degree case.
https://www.mathnet.ru/eng/tm3044
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset
open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- The exact full-block leaf with a constant uniform down to positive block scales. -/
theorem leaf_full_block_sum_bound_exact :
    type_of% @SplitS5d.leaf_full_block_sum_bound := by
  intro h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  obtain ⟨K, ρ, P₀, hK, hρ, hρ1, hP₀, hbound⟩ :=
    fixed_block_bound_r1122 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 h241
  refine ⟨max K P₀, ρ, hK.trans_le (le_max_left _ _), hρ, hρ1,
    fun N P n hP hn hn₀ f T hf a ha haL => ?_⟩
  let L := ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊
  change ‖∑ x ∈ Ico a (a + L), eC (f x)‖ ≤ max K P₀ * (L : ℝ) ^ (1 - ρ)
  by_cases h : P₀ ≤ (P : ℝ)
  · exact (hbound N P n hn hn₀ h f T hf a ha haL).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have hA : 0 ≤ c1 - c4 / 2 := by linarith
    have hL1 : (1 : ℝ) ≤ L := by
      have hnL : 1 ≤ L := Nat.le_floor (by simpa using Real.one_le_rpow hP1 hA)
      exact_mod_cast hnL
    have hLP : (L : ℝ) ≤ P := calc
      _ ≤ (P : ℝ) ^ (c1 - c4 / 2) := Nat.floor_le (by positivity)
      _ ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      _ = _ := Real.rpow_one _
    calc
      _ ≤ ∑ _x ∈ Ico a (a + L), (1 : ℝ) := by
        simpa only [norm_eC] using norm_sum_le (Ico a (a + L)) (fun x => eC (f x))
      _ = (L : ℝ) := by simp
      _ ≤ P₀ := hLP.trans (le_of_not_ge h)
      _ ≤ max K P₀ := le_max_right _ _
      _ ≤ max K P₀ * (L : ℝ) ^ (1 - ρ) :=
        le_mul_of_one_le_right (hK.le.trans (le_max_left _ _))
          (Real.one_le_rpow hL1 (by linarith))

end LeanLab.ExceptionalSet.Task736
