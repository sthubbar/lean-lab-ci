import LeanLab.ExceptionalSet.SmallCaseRepair1122
import LeanLab.ExceptionalSet.SPLIT_s5_S5_16d_full_block

/-!
The fixed length estimate of Karacuba 1971 page 248 at all positive scales.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Karacuba's fixed block bound extends to all positive P by increasing the constant. -/
theorem full_block_bound_all_scales : type_of% @SplitS5d.leaf_full_block_sum_bound := by
  intro h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hgap
  obtain ⟨K, ρ, P₀, hK, hρ, hρ1, hP₀, hlarge⟩ :=
    fixed_block_bound_r1122 h2 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hgap
  refine ⟨max K P₀, ρ, hK.trans_le (le_max_left _ _), hρ, hρ1, ?_⟩
  intro N P n hP hn hn' f T hH a ha haL
  let L := ⌊(P : ℝ) ^ (c1 - c4 / 2)⌋₊
  change ‖∑ x ∈ Finset.Ico a (a + L), eC (f x)‖ ≤ max K P₀ * (L : ℝ) ^ (1 - ρ)
  by_cases hbig : P₀ ≤ P
  · exact (hlarge N P n hn hn' hbig f T hH a ha haL).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have hL1 : 1 ≤ L := Nat.le_floor
      (by simpa using Real.one_le_rpow hP1 (by linarith : 0 ≤ c1 - c4 / 2))
    have hpow : 1 ≤ (L : ℝ) ^ (1 - ρ) :=
      Real.one_le_rpow (by exact_mod_cast hL1) (by linarith)
    change a + L ≤ N + P at haL
    calc
      _ ≤ ∑ x ∈ Finset.Ico a (a + L), ‖eC (f x)‖ := norm_sum_le _ _
      _ = (L : ℝ) := by simp [norm_eC]
      _ ≤ (P : ℝ) := by exact_mod_cast (show L ≤ P by omega)
      _ ≤ max K P₀ := (le_of_not_ge hbig).trans (le_max_right _ _)
      _ ≤ _ := le_mul_of_one_le_right (hK.trans_le (le_max_left _ _)).le hpow

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
