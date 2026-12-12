/-
Kumchev and Liu 2007, arXiv 0801.0130, pages 11 and 12 Lemma 3.4 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34Unit787
import LeanLab.KumchevLiu2007.RoughBlockSplit628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Page 15 display 52 on the upper half. Supplement the interior rough
sum by the terminal interval estimate for coefficients of modulus at most one. -/
theorem block_rough_upper_half_with_edge_clean : type_of% @block_rough_upper_half_with_edge := by
  intro A hA
  obtain ⟨B0, hB0, hleaf⟩ := block_rough_upper_half_clean A hA
  refine ⟨max B0 (max 1 (A / 4)), hB0.trans_le (le_max_left _ _), fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, hcore⟩ := hleaf B ((le_max_left _ _).trans hB) ε hε hε'
  obtain ⟨X1, hX1, hroot⟩ := Task628.block_root_eventually B ε hε
  refine ⟨C + 4, max X0 (max X1 (Real.exp 2)), by positivity,
    hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
  have hX1' : X1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith [hX1.trans hX1']) (by linarith)
  have hB1 : 1 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hB4 : A / 4 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  obtain ⟨hL, hH2, hsmall⟩ := upper_edge_parameters hXe (by linarith [hY1]) hB1 hhi
  have henergy := hcore X H ((le_max_left _ _).trans hX) hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
  have h := square_energy_with_upper_edge (squareWindow (windowY X ε))
    (fun m => roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    (by linarith [hY1]) (hroot X H hX1' hlo) hH2 hsmall hL hB4 zero_le_one
    (fun m _ => by
      rw [norm_mul, show ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 from
        Circle.norm_coe _, mul_one]
      exact roughWeight_norm_le_one z m)
    henergy
  convert h using 1
  ring

/-- Page 15 display 52 for the first genuinely rough sum. Combine the
intervals at Y over two with the same cutoff and phase. -/
theorem first_rough_block_clean : type_of% @Prep1121DKLRoughCut.first_rough_block := by
  intro A hA
  obtain ⟨B1, hB1, h1⟩ := block_rough_lower_half A hA
  obtain ⟨B2, _, h2⟩ := block_rough_upper_half_with_edge_clean A hA
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε hε'
  obtain ⟨C2, X2, hC2, _, k2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε hε'
  refine ⟨C1 + C2, max X1 X2, by positivity, hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
  have e1 := k1 X H ((le_max_left _ _).trans hX) hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
  have e2 := k2 X H ((le_max_right _ _).trans hX) hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
  let Y := windowY X ε
  let c (m : ℕ) := roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hint1 := short_sum_sq_intervalIntegrable (squareWindow Y) c H (Y / 4) (Y / 2)
  have hint2 := short_sum_sq_intervalIntegrable (squareWindow Y) c H (Y / 2) Y
  refine le_of_eq_of_le (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm ?_
  rw [add_mul, add_div]
  exact add_le_add e1 e2

/-- Page 15 display 52 for the first sum at every allowed cutoff. The
rough weight is one at cutoff at most two, where the proved small-cutoff
block supplies the same estimate. -/
theorem first_sum_block_clean : type_of% @Prep1121KLRough.first_sum_block := by
  intro A hA
  obtain ⟨B1, hB1, h1⟩ := first_small_block A hA
  obtain ⟨B2, _, h2⟩ := first_rough_block_clean A hA
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε hε'
  obtain ⟨C2, X2, _, _, k2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε hε'
  refine ⟨max C1 C2, max X1 X2, lt_max_of_lt_left hC1, hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose z hz
  have hL : 0 < Real.log X := Real.log_pos (by linarith [hX1.trans ((le_max_left _ _).trans hX)])
  have hC (C : ℝ) (hC : C ≤ max C1 C2) :
      C * H ^ 2 / Real.log X ^ A ≤ max C1 C2 * H ^ 2 / Real.log X ^ A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg H)) (by positivity)
  by_cases hz2 : z ≤ 2
  · simp only [Prep1121DKLRoughCut.roughWeight_eq_one_of_le_two hz2, one_mul]
    exact (k1 X H ((le_max_left _ _).trans hX) hlo hhi α q a hcop hqP hqQ hclose).trans
      (hC C1 (le_max_left _ _))
  · exact (k2 X H ((le_max_right _ _).trans hX) hlo hhi α q a hcop hqP hqQ hclose z
      (lt_of_not_ge hz2) hz).trans (hC C2 (le_max_right _ _))

end LeanLab.KumchevLiu2007.BlockSplit628
