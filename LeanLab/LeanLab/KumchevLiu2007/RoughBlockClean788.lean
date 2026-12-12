/-
P0088 pages 7 and 15, hypothesis A2.3 and display 52.
The assembly follows the upper half and the rough block proofs on main.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.UpperHalfLemma34Clean788
import LeanLab.KumchevLiu2007.SPLIT_block_rough_upper_half_corrected
import LeanLab.KumchevLiu2007.RoughBlockSplit628
import LeanLab.KumchevLiu2007.DQThm1CharWiring

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Task628 Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 display 52. Apply the unit first factor estimate to the
upper interior of the square root window. -/
theorem block_rough_upper_half_clean (A : ℝ) (hA : 0 < A) :
    type_of% (block_rough_upper_half_corrected A hA) := by
  obtain ⟨B0, hB0, hlemma⟩ := upper_half_lemma34_unit_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε hεhi => ?_⟩
  have hBpos := hB0.trans_le hB
  obtain ⟨C, x0, hC, _, hbound⟩ := hlemma B hB
  obtain ⟨X0, hX0, hrange⟩ := upper_half_window_parameters B ε x0 hBpos hε hεhi
  refine ⟨C * 2 ^ A, X0, by positivity, hX0, ?_⟩
  intro X H hX hHlo hHhi α q a hcop hqP hqQ hclose z hz2 hz
  let x := windowY X ε / 2
  obtain ⟨hx0, _, hlogx, hlogs, hlog, hsx, hHx, hcut⟩ := hrange X H hX hHlo hHhi
  have hP0 : 0 < Real.log X ^ B :=
    Real.rpow_pos_of_pos (hlogx.trans_le hlogs) _
  have hq0 : 0 < q := by exact_mod_cast hP0.trans hqP
  have hPlo : Real.log x ^ B ≤ Real.log X ^ B :=
    Real.rpow_le_rpow hlogx.le hlogs hBpos.le
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg x).trans hsx
  have hq1 := hPlo.trans hqP.le
  have hq2 := hqQ.trans (div_le_div_of_nonneg_left hH0
    (Real.rpow_pos_of_pos hlogx _) hPlo)
  have hdir := display41_of_minor hq0 hqQ hclose
  have hmain := hbound x H hx0 hsx hHx α q a hcop hq1 hq2 hdir z hz2.le (hz.trans hcut)
  dsimp only [x] at hmain
  rw [show 2 * (windowY X ε / 2) = windowY X ε by ring] at hmain
  refine (upper_half_square_window_integral_le (windowY X ε) H hH0 hHx _).trans (hmain.trans ?_)
  exact upper_half_log_saving C H x (Real.log X) A hC.le hA (hlogx.trans_le hlogs) hlog

/-- P0088 page 15 display 52. Add the terminal interval with the square
window cutoff to the upper interior. -/
theorem block_rough_upper_half_with_edge_clean (A : ℝ) (hA : 0 < A) :
    type_of% (block_rough_upper_half_with_edge A hA) := by
  obtain ⟨B0, hB0, hleaf⟩ := block_rough_upper_half_clean A hA
  refine ⟨max B0 (max 1 (A / 4)), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε'
  obtain ⟨C, X0, hC, hX0, hcore⟩ := hleaf B ((le_max_left _ _).trans hB) ε hε hε'
  obtain ⟨X1, hX1, hroot⟩ := Task628.block_root_eventually B ε hε
  refine ⟨C + 4, max X0 (max X1 (Real.exp 2)), by positivity,
    hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX3 := hX1.trans hX1'
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith) (by linarith)
  have hB1 : 1 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  obtain ⟨hL, hH2, hsmall⟩ := upper_edge_parameters hXe (by linarith [hY1]) hB1 hhi
  have hB4 : A / 4 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have henergy := hcore X H hX0' hlo hhi α q a hcop hqP hqQ hclose z hz2 hz

  have h := square_energy_with_upper_edge (squareWindow (windowY X ε))
    (fun m => roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    (by linarith [hY1]) (hroot X H hX1' hlo) hH2 hsmall hL hB4 zero_le_one
    (fun m _ => by
      rw [norm_mul, show ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 from
        Circle.norm_coe _, mul_one]
      exact roughWeight_norm_le_one z m) henergy
  convert h using 1
  ring

/-- P0088 page 15 display 52. The first rough block follows from the two
short square halves and the small cutoff estimate. -/
theorem first_sum_block_clean (A : ℝ) (hA : 0 < A) :
    type_of% (first_sum_block A hA) := by
  obtain ⟨BL, hBL, hLower⟩ := block_rough_lower_half A hA
  obtain ⟨BU, hBU, hUpper⟩ := block_rough_upper_half_with_edge_clean A hA
  obtain ⟨BS, hBS, hSmall⟩ := first_small_block A hA
  refine ⟨max BL (max BU BS), hBL.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε'
  obtain ⟨CL, XL, hCL, hXL, hLo⟩ := hLower B ((le_max_left _ _).trans hB) ε hε hε'
  obtain ⟨CU, XU, hCU, _, hUp⟩ := hUpper B
    ((le_max_left _ _).trans ((le_max_right _ _).trans hB)) ε hε hε'
  obtain ⟨CS, XS, hCS, _, hSm⟩ := hSmall B
    ((le_max_right _ _).trans ((le_max_right _ _).trans hB)) ε hε hε'
  refine ⟨CL + CU + CS, max XL (max XU XS), by positivity, hXL.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose z hz
  have hXL' : XL ≤ X := (le_max_left _ _).trans hX
  have hXU : XU ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXS : XS ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hL : 0 < Real.log X := Real.log_pos (by linarith [hXL.trans hXL'])
  have hscale : 0 ≤ H ^ 2 / Real.log X ^ A := by positivity
  by_cases hz2 : z ≤ 2
  · simp only [Eq33RouteD.roughWeight_eq_one_of_le_two z hz2, one_mul]
    calc
      _ ≤ CS * H ^ 2 / Real.log X ^ A := hSm X H hXS hlo hhi α q a hcop hqP hqQ hclose
      _ = CS * (H ^ 2 / Real.log X ^ A) := by ring
      _ ≤ (CL + CU + CS) * (H ^ 2 / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hscale
      _ = _ := by ring
  · have hLw := hLo X H hXL' hlo hhi α q a hcop hqP hqQ hclose z (lt_of_not_ge hz2) hz
    have hUw := hUp X H hXU hlo hhi α q a hcop hqP hqQ hclose z (lt_of_not_ge hz2) hz
    let c : ℕ → ℂ := fun m => roughWeight z m *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
    have hLeft := short_sum_sq_intervalIntegrable (squareWindow (windowY X ε)) c H
      (windowY X ε / 4) (windowY X ε / 2)
    have hRight := short_sum_sq_intervalIntegrable (squareWindow (windowY X ε)) c H
      (windowY X ε / 2) (windowY X ε)
    change (∫ t in windowY X ε / 4..windowY X ε,
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hLeft hRight]
    calc
      _ ≤ CL * H ^ 2 / Real.log X ^ A + CU * H ^ 2 / Real.log X ^ A := add_le_add hLw hUw
      _ = (CL + CU) * (H ^ 2 / Real.log X ^ A) := by ring
      _ ≤ (CL + CU + CS) * (H ^ 2 / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hscale
      _ = _ := by ring

/-- P0088 page 7 hypothesis A2.3 and page 15 display 52. The complete
bulk bound follows from the first and second rough block estimates. -/
theorem rough_block_bulk_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Task628.rough_block_bulk A hA) :=
  DQThm1Char.rough_block_bulk_of_sums first_sum_block_clean second_sum_block_of_dyadic A hA

/-- P0088 pages 7 and 8, hypothesis A2.3 in the form needed for Gallagher's
lemma after display 31. Add the initial interval to the bulk estimate
with the proved prefix bound. -/
theorem rough_block_energy_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Task628.rough_block_energy A hA) := by
  obtain ⟨B0, hB0, hb⟩ := rough_block_bulk_clean A hA
  refine ⟨max B0 (A + 2), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε
  obtain ⟨C, X0, hC, hX0, hb⟩ := hb B ((le_max_left _ _).trans hB) ε hε
  obtain ⟨X1, hX1, hroot⟩ := block_root_eventually B ε hε
  refine ⟨4 + C, max X0 X1, by positivity, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α hα
  have hx0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hx1 : X1 ≤ X := (le_max_right _ _).trans hX
  have hX3 : 3 ≤ X := hX1.trans hx1
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith) _
  have hB' : A + 2 ≤ 4 * B := by linarith [le_trans (le_max_right B0 (A + 2)) hB]
  have hi := block_initial_energy (α := α) hX3 hY (hroot X H hx1 hlo) hB' hhi
  have hm := hb X H hx0 hlo hhi α hα
  calc
    _ ≤ 4 * H ^ 2 / Real.log X ^ (A + 2) + C * H ^ 2 / Real.log X ^ (A + 2) :=
      add_le_add hi hm
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
