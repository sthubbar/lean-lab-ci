/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_square_character_relative_energy
import LeanLab.KumchevLiu2007.SquareWindowPrefix628
import LeanLab.KumchevLiu2007.BlockSquareCoefficient628
import LeanLab.KumchevLiu2007.BlockRoughEdge628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 6 before display 20. Apply the Saffari Vaughan transfer to
one relative character sum from corrected A2.2. The contribution from
before Y over four is absorbed by counting squares and using H at most
Y times P to the minus fourth.
CONDITIONAL ON block_square_character_relative_energy. -/
theorem block_square_character_short_energy :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ t in (windowY X ε / 4 - (q : ℝ) * (H / Real.log X ^ B) / 2)..windowY X ε,
              ‖∑ m ∈ (squareWindow (windowY X ε)).filter
                  (fun m : ℕ => t < (m : ℝ) ^ 2 ∧
                    (m : ℝ) ^ 2 ≤ t + (q : ℝ) * (H / Real.log X ^ B) / 2),
                (roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
                  (if χ = 1 then ((f2Weight
                      (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                   else 0))‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C, X0, hC, hrel⟩ := block_square_character_relative_energy B hB ε hε hε'
  obtain ⟨X1, hX13, hroot⟩ := Task628.block_root_eventually (5 * B / 4) ε hε
  obtain ⟨X2, hcoeff⟩ := eventual_square_defect_bound B ε hB hε hε'
  refine ⟨81 + 1728 * C, max X0 (max X1 X2), by positivity, ?_⟩
  intro X H hX hlo hhi q hq hqP χ
  have hX1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX3 : 3 ≤ X := hX13.trans hX1
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  let Y := windowY X ε
  let P := Real.log X ^ B
  let R := (q : ℝ) * (H / P)
  let w := R / 2
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let S := squareWindow Y
  let c : ℕ → ℂ := fun m => roughWeight z m * χ m -
      (if χ = 1 then (f2Weight z m : ℂ) else 0)
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hH : 0 < H := (mul_pos (Real.rpow_pos_of_pos hXpos _) (zpow_pos hP _)).trans_le hlo
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hR : 0 < R := mul_pos (by linarith) (div_pos hH hP)
  have hw : 0 < w := by dsimp [w]; positivity
  have hwR : w ≤ R := by dsimp [w]; linarith
  have hP1 : 1 ≤ P := by
    have h1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).mpr
      ((by have := Real.exp_one_lt_d9; norm_num at this; linarith : Real.exp 1 ≤ 3).trans hX3)
    exact Real.one_le_rpow h1 hB.le
  have hpinv : P ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hSH : R ≤ H := by
    dsimp [R]
    rw [← mul_div_assoc, div_le_iff₀ hP]
    exact (mul_le_mul_of_nonneg_right hqP hH.le).trans_eq (mul_comm P H)
  have hRY : R ≤ Y := (hSH.trans hhi).trans
    ((mul_le_mul_of_nonneg_left hpinv hY.le).trans_eq (mul_one _))
  have hR_pow : R / Y ≤ P ^ (-4 : ℤ) := by
    rw [div_le_iff₀ hY, mul_comm]
    exact hSH.trans hhi
  have hLog : (Real.log X ^ (5 * B / 4)) ^ (-4 : ℤ) * P = P ^ (-4 : ℤ) := by
    dsimp [P]
    rw [← Real.rpow_intCast, ← Real.rpow_mul hL.le, ← Real.rpow_intCast,
      ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
    push_cast
    congr 1
    ring
  have hRoot : Real.sqrt Y ≤ R := by
    have h := hroot X (H / P) hX1 (by
      rw [le_div_iff₀ hP, mul_assoc, hLog]
      exact hlo)
    exact h.trans ((one_mul (H / P)).symm ▸ mul_le_mul_of_nonneg_right hq' (div_pos hH hP).le)
  have hS (m : ℕ) (hm : m ∈ S) : Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ Y := by
    have hm' := (Finset.mem_filter.mp hm).2
    exact ⟨hm'.1, le_trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hm'.2.le 2) (Real.sq_sqrt hY.le).le⟩
  have hLow := square_lower_edge S c hY hw.le (by norm_num : (0 : ℝ) ≤ 3)
    (fun m hm => (hS m hm).1) (fun m hm => hcoeff X hX2 χ m hm)
  have hScale : w * ((w / Real.sqrt Y + 2) * 3) ^ 2 ≤ 81 * R ^ 2 * P ^ (-4 : ℤ) := by
    have hs : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
    have hn : 1 ≤ R / Real.sqrt Y := (le_div_iff₀ hs).mpr (by simpa using hRoot)
    have hwdiv : w / Real.sqrt Y ≤ R / Real.sqrt Y := div_le_div_of_nonneg_right hwR hs.le
    have hsize : (w / Real.sqrt Y + 2) * 3 ≤ 9 * (R / Real.sqrt Y) := by linarith
    calc
      _ ≤ R * (9 * (R / Real.sqrt Y)) ^ 2 :=
        mul_le_mul hwR (pow_le_pow_left₀ (by positivity) hsize 2) (sq_nonneg _) hR.le
      _ = 81 * R ^ 2 * (R / Y) := by
        rw [mul_pow, div_pow, Real.sq_sqrt hY.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR_pow (by positivity)
  have hInterior := finite_square_window_interior_transfer S c hY hR hRY
    (show 0 ≤ C * R ^ 2 * P ^ (-4 : ℤ) by positivity) (fun m hm => (hS m hm).2)
    (fun δ hδ hδ' => hrel X H ((le_max_left _ _).trans hX) hlo hhi q hq hqP χ δ hδ hδ')
  change (∫ t in (Y / 4 - w)..Y,
    ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + w), c m‖ ^ 2) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Eq33RouteD.short_sum_sq_intervalIntegrable S c w (Y / 4 - w) (Y / 4))
    (Eq33RouteD.short_sum_sq_intervalIntegrable S c w (Y / 4) Y)]
  calc
    _ ≤ 81 * R ^ 2 * P ^ (-4 : ℤ) + 1728 * (C * R ^ 2 * P ^ (-4 : ℤ)) :=
      add_le_add (hLow.trans hScale) hInterior
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
