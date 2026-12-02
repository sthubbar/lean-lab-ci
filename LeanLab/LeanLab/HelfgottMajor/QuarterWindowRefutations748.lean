import LeanLab.HelfgottMajor.QuarterWindowCount748
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_order_upper_lower_half

/-! Four disk tests for the negative windows. AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor

/-- The circle enclosure for the first quarter implies the negation of its sealed bound. -/
theorem first_quarter_refuted_of_disk (χ : DirichletCharacter ℂ 11) :
    let c : ℂ := ⟨1 / 2, -1.23119⟩
    (∀ z ∈ Metric.sphere c (1 / 1024), ‖χ.LFunction c‖ < ‖χ.LFunction z‖) →
      ¬ (type_of% @Decomp431a.negative_bottom_order_lower_half_first_quarter) := by
  dsimp only
  intro hcircle claim
  have hbad := window_count_exceeds_budget_of_disk χ (a := -(5 / 4)) (b := -(39 / 32)) (T := 5 / 4)
    (B := (0.15 * Real.log 11 + 3.389) / 32) (by norm_num : (0 : ℝ) < 1 / 1024)
    (c := ⟨1 / 2, -1.23119⟩) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11)]) hcircle
  exact (not_le_of_gt hbad) (claim 11 χ (5 / 4))

/-- The circle enclosure for the second quarter implies the negation of its sealed bound. -/
theorem second_quarter_refuted_of_disk (χ : DirichletCharacter ℂ 28) :
    let c : ℂ := ⟨1 / 2, -1.20418⟩
    (∀ z ∈ Metric.sphere c (1 / 1024), ‖χ.LFunction c‖ < ‖χ.LFunction z‖) →
      ¬ (type_of% @Decomp431a.negative_bottom_order_lower_half_second_quarter) := by
  dsimp only
  intro hcircle claim
  have hbad := window_count_exceeds_budget_of_disk χ (a := -(39 / 32)) (b := -(19 / 16)) (T := 5 / 4)
    (B := (0.15 * Real.log 28 + 3.389) / 32) (by norm_num : (0 : ℝ) < 1 / 1024)
    (c := ⟨1 / 2, -1.20418⟩) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 28)]) hcircle
  exact (not_le_of_gt hbad) (claim 28 χ (5 / 4))

/-- The circle enclosure for the third quarter implies the negation of its sealed bound. -/
theorem third_quarter_refuted_of_disk (χ : DirichletCharacter ℂ 37) :
    let c : ℂ := ⟨1 / 2, -1.16523⟩
    (∀ z ∈ Metric.sphere c (1 / 1024), ‖χ.LFunction c‖ < ‖χ.LFunction z‖) →
      ¬ (type_of% @Decomp431a.negative_bottom_order_lower_half_third_quarter) := by
  dsimp only
  intro hcircle claim
  have hbad := window_count_exceeds_budget_of_disk χ (a := -(19 / 16)) (b := -(37 / 32)) (T := 5 / 4)
    (B := (0.15 * Real.log 37 + 3.389) / 32) (by norm_num : (0 : ℝ) < 1 / 1024)
    (c := ⟨1 / 2, -1.16523⟩) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 37)]) hcircle
  exact (not_le_of_gt hbad) (claim 37 χ (5 / 4))

/-- The circle enclosure for the fourth quarter implies the negation of its sealed bound. -/
theorem fourth_quarter_refuted_of_disk (χ : DirichletCharacter ℂ 39) :
    let c : ℂ := ⟨1 / 2, -1.13662⟩
    (∀ z ∈ Metric.sphere c (1 / 1024), ‖χ.LFunction c‖ < ‖χ.LFunction z‖) →
      ¬ (type_of% @Decomp431a.negative_bottom_order_lower_half_fourth_quarter) := by
  dsimp only
  intro hcircle claim
  have hbad := window_count_exceeds_budget_of_disk χ (a := -(37 / 32)) (b := -(9 / 8)) (T := 5 / 4)
    (B := (0.15 * Real.log 39 + 3.389) / 32) (by norm_num : (0 : ℝ) < 1 / 1024)
    (c := ⟨1 / 2, -1.13662⟩) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 39)]) hcircle
  exact (not_le_of_gt hbad) (claim 39 χ (5 / 4))

end LeanLab.HelfgottMajor
