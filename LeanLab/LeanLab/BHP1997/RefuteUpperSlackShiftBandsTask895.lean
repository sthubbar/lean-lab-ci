/-
P0069 page 3. Every band of the lab's modulus-one transfer has a
fixed positive shift that admits the checked spike.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.RefuteUpperSlackTransferTask794
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_middle
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_right
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_upper
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_upper_left
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_upper_right

namespace LeanLab.BHP1997.DecompC165d
open DecompC165b

/-- The same modulus-one counterexample refutes all sealed subranges.
Each fixed shift used below lies in the corresponding band. -/
theorem slack_transfer_modulus_one_bands_false_task895 :
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_long_windows) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_lower) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_upper) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle_right) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_right) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left_left) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left_right) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_right_lower) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_right_upper) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_upper_left) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_upper_right) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_upper_left_lower) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_upper_left_upper) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_upper_right_lower) ∧
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087_short_windows_upper_right_upper) := by
  refine ⟨?short, ?long, ?lower, ?middle, ?upper, ?middleLeft, ?middleRight,
    ?middleLeftLeft, ?middleLeftRight, ?middleLeftLeftLeft, ?middleLeftLeftRight,
    ?middleLeftRightLower, ?middleLeftRightUpper, ?upperLeft, ?upperRight,
    ?upperLeftLower, ?upperLeftUpper, ?upperRightLower, ?upperRightUpper⟩
  case' short => let κ : ℝ := 1
  case' long => let κ : ℝ := 1
  case' lower => let κ : ℝ := 1 / 3
  case' middle => let κ : ℝ := 1 / 3
  case' upper => let κ : ℝ := 1
  case' middleLeft => let κ : ℝ := 1 / 3
  case' middleRight => let κ : ℝ := 1 / 2
  case' middleLeftLeft => let κ : ℝ := 1 / 3
  case' middleLeftRight => let κ : ℝ := 1 / 2
  case' middleLeftLeftLeft => let κ : ℝ := 1 / 3
  case' middleLeftLeftRight => let κ : ℝ := 3 / 8
  case' middleLeftRightLower => let κ : ℝ := 5 / 12
  case' middleLeftRightUpper => let κ : ℝ := 1 / 2
  case' upperLeft => let κ : ℝ := 3 / 4
  case' upperRight => let κ : ℝ := 1
  case' upperLeftLower => let κ : ℝ := 3 / 4
  case' upperLeftUpper => let κ : ℝ := 3 / 4
  case' upperRightLower => let κ : ℝ := 5 / 6
  case' upperRightUpper => let κ : ℝ := 1
  all_goals
    intro h
    have hκ : 0 < κ := by dsimp [κ]; norm_num
    obtain ⟨δ, hδ, hdist, hbad⟩ :=
      slack_transfer_spike_centered_fixed_shift_false_task895 hκ
    obtain ⟨C, hC⟩ := h (ω := fun _ => 1) (ε := 9 / 20) hδ slackTransferSpike hdist
      (A := 1) (by norm_num)
    apply hbad
    refine ⟨C, fun x hx hx4 => ?_⟩
    have hx0 : 0 < x := by linarith
    have hQ : 0 ≤ (sieveQ (9 / 20) x : ℝ) := Nat.cast_nonneg _
    have hWindow := hC x hx 1 le_rfl le_rfl
      (κ * (sieveQ (9 / 20) x : ℝ) / x ^ (11 / 20 + (9 / 20 : ℝ)))
    dsimp only at hWindow ⊢
    simp only [show (11 / 20 + (9 / 20 : ℝ)) = 1 by norm_num, Real.rpow_one,
      Nat.cast_one, one_mul, mul_one] at hWindow ⊢
    apply hWindow
    all_goals
      dsimp only [κ]
      field_simp (disch := positivity)
      nlinarith [mul_nonneg hx0.le hQ]

end LeanLab.BHP1997.DecompC165d
