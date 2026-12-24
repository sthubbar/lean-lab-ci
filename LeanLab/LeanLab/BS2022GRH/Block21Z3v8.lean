import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB21AZ3v8
import LeanLab.BS2022GRH.ChunksB21BZ3v8
import LeanLab.BS2022GRH.ChunksB21CZ3v8
import LeanLab.BS2022GRH.ChunksB21DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_21_z3v8 : (1001494.439986 : ℝ) ≤
    ∑ p ∈ (Ico 21000000 22000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 21000000 22000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001494.439987 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21000000) (b := 21050000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21050000) (b := 21100000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21100000) (b := 21150000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21150000) (b := 21200000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21200000) (b := 21250000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21250000) (b := 21300000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21300000) (b := 21350000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21350000) (b := 21400000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21400000) (b := 21450000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21450000) (b := 21500000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21500000) (b := 21550000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21550000) (b := 21600000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21600000) (b := 21650000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21650000) (b := 21700000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21700000) (b := 21750000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21750000) (b := 21800000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21800000) (b := 21850000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21850000) (b := 21900000) (c := 22000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21900000) (b := 21950000) (c := 22000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_21_0_z3v8).1) (add_le_add ((win_21_1_z3v8).1) (add_le_add ((win_21_2_z3v8).1) (add_le_add ((win_21_3_z3v8).1) (add_le_add ((win_21_4_z3v8).1) (add_le_add ((win_21_5_z3v8).1) (add_le_add ((win_21_6_z3v8).1) (add_le_add ((win_21_7_z3v8).1) (add_le_add ((win_21_8_z3v8).1) (add_le_add ((win_21_9_z3v8).1) (add_le_add ((win_21_10_z3v8).1) (add_le_add ((win_21_11_z3v8).1) (add_le_add ((win_21_12_z3v8).1) (add_le_add ((win_21_13_z3v8).1) (add_le_add ((win_21_14_z3v8).1) (add_le_add ((win_21_15_z3v8).1) (add_le_add ((win_21_16_z3v8).1) (add_le_add ((win_21_17_z3v8).1) (add_le_add ((win_21_18_z3v8).1) ((win_21_19_z3v8).1))))))))))))))))))))
    have hc : (1001494.439986 : ℝ) ≤ ((50448.736110619059549 : ℝ) + ((49680.123040313025613 : ℝ) + ((50328.046097755912660 : ℝ) + ((49424.252471910732445 : ℝ) + ((49279.298762764608703 : ℝ) + ((51175.937852893253311 : ℝ) + ((49647.412068973895514 : ℝ) + ((50126.884211098283999 : ℝ) + ((49610.532560692732598 : ℝ) + ((51170.511455351444109 : ℝ) + ((49083.949201498757150 : ℝ) + ((50205.206423972330108 : ℝ) + ((49587.133629941133511 : ℝ) + ((50421.628852394141712 : ℝ) + ((50496.094467561366238 : ℝ) + ((50080.565620138232366 : ℝ) + ((49985.983608851293261 : ℝ) + ((49823.703124770581648 : ℝ) + ((51284.130059873620881 : ℝ) + (49634.310364699472650 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_21_0_z3v8).2) (add_le_add ((win_21_1_z3v8).2) (add_le_add ((win_21_2_z3v8).2) (add_le_add ((win_21_3_z3v8).2) (add_le_add ((win_21_4_z3v8).2) (add_le_add ((win_21_5_z3v8).2) (add_le_add ((win_21_6_z3v8).2) (add_le_add ((win_21_7_z3v8).2) (add_le_add ((win_21_8_z3v8).2) (add_le_add ((win_21_9_z3v8).2) (add_le_add ((win_21_10_z3v8).2) (add_le_add ((win_21_11_z3v8).2) (add_le_add ((win_21_12_z3v8).2) (add_le_add ((win_21_13_z3v8).2) (add_le_add ((win_21_14_z3v8).2) (add_le_add ((win_21_15_z3v8).2) (add_le_add ((win_21_16_z3v8).2) (add_le_add ((win_21_17_z3v8).2) (add_le_add ((win_21_18_z3v8).2) ((win_21_19_z3v8).2))))))))))))))))))))
    have hc : ((50448.736110619061684 : ℝ) + ((49680.123040313027714 : ℝ) + ((50328.046097755914789 : ℝ) + ((49424.252471910734535 : ℝ) + ((49279.298762764610787 : ℝ) + ((51175.937852893255474 : ℝ) + ((49647.412068973897613 : ℝ) + ((50126.884211098286118 : ℝ) + ((49610.532560692734694 : ℝ) + ((51170.511455351446271 : ℝ) + ((49083.949201498759224 : ℝ) + ((50205.206423972332229 : ℝ) + ((49587.133629941135606 : ℝ) + ((50421.628852394143841 : ℝ) + ((50496.094467561368370 : ℝ) + ((50080.565620138234480 : ℝ) + ((49985.983608851295371 : ℝ) + ((49823.703124770583750 : ℝ) + ((51284.130059873623045 : ℝ) + (49634.310364699474744 : ℝ)))))))))))))))))))) ≤ (1001494.439987 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
