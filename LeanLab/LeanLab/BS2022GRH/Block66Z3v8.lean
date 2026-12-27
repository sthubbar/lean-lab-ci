import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB66AZ3v8
import LeanLab.BS2022GRH.ChunksB66BZ3v8
import LeanLab.BS2022GRH.ChunksB66CZ3v8
import LeanLab.BS2022GRH.ChunksB66DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_66_z3v8 : (1002298.103309 : ℝ) ≤
    ∑ p ∈ (Ico 66000000 67000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 66000000 67000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002298.103310 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66000000) (b := 66050000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66050000) (b := 66100000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66100000) (b := 66150000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66150000) (b := 66200000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66200000) (b := 66250000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66250000) (b := 66300000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66300000) (b := 66350000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66350000) (b := 66400000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66400000) (b := 66450000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66450000) (b := 66500000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66500000) (b := 66550000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66550000) (b := 66600000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66600000) (b := 66650000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66650000) (b := 66700000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66700000) (b := 66750000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66750000) (b := 66800000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66800000) (b := 66850000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66850000) (b := 66900000) (c := 67000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66900000) (b := 66950000) (c := 67000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_66_0_z3v8).1) (add_le_add ((win_66_1_z3v8).1) (add_le_add ((win_66_2_z3v8).1) (add_le_add ((win_66_3_z3v8).1) (add_le_add ((win_66_4_z3v8).1) (add_le_add ((win_66_5_z3v8).1) (add_le_add ((win_66_6_z3v8).1) (add_le_add ((win_66_7_z3v8).1) (add_le_add ((win_66_8_z3v8).1) (add_le_add ((win_66_9_z3v8).1) (add_le_add ((win_66_10_z3v8).1) (add_le_add ((win_66_11_z3v8).1) (add_le_add ((win_66_12_z3v8).1) (add_le_add ((win_66_13_z3v8).1) (add_le_add ((win_66_14_z3v8).1) (add_le_add ((win_66_15_z3v8).1) (add_le_add ((win_66_16_z3v8).1) (add_le_add ((win_66_17_z3v8).1) (add_le_add ((win_66_18_z3v8).1) ((win_66_19_z3v8).1))))))))))))))))))))
    have hc : (1002298.103309 : ℝ) ≤ ((50487.546405796316893 : ℝ) + ((50417.640363698004135 : ℝ) + ((49051.216881894662887 : ℝ) + ((51322.269054174420981 : ℝ) + ((50351.964926379210192 : ℝ) + ((49435.601869138606242 : ℝ) + ((51256.664743379319858 : ℝ) + ((50610.443831139127815 : ℝ) + ((49405.776375609508617 : ℝ) + ((49858.148615114048186 : ℝ) + ((50184.451072911942993 : ℝ) + ((50240.610751533781927 : ℝ) + ((50080.557668296637467 : ℝ) + ((50587.075675897996053 : ℝ) + ((49490.202426796348487 : ℝ) + ((49834.577349936023809 : ℝ) + ((49386.208819392887153 : ℝ) + ((50901.791408086364930 : ℝ) + ((49570.513382506702004 : ℝ) + (49824.841687853859171 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_66_0_z3v8).2) (add_le_add ((win_66_1_z3v8).2) (add_le_add ((win_66_2_z3v8).2) (add_le_add ((win_66_3_z3v8).2) (add_le_add ((win_66_4_z3v8).2) (add_le_add ((win_66_5_z3v8).2) (add_le_add ((win_66_6_z3v8).2) (add_le_add ((win_66_7_z3v8).2) (add_le_add ((win_66_8_z3v8).2) (add_le_add ((win_66_9_z3v8).2) (add_le_add ((win_66_10_z3v8).2) (add_le_add ((win_66_11_z3v8).2) (add_le_add ((win_66_12_z3v8).2) (add_le_add ((win_66_13_z3v8).2) (add_le_add ((win_66_14_z3v8).2) (add_le_add ((win_66_15_z3v8).2) (add_le_add ((win_66_16_z3v8).2) (add_le_add ((win_66_17_z3v8).2) (add_le_add ((win_66_18_z3v8).2) ((win_66_19_z3v8).2))))))))))))))))))))
    have hc : ((50487.546405796319005 : ℝ) + ((50417.640363698006245 : ℝ) + ((49051.216881894664939 : ℝ) + ((51322.269054174423129 : ℝ) + ((50351.964926379212298 : ℝ) + ((49435.601869138608310 : ℝ) + ((51256.664743379322002 : ℝ) + ((50610.443831139129932 : ℝ) + ((49405.776375609510683 : ℝ) + ((49858.148615114050271 : ℝ) + ((50184.451072911945092 : ℝ) + ((50240.610751533784028 : ℝ) + ((50080.557668296639561 : ℝ) + ((50587.075675897998168 : ℝ) + ((49490.202426796350556 : ℝ) + ((49834.577349936025893 : ℝ) + ((49386.208819392889217 : ℝ) + ((50901.791408086367059 : ℝ) + ((49570.513382506704076 : ℝ) + (49824.841687853861255 : ℝ)))))))))))))))))))) ≤ (1002298.103310 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
