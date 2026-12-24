import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB15AZ3v8
import LeanLab.BS2022GRH.ChunksB15BZ3v8
import LeanLab.BS2022GRH.ChunksB15CZ3v8
import LeanLab.BS2022GRH.ChunksB15DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_15_z3v8 : (1000423.849383 : ℝ) ≤
    ∑ p ∈ (Ico 15000000 16000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 15000000 16000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000423.849384 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15000000) (b := 15050000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15050000) (b := 15100000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15100000) (b := 15150000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15150000) (b := 15200000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15200000) (b := 15250000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15250000) (b := 15300000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15300000) (b := 15350000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15350000) (b := 15400000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15400000) (b := 15450000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15450000) (b := 15500000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15500000) (b := 15550000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15550000) (b := 15600000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15600000) (b := 15650000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15650000) (b := 15700000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15700000) (b := 15750000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15750000) (b := 15800000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15800000) (b := 15850000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15850000) (b := 15900000) (c := 16000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15900000) (b := 15950000) (c := 16000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_15_0_z3v8).1) (add_le_add ((win_15_1_z3v8).1) (add_le_add ((win_15_2_z3v8).1) (add_le_add ((win_15_3_z3v8).1) (add_le_add ((win_15_4_z3v8).1) (add_le_add ((win_15_5_z3v8).1) (add_le_add ((win_15_6_z3v8).1) (add_le_add ((win_15_7_z3v8).1) (add_le_add ((win_15_8_z3v8).1) (add_le_add ((win_15_9_z3v8).1) (add_le_add ((win_15_10_z3v8).1) (add_le_add ((win_15_11_z3v8).1) (add_le_add ((win_15_12_z3v8).1) (add_le_add ((win_15_13_z3v8).1) (add_le_add ((win_15_14_z3v8).1) (add_le_add ((win_15_15_z3v8).1) (add_le_add ((win_15_16_z3v8).1) (add_le_add ((win_15_17_z3v8).1) (add_le_add ((win_15_18_z3v8).1) ((win_15_19_z3v8).1))))))))))))))))))))
    have hc : (1000423.849383 : ℝ) ≤ ((50154.069617806013254 : ℝ) + ((49949.292952502659263 : ℝ) + ((49645.186825031885887 : ℝ) + ((49803.860138274121578 : ℝ) + ((50128.067211815971575 : ℝ) + ((50352.993037138677498 : ℝ) + ((50114.802531207012657 : ℝ) + ((48966.250869239833792 : ℝ) + ((49290.338416328141972 : ℝ) + ((50409.151045253586815 : ℝ) + ((50733.568072156858143 : ℝ) + ((50345.949184002255791 : ℝ) + ((50007.849391928044421 : ℝ) + ((50150.034120247898947 : ℝ) + ((49944.267549050507468 : ℝ) + ((49489.760187246593948 : ℝ) + ((50477.320756580267988 : ℝ) + ((50321.026004667316603 : ℝ) + ((49700.417506316300229 : ℝ) + (50439.643966681648070 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_15_0_z3v8).2) (add_le_add ((win_15_1_z3v8).2) (add_le_add ((win_15_2_z3v8).2) (add_le_add ((win_15_3_z3v8).2) (add_le_add ((win_15_4_z3v8).2) (add_le_add ((win_15_5_z3v8).2) (add_le_add ((win_15_6_z3v8).2) (add_le_add ((win_15_7_z3v8).2) (add_le_add ((win_15_8_z3v8).2) (add_le_add ((win_15_9_z3v8).2) (add_le_add ((win_15_10_z3v8).2) (add_le_add ((win_15_11_z3v8).2) (add_le_add ((win_15_12_z3v8).2) (add_le_add ((win_15_13_z3v8).2) (add_le_add ((win_15_14_z3v8).2) (add_le_add ((win_15_15_z3v8).2) (add_le_add ((win_15_16_z3v8).2) (add_le_add ((win_15_17_z3v8).2) (add_le_add ((win_15_18_z3v8).2) ((win_15_19_z3v8).2))))))))))))))))))))
    have hc : ((50154.069617806015334 : ℝ) + ((49949.292952502661334 : ℝ) + ((49645.186825031887945 : ℝ) + ((49803.860138274123642 : ℝ) + ((50128.067211815973652 : ℝ) + ((50352.993037138679584 : ℝ) + ((50114.802531207014733 : ℝ) + ((48966.250869239835820 : ℝ) + ((49290.338416328144013 : ℝ) + ((50409.151045253588902 : ℝ) + ((50733.568072156860243 : ℝ) + ((50345.949184002257874 : ℝ) + ((50007.849391928046490 : ℝ) + ((50150.034120247901021 : ℝ) + ((49944.267549050509533 : ℝ) + ((49489.760187246595995 : ℝ) + ((50477.320756580270074 : ℝ) + ((50321.026004667318683 : ℝ) + ((49700.417506316302283 : ℝ) + (50439.643966681650154 : ℝ)))))))))))))))))))) ≤ (1000423.849384 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
