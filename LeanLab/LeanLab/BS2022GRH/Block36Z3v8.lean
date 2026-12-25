import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB36AZ3v8
import LeanLab.BS2022GRH.ChunksB36BZ3v8
import LeanLab.BS2022GRH.ChunksB36CZ3v8
import LeanLab.BS2022GRH.ChunksB36DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_36_z3v8 : (998813.882373 : ℝ) ≤
    ∑ p ∈ (Ico 36000000 37000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 36000000 37000000).filter Nat.Prime, log (p : ℝ)) ≤ 998813.882374 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36000000) (b := 36050000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36050000) (b := 36100000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36100000) (b := 36150000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36150000) (b := 36200000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36200000) (b := 36250000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36250000) (b := 36300000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36300000) (b := 36350000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36350000) (b := 36400000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36400000) (b := 36450000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36450000) (b := 36500000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36500000) (b := 36550000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36550000) (b := 36600000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36600000) (b := 36650000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36650000) (b := 36700000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36700000) (b := 36750000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36750000) (b := 36800000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36800000) (b := 36850000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36850000) (b := 36900000) (c := 37000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 36900000) (b := 36950000) (c := 37000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_36_0_z3v8).1) (add_le_add ((win_36_1_z3v8).1) (add_le_add ((win_36_2_z3v8).1) (add_le_add ((win_36_3_z3v8).1) (add_le_add ((win_36_4_z3v8).1) (add_le_add ((win_36_5_z3v8).1) (add_le_add ((win_36_6_z3v8).1) (add_le_add ((win_36_7_z3v8).1) (add_le_add ((win_36_8_z3v8).1) (add_le_add ((win_36_9_z3v8).1) (add_le_add ((win_36_10_z3v8).1) (add_le_add ((win_36_11_z3v8).1) (add_le_add ((win_36_12_z3v8).1) (add_le_add ((win_36_13_z3v8).1) (add_le_add ((win_36_14_z3v8).1) (add_le_add ((win_36_15_z3v8).1) (add_le_add ((win_36_16_z3v8).1) (add_le_add ((win_36_17_z3v8).1) (add_le_add ((win_36_18_z3v8).1) ((win_36_19_z3v8).1))))))))))))))))))))
    have hc : (998813.882373 : ℝ) ≤ ((50250.386195300104608 : ℝ) + ((50045.616360812450460 : ℝ) + ((50275.817061055398462 : ℝ) + ((49009.340640963801644 : ℝ) + ((50092.350228911434602 : ℝ) + ((51071.075495593045903 : ℝ) + ((50344.000460716747743 : ℝ) + ((49512.299953075815937 : ℝ) + ((49759.972333832633347 : ℝ) + ((50477.779787589040646 : ℝ) + ((49854.877041623613297 : ℝ) + ((50137.440471607494091 : ℝ) + ((49601.451765753457559 : ℝ) + ((49587.917165721787961 : ℝ) + ((49243.431368514673113 : ℝ) + ((50971.856275096509351 : ℝ) + ((49390.477223969483260 : ℝ) + ((49411.739849520123046 : ℝ) + ((49380.778710074394961 : ℝ) + (50395.273983800969608 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_36_0_z3v8).2) (add_le_add ((win_36_1_z3v8).2) (add_le_add ((win_36_2_z3v8).2) (add_le_add ((win_36_3_z3v8).2) (add_le_add ((win_36_4_z3v8).2) (add_le_add ((win_36_5_z3v8).2) (add_le_add ((win_36_6_z3v8).2) (add_le_add ((win_36_7_z3v8).2) (add_le_add ((win_36_8_z3v8).2) (add_le_add ((win_36_9_z3v8).2) (add_le_add ((win_36_10_z3v8).2) (add_le_add ((win_36_11_z3v8).2) (add_le_add ((win_36_12_z3v8).2) (add_le_add ((win_36_13_z3v8).2) (add_le_add ((win_36_14_z3v8).2) (add_le_add ((win_36_15_z3v8).2) (add_le_add ((win_36_16_z3v8).2) (add_le_add ((win_36_17_z3v8).2) (add_le_add ((win_36_18_z3v8).2) ((win_36_19_z3v8).2))))))))))))))))))))
    have hc : ((50250.386195300106752 : ℝ) + ((50045.616360812452595 : ℝ) + ((50275.817061055400607 : ℝ) + ((49009.340640963803735 : ℝ) + ((50092.350228911436738 : ℝ) + ((51071.075495593048081 : ℝ) + ((50344.000460716749890 : ℝ) + ((49512.299953075818049 : ℝ) + ((49759.972333832635468 : ℝ) + ((50477.779787589042798 : ℝ) + ((49854.877041623615422 : ℝ) + ((50137.440471607496228 : ℝ) + ((49601.451765753459673 : ℝ) + ((49587.917165721790074 : ℝ) + ((49243.431368514675212 : ℝ) + ((50971.856275096511523 : ℝ) + ((49390.477223969485365 : ℝ) + ((49411.739849520125152 : ℝ) + ((49380.778710074397065 : ℝ) + (50395.273983800971755 : ℝ)))))))))))))))))))) ≤ (998813.882374 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
