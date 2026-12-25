import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB96AZ3v8
import LeanLab.BS2022GRH.ChunksB96BZ3v8
import LeanLab.BS2022GRH.ChunksB96CZ3v8
import LeanLab.BS2022GRH.ChunksB96DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_96_z3v8 : (999485.376804 : ℝ) ≤
    ∑ p ∈ (Ico 96000000 97000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 96000000 97000000).filter Nat.Prime, log (p : ℝ)) ≤ 999485.376805 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96000000) (b := 96050000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96050000) (b := 96100000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96100000) (b := 96150000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96150000) (b := 96200000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96200000) (b := 96250000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96250000) (b := 96300000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96300000) (b := 96350000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96350000) (b := 96400000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96400000) (b := 96450000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96450000) (b := 96500000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96500000) (b := 96550000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96550000) (b := 96600000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96600000) (b := 96650000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96650000) (b := 96700000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96700000) (b := 96750000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96750000) (b := 96800000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96800000) (b := 96850000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96850000) (b := 96900000) (c := 97000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 96900000) (b := 96950000) (c := 97000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_96_0_z3v8).1) (add_le_add ((win_96_1_z3v8).1) (add_le_add ((win_96_2_z3v8).1) (add_le_add ((win_96_3_z3v8).1) (add_le_add ((win_96_4_z3v8).1) (add_le_add ((win_96_5_z3v8).1) (add_le_add ((win_96_6_z3v8).1) (add_le_add ((win_96_7_z3v8).1) (add_le_add ((win_96_8_z3v8).1) (add_le_add ((win_96_9_z3v8).1) (add_le_add ((win_96_10_z3v8).1) (add_le_add ((win_96_11_z3v8).1) (add_le_add ((win_96_12_z3v8).1) (add_le_add ((win_96_13_z3v8).1) (add_le_add ((win_96_14_z3v8).1) (add_le_add ((win_96_15_z3v8).1) (add_le_add ((win_96_16_z3v8).1) (add_le_add ((win_96_17_z3v8).1) (add_le_add ((win_96_18_z3v8).1) ((win_96_19_z3v8).1))))))))))))))))))))
    have hc : (999485.376804 : ℝ) ≤ ((49240.337986182230801 : ℝ) + ((49407.158880947442000 : ℝ) + ((49996.745529013669838 : ℝ) + ((49906.241616100628399 : ℝ) + ((49337.828523412034920 : ℝ) + ((50111.286506735114086 : ℝ) + ((50241.390885322839874 : ℝ) + ((50150.896010852234326 : ℝ) + ((50023.606141096674097 : ℝ) + ((49914.720731401809760 : ℝ) + ((49180.720308526981999 : ℝ) + ((50542.644697446075773 : ℝ) + ((50966.954720728336365 : ℝ) + ((50398.401091855056123 : ℝ) + ((49314.955632763797815 : ℝ) + ((50364.451643415884530 : ℝ) + ((49777.428880211046915 : ℝ) + ((49521.384616555119302 : ℝ) + ((49964.128037977244083 : ℝ) + (51124.094364233579744 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_96_0_z3v8).2) (add_le_add ((win_96_1_z3v8).2) (add_le_add ((win_96_2_z3v8).2) (add_le_add ((win_96_3_z3v8).2) (add_le_add ((win_96_4_z3v8).2) (add_le_add ((win_96_5_z3v8).2) (add_le_add ((win_96_6_z3v8).2) (add_le_add ((win_96_7_z3v8).2) (add_le_add ((win_96_8_z3v8).2) (add_le_add ((win_96_9_z3v8).2) (add_le_add ((win_96_10_z3v8).2) (add_le_add ((win_96_11_z3v8).2) (add_le_add ((win_96_12_z3v8).2) (add_le_add ((win_96_13_z3v8).2) (add_le_add ((win_96_14_z3v8).2) (add_le_add ((win_96_15_z3v8).2) (add_le_add ((win_96_16_z3v8).2) (add_le_add ((win_96_17_z3v8).2) (add_le_add ((win_96_18_z3v8).2) ((win_96_19_z3v8).2))))))))))))))))))))
    have hc : ((49240.337986182232868 : ℝ) + ((49407.158880947444073 : ℝ) + ((49996.745529013671936 : ℝ) + ((49906.241616100630493 : ℝ) + ((49337.828523412036991 : ℝ) + ((50111.286506735116188 : ℝ) + ((50241.390885322841982 : ℝ) + ((50150.896010852236430 : ℝ) + ((50023.606141096676196 : ℝ) + ((49914.720731401811855 : ℝ) + ((49180.720308526984062 : ℝ) + ((50542.644697446077894 : ℝ) + ((50966.954720728338503 : ℝ) + ((50398.401091855058237 : ℝ) + ((49314.955632763799884 : ℝ) + ((50364.451643415886642 : ℝ) + ((49777.428880211049003 : ℝ) + ((49521.384616555121380 : ℝ) + ((49964.128037977246179 : ℝ) + (51124.094364233581889 : ℝ)))))))))))))))))))) ≤ (999485.376805 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
