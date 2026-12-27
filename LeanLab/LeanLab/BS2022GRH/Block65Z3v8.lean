import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB65AZ3v8
import LeanLab.BS2022GRH.ChunksB65BZ3v8
import LeanLab.BS2022GRH.ChunksB65CZ3v8
import LeanLab.BS2022GRH.ChunksB65DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_65_z3v8 : (1000106.21402 : ℝ) ≤
    ∑ p ∈ (Ico 65000000 66000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 65000000 66000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000106.214021 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65000000) (b := 65050000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65050000) (b := 65100000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65100000) (b := 65150000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65150000) (b := 65200000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65200000) (b := 65250000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65250000) (b := 65300000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65300000) (b := 65350000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65350000) (b := 65400000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65400000) (b := 65450000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65450000) (b := 65500000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65500000) (b := 65550000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65550000) (b := 65600000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65600000) (b := 65650000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65650000) (b := 65700000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65700000) (b := 65750000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65750000) (b := 65800000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65800000) (b := 65850000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65850000) (b := 65900000) (c := 66000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 65900000) (b := 65950000) (c := 66000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_65_0_z3v8).1) (add_le_add ((win_65_1_z3v8).1) (add_le_add ((win_65_2_z3v8).1) (add_le_add ((win_65_3_z3v8).1) (add_le_add ((win_65_4_z3v8).1) (add_le_add ((win_65_5_z3v8).1) (add_le_add ((win_65_6_z3v8).1) (add_le_add ((win_65_7_z3v8).1) (add_le_add ((win_65_8_z3v8).1) (add_le_add ((win_65_9_z3v8).1) (add_le_add ((win_65_10_z3v8).1) (add_le_add ((win_65_11_z3v8).1) (add_le_add ((win_65_12_z3v8).1) (add_le_add ((win_65_13_z3v8).1) (add_le_add ((win_65_14_z3v8).1) (add_le_add ((win_65_15_z3v8).1) (add_le_add ((win_65_16_z3v8).1) (add_le_add ((win_65_17_z3v8).1) (add_le_add ((win_65_18_z3v8).1) ((win_65_19_z3v8).1))))))))))))))))))))
    have hc : (1000106.21402 : ℝ) ≤ ((50588.671342527921252 : ℝ) + ((49727.263879456231688 : ℝ) + ((49009.710729976294654 : ℝ) + ((50073.363684295696132 : ℝ) + ((49643.662779280009000 : ℝ) + ((50473.513283912261292 : ℝ) + ((50367.691199866360807 : ℝ) + ((48480.284861622055529 : ℝ) + ((51505.732250212525481 : ℝ) + ((51255.963917888832233 : ℝ) + ((49098.390242020303957 : ℝ) + ((49352.439645636075477 : ℝ) + ((50038.515487714467113 : ℝ) + ((49914.650513893181525 : ℝ) + ((49808.743688030467267 : ℝ) + ((49432.811039558785079 : ℝ) + ((50533.041915046567190 : ℝ) + ((49617.000713662522209 : ℝ) + ((50195.213230700290306 : ℝ) + (50989.549614870018873 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_65_0_z3v8).2) (add_le_add ((win_65_1_z3v8).2) (add_le_add ((win_65_2_z3v8).2) (add_le_add ((win_65_3_z3v8).2) (add_le_add ((win_65_4_z3v8).2) (add_le_add ((win_65_5_z3v8).2) (add_le_add ((win_65_6_z3v8).2) (add_le_add ((win_65_7_z3v8).2) (add_le_add ((win_65_8_z3v8).2) (add_le_add ((win_65_9_z3v8).2) (add_le_add ((win_65_10_z3v8).2) (add_le_add ((win_65_11_z3v8).2) (add_le_add ((win_65_12_z3v8).2) (add_le_add ((win_65_13_z3v8).2) (add_le_add ((win_65_14_z3v8).2) (add_le_add ((win_65_15_z3v8).2) (add_le_add ((win_65_16_z3v8).2) (add_le_add ((win_65_17_z3v8).2) (add_le_add ((win_65_18_z3v8).2) ((win_65_19_z3v8).2))))))))))))))))))))
    have hc : ((50588.671342527923354 : ℝ) + ((49727.263879456233753 : ℝ) + ((49009.710729976296690 : ℝ) + ((50073.363684295698212 : ℝ) + ((49643.662779280011062 : ℝ) + ((50473.513283912263388 : ℝ) + ((50367.691199866362898 : ℝ) + ((48480.284861622057542 : ℝ) + ((51505.732250212527620 : ℝ) + ((51255.963917888834361 : ℝ) + ((49098.390242020305995 : ℝ) + ((49352.439645636077526 : ℝ) + ((50038.515487714469191 : ℝ) + ((49914.650513893183597 : ℝ) + ((49808.743688030469335 : ℝ) + ((49432.811039558787132 : ℝ) + ((50533.041915046569288 : ℝ) + ((49617.000713662524269 : ℝ) + ((50195.213230700292390 : ℝ) + (50989.549614870020989 : ℝ)))))))))))))))))))) ≤ (1000106.214021 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
