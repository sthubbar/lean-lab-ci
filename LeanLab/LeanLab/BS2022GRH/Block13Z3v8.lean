import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB13AZ3v8
import LeanLab.BS2022GRH.ChunksB13BZ3v8
import LeanLab.BS2022GRH.ChunksB13CZ3v8
import LeanLab.BS2022GRH.ChunksB13DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_13_z3v8 : (998623.49208 : ℝ) ≤
    ∑ p ∈ (Ico 13000000 14000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 13000000 14000000).filter Nat.Prime, log (p : ℝ)) ≤ 998623.492081 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13000000) (b := 13050000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13050000) (b := 13100000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13100000) (b := 13150000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13150000) (b := 13200000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13200000) (b := 13250000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13250000) (b := 13300000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13300000) (b := 13350000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13350000) (b := 13400000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13400000) (b := 13450000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13450000) (b := 13500000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13500000) (b := 13550000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13550000) (b := 13600000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13600000) (b := 13650000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13650000) (b := 13700000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13700000) (b := 13750000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13750000) (b := 13800000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13800000) (b := 13850000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13850000) (b := 13900000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13900000) (b := 13950000) (c := 14000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_13_0_z3v8).1) (add_le_add ((win_13_1_z3v8).1) (add_le_add ((win_13_2_z3v8).1) (add_le_add ((win_13_3_z3v8).1) (add_le_add ((win_13_4_z3v8).1) (add_le_add ((win_13_5_z3v8).1) (add_le_add ((win_13_6_z3v8).1) (add_le_add ((win_13_7_z3v8).1) (add_le_add ((win_13_8_z3v8).1) (add_le_add ((win_13_9_z3v8).1) (add_le_add ((win_13_10_z3v8).1) (add_le_add ((win_13_11_z3v8).1) (add_le_add ((win_13_12_z3v8).1) (add_le_add ((win_13_13_z3v8).1) (add_le_add ((win_13_14_z3v8).1) (add_le_add ((win_13_15_z3v8).1) (add_le_add ((win_13_16_z3v8).1) (add_le_add ((win_13_17_z3v8).1) (add_le_add ((win_13_18_z3v8).1) ((win_13_19_z3v8).1))))))))))))))))))))
    have hc : (998623.49208 : ℝ) ≤ ((49786.037048374508024 : ℝ) + ((48994.775256197458544 : ℝ) + ((50104.310533862114303 : ℝ) + ((50214.351993893788662 : ℝ) + ((49930.745952370451145 : ℝ) + ((49794.654892405023106 : ℝ) + ((50035.693115892341454 : ℝ) + ((50440.953233287055941 : ℝ) + ((49402.039739623440382 : ℝ) + ((49643.063315472997721 : ℝ) + ((49457.192640825983056 : ℝ) + ((50026.691741434070924 : ℝ) + ((50333.535612844663683 : ℝ) + ((50459.782548775942898 : ℝ) + ((50027.301997127615328 : ℝ) + ((50317.850913239756654 : ℝ) + ((50279.656028007942082 : ℝ) + ((50340.021536788756178 : ℝ) + ((50071.328577767830543 : ℝ) + (48963.505401957336327 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_13_0_z3v8).2) (add_le_add ((win_13_1_z3v8).2) (add_le_add ((win_13_2_z3v8).2) (add_le_add ((win_13_3_z3v8).2) (add_le_add ((win_13_4_z3v8).2) (add_le_add ((win_13_5_z3v8).2) (add_le_add ((win_13_6_z3v8).2) (add_le_add ((win_13_7_z3v8).2) (add_le_add ((win_13_8_z3v8).2) (add_le_add ((win_13_9_z3v8).2) (add_le_add ((win_13_10_z3v8).2) (add_le_add ((win_13_11_z3v8).2) (add_le_add ((win_13_12_z3v8).2) (add_le_add ((win_13_13_z3v8).2) (add_le_add ((win_13_14_z3v8).2) (add_le_add ((win_13_15_z3v8).2) (add_le_add ((win_13_16_z3v8).2) (add_le_add ((win_13_17_z3v8).2) (add_le_add ((win_13_18_z3v8).2) ((win_13_19_z3v8).2))))))))))))))))))))
    have hc : ((49786.037048374510104 : ℝ) + ((48994.775256197460590 : ℝ) + ((50104.310533862116395 : ℝ) + ((50214.351993893790758 : ℝ) + ((49930.745952370453229 : ℝ) + ((49794.654892405025184 : ℝ) + ((50035.693115892343541 : ℝ) + ((50440.953233287058045 : ℝ) + ((49402.039739623442442 : ℝ) + ((49643.063315472999791 : ℝ) + ((49457.192640825985117 : ℝ) + ((50026.691741434073009 : ℝ) + ((50333.535612844665780 : ℝ) + ((50459.782548775945000 : ℝ) + ((50027.301997127617411 : ℝ) + ((50317.850913239758749 : ℝ) + ((50279.656028007944175 : ℝ) + ((50340.021536788758273 : ℝ) + ((50071.328577767832626 : ℝ) + (48963.505401957338363 : ℝ)))))))))))))))))))) ≤ (998623.492081 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
