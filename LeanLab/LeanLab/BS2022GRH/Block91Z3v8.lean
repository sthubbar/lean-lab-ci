import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB91AZ3v8
import LeanLab.BS2022GRH.ChunksB91BZ3v8
import LeanLab.BS2022GRH.ChunksB91CZ3v8
import LeanLab.BS2022GRH.ChunksB91DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_91_z3v8 : (1000515.180097 : ℝ) ≤
    ∑ p ∈ (Ico 91000000 92000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 91000000 92000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000515.180098 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91000000) (b := 91050000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91050000) (b := 91100000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91100000) (b := 91150000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91150000) (b := 91200000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91200000) (b := 91250000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91250000) (b := 91300000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91300000) (b := 91350000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91350000) (b := 91400000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91400000) (b := 91450000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91450000) (b := 91500000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91500000) (b := 91550000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91550000) (b := 91600000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91600000) (b := 91650000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91650000) (b := 91700000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91700000) (b := 91750000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91750000) (b := 91800000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91800000) (b := 91850000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91850000) (b := 91900000) (c := 92000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91900000) (b := 91950000) (c := 92000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_91_0_z3v8).1) (add_le_add ((win_91_1_z3v8).1) (add_le_add ((win_91_2_z3v8).1) (add_le_add ((win_91_3_z3v8).1) (add_le_add ((win_91_4_z3v8).1) (add_le_add ((win_91_5_z3v8).1) (add_le_add ((win_91_6_z3v8).1) (add_le_add ((win_91_7_z3v8).1) (add_le_add ((win_91_8_z3v8).1) (add_le_add ((win_91_9_z3v8).1) (add_le_add ((win_91_10_z3v8).1) (add_le_add ((win_91_11_z3v8).1) (add_le_add ((win_91_12_z3v8).1) (add_le_add ((win_91_13_z3v8).1) (add_le_add ((win_91_14_z3v8).1) (add_le_add ((win_91_15_z3v8).1) (add_le_add ((win_91_16_z3v8).1) (add_le_add ((win_91_17_z3v8).1) (add_le_add ((win_91_18_z3v8).1) ((win_91_19_z3v8).1))))))))))))))))))))
    have hc : (1000515.180097 : ℝ) ≤ ((50160.024281324566152 : ℝ) + ((49611.713519360411839 : ℝ) + ((49851.459172555507537 : ℝ) + ((50531.101577380987845 : ℝ) + ((50954.175308507193196 : ℝ) + ((50589.116606054045958 : ℝ) + ((49325.851521804807257 : ℝ) + ((50097.201819266034597 : ℝ) + ((49512.113345508043219 : ℝ) + ((50338.514332796434715 : ℝ) + ((49643.391523084353632 : ℝ) + ((49589.871748345240201 : ℝ) + ((50563.002568854903088 : ℝ) + ((50674.518115203921363 : ℝ) + ((50144.320871473696342 : ℝ) + ((49669.109386001451440 : ℝ) + ((48882.166362379754455 : ℝ) + ((49543.705727787989440 : ℝ) + ((50535.358618636458275 : ℝ) + (50298.463691389228773 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_91_0_z3v8).2) (add_le_add ((win_91_1_z3v8).2) (add_le_add ((win_91_2_z3v8).2) (add_le_add ((win_91_3_z3v8).2) (add_le_add ((win_91_4_z3v8).2) (add_le_add ((win_91_5_z3v8).2) (add_le_add ((win_91_6_z3v8).2) (add_le_add ((win_91_7_z3v8).2) (add_le_add ((win_91_8_z3v8).2) (add_le_add ((win_91_9_z3v8).2) (add_le_add ((win_91_10_z3v8).2) (add_le_add ((win_91_11_z3v8).2) (add_le_add ((win_91_12_z3v8).2) (add_le_add ((win_91_13_z3v8).2) (add_le_add ((win_91_14_z3v8).2) (add_le_add ((win_91_15_z3v8).2) (add_le_add ((win_91_16_z3v8).2) (add_le_add ((win_91_17_z3v8).2) (add_le_add ((win_91_18_z3v8).2) ((win_91_19_z3v8).2))))))))))))))))))))
    have hc : ((50160.024281324568264 : ℝ) + ((49611.713519360413927 : ℝ) + ((49851.459172555509635 : ℝ) + ((50531.101577380989972 : ℝ) + ((50954.175308507195340 : ℝ) + ((50589.116606054048087 : ℝ) + ((49325.851521804809333 : ℝ) + ((50097.201819266036705 : ℝ) + ((49512.113345508045303 : ℝ) + ((50338.514332796436833 : ℝ) + ((49643.391523084355721 : ℝ) + ((49589.871748345242287 : ℝ) + ((50563.002568854905216 : ℝ) + ((50674.518115203923495 : ℝ) + ((50144.320871473698451 : ℝ) + ((49669.109386001453530 : ℝ) + ((48882.166362379756511 : ℝ) + ((49543.705727787991524 : ℝ) + ((50535.358618636460401 : ℝ) + (50298.463691389230888 : ℝ)))))))))))))))))))) ≤ (1000515.180098 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
