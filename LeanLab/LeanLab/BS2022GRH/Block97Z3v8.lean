import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB97AZ3v8
import LeanLab.BS2022GRH.ChunksB97BZ3v8
import LeanLab.BS2022GRH.ChunksB97CZ3v8
import LeanLab.BS2022GRH.ChunksB97DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_97_z3v8 : (1001278.112246 : ℝ) ≤
    ∑ p ∈ (Ico 97000000 98000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 97000000 98000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001278.112247 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97000000) (b := 97050000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97050000) (b := 97100000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97100000) (b := 97150000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97150000) (b := 97200000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97200000) (b := 97250000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97250000) (b := 97300000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97300000) (b := 97350000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97350000) (b := 97400000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97400000) (b := 97450000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97450000) (b := 97500000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97500000) (b := 97550000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97550000) (b := 97600000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97600000) (b := 97650000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97650000) (b := 97700000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97700000) (b := 97750000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97750000) (b := 97800000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97800000) (b := 97850000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97850000) (b := 97900000) (c := 98000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97900000) (b := 97950000) (c := 98000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_97_0_z3v8).1) (add_le_add ((win_97_1_z3v8).1) (add_le_add ((win_97_2_z3v8).1) (add_le_add ((win_97_3_z3v8).1) (add_le_add ((win_97_4_z3v8).1) (add_le_add ((win_97_5_z3v8).1) (add_le_add ((win_97_6_z3v8).1) (add_le_add ((win_97_7_z3v8).1) (add_le_add ((win_97_8_z3v8).1) (add_le_add ((win_97_9_z3v8).1) (add_le_add ((win_97_10_z3v8).1) (add_le_add ((win_97_11_z3v8).1) (add_le_add ((win_97_12_z3v8).1) (add_le_add ((win_97_13_z3v8).1) (add_le_add ((win_97_14_z3v8).1) (add_le_add ((win_97_15_z3v8).1) (add_le_add ((win_97_16_z3v8).1) (add_le_add ((win_97_17_z3v8).1) (add_le_add ((win_97_18_z3v8).1) ((win_97_19_z3v8).1))))))))))))))))))))
    have hc : (1001278.112246 : ℝ) ≤ ((50169.226267486714253 : ℝ) + ((49839.594647757078428 : ℝ) + ((49307.633956451357048 : ℝ) + ((49014.734879037447512 : ℝ) + ((49935.751770663210182 : ℝ) + ((50286.601294907768770 : ℝ) + ((49754.596033115752420 : ℝ) + ((50179.055818999922542 : ℝ) + ((49812.557441901058712 : ℝ) + ((51377.531933902091111 : ℝ) + ((51029.450281001894911 : ℝ) + ((50092.662033017826775 : ℝ) + ((49928.488139195947103 : ℝ) + ((49837.891406055205984 : ℝ) + ((50391.215114597166847 : ℝ) + ((49638.289112173035195 : ℝ) + ((50743.582027732205808 : ℝ) + ((49273.067028423200294 : ℝ) + ((51059.188328113395749 : ℝ) + (49606.994731763136551 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_97_0_z3v8).2) (add_le_add ((win_97_1_z3v8).2) (add_le_add ((win_97_2_z3v8).2) (add_le_add ((win_97_3_z3v8).2) (add_le_add ((win_97_4_z3v8).2) (add_le_add ((win_97_5_z3v8).2) (add_le_add ((win_97_6_z3v8).2) (add_le_add ((win_97_7_z3v8).2) (add_le_add ((win_97_8_z3v8).2) (add_le_add ((win_97_9_z3v8).2) (add_le_add ((win_97_10_z3v8).2) (add_le_add ((win_97_11_z3v8).2) (add_le_add ((win_97_12_z3v8).2) (add_le_add ((win_97_13_z3v8).2) (add_le_add ((win_97_14_z3v8).2) (add_le_add ((win_97_15_z3v8).2) (add_le_add ((win_97_16_z3v8).2) (add_le_add ((win_97_17_z3v8).2) (add_le_add ((win_97_18_z3v8).2) ((win_97_19_z3v8).2))))))))))))))))))))
    have hc : ((50169.226267486716358 : ℝ) + ((49839.594647757080519 : ℝ) + ((49307.633956451359116 : ℝ) + ((49014.734879037449568 : ℝ) + ((49935.751770663212276 : ℝ) + ((50286.601294907770879 : ℝ) + ((49754.596033115754506 : ℝ) + ((50179.055818999924647 : ℝ) + ((49812.557441901060801 : ℝ) + ((51377.531933902093266 : ℝ) + ((51029.450281001897051 : ℝ) + ((50092.662033017828875 : ℝ) + ((49928.488139195949196 : ℝ) + ((49837.891406055208074 : ℝ) + ((50391.215114597168960 : ℝ) + ((49638.289112173037276 : ℝ) + ((50743.582027732207936 : ℝ) + ((49273.067028423202360 : ℝ) + ((51059.188328113397890 : ℝ) + (49606.994731763138630 : ℝ)))))))))))))))))))) ≤ (1001278.112247 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
