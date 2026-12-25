import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB30AZ3v8
import LeanLab.BS2022GRH.ChunksB30BZ3v8
import LeanLab.BS2022GRH.ChunksB30CZ3v8
import LeanLab.BS2022GRH.ChunksB30DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_30_z3v8 : (1001591.44711 : ℝ) ≤
    ∑ p ∈ (Ico 30000000 31000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 30000000 31000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001591.447111 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30000000) (b := 30050000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30050000) (b := 30100000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30100000) (b := 30150000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30150000) (b := 30200000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30200000) (b := 30250000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30250000) (b := 30300000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30300000) (b := 30350000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30350000) (b := 30400000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30400000) (b := 30450000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30450000) (b := 30500000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30500000) (b := 30550000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30550000) (b := 30600000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30600000) (b := 30650000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30650000) (b := 30700000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30700000) (b := 30750000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30750000) (b := 30800000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30800000) (b := 30850000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30850000) (b := 30900000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30900000) (b := 30950000) (c := 31000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_30_0_z3v8).1) (add_le_add ((win_30_1_z3v8).1) (add_le_add ((win_30_2_z3v8).1) (add_le_add ((win_30_3_z3v8).1) (add_le_add ((win_30_4_z3v8).1) (add_le_add ((win_30_5_z3v8).1) (add_le_add ((win_30_6_z3v8).1) (add_le_add ((win_30_7_z3v8).1) (add_le_add ((win_30_8_z3v8).1) (add_le_add ((win_30_9_z3v8).1) (add_le_add ((win_30_10_z3v8).1) (add_le_add ((win_30_11_z3v8).1) (add_le_add ((win_30_12_z3v8).1) (add_le_add ((win_30_13_z3v8).1) (add_le_add ((win_30_14_z3v8).1) (add_le_add ((win_30_15_z3v8).1) (add_le_add ((win_30_16_z3v8).1) (add_le_add ((win_30_17_z3v8).1) (add_le_add ((win_30_18_z3v8).1) ((win_30_19_z3v8).1))))))))))))))))))))
    have hc : (1001591.44711 : ℝ) ≤ ((50430.161603910600179 : ℝ) + ((50469.490032059671521 : ℝ) + ((50388.280917011014531 : ℝ) + ((49790.344413555763565 : ℝ) + ((50036.229993368678912 : ℝ) + ((50402.803451033469503 : ℝ) + ((50442.078253398322905 : ℝ) + ((50033.410358961634481 : ℝ) + ((48625.216990670411986 : ℝ) + ((50008.469590317633195 : ℝ) + ((50530.267350150724005 : ℝ) + ((50500.609366505361987 : ℝ) + ((50281.299442006075603 : ℝ) + ((50510.117017853637663 : ℝ) + ((49790.811036369520714 : ℝ) + ((49588.604891900459661 : ℝ) + ((50179.551074076318244 : ℝ) + ((50736.123823732290942 : ℝ) + ((49809.545248155774014 : ℝ) + (49038.032255770226828 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_30_0_z3v8).2) (add_le_add ((win_30_1_z3v8).2) (add_le_add ((win_30_2_z3v8).2) (add_le_add ((win_30_3_z3v8).2) (add_le_add ((win_30_4_z3v8).2) (add_le_add ((win_30_5_z3v8).2) (add_le_add ((win_30_6_z3v8).2) (add_le_add ((win_30_7_z3v8).2) (add_le_add ((win_30_8_z3v8).2) (add_le_add ((win_30_9_z3v8).2) (add_le_add ((win_30_10_z3v8).2) (add_le_add ((win_30_11_z3v8).2) (add_le_add ((win_30_12_z3v8).2) (add_le_add ((win_30_13_z3v8).2) (add_le_add ((win_30_14_z3v8).2) (add_le_add ((win_30_15_z3v8).2) (add_le_add ((win_30_16_z3v8).2) (add_le_add ((win_30_17_z3v8).2) (add_le_add ((win_30_18_z3v8).2) ((win_30_19_z3v8).2))))))))))))))))))))
    have hc : ((50430.161603910602268 : ℝ) + ((50469.490032059673612 : ℝ) + ((50388.280917011016618 : ℝ) + ((49790.344413555765627 : ℝ) + ((50036.229993368680984 : ℝ) + ((50402.803451033471590 : ℝ) + ((50442.078253398324993 : ℝ) + ((50033.410358961636553 : ℝ) + ((48625.216990670413999 : ℝ) + ((50008.469590317635265 : ℝ) + ((50530.267350150726096 : ℝ) + ((50500.609366505364077 : ℝ) + ((50281.299442006077684 : ℝ) + ((50510.117017853639753 : ℝ) + ((49790.811036369522774 : ℝ) + ((49588.604891900461713 : ℝ) + ((50179.551074076320320 : ℝ) + ((50736.123823732293041 : ℝ) + ((49809.545248155776074 : ℝ) + (49038.032255770228856 : ℝ)))))))))))))))))))) ≤ (1001591.447111 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
