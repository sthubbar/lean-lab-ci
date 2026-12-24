import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB12AZ3v8
import LeanLab.BS2022GRH.ChunksB12BZ3v8
import LeanLab.BS2022GRH.ChunksB12CZ3v8
import LeanLab.BS2022GRH.ChunksB12DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_12_z3v8 : (999934.110439 : ℝ) ≤
    ∑ p ∈ (Ico 12000000 13000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 12000000 13000000).filter Nat.Prime, log (p : ℝ)) ≤ 999934.110440 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12000000) (b := 12050000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12050000) (b := 12100000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12100000) (b := 12150000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12150000) (b := 12200000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12200000) (b := 12250000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12250000) (b := 12300000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12300000) (b := 12350000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12350000) (b := 12400000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12400000) (b := 12450000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12450000) (b := 12500000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12500000) (b := 12550000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12550000) (b := 12600000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12600000) (b := 12650000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12650000) (b := 12700000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12700000) (b := 12750000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12750000) (b := 12800000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12800000) (b := 12850000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12850000) (b := 12900000) (c := 13000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12900000) (b := 12950000) (c := 13000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_12_0_z3v8).1) (add_le_add ((win_12_1_z3v8).1) (add_le_add ((win_12_2_z3v8).1) (add_le_add ((win_12_3_z3v8).1) (add_le_add ((win_12_4_z3v8).1) (add_le_add ((win_12_5_z3v8).1) (add_le_add ((win_12_6_z3v8).1) (add_le_add ((win_12_7_z3v8).1) (add_le_add ((win_12_8_z3v8).1) (add_le_add ((win_12_9_z3v8).1) (add_le_add ((win_12_10_z3v8).1) (add_le_add ((win_12_11_z3v8).1) (add_le_add ((win_12_12_z3v8).1) (add_le_add ((win_12_13_z3v8).1) (add_le_add ((win_12_14_z3v8).1) (add_le_add ((win_12_15_z3v8).1) (add_le_add ((win_12_16_z3v8).1) (add_le_add ((win_12_17_z3v8).1) (add_le_add ((win_12_18_z3v8).1) ((win_12_19_z3v8).1))))))))))))))))))))
    have hc : (999934.110439 : ℝ) ≤ ((49738.934750410256707 : ℝ) + ((49539.521107429874727 : ℝ) + ((50759.162116078428683 : ℝ) + ((49336.269950165080259 : ℝ) + ((50148.239368086170595 : ℝ) + ((50226.135847301016225 : ℝ) + ((49830.368851475032423 : ℝ) + ((50855.260934946494964 : ℝ) + ((50198.109053707378278 : ℝ) + ((49491.505117699945622 : ℝ) + ((49797.829473606597485 : ℝ) + ((49875.381564783424207 : ℝ) + ((50410.690441936962785 : ℝ) + ((49981.380687687209160 : ℝ) + ((50484.142244732452681 : ℝ) + ((50283.501955809440781 : ℝ) + ((50246.449352898075652 : ℝ) + ((49488.897452840854309 : ℝ) + ((49336.904798268572955 : ℝ) + (49905.425369966856619 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_12_0_z3v8).2) (add_le_add ((win_12_1_z3v8).2) (add_le_add ((win_12_2_z3v8).2) (add_le_add ((win_12_3_z3v8).2) (add_le_add ((win_12_4_z3v8).2) (add_le_add ((win_12_5_z3v8).2) (add_le_add ((win_12_6_z3v8).2) (add_le_add ((win_12_7_z3v8).2) (add_le_add ((win_12_8_z3v8).2) (add_le_add ((win_12_9_z3v8).2) (add_le_add ((win_12_10_z3v8).2) (add_le_add ((win_12_11_z3v8).2) (add_le_add ((win_12_12_z3v8).2) (add_le_add ((win_12_13_z3v8).2) (add_le_add ((win_12_14_z3v8).2) (add_le_add ((win_12_15_z3v8).2) (add_le_add ((win_12_16_z3v8).2) (add_le_add ((win_12_17_z3v8).2) (add_le_add ((win_12_18_z3v8).2) ((win_12_19_z3v8).2))))))))))))))))))))
    have hc : ((49738.934750410258795 : ℝ) + ((49539.521107429876806 : ℝ) + ((50759.162116078430812 : ℝ) + ((49336.269950165082329 : ℝ) + ((50148.239368086172698 : ℝ) + ((50226.135847301018331 : ℝ) + ((49830.368851475034512 : ℝ) + ((50855.260934946497095 : ℝ) + ((50198.109053707380381 : ℝ) + ((49491.505117699947695 : ℝ) + ((49797.829473606599570 : ℝ) + ((49875.381564783426295 : ℝ) + ((50410.690441936964895 : ℝ) + ((49981.380687687211251 : ℝ) + ((50484.142244732454793 : ℝ) + ((50283.501955809442884 : ℝ) + ((50246.449352898077753 : ℝ) + ((49488.897452840856378 : ℝ) + ((49336.904798268575017 : ℝ) + (49905.425369966858704 : ℝ)))))))))))))))))))) ≤ (999934.110440 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
