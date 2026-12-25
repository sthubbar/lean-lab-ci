import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB39AZ3v8
import LeanLab.BS2022GRH.ChunksB39BZ3v8
import LeanLab.BS2022GRH.ChunksB39CZ3v8
import LeanLab.BS2022GRH.ChunksB39DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_39_z3v8 : (1001438.273717 : ℝ) ≤
    ∑ p ∈ (Ico 39000000 40000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 39000000 40000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001438.273718 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39000000) (b := 39050000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39050000) (b := 39100000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39100000) (b := 39150000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39150000) (b := 39200000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39200000) (b := 39250000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39250000) (b := 39300000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39300000) (b := 39350000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39350000) (b := 39400000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39400000) (b := 39450000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39450000) (b := 39500000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39500000) (b := 39550000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39550000) (b := 39600000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39600000) (b := 39650000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39650000) (b := 39700000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39700000) (b := 39750000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39750000) (b := 39800000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39800000) (b := 39850000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39850000) (b := 39900000) (c := 40000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 39900000) (b := 39950000) (c := 40000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_39_0_z3v8).1) (add_le_add ((win_39_1_z3v8).1) (add_le_add ((win_39_2_z3v8).1) (add_le_add ((win_39_3_z3v8).1) (add_le_add ((win_39_4_z3v8).1) (add_le_add ((win_39_5_z3v8).1) (add_le_add ((win_39_6_z3v8).1) (add_le_add ((win_39_7_z3v8).1) (add_le_add ((win_39_8_z3v8).1) (add_le_add ((win_39_9_z3v8).1) (add_le_add ((win_39_10_z3v8).1) (add_le_add ((win_39_11_z3v8).1) (add_le_add ((win_39_12_z3v8).1) (add_le_add ((win_39_13_z3v8).1) (add_le_add ((win_39_14_z3v8).1) (add_le_add ((win_39_15_z3v8).1) (add_le_add ((win_39_16_z3v8).1) (add_le_add ((win_39_17_z3v8).1) (add_le_add ((win_39_18_z3v8).1) ((win_39_19_z3v8).1))))))))))))))))))))
    have hc : (1001438.273717 : ℝ) ≤ ((49974.509252216911593 : ℝ) + ((49978.171669457229707 : ℝ) + ((50174.128483924574078 : ℝ) + ((49618.295136318123174 : ℝ) + ((50863.360666050483187 : ℝ) + ((50587.321826995761822 : ℝ) + ((50783.321977045209312 : ℝ) + ((49405.423758033878703 : ℝ) + ((50423.401468276485320 : ℝ) + ((50007.287171828388166 : ℝ) + ((50430.702352278130680 : ℝ) + ((49734.618341352134862 : ℝ) + ((51120.284303671430592 : ℝ) + ((50301.672018888340444 : ℝ) + ((49167.963553127899134 : ℝ) + ((50238.906046130436864 : ℝ) + ((49805.026200030888287 : ℝ) + ((49528.568966670982142 : ℝ) + ((49444.580862486098398 : ℝ) + (49850.729663054100724 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_39_0_z3v8).2) (add_le_add ((win_39_1_z3v8).2) (add_le_add ((win_39_2_z3v8).2) (add_le_add ((win_39_3_z3v8).2) (add_le_add ((win_39_4_z3v8).2) (add_le_add ((win_39_5_z3v8).2) (add_le_add ((win_39_6_z3v8).2) (add_le_add ((win_39_7_z3v8).2) (add_le_add ((win_39_8_z3v8).2) (add_le_add ((win_39_9_z3v8).2) (add_le_add ((win_39_10_z3v8).2) (add_le_add ((win_39_11_z3v8).2) (add_le_add ((win_39_12_z3v8).2) (add_le_add ((win_39_13_z3v8).2) (add_le_add ((win_39_14_z3v8).2) (add_le_add ((win_39_15_z3v8).2) (add_le_add ((win_39_16_z3v8).2) (add_le_add ((win_39_17_z3v8).2) (add_le_add ((win_39_18_z3v8).2) ((win_39_19_z3v8).2))))))))))))))))))))
    have hc : ((49974.509252216913715 : ℝ) + ((49978.171669457231830 : ℝ) + ((50174.128483924576209 : ℝ) + ((49618.295136318125281 : ℝ) + ((50863.360666050485347 : ℝ) + ((50587.321826995763969 : ℝ) + ((50783.321977045211468 : ℝ) + ((49405.423758033880801 : ℝ) + ((50423.401468276487460 : ℝ) + ((50007.287171828390288 : ℝ) + ((50430.702352278132820 : ℝ) + ((49734.618341352136972 : ℝ) + ((51120.284303671432761 : ℝ) + ((50301.672018888342578 : ℝ) + ((49167.963553127901220 : ℝ) + ((50238.906046130438995 : ℝ) + ((49805.026200030890400 : ℝ) + ((49528.568966670984243 : ℝ) + ((49444.580862486100495 : ℝ) + (49850.729663054102838 : ℝ)))))))))))))))))))) ≤ (1001438.273718 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
