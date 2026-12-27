import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB82AZ3v8
import LeanLab.BS2022GRH.ChunksB82BZ3v8
import LeanLab.BS2022GRH.ChunksB82CZ3v8
import LeanLab.BS2022GRH.ChunksB82DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_82_z3v8 : (1000497.356606 : ℝ) ≤
    ∑ p ∈ (Ico 82000000 83000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 82000000 83000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000497.356607 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82000000) (b := 82050000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82050000) (b := 82100000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82100000) (b := 82150000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82150000) (b := 82200000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82200000) (b := 82250000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82250000) (b := 82300000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82300000) (b := 82350000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82350000) (b := 82400000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82400000) (b := 82450000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82450000) (b := 82500000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82500000) (b := 82550000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82550000) (b := 82600000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82600000) (b := 82650000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82650000) (b := 82700000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82700000) (b := 82750000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82750000) (b := 82800000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82800000) (b := 82850000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82850000) (b := 82900000) (c := 83000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82900000) (b := 82950000) (c := 83000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_82_0_z3v8).1) (add_le_add ((win_82_1_z3v8).1) (add_le_add ((win_82_2_z3v8).1) (add_le_add ((win_82_3_z3v8).1) (add_le_add ((win_82_4_z3v8).1) (add_le_add ((win_82_5_z3v8).1) (add_le_add ((win_82_6_z3v8).1) (add_le_add ((win_82_7_z3v8).1) (add_le_add ((win_82_8_z3v8).1) (add_le_add ((win_82_9_z3v8).1) (add_le_add ((win_82_10_z3v8).1) (add_le_add ((win_82_11_z3v8).1) (add_le_add ((win_82_12_z3v8).1) (add_le_add ((win_82_13_z3v8).1) (add_le_add ((win_82_14_z3v8).1) (add_le_add ((win_82_15_z3v8).1) (add_le_add ((win_82_16_z3v8).1) (add_le_add ((win_82_17_z3v8).1) (add_le_add ((win_82_18_z3v8).1) ((win_82_19_z3v8).1))))))))))))))))))))
    have hc : (1000497.356606 : ℝ) ≤ ((50403.530125721852808 : ℝ) + ((50168.316112941015159 : ℝ) + ((50115.322890756615991 : ℝ) + ((48932.409264971375016 : ℝ) + ((49499.018258064354268 : ℝ) + ((49427.771972084645586 : ℝ) + ((50431.859889994317386 : ℝ) + ((49777.376016179734633 : ℝ) + ((50307.630210638617094 : ℝ) + ((49033.329235264016224 : ℝ) + ((50383.878506108467319 : ℝ) + ((50695.452826950371739 : ℝ) + ((49530.439650923245005 : ℝ) + ((50935.822825225756172 : ℝ) + ((49242.012482666317635 : ℝ) + ((50793.350477268279198 : ℝ) + ((50485.075489191253548 : ℝ) + ((50304.409328436968860 : ℝ) + ((49959.647592937766830 : ℝ) + (50070.703450247083441 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_82_0_z3v8).2) (add_le_add ((win_82_1_z3v8).2) (add_le_add ((win_82_2_z3v8).2) (add_le_add ((win_82_3_z3v8).2) (add_le_add ((win_82_4_z3v8).2) (add_le_add ((win_82_5_z3v8).2) (add_le_add ((win_82_6_z3v8).2) (add_le_add ((win_82_7_z3v8).2) (add_le_add ((win_82_8_z3v8).2) (add_le_add ((win_82_9_z3v8).2) (add_le_add ((win_82_10_z3v8).2) (add_le_add ((win_82_11_z3v8).2) (add_le_add ((win_82_12_z3v8).2) (add_le_add ((win_82_13_z3v8).2) (add_le_add ((win_82_14_z3v8).2) (add_le_add ((win_82_15_z3v8).2) (add_le_add ((win_82_16_z3v8).2) (add_le_add ((win_82_17_z3v8).2) (add_le_add ((win_82_18_z3v8).2) ((win_82_19_z3v8).2))))))))))))))))))))
    have hc : ((50403.530125721854942 : ℝ) + ((50168.316112941017283 : ℝ) + ((50115.322890756618112 : ℝ) + ((48932.409264971377087 : ℝ) + ((49499.018258064356363 : ℝ) + ((49427.771972084647678 : ℝ) + ((50431.859889994319520 : ℝ) + ((49777.376016179736740 : ℝ) + ((50307.630210638619223 : ℝ) + ((49033.329235264018299 : ℝ) + ((50383.878506108469451 : ℝ) + ((50695.452826950373884 : ℝ) + ((49530.439650923247101 : ℝ) + ((50935.822825225758327 : ℝ) + ((49242.012482666319719 : ℝ) + ((50793.350477268281347 : ℝ) + ((50485.075489191255684 : ℝ) + ((50304.409328436970989 : ℝ) + ((49959.647592937768943 : ℝ) + (50070.703450247085560 : ℝ)))))))))))))))))))) ≤ (1000497.356607 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
