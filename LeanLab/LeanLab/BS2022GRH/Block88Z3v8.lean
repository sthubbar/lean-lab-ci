import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB88AZ3v8
import LeanLab.BS2022GRH.ChunksB88BZ3v8
import LeanLab.BS2022GRH.ChunksB88CZ3v8
import LeanLab.BS2022GRH.ChunksB88DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_88_z3v8 : (1001532.131813 : ℝ) ≤
    ∑ p ∈ (Ico 88000000 89000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 88000000 89000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001532.131814 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88000000) (b := 88050000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88050000) (b := 88100000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88100000) (b := 88150000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88150000) (b := 88200000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88200000) (b := 88250000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88250000) (b := 88300000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88300000) (b := 88350000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88350000) (b := 88400000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88400000) (b := 88450000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88450000) (b := 88500000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88500000) (b := 88550000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88550000) (b := 88600000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88600000) (b := 88650000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88650000) (b := 88700000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88700000) (b := 88750000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88750000) (b := 88800000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88800000) (b := 88850000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88850000) (b := 88900000) (c := 89000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88900000) (b := 88950000) (c := 89000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_88_0_z3v8).1) (add_le_add ((win_88_1_z3v8).1) (add_le_add ((win_88_2_z3v8).1) (add_le_add ((win_88_3_z3v8).1) (add_le_add ((win_88_4_z3v8).1) (add_le_add ((win_88_5_z3v8).1) (add_le_add ((win_88_6_z3v8).1) (add_le_add ((win_88_7_z3v8).1) (add_le_add ((win_88_8_z3v8).1) (add_le_add ((win_88_9_z3v8).1) (add_le_add ((win_88_10_z3v8).1) (add_le_add ((win_88_11_z3v8).1) (add_le_add ((win_88_12_z3v8).1) (add_le_add ((win_88_13_z3v8).1) (add_le_add ((win_88_14_z3v8).1) (add_le_add ((win_88_15_z3v8).1) (add_le_add ((win_88_16_z3v8).1) (add_le_add ((win_88_17_z3v8).1) (add_le_add ((win_88_18_z3v8).1) ((win_88_19_z3v8).1))))))))))))))))))))
    have hc : (1001532.131813 : ℝ) ≤ ((50214.645646064367491 : ℝ) + ((50819.887002526703224 : ℝ) + ((49028.628223681518777 : ℝ) + ((50420.555664409108658 : ℝ) + ((51556.443333644533852 : ℝ) + ((50259.023743941973156 : ℝ) + ((49803.165776774877079 : ℝ) + ((49310.680980094618622 : ℝ) + ((50684.523742723196930 : ℝ) + ((49203.943140341903711 : ℝ) + ((48436.909024931630974 : ℝ) + ((49664.466341476459923 : ℝ) + ((51239.788537263023920 : ℝ) + ((49100.212117374339476 : ℝ) + ((50163.181045309189009 : ℝ) + ((50146.430288576898126 : ℝ) + ((50477.408581733102595 : ℝ) + ((50716.899274731174313 : ℝ) + ((50388.998260077478760 : ℝ) + (49896.341087609041206 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_88_0_z3v8).2) (add_le_add ((win_88_1_z3v8).2) (add_le_add ((win_88_2_z3v8).2) (add_le_add ((win_88_3_z3v8).2) (add_le_add ((win_88_4_z3v8).2) (add_le_add ((win_88_5_z3v8).2) (add_le_add ((win_88_6_z3v8).2) (add_le_add ((win_88_7_z3v8).2) (add_le_add ((win_88_8_z3v8).2) (add_le_add ((win_88_9_z3v8).2) (add_le_add ((win_88_10_z3v8).2) (add_le_add ((win_88_11_z3v8).2) (add_le_add ((win_88_12_z3v8).2) (add_le_add ((win_88_13_z3v8).2) (add_le_add ((win_88_14_z3v8).2) (add_le_add ((win_88_15_z3v8).2) (add_le_add ((win_88_16_z3v8).2) (add_le_add ((win_88_17_z3v8).2) (add_le_add ((win_88_18_z3v8).2) ((win_88_19_z3v8).2))))))))))))))))))))
    have hc : ((50214.645646064369609 : ℝ) + ((50819.887002526705367 : ℝ) + ((49028.628223681520845 : ℝ) + ((50420.555664409110784 : ℝ) + ((51556.443333644536026 : ℝ) + ((50259.023743941975275 : ℝ) + ((49803.165776774879179 : ℝ) + ((49310.680980094620701 : ℝ) + ((50684.523742723199066 : ℝ) + ((49203.943140341905785 : ℝ) + ((48436.909024931633016 : ℝ) + ((49664.466341476462017 : ℝ) + ((51239.788537263026079 : ℝ) + ((49100.212117374341546 : ℝ) + ((50163.181045309191124 : ℝ) + ((50146.430288576900239 : ℝ) + ((50477.408581733104723 : ℝ) + ((50716.899274731176450 : ℝ) + ((50388.998260077480883 : ℝ) + (49896.341087609043309 : ℝ)))))))))))))))))))) ≤ (1001532.131814 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
