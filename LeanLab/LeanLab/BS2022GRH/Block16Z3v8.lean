import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB16AZ3v8
import LeanLab.BS2022GRH.ChunksB16BZ3v8
import LeanLab.BS2022GRH.ChunksB16CZ3v8
import LeanLab.BS2022GRH.ChunksB16DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_16_z3v8 : (1000183.226634 : ℝ) ≤
    ∑ p ∈ (Ico 16000000 17000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 16000000 17000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000183.226635 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16000000) (b := 16050000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16050000) (b := 16100000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16100000) (b := 16150000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16150000) (b := 16200000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16200000) (b := 16250000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16250000) (b := 16300000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16300000) (b := 16350000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16350000) (b := 16400000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16400000) (b := 16450000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16450000) (b := 16500000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16500000) (b := 16550000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16550000) (b := 16600000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16600000) (b := 16650000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16650000) (b := 16700000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16700000) (b := 16750000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16750000) (b := 16800000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16800000) (b := 16850000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16850000) (b := 16900000) (c := 17000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16900000) (b := 16950000) (c := 17000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_16_0_z3v8).1) (add_le_add ((win_16_1_z3v8).1) (add_le_add ((win_16_2_z3v8).1) (add_le_add ((win_16_3_z3v8).1) (add_le_add ((win_16_4_z3v8).1) (add_le_add ((win_16_5_z3v8).1) (add_le_add ((win_16_6_z3v8).1) (add_le_add ((win_16_7_z3v8).1) (add_le_add ((win_16_8_z3v8).1) (add_le_add ((win_16_9_z3v8).1) (add_le_add ((win_16_10_z3v8).1) (add_le_add ((win_16_11_z3v8).1) (add_le_add ((win_16_12_z3v8).1) (add_le_add ((win_16_13_z3v8).1) (add_le_add ((win_16_14_z3v8).1) (add_le_add ((win_16_15_z3v8).1) (add_le_add ((win_16_16_z3v8).1) (add_le_add ((win_16_17_z3v8).1) (add_le_add ((win_16_18_z3v8).1) ((win_16_19_z3v8).1))))))))))))))))))))
    have hc : (1000183.226634 : ℝ) ≤ ((49520.149245529200503 : ℝ) + ((49844.709489245629930 : ℝ) + ((50202.563843196097326 : ℝ) + ((49282.408069179420756 : ℝ) + ((50453.635660316276384 : ℝ) + ((50147.509871667728525 : ℝ) + ((49293.145060263425463 : ℝ) + ((49817.192734985047352 : ℝ) + ((50407.819144231039456 : ℝ) + ((50267.548856037620687 : ℝ) + ((49262.800129908691632 : ℝ) + ((50252.607054992554301 : ℝ) + ((50095.386002203578852 : ℝ) + ((49888.224889636689100 : ℝ) + ((50279.792343200229064 : ℝ) + ((50654.806007774405047 : ℝ) + ((49732.093209988614290 : ℝ) + ((49724.335432104981608 : ℝ) + ((50315.729515878687223 : ℝ) + (50740.770073872697543 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_16_0_z3v8).2) (add_le_add ((win_16_1_z3v8).2) (add_le_add ((win_16_2_z3v8).2) (add_le_add ((win_16_3_z3v8).2) (add_le_add ((win_16_4_z3v8).2) (add_le_add ((win_16_5_z3v8).2) (add_le_add ((win_16_6_z3v8).2) (add_le_add ((win_16_7_z3v8).2) (add_le_add ((win_16_8_z3v8).2) (add_le_add ((win_16_9_z3v8).2) (add_le_add ((win_16_10_z3v8).2) (add_le_add ((win_16_11_z3v8).2) (add_le_add ((win_16_12_z3v8).2) (add_le_add ((win_16_13_z3v8).2) (add_le_add ((win_16_14_z3v8).2) (add_le_add ((win_16_15_z3v8).2) (add_le_add ((win_16_16_z3v8).2) (add_le_add ((win_16_17_z3v8).2) (add_le_add ((win_16_18_z3v8).2) ((win_16_19_z3v8).2))))))))))))))))))))
    have hc : ((49520.149245529202632 : ℝ) + ((49844.709489245632072 : ℝ) + ((50202.563843196099484 : ℝ) + ((49282.408069179422873 : ℝ) + ((50453.635660316278551 : ℝ) + ((50147.509871667730679 : ℝ) + ((49293.145060263427581 : ℝ) + ((49817.192734985049491 : ℝ) + ((50407.819144231041620 : ℝ) + ((50267.548856037622845 : ℝ) + ((49262.800129908693747 : ℝ) + ((50252.607054992556457 : ℝ) + ((50095.386002203581001 : ℝ) + ((49888.224889636691240 : ℝ) + ((50279.792343200231220 : ℝ) + ((50654.806007774407219 : ℝ) + ((49732.093209988616422 : ℝ) + ((49724.335432104983740 : ℝ) + ((50315.729515878689380 : ℝ) + (50740.770073872699717 : ℝ)))))))))))))))))))) ≤ (1000183.226635 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
