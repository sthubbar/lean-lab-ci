import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB41AZ3v8
import LeanLab.BS2022GRH.ChunksB41BZ3v8
import LeanLab.BS2022GRH.ChunksB41CZ3v8
import LeanLab.BS2022GRH.ChunksB41DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_41_z3v8 : (997460.759672 : ℝ) ≤
    ∑ p ∈ (Ico 41000000 42000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 41000000 42000000).filter Nat.Prime, log (p : ℝ)) ≤ 997460.759673 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41000000) (b := 41050000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41050000) (b := 41100000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41100000) (b := 41150000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41150000) (b := 41200000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41200000) (b := 41250000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41250000) (b := 41300000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41300000) (b := 41350000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41350000) (b := 41400000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41400000) (b := 41450000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41450000) (b := 41500000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41500000) (b := 41550000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41550000) (b := 41600000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41600000) (b := 41650000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41650000) (b := 41700000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41700000) (b := 41750000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41750000) (b := 41800000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41800000) (b := 41850000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41850000) (b := 41900000) (c := 42000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 41900000) (b := 41950000) (c := 42000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_41_0_z3v8).1) (add_le_add ((win_41_1_z3v8).1) (add_le_add ((win_41_2_z3v8).1) (add_le_add ((win_41_3_z3v8).1) (add_le_add ((win_41_4_z3v8).1) (add_le_add ((win_41_5_z3v8).1) (add_le_add ((win_41_6_z3v8).1) (add_le_add ((win_41_7_z3v8).1) (add_le_add ((win_41_8_z3v8).1) (add_le_add ((win_41_9_z3v8).1) (add_le_add ((win_41_10_z3v8).1) (add_le_add ((win_41_11_z3v8).1) (add_le_add ((win_41_12_z3v8).1) (add_le_add ((win_41_13_z3v8).1) (add_le_add ((win_41_14_z3v8).1) (add_le_add ((win_41_15_z3v8).1) (add_le_add ((win_41_16_z3v8).1) (add_le_add ((win_41_17_z3v8).1) (add_le_add ((win_41_18_z3v8).1) ((win_41_19_z3v8).1))))))))))))))))))))
    have hc : (997460.759672 : ℝ) ≤ ((49801.846828036793546 : ℝ) + ((50471.507549774454252 : ℝ) + ((50159.419940248778865 : ℝ) + ((50285.632621118582468 : ℝ) + ((49535.126289431322456 : ℝ) + ((49450.872732029932370 : ℝ) + ((50348.666289408190041 : ℝ) + ((49334.918302849263176 : ℝ) + ((50162.681864616508965 : ℝ) + ((50025.790371456282646 : ℝ) + ((49923.986148785004654 : ℝ) + ((49225.679472394773648 : ℝ) + ((49088.714791493972204 : ℝ) + ((50513.243754243769211 : ℝ) + ((49955.203184126269464 : ℝ) + ((50256.925217909592384 : ℝ) + ((50892.116922057961922 : ℝ) + ((49702.174937567613342 : ℝ) + ((48968.389543482459340 : ℝ) + (49357.862911321826347 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_41_0_z3v8).2) (add_le_add ((win_41_1_z3v8).2) (add_le_add ((win_41_2_z3v8).2) (add_le_add ((win_41_3_z3v8).2) (add_le_add ((win_41_4_z3v8).2) (add_le_add ((win_41_5_z3v8).2) (add_le_add ((win_41_6_z3v8).2) (add_le_add ((win_41_7_z3v8).2) (add_le_add ((win_41_8_z3v8).2) (add_le_add ((win_41_9_z3v8).2) (add_le_add ((win_41_10_z3v8).2) (add_le_add ((win_41_11_z3v8).2) (add_le_add ((win_41_12_z3v8).2) (add_le_add ((win_41_13_z3v8).2) (add_le_add ((win_41_14_z3v8).2) (add_le_add ((win_41_15_z3v8).2) (add_le_add ((win_41_16_z3v8).2) (add_le_add ((win_41_17_z3v8).2) (add_le_add ((win_41_18_z3v8).2) ((win_41_19_z3v8).2))))))))))))))))))))
    have hc : ((49801.846828036795655 : ℝ) + ((50471.507549774456390 : ℝ) + ((50159.419940248780989 : ℝ) + ((50285.632621118584597 : ℝ) + ((49535.126289431324553 : ℝ) + ((49450.872732029934464 : ℝ) + ((50348.666289408192172 : ℝ) + ((49334.918302849265264 : ℝ) + ((50162.681864616511088 : ℝ) + ((50025.790371456284763 : ℝ) + ((49923.986148785006767 : ℝ) + ((49225.679472394775731 : ℝ) + ((49088.714791493974281 : ℝ) + ((50513.243754243771348 : ℝ) + ((49955.203184126271577 : ℝ) + ((50256.925217909594510 : ℝ) + ((50892.116922057964075 : ℝ) + ((49702.174937567615445 : ℝ) + ((48968.389543482461411 : ℝ) + (49357.862911321828434 : ℝ)))))))))))))))))))) ≤ (997460.759673 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
