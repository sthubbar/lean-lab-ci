import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB24AZ3v8
import LeanLab.BS2022GRH.ChunksB24BZ3v8
import LeanLab.BS2022GRH.ChunksB24CZ3v8
import LeanLab.BS2022GRH.ChunksB24DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_24_z3v8 : (1000513.141077 : ℝ) ≤
    ∑ p ∈ (Ico 24000000 25000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 24000000 25000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000513.141078 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24000000) (b := 24050000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24050000) (b := 24100000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24100000) (b := 24150000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24150000) (b := 24200000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24200000) (b := 24250000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24250000) (b := 24300000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24300000) (b := 24350000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24350000) (b := 24400000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24400000) (b := 24450000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24450000) (b := 24500000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24500000) (b := 24550000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24550000) (b := 24600000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24600000) (b := 24650000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24650000) (b := 24700000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24700000) (b := 24750000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24750000) (b := 24800000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24800000) (b := 24850000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24850000) (b := 24900000) (c := 25000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 24900000) (b := 24950000) (c := 25000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_24_0_z3v8).1) (add_le_add ((win_24_1_z3v8).1) (add_le_add ((win_24_2_z3v8).1) (add_le_add ((win_24_3_z3v8).1) (add_le_add ((win_24_4_z3v8).1) (add_le_add ((win_24_5_z3v8).1) (add_le_add ((win_24_6_z3v8).1) (add_le_add ((win_24_7_z3v8).1) (add_le_add ((win_24_8_z3v8).1) (add_le_add ((win_24_9_z3v8).1) (add_le_add ((win_24_10_z3v8).1) (add_le_add ((win_24_11_z3v8).1) (add_le_add ((win_24_12_z3v8).1) (add_le_add ((win_24_13_z3v8).1) (add_le_add ((win_24_14_z3v8).1) (add_le_add ((win_24_15_z3v8).1) (add_le_add ((win_24_16_z3v8).1) (add_le_add ((win_24_17_z3v8).1) (add_le_add ((win_24_18_z3v8).1) ((win_24_19_z3v8).1))))))))))))))))))))
    have hc : (1000513.141077 : ℝ) ≤ ((49998.112960015439169 : ℝ) + ((49766.246588706434022 : ℝ) + ((50027.361503664702486 : ℝ) + ((50373.432765983270191 : ℝ) + ((50345.576716326243308 : ℝ) + ((50538.735926171960879 : ℝ) + ((49949.593918592638091 : ℝ) + ((50363.857836230529542 : ℝ) + ((49808.535422383233970 : ℝ) + ((49542.347970012367674 : ℝ) + ((50569.189779573212355 : ℝ) + ((49656.311998939800873 : ℝ) + ((49577.145972654556318 : ℝ) + ((50961.779438251685380 : ℝ) + ((49980.458981266483272 : ℝ) + ((50105.567983503987673 : ℝ) + ((49157.982262508972055 : ℝ) + ((50423.951070670685833 : ℝ) + ((49101.470906722726184 : ℝ) + (50265.481075194270287 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_24_0_z3v8).2) (add_le_add ((win_24_1_z3v8).2) (add_le_add ((win_24_2_z3v8).2) (add_le_add ((win_24_3_z3v8).2) (add_le_add ((win_24_4_z3v8).2) (add_le_add ((win_24_5_z3v8).2) (add_le_add ((win_24_6_z3v8).2) (add_le_add ((win_24_7_z3v8).2) (add_le_add ((win_24_8_z3v8).2) (add_le_add ((win_24_9_z3v8).2) (add_le_add ((win_24_10_z3v8).2) (add_le_add ((win_24_11_z3v8).2) (add_le_add ((win_24_12_z3v8).2) (add_le_add ((win_24_13_z3v8).2) (add_le_add ((win_24_14_z3v8).2) (add_le_add ((win_24_15_z3v8).2) (add_le_add ((win_24_16_z3v8).2) (add_le_add ((win_24_17_z3v8).2) (add_le_add ((win_24_18_z3v8).2) ((win_24_19_z3v8).2))))))))))))))))))))
    have hc : ((49998.112960015441267 : ℝ) + ((49766.246588706436111 : ℝ) + ((50027.361503664704585 : ℝ) + ((50373.432765983272305 : ℝ) + ((50345.576716326245420 : ℝ) + ((50538.735926171962999 : ℝ) + ((49949.593918592640187 : ℝ) + ((50363.857836230531654 : ℝ) + ((49808.535422383236059 : ℝ) + ((49542.347970012369751 : ℝ) + ((50569.189779573214475 : ℝ) + ((49656.311998939802954 : ℝ) + ((49577.145972654558396 : ℝ) + ((50961.779438251687516 : ℝ) + ((49980.458981266485366 : ℝ) + ((50105.567983503989772 : ℝ) + ((49157.982262508974114 : ℝ) + ((50423.951070670687945 : ℝ) + ((49101.470906722728241 : ℝ) + (50265.481075194272392 : ℝ)))))))))))))))))))) ≤ (1000513.141078 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
