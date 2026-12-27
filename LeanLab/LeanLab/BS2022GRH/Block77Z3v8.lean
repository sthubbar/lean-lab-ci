import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB77AZ3v8
import LeanLab.BS2022GRH.ChunksB77BZ3v8
import LeanLab.BS2022GRH.ChunksB77CZ3v8
import LeanLab.BS2022GRH.ChunksB77DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_77_z3v8 : (999281.366514 : ℝ) ≤
    ∑ p ∈ (Ico 77000000 78000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 77000000 78000000).filter Nat.Prime, log (p : ℝ)) ≤ 999281.366515 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77000000) (b := 77050000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77050000) (b := 77100000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77100000) (b := 77150000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77150000) (b := 77200000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77200000) (b := 77250000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77250000) (b := 77300000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77300000) (b := 77350000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77350000) (b := 77400000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77400000) (b := 77450000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77450000) (b := 77500000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77500000) (b := 77550000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77550000) (b := 77600000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77600000) (b := 77650000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77650000) (b := 77700000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77700000) (b := 77750000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77750000) (b := 77800000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77800000) (b := 77850000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77850000) (b := 77900000) (c := 78000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77900000) (b := 77950000) (c := 78000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_77_0_z3v8).1) (add_le_add ((win_77_1_z3v8).1) (add_le_add ((win_77_2_z3v8).1) (add_le_add ((win_77_3_z3v8).1) (add_le_add ((win_77_4_z3v8).1) (add_le_add ((win_77_5_z3v8).1) (add_le_add ((win_77_6_z3v8).1) (add_le_add ((win_77_7_z3v8).1) (add_le_add ((win_77_8_z3v8).1) (add_le_add ((win_77_9_z3v8).1) (add_le_add ((win_77_10_z3v8).1) (add_le_add ((win_77_11_z3v8).1) (add_le_add ((win_77_12_z3v8).1) (add_le_add ((win_77_13_z3v8).1) (add_le_add ((win_77_14_z3v8).1) (add_le_add ((win_77_15_z3v8).1) (add_le_add ((win_77_16_z3v8).1) (add_le_add ((win_77_17_z3v8).1) (add_le_add ((win_77_18_z3v8).1) ((win_77_19_z3v8).1))))))))))))))))))))
    have hc : (999281.366514 : ℝ) ≤ ((50193.235752533115318 : ℝ) + ((50176.887244091117980 : ℝ) + ((49833.620731332919685 : ℝ) + ((50416.561018026429887 : ℝ) + ((49855.328885897477949 : ℝ) + ((49275.894918372532449 : ℝ) + ((50658.084301159855481 : ℝ) + ((49896.989133275612985 : ℝ) + ((49480.970461581240009 : ℝ) + ((49827.875488307396988 : ℝ) + ((49974.969974076075448 : ℝ) + ((50085.744385404786069 : ℝ) + ((49542.499198821018742 : ℝ) + ((49562.429361057911662 : ℝ) + ((50545.288817263334374 : ℝ) + ((49747.629845425157235 : ℝ) + ((49549.512580765144699 : ℝ) + ((50841.382069997569189 : ℝ) + ((49989.122441398931322 : ℝ) + (49827.339905925469081 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_77_0_z3v8).2) (add_le_add ((win_77_1_z3v8).2) (add_le_add ((win_77_2_z3v8).2) (add_le_add ((win_77_3_z3v8).2) (add_le_add ((win_77_4_z3v8).2) (add_le_add ((win_77_5_z3v8).2) (add_le_add ((win_77_6_z3v8).2) (add_le_add ((win_77_7_z3v8).2) (add_le_add ((win_77_8_z3v8).2) (add_le_add ((win_77_9_z3v8).2) (add_le_add ((win_77_10_z3v8).2) (add_le_add ((win_77_11_z3v8).2) (add_le_add ((win_77_12_z3v8).2) (add_le_add ((win_77_13_z3v8).2) (add_le_add ((win_77_14_z3v8).2) (add_le_add ((win_77_15_z3v8).2) (add_le_add ((win_77_16_z3v8).2) (add_le_add ((win_77_17_z3v8).2) (add_le_add ((win_77_18_z3v8).2) ((win_77_19_z3v8).2))))))))))))))))))))
    have hc : ((50193.235752533117450 : ℝ) + ((50176.887244091120111 : ℝ) + ((49833.620731332921802 : ℝ) + ((50416.561018026432029 : ℝ) + ((49855.328885897480066 : ℝ) + ((49275.894918372534541 : ℝ) + ((50658.084301159857633 : ℝ) + ((49896.989133275615104 : ℝ) + ((49480.970461581242110 : ℝ) + ((49827.875488307399104 : ℝ) + ((49974.969974076077570 : ℝ) + ((50085.744385404788196 : ℝ) + ((49542.499198821020846 : ℝ) + ((49562.429361057913766 : ℝ) + ((50545.288817263336520 : ℝ) + ((49747.629845425159347 : ℝ) + ((49549.512580765146802 : ℝ) + ((50841.382069997571347 : ℝ) + ((49989.122441398933444 : ℝ) + (49827.339905925471196 : ℝ)))))))))))))))))))) ≤ (999281.366515 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
