import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB60AZ3v8
import LeanLab.BS2022GRH.ChunksB60BZ3v8
import LeanLab.BS2022GRH.ChunksB60CZ3v8
import LeanLab.BS2022GRH.ChunksB60DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_60_z3v8 : (1002162.342142 : ℝ) ≤
    ∑ p ∈ (Ico 60000000 61000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 60000000 61000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002162.342143 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60000000) (b := 60050000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60050000) (b := 60100000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60100000) (b := 60150000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60150000) (b := 60200000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60200000) (b := 60250000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60250000) (b := 60300000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60300000) (b := 60350000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60350000) (b := 60400000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60400000) (b := 60450000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60450000) (b := 60500000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60500000) (b := 60550000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60550000) (b := 60600000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60600000) (b := 60650000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60650000) (b := 60700000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60700000) (b := 60750000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60750000) (b := 60800000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60800000) (b := 60850000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60850000) (b := 60900000) (c := 61000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 60900000) (b := 60950000) (c := 61000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_60_0_z3v8).1) (add_le_add ((win_60_1_z3v8).1) (add_le_add ((win_60_2_z3v8).1) (add_le_add ((win_60_3_z3v8).1) (add_le_add ((win_60_4_z3v8).1) (add_le_add ((win_60_5_z3v8).1) (add_le_add ((win_60_6_z3v8).1) (add_le_add ((win_60_7_z3v8).1) (add_le_add ((win_60_8_z3v8).1) (add_le_add ((win_60_9_z3v8).1) (add_le_add ((win_60_10_z3v8).1) (add_le_add ((win_60_11_z3v8).1) (add_le_add ((win_60_12_z3v8).1) (add_le_add ((win_60_13_z3v8).1) (add_le_add ((win_60_14_z3v8).1) (add_le_add ((win_60_15_z3v8).1) (add_le_add ((win_60_16_z3v8).1) (add_le_add ((win_60_17_z3v8).1) (add_le_add ((win_60_18_z3v8).1) ((win_60_19_z3v8).1))))))))))))))))))))
    have hc : (1002162.342142 : ℝ) ≤ ((49808.467818742304475 : ℝ) + ((49810.783087386436736 : ℝ) + ((49562.335293742037993 : ℝ) + ((50030.350909891802344 : ℝ) + ((50928.362949475108722 : ℝ) + ((49318.428923908476373 : ℝ) + ((50467.271020676717281 : ℝ) + ((50218.786846725437285 : ℝ) + ((49826.911998319559480 : ℝ) + ((50528.031935584124812 : ℝ) + ((49401.500951573959223 : ℝ) + ((49582.959338027182170 : ℝ) + ((51413.102498043824650 : ℝ) + ((49408.311935985654003 : ℝ) + ((50503.828891288133885 : ℝ) + ((50004.293857258397185 : ℝ) + ((51207.476193663232718 : ℝ) + ((49829.649605285196072 : ℝ) + ((49383.792737078164031 : ℝ) + (50927.695349620254575 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_60_0_z3v8).2) (add_le_add ((win_60_1_z3v8).2) (add_le_add ((win_60_2_z3v8).2) (add_le_add ((win_60_3_z3v8).2) (add_le_add ((win_60_4_z3v8).2) (add_le_add ((win_60_5_z3v8).2) (add_le_add ((win_60_6_z3v8).2) (add_le_add ((win_60_7_z3v8).2) (add_le_add ((win_60_8_z3v8).2) (add_le_add ((win_60_9_z3v8).2) (add_le_add ((win_60_10_z3v8).2) (add_le_add ((win_60_11_z3v8).2) (add_le_add ((win_60_12_z3v8).2) (add_le_add ((win_60_13_z3v8).2) (add_le_add ((win_60_14_z3v8).2) (add_le_add ((win_60_15_z3v8).2) (add_le_add ((win_60_16_z3v8).2) (add_le_add ((win_60_17_z3v8).2) (add_le_add ((win_60_18_z3v8).2) ((win_60_19_z3v8).2))))))))))))))))))))
    have hc : ((49808.467818742306540 : ℝ) + ((49810.783087386438801 : ℝ) + ((49562.335293742040048 : ℝ) + ((50030.350909891804418 : ℝ) + ((50928.362949475110833 : ℝ) + ((49318.428923908478416 : ℝ) + ((50467.271020676719373 : ℝ) + ((50218.786846725439366 : ℝ) + ((49826.911998319561545 : ℝ) + ((50528.031935584126906 : ℝ) + ((49401.500951573961270 : ℝ) + ((49582.959338027184224 : ℝ) + ((51413.102498043826779 : ℝ) + ((49408.311935985656049 : ℝ) + ((50503.828891288135977 : ℝ) + ((50004.293857258399256 : ℝ) + ((51207.476193663234838 : ℝ) + ((49829.649605285198136 : ℝ) + ((49383.792737078166076 : ℝ) + (50927.695349620256684 : ℝ)))))))))))))))))))) ≤ (1002162.342143 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
