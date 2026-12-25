import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB40AZ3v8
import LeanLab.BS2022GRH.ChunksB40BZ3v8
import LeanLab.BS2022GRH.ChunksB40CZ3v8
import LeanLab.BS2022GRH.ChunksB40DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_40_z3v8 : (1000243.086665 : ℝ) ≤
    ∑ p ∈ (Ico 40000000 41000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 40000000 41000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000243.086666 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40000000) (b := 40050000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40050000) (b := 40100000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40100000) (b := 40150000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40150000) (b := 40200000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40200000) (b := 40250000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40250000) (b := 40300000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40300000) (b := 40350000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40350000) (b := 40400000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40400000) (b := 40450000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40450000) (b := 40500000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40500000) (b := 40550000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40550000) (b := 40600000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40600000) (b := 40650000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40650000) (b := 40700000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40700000) (b := 40750000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40750000) (b := 40800000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40800000) (b := 40850000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40850000) (b := 40900000) (c := 41000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 40900000) (b := 40950000) (c := 41000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_40_0_z3v8).1) (add_le_add ((win_40_1_z3v8).1) (add_le_add ((win_40_2_z3v8).1) (add_le_add ((win_40_3_z3v8).1) (add_le_add ((win_40_4_z3v8).1) (add_le_add ((win_40_5_z3v8).1) (add_le_add ((win_40_6_z3v8).1) (add_le_add ((win_40_7_z3v8).1) (add_le_add ((win_40_8_z3v8).1) (add_le_add ((win_40_9_z3v8).1) (add_le_add ((win_40_10_z3v8).1) (add_le_add ((win_40_11_z3v8).1) (add_le_add ((win_40_12_z3v8).1) (add_le_add ((win_40_13_z3v8).1) (add_le_add ((win_40_14_z3v8).1) (add_le_add ((win_40_15_z3v8).1) (add_le_add ((win_40_16_z3v8).1) (add_le_add ((win_40_17_z3v8).1) (add_le_add ((win_40_18_z3v8).1) ((win_40_19_z3v8).1))))))))))))))))))))
    have hc : (1000243.086665 : ℝ) ≤ ((49591.697347954064769 : ℝ) + ((50488.086980366854622 : ℝ) + ((50141.510138809733494 : ℝ) + ((49777.388879024881820 : ℝ) + ((49448.242355374335970 : ℝ) + ((51080.296407008929403 : ℝ) + ((50365.892920438490290 : ℝ) + ((50474.539904687448705 : ℝ) + ((49129.467894981619788 : ℝ) + ((50639.328217754075533 : ℝ) + ((49679.440376314189043 : ℝ) + ((48929.633789074824771 : ℝ) + ((49826.580484557770548 : ℝ) + ((50057.860517622204197 : ℝ) + ((50919.953452507991458 : ℝ) + ((50818.382034851396471 : ℝ) + ((50085.900381727490636 : ℝ) + ((49213.064046945479503 : ℝ) + ((49269.107081990403527 : ℝ) + (50306.713453191675079 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_40_0_z3v8).2) (add_le_add ((win_40_1_z3v8).2) (add_le_add ((win_40_2_z3v8).2) (add_le_add ((win_40_3_z3v8).2) (add_le_add ((win_40_4_z3v8).2) (add_le_add ((win_40_5_z3v8).2) (add_le_add ((win_40_6_z3v8).2) (add_le_add ((win_40_7_z3v8).2) (add_le_add ((win_40_8_z3v8).2) (add_le_add ((win_40_9_z3v8).2) (add_le_add ((win_40_10_z3v8).2) (add_le_add ((win_40_11_z3v8).2) (add_le_add ((win_40_12_z3v8).2) (add_le_add ((win_40_13_z3v8).2) (add_le_add ((win_40_14_z3v8).2) (add_le_add ((win_40_15_z3v8).2) (add_le_add ((win_40_16_z3v8).2) (add_le_add ((win_40_17_z3v8).2) (add_le_add ((win_40_18_z3v8).2) ((win_40_19_z3v8).2))))))))))))))))))))
    have hc : ((49591.697347954066872 : ℝ) + ((50488.086980366856763 : ℝ) + ((50141.510138809735620 : ℝ) + ((49777.388879024883930 : ℝ) + ((49448.242355374338066 : ℝ) + ((51080.296407008931569 : ℝ) + ((50365.892920438492425 : ℝ) + ((50474.539904687450845 : ℝ) + ((49129.467894981621870 : ℝ) + ((50639.328217754077679 : ℝ) + ((49679.440376314191148 : ℝ) + ((48929.633789074826844 : ℝ) + ((49826.580484557772659 : ℝ) + ((50057.860517622206318 : ℝ) + ((50919.953452507993616 : ℝ) + ((50818.382034851398624 : ℝ) + ((50085.900381727492758 : ℝ) + ((49213.064046945481587 : ℝ) + ((49269.107081990405613 : ℝ) + (50306.713453191677209 : ℝ)))))))))))))))))))) ≤ (1000243.086666 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
