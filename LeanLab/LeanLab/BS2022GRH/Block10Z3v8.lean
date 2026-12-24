import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB10AZ3v8
import LeanLab.BS2022GRH.ChunksB10BZ3v8
import LeanLab.BS2022GRH.ChunksB10CZ3v8
import LeanLab.BS2022GRH.ChunksB10DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_10_z3v8 : (1001317.922657 : ℝ) ≤
    ∑ p ∈ (Ico 10000000 11000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 10000000 11000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001317.922658 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10000000) (b := 10050000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10050000) (b := 10100000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10100000) (b := 10150000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10150000) (b := 10200000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10200000) (b := 10250000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10250000) (b := 10300000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10300000) (b := 10350000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10350000) (b := 10400000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10400000) (b := 10450000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10450000) (b := 10500000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10500000) (b := 10550000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10550000) (b := 10600000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10600000) (b := 10650000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10650000) (b := 10700000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10700000) (b := 10750000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10750000) (b := 10800000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10800000) (b := 10850000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10850000) (b := 10900000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10900000) (b := 10950000) (c := 11000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_10_0_z3v8).1) (add_le_add ((win_10_1_z3v8).1) (add_le_add ((win_10_2_z3v8).1) (add_le_add ((win_10_3_z3v8).1) (add_le_add ((win_10_4_z3v8).1) (add_le_add ((win_10_5_z3v8).1) (add_le_add ((win_10_6_z3v8).1) (add_le_add ((win_10_7_z3v8).1) (add_le_add ((win_10_8_z3v8).1) (add_le_add ((win_10_9_z3v8).1) (add_le_add ((win_10_10_z3v8).1) (add_le_add ((win_10_11_z3v8).1) (add_le_add ((win_10_12_z3v8).1) (add_le_add ((win_10_13_z3v8).1) (add_le_add ((win_10_14_z3v8).1) (add_le_add ((win_10_15_z3v8).1) (add_le_add ((win_10_16_z3v8).1) (add_le_add ((win_10_17_z3v8).1) (add_le_add ((win_10_18_z3v8).1) ((win_10_19_z3v8).1))))))))))))))))))))
    have hc : (1001317.922657 : ℝ) ≤ ((50457.476882378690920 : ℝ) + ((50166.630648886140584 : ℝ) + ((50117.554757180963057 : ℝ) + ((49100.104964057443257 : ℝ) + ((49922.065508033582112 : ℝ) + ((50292.300126269229404 : ℝ) + ((49806.843030950410116 : ℝ) + ((50403.343132310164735 : ℝ) + ((50159.740708875065493 : ℝ) + ((50481.734189237191742 : ℝ) + ((50027.727802107627575 : ℝ) + ((50010.019038579707606 : ℝ) + ((50154.109244499558732 : ℝ) + ((50362.806618032448213 : ℝ) + ((50199.203656922817477 : ℝ) + ((49323.107943736544155 : ℝ) + ((50260.462197138368993 : ℝ) + ((49966.917872426814837 : ℝ) + ((50499.701923037759860 : ℝ) + (49606.072412536037260 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_10_0_z3v8).2) (add_le_add ((win_10_1_z3v8).2) (add_le_add ((win_10_2_z3v8).2) (add_le_add ((win_10_3_z3v8).2) (add_le_add ((win_10_4_z3v8).2) (add_le_add ((win_10_5_z3v8).2) (add_le_add ((win_10_6_z3v8).2) (add_le_add ((win_10_7_z3v8).2) (add_le_add ((win_10_8_z3v8).2) (add_le_add ((win_10_9_z3v8).2) (add_le_add ((win_10_10_z3v8).2) (add_le_add ((win_10_11_z3v8).2) (add_le_add ((win_10_12_z3v8).2) (add_le_add ((win_10_13_z3v8).2) (add_le_add ((win_10_14_z3v8).2) (add_le_add ((win_10_15_z3v8).2) (add_le_add ((win_10_16_z3v8).2) (add_le_add ((win_10_17_z3v8).2) (add_le_add ((win_10_18_z3v8).2) ((win_10_19_z3v8).2))))))))))))))))))))
    have hc : ((50457.476882378693075 : ℝ) + ((50166.630648886142718 : ℝ) + ((50117.554757180965185 : ℝ) + ((49100.104964057445340 : ℝ) + ((49922.065508033584229 : ℝ) + ((50292.300126269231536 : ℝ) + ((49806.843030950412226 : ℝ) + ((50403.343132310166870 : ℝ) + ((50159.740708875067617 : ℝ) + ((50481.734189237193879 : ℝ) + ((50027.727802107629692 : ℝ) + ((50010.019038579709722 : ℝ) + ((50154.109244499560854 : ℝ) + ((50362.806618032450342 : ℝ) + ((50199.203656922819599 : ℝ) + ((49323.107943736546240 : ℝ) + ((50260.462197138371117 : ℝ) + ((49966.917872426816948 : ℝ) + ((50499.701923037761992 : ℝ) + (49606.072412536039354 : ℝ)))))))))))))))))))) ≤ (1001317.922658 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
