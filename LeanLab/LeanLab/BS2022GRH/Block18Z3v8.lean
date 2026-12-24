import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB18AZ3v8
import LeanLab.BS2022GRH.ChunksB18BZ3v8
import LeanLab.BS2022GRH.ChunksB18CZ3v8
import LeanLab.BS2022GRH.ChunksB18DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_18_z3v8 : (998686.514992 : ℝ) ≤
    ∑ p ∈ (Ico 18000000 19000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 18000000 19000000).filter Nat.Prime, log (p : ℝ)) ≤ 998686.514993 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18000000) (b := 18050000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18050000) (b := 18100000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18100000) (b := 18150000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18150000) (b := 18200000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18200000) (b := 18250000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18250000) (b := 18300000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18300000) (b := 18350000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18350000) (b := 18400000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18400000) (b := 18450000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18450000) (b := 18500000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18500000) (b := 18550000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18550000) (b := 18600000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18600000) (b := 18650000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18650000) (b := 18700000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18700000) (b := 18750000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18750000) (b := 18800000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18800000) (b := 18850000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18850000) (b := 18900000) (c := 19000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18900000) (b := 18950000) (c := 19000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_18_0_z3v8).1) (add_le_add ((win_18_1_z3v8).1) (add_le_add ((win_18_2_z3v8).1) (add_le_add ((win_18_3_z3v8).1) (add_le_add ((win_18_4_z3v8).1) (add_le_add ((win_18_5_z3v8).1) (add_le_add ((win_18_6_z3v8).1) (add_le_add ((win_18_7_z3v8).1) (add_le_add ((win_18_8_z3v8).1) (add_le_add ((win_18_9_z3v8).1) (add_le_add ((win_18_10_z3v8).1) (add_le_add ((win_18_11_z3v8).1) (add_le_add ((win_18_12_z3v8).1) (add_le_add ((win_18_13_z3v8).1) (add_le_add ((win_18_14_z3v8).1) (add_le_add ((win_18_15_z3v8).1) (add_le_add ((win_18_16_z3v8).1) (add_le_add ((win_18_17_z3v8).1) (add_le_add ((win_18_18_z3v8).1) ((win_18_19_z3v8).1))))))))))))))))))))
    have hc : (998686.514992 : ℝ) ≤ ((49119.368392285979015 : ℝ) + ((49595.401456561366851 : ℝ) + ((50104.986915721050069 : ℝ) + ((49010.018258154357734 : ℝ) + ((50923.977056630700603 : ℝ) + ((50430.661634945378571 : ℝ) + ((50121.117897994414479 : ℝ) + ((49343.198375810868513 : ℝ) + ((50254.550304315200924 : ℝ) + ((49191.863582093744445 : ℝ) + ((49701.863507352297500 : ℝ) + ((50546.728811850191679 : ℝ) + ((50605.086635973426267 : ℝ) + ((49407.661005851216334 : ℝ) + ((50420.324243647813436 : ℝ) + ((49724.885928659973994 : ℝ) + ((49883.567303003732967 : ℝ) + ((50008.703690102504044 : ℝ) + ((50485.866388846963631 : ℝ) + (49806.683602468504101 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_18_0_z3v8).2) (add_le_add ((win_18_1_z3v8).2) (add_le_add ((win_18_2_z3v8).2) (add_le_add ((win_18_3_z3v8).2) (add_le_add ((win_18_4_z3v8).2) (add_le_add ((win_18_5_z3v8).2) (add_le_add ((win_18_6_z3v8).2) (add_le_add ((win_18_7_z3v8).2) (add_le_add ((win_18_8_z3v8).2) (add_le_add ((win_18_9_z3v8).2) (add_le_add ((win_18_10_z3v8).2) (add_le_add ((win_18_11_z3v8).2) (add_le_add ((win_18_12_z3v8).2) (add_le_add ((win_18_13_z3v8).2) (add_le_add ((win_18_14_z3v8).2) (add_le_add ((win_18_15_z3v8).2) (add_le_add ((win_18_16_z3v8).2) (add_le_add ((win_18_17_z3v8).2) (add_le_add ((win_18_18_z3v8).2) ((win_18_19_z3v8).2))))))))))))))))))))
    have hc : ((49119.368392285981113 : ℝ) + ((49595.401456561368968 : ℝ) + ((50104.986915721052208 : ℝ) + ((49010.018258154359825 : ℝ) + ((50923.977056630702776 : ℝ) + ((50430.661634945380722 : ℝ) + ((50121.117897994416617 : ℝ) + ((49343.198375810870618 : ℝ) + ((50254.550304315203067 : ℝ) + ((49191.863582093746542 : ℝ) + ((49701.863507352299618 : ℝ) + ((50546.728811850193834 : ℝ) + ((50605.086635973428423 : ℝ) + ((49407.661005851218439 : ℝ) + ((50420.324243647815584 : ℝ) + ((49724.885928659976112 : ℝ) + ((49883.567303003735091 : ℝ) + ((50008.703690102506173 : ℝ) + ((50485.866388846965780 : ℝ) + (49806.683602468506221 : ℝ)))))))))))))))))))) ≤ (998686.514993 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
