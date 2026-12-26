import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB46AZ3v8
import LeanLab.BS2022GRH.ChunksB46BZ3v8
import LeanLab.BS2022GRH.ChunksB46CZ3v8
import LeanLab.BS2022GRH.ChunksB46DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_46_z3v8 : (999976.519655 : ℝ) ≤
    ∑ p ∈ (Ico 46000000 47000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 46000000 47000000).filter Nat.Prime, log (p : ℝ)) ≤ 999976.519656 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46000000) (b := 46050000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46050000) (b := 46100000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46100000) (b := 46150000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46150000) (b := 46200000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46200000) (b := 46250000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46250000) (b := 46300000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46300000) (b := 46350000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46350000) (b := 46400000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46400000) (b := 46450000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46450000) (b := 46500000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46500000) (b := 46550000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46550000) (b := 46600000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46600000) (b := 46650000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46650000) (b := 46700000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46700000) (b := 46750000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46750000) (b := 46800000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46800000) (b := 46850000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46850000) (b := 46900000) (c := 47000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 46900000) (b := 46950000) (c := 47000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_46_0_z3v8).1) (add_le_add ((win_46_1_z3v8).1) (add_le_add ((win_46_2_z3v8).1) (add_le_add ((win_46_3_z3v8).1) (add_le_add ((win_46_4_z3v8).1) (add_le_add ((win_46_5_z3v8).1) (add_le_add ((win_46_6_z3v8).1) (add_le_add ((win_46_7_z3v8).1) (add_le_add ((win_46_8_z3v8).1) (add_le_add ((win_46_9_z3v8).1) (add_le_add ((win_46_10_z3v8).1) (add_le_add ((win_46_11_z3v8).1) (add_le_add ((win_46_12_z3v8).1) (add_le_add ((win_46_13_z3v8).1) (add_le_add ((win_46_14_z3v8).1) (add_le_add ((win_46_15_z3v8).1) (add_le_add ((win_46_16_z3v8).1) (add_le_add ((win_46_17_z3v8).1) (add_le_add ((win_46_18_z3v8).1) ((win_46_19_z3v8).1))))))))))))))))))))
    have hc : (999976.519655 : ℝ) ≤ ((50269.739838610469626 : ℝ) + ((49919.913293379369267 : ℝ) + ((49323.001295234599480 : ℝ) + ((49926.054208994063265 : ℝ) + ((50017.339127724676363 : ℝ) + ((49155.556801224149992 : ℝ) + ((50535.358996639007557 : ℝ) + ((49691.140314497836477 : ℝ) + ((49976.617365644845982 : ℝ) + ((50156.228900225791701 : ℝ) + ((50123.949235002618042 : ℝ) + ((49667.948733834053608 : ℝ) + ((50801.033328663943098 : ℝ) + ((50239.058394051027447 : ℝ) + ((49800.616432421462531 : ℝ) + ((50103.867702797224265 : ℝ) + ((49859.613595796131336 : ℝ) + ((50551.507115689207121 : ℝ) + ((49671.339590947004405 : ℝ) + (50186.635383622877109 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_46_0_z3v8).2) (add_le_add ((win_46_1_z3v8).2) (add_le_add ((win_46_2_z3v8).2) (add_le_add ((win_46_3_z3v8).2) (add_le_add ((win_46_4_z3v8).2) (add_le_add ((win_46_5_z3v8).2) (add_le_add ((win_46_6_z3v8).2) (add_le_add ((win_46_7_z3v8).2) (add_le_add ((win_46_8_z3v8).2) (add_le_add ((win_46_9_z3v8).2) (add_le_add ((win_46_10_z3v8).2) (add_le_add ((win_46_11_z3v8).2) (add_le_add ((win_46_12_z3v8).2) (add_le_add ((win_46_13_z3v8).2) (add_le_add ((win_46_14_z3v8).2) (add_le_add ((win_46_15_z3v8).2) (add_le_add ((win_46_16_z3v8).2) (add_le_add ((win_46_17_z3v8).2) (add_le_add ((win_46_18_z3v8).2) ((win_46_19_z3v8).2))))))))))))))))))))
    have hc : ((50269.739838610471741 : ℝ) + ((49919.913293379371368 : ℝ) + ((49323.001295234601555 : ℝ) + ((49926.054208994065365 : ℝ) + ((50017.339127724678467 : ℝ) + ((49155.556801224152059 : ℝ) + ((50535.358996639009682 : ℝ) + ((49691.140314497838566 : ℝ) + ((49976.617365644848084 : ℝ) + ((50156.228900225793810 : ℝ) + ((50123.949235002620150 : ℝ) + ((49667.948733834055696 : ℝ) + ((50801.033328663945234 : ℝ) + ((50239.058394051029559 : ℝ) + ((49800.616432421464624 : ℝ) + ((50103.867702797226371 : ℝ) + ((49859.613595796133431 : ℝ) + ((50551.507115689209246 : ℝ) + ((49671.339590947006493 : ℝ) + (50186.635383622879219 : ℝ)))))))))))))))))))) ≤ (999976.519656 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
