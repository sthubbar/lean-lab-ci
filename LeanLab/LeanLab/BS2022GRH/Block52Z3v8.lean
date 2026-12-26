import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB52AZ3v8
import LeanLab.BS2022GRH.ChunksB52BZ3v8
import LeanLab.BS2022GRH.ChunksB52CZ3v8
import LeanLab.BS2022GRH.ChunksB52DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_52_z3v8 : (999188.747907 : ℝ) ≤
    ∑ p ∈ (Ico 52000000 53000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 52000000 53000000).filter Nat.Prime, log (p : ℝ)) ≤ 999188.747908 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52000000) (b := 52050000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52050000) (b := 52100000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52100000) (b := 52150000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52150000) (b := 52200000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52200000) (b := 52250000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52250000) (b := 52300000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52300000) (b := 52350000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52350000) (b := 52400000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52400000) (b := 52450000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52450000) (b := 52500000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52500000) (b := 52550000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52550000) (b := 52600000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52600000) (b := 52650000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52650000) (b := 52700000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52700000) (b := 52750000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52750000) (b := 52800000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52800000) (b := 52850000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52850000) (b := 52900000) (c := 53000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 52900000) (b := 52950000) (c := 53000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_52_0_z3v8).1) (add_le_add ((win_52_1_z3v8).1) (add_le_add ((win_52_2_z3v8).1) (add_le_add ((win_52_3_z3v8).1) (add_le_add ((win_52_4_z3v8).1) (add_le_add ((win_52_5_z3v8).1) (add_le_add ((win_52_6_z3v8).1) (add_le_add ((win_52_7_z3v8).1) (add_le_add ((win_52_8_z3v8).1) (add_le_add ((win_52_9_z3v8).1) (add_le_add ((win_52_10_z3v8).1) (add_le_add ((win_52_11_z3v8).1) (add_le_add ((win_52_12_z3v8).1) (add_le_add ((win_52_13_z3v8).1) (add_le_add ((win_52_14_z3v8).1) (add_le_add ((win_52_15_z3v8).1) (add_le_add ((win_52_16_z3v8).1) (add_le_add ((win_52_17_z3v8).1) (add_le_add ((win_52_18_z3v8).1) ((win_52_19_z3v8).1))))))))))))))))))))
    have hc : (999188.747907 : ℝ) ≤ ((50085.848687495405267 : ℝ) + ((50532.749238316472256 : ℝ) + ((49362.726455145254662 : ℝ) + ((49791.868740030740740 : ℝ) + ((49759.002328548385432 : ℝ) + ((49068.560922626864917 : ℝ) + ((50457.508866986458832 : ℝ) + ((50442.439399265999951 : ℝ) + ((49609.731466083840157 : ℝ) + ((49985.684450100505897 : ℝ) + ((49615.053921873757172 : ℝ) + ((49831.031737180031097 : ℝ) + ((51060.431092048967787 : ℝ) + ((49391.879629607116312 : ℝ) + ((49892.361403168281578 : ℝ) + ((50215.087508123181877 : ℝ) + ((50039.933731236862283 : ℝ) + ((50078.163454707325089 : ℝ) + ((49991.902599872767043 : ℝ) + (49976.782275270323804 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_52_0_z3v8).2) (add_le_add ((win_52_1_z3v8).2) (add_le_add ((win_52_2_z3v8).2) (add_le_add ((win_52_3_z3v8).2) (add_le_add ((win_52_4_z3v8).2) (add_le_add ((win_52_5_z3v8).2) (add_le_add ((win_52_6_z3v8).2) (add_le_add ((win_52_7_z3v8).2) (add_le_add ((win_52_8_z3v8).2) (add_le_add ((win_52_9_z3v8).2) (add_le_add ((win_52_10_z3v8).2) (add_le_add ((win_52_11_z3v8).2) (add_le_add ((win_52_12_z3v8).2) (add_le_add ((win_52_13_z3v8).2) (add_le_add ((win_52_14_z3v8).2) (add_le_add ((win_52_15_z3v8).2) (add_le_add ((win_52_16_z3v8).2) (add_le_add ((win_52_17_z3v8).2) (add_le_add ((win_52_18_z3v8).2) ((win_52_19_z3v8).2))))))))))))))))))))
    have hc : ((50085.848687495407359 : ℝ) + ((50532.749238316474368 : ℝ) + ((49362.726455145256725 : ℝ) + ((49791.868740030742820 : ℝ) + ((49759.002328548387510 : ℝ) + ((49068.560922626866967 : ℝ) + ((50457.508866986460939 : ℝ) + ((50442.439399266002058 : ℝ) + ((49609.731466083842229 : ℝ) + ((49985.684450100507984 : ℝ) + ((49615.053921873759244 : ℝ) + ((49831.031737180033178 : ℝ) + ((51060.431092048969919 : ℝ) + ((49391.879629607118374 : ℝ) + ((49892.361403168283661 : ℝ) + ((50215.087508123183974 : ℝ) + ((50039.933731236864372 : ℝ) + ((50078.163454707327179 : ℝ) + ((49991.902599872769130 : ℝ) + (49976.782275270325890 : ℝ)))))))))))))))))))) ≤ (999188.747908 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
