import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB86AZ3v8
import LeanLab.BS2022GRH.ChunksB86BZ3v8
import LeanLab.BS2022GRH.ChunksB86CZ3v8
import LeanLab.BS2022GRH.ChunksB86DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_86_z3v8 : (999860.63636 : ℝ) ≤
    ∑ p ∈ (Ico 86000000 87000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 86000000 87000000).filter Nat.Prime, log (p : ℝ)) ≤ 999860.636361 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86000000) (b := 86050000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86050000) (b := 86100000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86100000) (b := 86150000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86150000) (b := 86200000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86200000) (b := 86250000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86250000) (b := 86300000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86300000) (b := 86350000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86350000) (b := 86400000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86400000) (b := 86450000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86450000) (b := 86500000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86500000) (b := 86550000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86550000) (b := 86600000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86600000) (b := 86650000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86650000) (b := 86700000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86700000) (b := 86750000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86750000) (b := 86800000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86800000) (b := 86850000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86850000) (b := 86900000) (c := 87000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86900000) (b := 86950000) (c := 87000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_86_0_z3v8).1) (add_le_add ((win_86_1_z3v8).1) (add_le_add ((win_86_2_z3v8).1) (add_le_add ((win_86_3_z3v8).1) (add_le_add ((win_86_4_z3v8).1) (add_le_add ((win_86_5_z3v8).1) (add_le_add ((win_86_6_z3v8).1) (add_le_add ((win_86_7_z3v8).1) (add_le_add ((win_86_8_z3v8).1) (add_le_add ((win_86_9_z3v8).1) (add_le_add ((win_86_10_z3v8).1) (add_le_add ((win_86_11_z3v8).1) (add_le_add ((win_86_12_z3v8).1) (add_le_add ((win_86_13_z3v8).1) (add_le_add ((win_86_14_z3v8).1) (add_le_add ((win_86_15_z3v8).1) (add_le_add ((win_86_16_z3v8).1) (add_le_add ((win_86_17_z3v8).1) (add_le_add ((win_86_18_z3v8).1) ((win_86_19_z3v8).1))))))))))))))))))))
    have hc : (999860.63636 : ℝ) ≤ ((50315.995796671770040 : ℝ) + ((50335.858693057698436 : ℝ) + ((49314.259517248899190 : ℝ) + ((49863.988313713245803 : ℝ) + ((49755.939544210527974 : ℝ) + ((49921.974737849104197 : ℝ) + ((50033.194448257986473 : ℝ) + ((50272.353315686989710 : ℝ) + ((50146.024921468856994 : ℝ) + ((49855.190913204157219 : ℝ) + ((50679.178491047951425 : ℝ) + ((49693.858159199501288 : ℝ) + ((50554.455982318791254 : ℝ) + ((49276.618142516317635 : ℝ) + ((50137.246506545606968 : ℝ) + ((50175.386252921145322 : ℝ) + ((49409.224856376342678 : ℝ) + ((51055.985610339528100 : ℝ) + ((49119.853032068151445 : ℝ) + (49944.049125704057981 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_86_0_z3v8).2) (add_le_add ((win_86_1_z3v8).2) (add_le_add ((win_86_2_z3v8).2) (add_le_add ((win_86_3_z3v8).2) (add_le_add ((win_86_4_z3v8).2) (add_le_add ((win_86_5_z3v8).2) (add_le_add ((win_86_6_z3v8).2) (add_le_add ((win_86_7_z3v8).2) (add_le_add ((win_86_8_z3v8).2) (add_le_add ((win_86_9_z3v8).2) (add_le_add ((win_86_10_z3v8).2) (add_le_add ((win_86_11_z3v8).2) (add_le_add ((win_86_12_z3v8).2) (add_le_add ((win_86_13_z3v8).2) (add_le_add ((win_86_14_z3v8).2) (add_le_add ((win_86_15_z3v8).2) (add_le_add ((win_86_16_z3v8).2) (add_le_add ((win_86_17_z3v8).2) (add_le_add ((win_86_18_z3v8).2) ((win_86_19_z3v8).2))))))))))))))))))))
    have hc : ((50315.995796671772164 : ℝ) + ((50335.858693057700561 : ℝ) + ((49314.259517248901272 : ℝ) + ((49863.988313713247908 : ℝ) + ((49755.939544210530074 : ℝ) + ((49921.974737849106305 : ℝ) + ((50033.194448257988585 : ℝ) + ((50272.353315686991832 : ℝ) + ((50146.024921468859111 : ℝ) + ((49855.190913204159323 : ℝ) + ((50679.178491047953564 : ℝ) + ((49693.858159199503385 : ℝ) + ((50554.455982318793387 : ℝ) + ((49276.618142516319715 : ℝ) + ((50137.246506545609084 : ℝ) + ((50175.386252921147439 : ℝ) + ((49409.224856376344763 : ℝ) + ((51055.985610339530255 : ℝ) + ((49119.853032068153517 : ℝ) + (49944.049125704060088 : ℝ)))))))))))))))))))) ≤ (999860.636361 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
