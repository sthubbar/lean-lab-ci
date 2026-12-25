import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB28AZ3v8
import LeanLab.BS2022GRH.ChunksB28BZ3v8
import LeanLab.BS2022GRH.ChunksB28CZ3v8
import LeanLab.BS2022GRH.ChunksB28DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_28_z3v8 : (999812.588242 : ℝ) ≤
    ∑ p ∈ (Ico 28000000 29000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 28000000 29000000).filter Nat.Prime, log (p : ℝ)) ≤ 999812.588243 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28000000) (b := 28050000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28050000) (b := 28100000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28100000) (b := 28150000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28150000) (b := 28200000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28200000) (b := 28250000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28250000) (b := 28300000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28300000) (b := 28350000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28350000) (b := 28400000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28400000) (b := 28450000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28450000) (b := 28500000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28500000) (b := 28550000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28550000) (b := 28600000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28600000) (b := 28650000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28650000) (b := 28700000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28700000) (b := 28750000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28750000) (b := 28800000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28800000) (b := 28850000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28850000) (b := 28900000) (c := 29000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 28900000) (b := 28950000) (c := 29000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_28_0_z3v8).1) (add_le_add ((win_28_1_z3v8).1) (add_le_add ((win_28_2_z3v8).1) (add_le_add ((win_28_3_z3v8).1) (add_le_add ((win_28_4_z3v8).1) (add_le_add ((win_28_5_z3v8).1) (add_le_add ((win_28_6_z3v8).1) (add_le_add ((win_28_7_z3v8).1) (add_le_add ((win_28_8_z3v8).1) (add_le_add ((win_28_9_z3v8).1) (add_le_add ((win_28_10_z3v8).1) (add_le_add ((win_28_11_z3v8).1) (add_le_add ((win_28_12_z3v8).1) (add_le_add ((win_28_13_z3v8).1) (add_le_add ((win_28_14_z3v8).1) (add_le_add ((win_28_15_z3v8).1) (add_le_add ((win_28_16_z3v8).1) (add_le_add ((win_28_17_z3v8).1) (add_le_add ((win_28_18_z3v8).1) ((win_28_19_z3v8).1))))))))))))))))))))
    have hc : (999812.588242 : ℝ) ≤ ((50931.359194101839217 : ℝ) + ((49684.736298031263036 : ℝ) + ((49861.401545919573246 : ℝ) + ((48957.354985475820409 : ℝ) + ((50901.008847254319883 : ℝ) + ((50425.868996856634742 : ℝ) + ((50139.321247459398063 : ℝ) + ((49440.916460696938146 : ℝ) + ((50183.993832279960827 : ℝ) + ((50154.824804787647863 : ℝ) + ((50005.396996172796887 : ℝ) + ((49855.987729586085702 : ℝ) + ((50358.999841470230751 : ℝ) + ((49745.926310181373978 : ℝ) + ((50025.781775640111326 : ℝ) + ((49670.176448125431622 : ℝ) + ((49211.423442007448588 : ℝ) + ((50384.487140802706502 : ℝ) + ((49805.429964973743984 : ℝ) + (50068.192380967015093 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_28_0_z3v8).2) (add_le_add ((win_28_1_z3v8).2) (add_le_add ((win_28_2_z3v8).2) (add_le_add ((win_28_3_z3v8).2) (add_le_add ((win_28_4_z3v8).2) (add_le_add ((win_28_5_z3v8).2) (add_le_add ((win_28_6_z3v8).2) (add_le_add ((win_28_7_z3v8).2) (add_le_add ((win_28_8_z3v8).2) (add_le_add ((win_28_9_z3v8).2) (add_le_add ((win_28_10_z3v8).2) (add_le_add ((win_28_11_z3v8).2) (add_le_add ((win_28_12_z3v8).2) (add_le_add ((win_28_13_z3v8).2) (add_le_add ((win_28_14_z3v8).2) (add_le_add ((win_28_15_z3v8).2) (add_le_add ((win_28_16_z3v8).2) (add_le_add ((win_28_17_z3v8).2) (add_le_add ((win_28_18_z3v8).2) ((win_28_19_z3v8).2))))))))))))))))))))
    have hc : ((50931.359194101841336 : ℝ) + ((49684.736298031265103 : ℝ) + ((49861.401545919575319 : ℝ) + ((48957.354985475822445 : ℝ) + ((50901.008847254321999 : ℝ) + ((50425.868996856636839 : ℝ) + ((50139.321247459400148 : ℝ) + ((49440.916460696940201 : ℝ) + ((50183.993832279962913 : ℝ) + ((50154.824804787649948 : ℝ) + ((50005.396996172798965 : ℝ) + ((49855.987729586087774 : ℝ) + ((50358.999841470232844 : ℝ) + ((49745.926310181376045 : ℝ) + ((50025.781775640113404 : ℝ) + ((49670.176448125433685 : ℝ) + ((49211.423442007450632 : ℝ) + ((50384.487140802708594 : ℝ) + ((49805.429964973746052 : ℝ) + (50068.192380967017171 : ℝ)))))))))))))))))))) ≤ (999812.588243 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
