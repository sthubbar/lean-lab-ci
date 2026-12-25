import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB33AZ3v8
import LeanLab.BS2022GRH.ChunksB33BZ3v8
import LeanLab.BS2022GRH.ChunksB33CZ3v8
import LeanLab.BS2022GRH.ChunksB33DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_33_z3v8 : (999976.359849 : ℝ) ≤
    ∑ p ∈ (Ico 33000000 34000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 33000000 34000000).filter Nat.Prime, log (p : ℝ)) ≤ 999976.359850 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33000000) (b := 33050000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33050000) (b := 33100000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33100000) (b := 33150000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33150000) (b := 33200000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33200000) (b := 33250000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33250000) (b := 33300000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33300000) (b := 33350000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33350000) (b := 33400000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33400000) (b := 33450000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33450000) (b := 33500000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33500000) (b := 33550000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33550000) (b := 33600000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33600000) (b := 33650000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33650000) (b := 33700000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33700000) (b := 33750000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33750000) (b := 33800000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33800000) (b := 33850000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33850000) (b := 33900000) (c := 34000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 33900000) (b := 33950000) (c := 34000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_33_0_z3v8).1) (add_le_add ((win_33_1_z3v8).1) (add_le_add ((win_33_2_z3v8).1) (add_le_add ((win_33_3_z3v8).1) (add_le_add ((win_33_4_z3v8).1) (add_le_add ((win_33_5_z3v8).1) (add_le_add ((win_33_6_z3v8).1) (add_le_add ((win_33_7_z3v8).1) (add_le_add ((win_33_8_z3v8).1) (add_le_add ((win_33_9_z3v8).1) (add_le_add ((win_33_10_z3v8).1) (add_le_add ((win_33_11_z3v8).1) (add_le_add ((win_33_12_z3v8).1) (add_le_add ((win_33_13_z3v8).1) (add_le_add ((win_33_14_z3v8).1) (add_le_add ((win_33_15_z3v8).1) (add_le_add ((win_33_16_z3v8).1) (add_le_add ((win_33_17_z3v8).1) (add_le_add ((win_33_18_z3v8).1) ((win_33_19_z3v8).1))))))))))))))))))))
    have hc : (999976.359849 : ℝ) ≤ ((49427.967616179941982 : ℝ) + ((49570.809756549009875 : ℝ) + ((50354.332961353993241 : ℝ) + ((50202.859501665495883 : ℝ) + ((50137.980803669965798 : ℝ) + ((50263.555106480263610 : ℝ) + ((50267.909130969420264 : ℝ) + ((50428.169477516536726 : ℝ) + ((50224.632233013996472 : ℝ) + ((49830.456578501958793 : ℝ) + ((49436.227704150811553 : ℝ) + ((50150.953317601607932 : ℝ) + ((49722.021791785369914 : ℝ) + ((50107.587473236868789 : ℝ) + ((49955.868696612190940 : ℝ) + ((50202.804587577448832 : ℝ) + ((50432.475389118529176 : ℝ) + ((50402.103650578832265 : ℝ) + ((49435.380963482954015 : ℝ) + (49422.263109434668318 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_33_0_z3v8).2) (add_le_add ((win_33_1_z3v8).2) (add_le_add ((win_33_2_z3v8).2) (add_le_add ((win_33_3_z3v8).2) (add_le_add ((win_33_4_z3v8).2) (add_le_add ((win_33_5_z3v8).2) (add_le_add ((win_33_6_z3v8).2) (add_le_add ((win_33_7_z3v8).2) (add_le_add ((win_33_8_z3v8).2) (add_le_add ((win_33_9_z3v8).2) (add_le_add ((win_33_10_z3v8).2) (add_le_add ((win_33_11_z3v8).2) (add_le_add ((win_33_12_z3v8).2) (add_le_add ((win_33_13_z3v8).2) (add_le_add ((win_33_14_z3v8).2) (add_le_add ((win_33_15_z3v8).2) (add_le_add ((win_33_16_z3v8).2) (add_le_add ((win_33_17_z3v8).2) (add_le_add ((win_33_18_z3v8).2) ((win_33_19_z3v8).2))))))))))))))))))))
    have hc : ((49427.967616179944101 : ℝ) + ((49570.809756549012000 : ℝ) + ((50354.332961353995399 : ℝ) + ((50202.859501665498035 : ℝ) + ((50137.980803669967947 : ℝ) + ((50263.555106480265765 : ℝ) + ((50267.909130969422418 : ℝ) + ((50428.169477516538887 : ℝ) + ((50224.632233013998624 : ℝ) + ((49830.456578501960928 : ℝ) + ((49436.227704150813671 : ℝ) + ((50150.953317601610080 : ℝ) + ((49722.021791785372044 : ℝ) + ((50107.587473236870935 : ℝ) + ((49955.868696612193080 : ℝ) + ((50202.804587577450982 : ℝ) + ((50432.475389118531335 : ℝ) + ((50402.103650578834423 : ℝ) + ((49435.380963482956131 : ℝ) + (49422.263109434670434 : ℝ)))))))))))))))))))) ≤ (999976.359850 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
