import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB48AZ3v8
import LeanLab.BS2022GRH.ChunksB48BZ3v8
import LeanLab.BS2022GRH.ChunksB48CZ3v8
import LeanLab.BS2022GRH.ChunksB48DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_48_z3v8 : (997884.109016 : ℝ) ≤
    ∑ p ∈ (Ico 48000000 49000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 48000000 49000000).filter Nat.Prime, log (p : ℝ)) ≤ 997884.109017 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48000000) (b := 48050000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48050000) (b := 48100000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48100000) (b := 48150000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48150000) (b := 48200000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48200000) (b := 48250000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48250000) (b := 48300000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48300000) (b := 48350000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48350000) (b := 48400000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48400000) (b := 48450000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48450000) (b := 48500000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48500000) (b := 48550000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48550000) (b := 48600000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48600000) (b := 48650000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48650000) (b := 48700000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48700000) (b := 48750000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48750000) (b := 48800000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48800000) (b := 48850000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48850000) (b := 48900000) (c := 49000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 48900000) (b := 48950000) (c := 49000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_48_0_z3v8).1) (add_le_add ((win_48_1_z3v8).1) (add_le_add ((win_48_2_z3v8).1) (add_le_add ((win_48_3_z3v8).1) (add_le_add ((win_48_4_z3v8).1) (add_le_add ((win_48_5_z3v8).1) (add_le_add ((win_48_6_z3v8).1) (add_le_add ((win_48_7_z3v8).1) (add_le_add ((win_48_8_z3v8).1) (add_le_add ((win_48_9_z3v8).1) (add_le_add ((win_48_10_z3v8).1) (add_le_add ((win_48_11_z3v8).1) (add_le_add ((win_48_12_z3v8).1) (add_le_add ((win_48_13_z3v8).1) (add_le_add ((win_48_14_z3v8).1) (add_le_add ((win_48_15_z3v8).1) (add_le_add ((win_48_16_z3v8).1) (add_le_add ((win_48_17_z3v8).1) (add_le_add ((win_48_18_z3v8).1) ((win_48_19_z3v8).1))))))))))))))))))))
    have hc : (997884.109016 : ℝ) ≤ ((49435.802500725735731 : ℝ) + ((49951.696583087109976 : ℝ) + ((50149.196889034449279 : ℝ) + ((49709.892336411349920 : ℝ) + ((49235.135726032861327 : ℝ) + ((50140.327533139415943 : ℝ) + ((50904.088469972620692 : ℝ) + ((49756.937207431265471 : ℝ) + ((49087.387108778045342 : ℝ) + ((50435.196602718197874 : ℝ) + ((50473.514107158187190 : ℝ) + ((49326.071135777761390 : ℝ) + ((49488.192387019447282 : ℝ) + ((50500.018397565517218 : ℝ) + ((49175.329923114600693 : ℝ) + ((49638.464692213204392 : ℝ) + ((50615.007044546162343 : ℝ) + ((50086.808062477676324 : ℝ) + ((50213.656054680578333 : ℝ) + (49561.386254250112919 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_48_0_z3v8).2) (add_le_add ((win_48_1_z3v8).2) (add_le_add ((win_48_2_z3v8).2) (add_le_add ((win_48_3_z3v8).2) (add_le_add ((win_48_4_z3v8).2) (add_le_add ((win_48_5_z3v8).2) (add_le_add ((win_48_6_z3v8).2) (add_le_add ((win_48_7_z3v8).2) (add_le_add ((win_48_8_z3v8).2) (add_le_add ((win_48_9_z3v8).2) (add_le_add ((win_48_10_z3v8).2) (add_le_add ((win_48_11_z3v8).2) (add_le_add ((win_48_12_z3v8).2) (add_le_add ((win_48_13_z3v8).2) (add_le_add ((win_48_14_z3v8).2) (add_le_add ((win_48_15_z3v8).2) (add_le_add ((win_48_16_z3v8).2) (add_le_add ((win_48_17_z3v8).2) (add_le_add ((win_48_18_z3v8).2) ((win_48_19_z3v8).2))))))))))))))))))))
    have hc : ((49435.802500725737806 : ℝ) + ((49951.696583087112072 : ℝ) + ((50149.196889034451384 : ℝ) + ((49709.892336411352006 : ℝ) + ((49235.135726032863393 : ℝ) + ((50140.327533139418047 : ℝ) + ((50904.088469972622828 : ℝ) + ((49756.937207431267558 : ℝ) + ((49087.387108778047401 : ℝ) + ((50435.196602718199990 : ℝ) + ((50473.514107158189307 : ℝ) + ((49326.071135777763459 : ℝ) + ((49488.192387019449358 : ℝ) + ((50500.018397565519336 : ℝ) + ((49175.329923114602755 : ℝ) + ((49638.464692213206474 : ℝ) + ((50615.007044546164465 : ℝ) + ((50086.808062477678424 : ℝ) + ((50213.656054680580438 : ℝ) + (49561.386254250114997 : ℝ)))))))))))))))))))) ≤ (997884.109017 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
