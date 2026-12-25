import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB32AZ3v8
import LeanLab.BS2022GRH.ChunksB32BZ3v8
import LeanLab.BS2022GRH.ChunksB32CZ3v8
import LeanLab.BS2022GRH.ChunksB32DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_32_z3v8 : (1000649.581744 : ℝ) ≤
    ∑ p ∈ (Ico 32000000 33000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 32000000 33000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000649.581745 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32000000) (b := 32050000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32050000) (b := 32100000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32100000) (b := 32150000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32150000) (b := 32200000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32200000) (b := 32250000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32250000) (b := 32300000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32300000) (b := 32350000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32350000) (b := 32400000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32400000) (b := 32450000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32450000) (b := 32500000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32500000) (b := 32550000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32550000) (b := 32600000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32600000) (b := 32650000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32650000) (b := 32700000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32700000) (b := 32750000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32750000) (b := 32800000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32800000) (b := 32850000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32850000) (b := 32900000) (c := 33000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32900000) (b := 32950000) (c := 33000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_32_0_z3v8).1) (add_le_add ((win_32_1_z3v8).1) (add_le_add ((win_32_2_z3v8).1) (add_le_add ((win_32_3_z3v8).1) (add_le_add ((win_32_4_z3v8).1) (add_le_add ((win_32_5_z3v8).1) (add_le_add ((win_32_6_z3v8).1) (add_le_add ((win_32_7_z3v8).1) (add_le_add ((win_32_8_z3v8).1) (add_le_add ((win_32_9_z3v8).1) (add_le_add ((win_32_10_z3v8).1) (add_le_add ((win_32_11_z3v8).1) (add_le_add ((win_32_12_z3v8).1) (add_le_add ((win_32_13_z3v8).1) (add_le_add ((win_32_14_z3v8).1) (add_le_add ((win_32_15_z3v8).1) (add_le_add ((win_32_16_z3v8).1) (add_le_add ((win_32_17_z3v8).1) (add_le_add ((win_32_18_z3v8).1) ((win_32_19_z3v8).1))))))))))))))))))))
    have hc : (1000649.581744 : ℝ) ≤ ((49305.630451050884610 : ℝ) + ((50053.264370582256396 : ℝ) + ((50904.742176085037736 : ℝ) + ((49491.821635658100580 : ℝ) + ((49824.774279738620958 : ℝ) + ((50278.773112260973360 : ℝ) + ((49954.720965848870606 : ℝ) + ((50270.460227734225125 : ℝ) + ((49548.573507031346771 : ℝ) + ((50608.024368542532560 : ℝ) + ((49972.531689806704790 : ℝ) + ((50565.146067186324033 : ℝ) + ((49496.970181041028302 : ℝ) + ((50435.686420607824698 : ℝ) + ((50076.771669931190848 : ℝ) + ((49700.488467560398281 : ℝ) + ((49168.336208323018967 : ℝ) + ((50540.020715664458715 : ℝ) + ((50198.276398210469700 : ℝ) + (50254.568831322081017 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_32_0_z3v8).2) (add_le_add ((win_32_1_z3v8).2) (add_le_add ((win_32_2_z3v8).2) (add_le_add ((win_32_3_z3v8).2) (add_le_add ((win_32_4_z3v8).2) (add_le_add ((win_32_5_z3v8).2) (add_le_add ((win_32_6_z3v8).2) (add_le_add ((win_32_7_z3v8).2) (add_le_add ((win_32_8_z3v8).2) (add_le_add ((win_32_9_z3v8).2) (add_le_add ((win_32_10_z3v8).2) (add_le_add ((win_32_11_z3v8).2) (add_le_add ((win_32_12_z3v8).2) (add_le_add ((win_32_13_z3v8).2) (add_le_add ((win_32_14_z3v8).2) (add_le_add ((win_32_15_z3v8).2) (add_le_add ((win_32_16_z3v8).2) (add_le_add ((win_32_17_z3v8).2) (add_le_add ((win_32_18_z3v8).2) ((win_32_19_z3v8).2))))))))))))))))))))
    have hc : ((49305.630451050886659 : ℝ) + ((50053.264370582258476 : ℝ) + ((50904.742176085039851 : ℝ) + ((49491.821635658102636 : ℝ) + ((49824.774279738623028 : ℝ) + ((50278.773112260975449 : ℝ) + ((49954.720965848872681 : ℝ) + ((50270.460227734227213 : ℝ) + ((49548.573507031348829 : ℝ) + ((50608.024368542534662 : ℝ) + ((49972.531689806706865 : ℝ) + ((50565.146067186326132 : ℝ) + ((49496.970181041030357 : ℝ) + ((50435.686420607826792 : ℝ) + ((50076.771669931192927 : ℝ) + ((49700.488467560400344 : ℝ) + ((49168.336208323021008 : ℝ) + ((50540.020715664460812 : ℝ) + ((50198.276398210471783 : ℝ) + (50254.568831322083103 : ℝ)))))))))))))))))))) ≤ (1000649.581745 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
