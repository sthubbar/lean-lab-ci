import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB11AZ3v8
import LeanLab.BS2022GRH.ChunksB11BZ3v8
import LeanLab.BS2022GRH.ChunksB11CZ3v8
import LeanLab.BS2022GRH.ChunksB11DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_11_z3v8 : (1000536.520825 : ℝ) ≤
    ∑ p ∈ (Ico 11000000 12000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 11000000 12000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000536.520826 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11000000) (b := 11050000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11050000) (b := 11100000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11100000) (b := 11150000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11150000) (b := 11200000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11200000) (b := 11250000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11250000) (b := 11300000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11300000) (b := 11350000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11350000) (b := 11400000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11400000) (b := 11450000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11450000) (b := 11500000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11500000) (b := 11550000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11550000) (b := 11600000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11600000) (b := 11650000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11650000) (b := 11700000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11700000) (b := 11750000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11750000) (b := 11800000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11800000) (b := 11850000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11850000) (b := 11900000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11900000) (b := 11950000) (c := 12000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_11_0_z3v8).1) (add_le_add ((win_11_1_z3v8).1) (add_le_add ((win_11_2_z3v8).1) (add_le_add ((win_11_3_z3v8).1) (add_le_add ((win_11_4_z3v8).1) (add_le_add ((win_11_5_z3v8).1) (add_le_add ((win_11_6_z3v8).1) (add_le_add ((win_11_7_z3v8).1) (add_le_add ((win_11_8_z3v8).1) (add_le_add ((win_11_9_z3v8).1) (add_le_add ((win_11_10_z3v8).1) (add_le_add ((win_11_11_z3v8).1) (add_le_add ((win_11_12_z3v8).1) (add_le_add ((win_11_13_z3v8).1) (add_le_add ((win_11_14_z3v8).1) (add_le_add ((win_11_15_z3v8).1) (add_le_add ((win_11_16_z3v8).1) (add_le_add ((win_11_17_z3v8).1) (add_le_add ((win_11_18_z3v8).1) ((win_11_19_z3v8).1))))))))))))))))))))
    have hc : (1000536.520825 : ℝ) ≤ ((49619.985221562167888 : ℝ) + ((50769.198821425049200 : ℝ) + ((49647.608091212547181 : ℝ) + ((50407.840061672430545 : ℝ) + ((49804.869625644786393 : ℝ) + ((49688.577834321264406 : ℝ) + ((49783.330515517988555 : ℝ) + ((49796.832315086988881 : ℝ) + ((49696.510902749132329 : ℝ) + ((50376.294130025620482 : ℝ) + ((50454.926606224648273 : ℝ) + ((49833.976489287866128 : ℝ) + ((50416.489808875665076 : ℝ) + ((50202.073831217280768 : ℝ) + ((49922.306538021268984 : ℝ) + ((49935.379793054381046 : ℝ) + ((49589.992380846677365 : ℝ) + ((50303.343114383043391 : ℝ) + ((50267.456358637866457 : ℝ) + (50019.528385864037976 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_11_0_z3v8).2) (add_le_add ((win_11_1_z3v8).2) (add_le_add ((win_11_2_z3v8).2) (add_le_add ((win_11_3_z3v8).2) (add_le_add ((win_11_4_z3v8).2) (add_le_add ((win_11_5_z3v8).2) (add_le_add ((win_11_6_z3v8).2) (add_le_add ((win_11_7_z3v8).2) (add_le_add ((win_11_8_z3v8).2) (add_le_add ((win_11_9_z3v8).2) (add_le_add ((win_11_10_z3v8).2) (add_le_add ((win_11_11_z3v8).2) (add_le_add ((win_11_12_z3v8).2) (add_le_add ((win_11_13_z3v8).2) (add_le_add ((win_11_14_z3v8).2) (add_le_add ((win_11_15_z3v8).2) (add_le_add ((win_11_16_z3v8).2) (add_le_add ((win_11_17_z3v8).2) (add_le_add ((win_11_18_z3v8).2) ((win_11_19_z3v8).2))))))))))))))))))))
    have hc : ((49619.985221562169985 : ℝ) + ((50769.198821425051343 : ℝ) + ((49647.608091212549275 : ℝ) + ((50407.840061672432671 : ℝ) + ((49804.869625644788493 : ℝ) + ((49688.577834321266500 : ℝ) + ((49783.330515517990652 : ℝ) + ((49796.832315086990978 : ℝ) + ((49696.510902749134421 : ℝ) + ((50376.294130025622603 : ℝ) + ((50454.926606224650397 : ℝ) + ((49833.976489287868225 : ℝ) + ((50416.489808875667197 : ℝ) + ((50202.073831217282879 : ℝ) + ((49922.306538021271083 : ℝ) + ((49935.379793054383144 : ℝ) + ((49589.992380846679449 : ℝ) + ((50303.343114383045504 : ℝ) + ((50267.456358637868568 : ℝ) + (50019.528385864040077 : ℝ)))))))))))))))))))) ≤ (1000536.520826 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
