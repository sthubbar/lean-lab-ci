import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB64AZ3v8
import LeanLab.BS2022GRH.ChunksB64BZ3v8
import LeanLab.BS2022GRH.ChunksB64CZ3v8
import LeanLab.BS2022GRH.ChunksB64DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_64_z3v8 : (997434.444115 : ℝ) ≤
    ∑ p ∈ (Ico 64000000 65000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 64000000 65000000).filter Nat.Prime, log (p : ℝ)) ≤ 997434.444116 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64000000) (b := 64050000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64050000) (b := 64100000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64100000) (b := 64150000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64150000) (b := 64200000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64200000) (b := 64250000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64250000) (b := 64300000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64300000) (b := 64350000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64350000) (b := 64400000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64400000) (b := 64450000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64450000) (b := 64500000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64500000) (b := 64550000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64550000) (b := 64600000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64600000) (b := 64650000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64650000) (b := 64700000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64700000) (b := 64750000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64750000) (b := 64800000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64800000) (b := 64850000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64850000) (b := 64900000) (c := 65000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64900000) (b := 64950000) (c := 65000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_64_0_z3v8).1) (add_le_add ((win_64_1_z3v8).1) (add_le_add ((win_64_2_z3v8).1) (add_le_add ((win_64_3_z3v8).1) (add_le_add ((win_64_4_z3v8).1) (add_le_add ((win_64_5_z3v8).1) (add_le_add ((win_64_6_z3v8).1) (add_le_add ((win_64_7_z3v8).1) (add_le_add ((win_64_8_z3v8).1) (add_le_add ((win_64_9_z3v8).1) (add_le_add ((win_64_10_z3v8).1) (add_le_add ((win_64_11_z3v8).1) (add_le_add ((win_64_12_z3v8).1) (add_le_add ((win_64_13_z3v8).1) (add_le_add ((win_64_14_z3v8).1) (add_le_add ((win_64_15_z3v8).1) (add_le_add ((win_64_16_z3v8).1) (add_le_add ((win_64_17_z3v8).1) (add_le_add ((win_64_18_z3v8).1) ((win_64_19_z3v8).1))))))))))))))))))))
    have hc : (997434.444115 : ℝ) ≤ ((49646.364737668409844 : ℝ) + ((50241.709013178233995 : ℝ) + ((50495.555143512743934 : ℝ) + ((49491.036471273382528 : ℝ) + ((49439.224557434505268 : ℝ) + ((51203.289958373631228 : ℝ) + ((49623.315331186924653 : ℝ) + ((50021.021082804498367 : ℝ) + ((50059.128802296554469 : ℝ) + ((49791.573274956813215 : ℝ) + ((49775.732019408941052 : ℝ) + ((48968.624827178038217 : ℝ) + ((49564.217557446599872 : ℝ) + ((50213.800655138911419 : ℝ) + ((49172.782466734733766 : ℝ) + ((49660.532822249882735 : ℝ) + ((50076.368860794324415 : ℝ) + ((50114.513959652040869 : ℝ) + ((49846.811297131156205 : ℝ) + (50028.841277122628243 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_64_0_z3v8).2) (add_le_add ((win_64_1_z3v8).2) (add_le_add ((win_64_2_z3v8).2) (add_le_add ((win_64_3_z3v8).2) (add_le_add ((win_64_4_z3v8).2) (add_le_add ((win_64_5_z3v8).2) (add_le_add ((win_64_6_z3v8).2) (add_le_add ((win_64_7_z3v8).2) (add_le_add ((win_64_8_z3v8).2) (add_le_add ((win_64_9_z3v8).2) (add_le_add ((win_64_10_z3v8).2) (add_le_add ((win_64_11_z3v8).2) (add_le_add ((win_64_12_z3v8).2) (add_le_add ((win_64_13_z3v8).2) (add_le_add ((win_64_14_z3v8).2) (add_le_add ((win_64_15_z3v8).2) (add_le_add ((win_64_16_z3v8).2) (add_le_add ((win_64_17_z3v8).2) (add_le_add ((win_64_18_z3v8).2) ((win_64_19_z3v8).2))))))))))))))))))))
    have hc : ((49646.364737668411899 : ℝ) + ((50241.709013178236076 : ℝ) + ((50495.555143512746025 : ℝ) + ((49491.036471273384578 : ℝ) + ((49439.224557434507315 : ℝ) + ((51203.289958373633348 : ℝ) + ((49623.315331186926707 : ℝ) + ((50021.021082804500438 : ℝ) + ((50059.128802296556541 : ℝ) + ((49791.573274956815276 : ℝ) + ((49775.732019408943113 : ℝ) + ((48968.624827178040244 : ℝ) + ((49564.217557446601924 : ℝ) + ((50213.800655138913497 : ℝ) + ((49172.782466734735801 : ℝ) + ((49660.532822249884790 : ℝ) + ((50076.368860794326487 : ℝ) + ((50114.513959652042942 : ℝ) + ((49846.811297131158268 : ℝ) + (50028.841277122630314 : ℝ)))))))))))))))))))) ≤ (997434.444116 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
