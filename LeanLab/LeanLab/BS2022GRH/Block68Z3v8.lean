import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB68AZ3v8
import LeanLab.BS2022GRH.ChunksB68BZ3v8
import LeanLab.BS2022GRH.ChunksB68CZ3v8
import LeanLab.BS2022GRH.ChunksB68DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_68_z3v8 : (998318.595415 : ℝ) ≤
    ∑ p ∈ (Ico 68000000 69000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 68000000 69000000).filter Nat.Prime, log (p : ℝ)) ≤ 998318.595416 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68000000) (b := 68050000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68050000) (b := 68100000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68100000) (b := 68150000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68150000) (b := 68200000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68200000) (b := 68250000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68250000) (b := 68300000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68300000) (b := 68350000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68350000) (b := 68400000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68400000) (b := 68450000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68450000) (b := 68500000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68500000) (b := 68550000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68550000) (b := 68600000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68600000) (b := 68650000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68650000) (b := 68700000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68700000) (b := 68750000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68750000) (b := 68800000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68800000) (b := 68850000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68850000) (b := 68900000) (c := 69000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 68900000) (b := 68950000) (c := 69000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_68_0_z3v8).1) (add_le_add ((win_68_1_z3v8).1) (add_le_add ((win_68_2_z3v8).1) (add_le_add ((win_68_3_z3v8).1) (add_le_add ((win_68_4_z3v8).1) (add_le_add ((win_68_5_z3v8).1) (add_le_add ((win_68_6_z3v8).1) (add_le_add ((win_68_7_z3v8).1) (add_le_add ((win_68_8_z3v8).1) (add_le_add ((win_68_9_z3v8).1) (add_le_add ((win_68_10_z3v8).1) (add_le_add ((win_68_11_z3v8).1) (add_le_add ((win_68_12_z3v8).1) (add_le_add ((win_68_13_z3v8).1) (add_le_add ((win_68_14_z3v8).1) (add_le_add ((win_68_15_z3v8).1) (add_le_add ((win_68_16_z3v8).1) (add_le_add ((win_68_17_z3v8).1) (add_le_add ((win_68_18_z3v8).1) ((win_68_19_z3v8).1))))))))))))))))))))
    have hc : (998318.595415 : ℝ) ≤ ((50120.345672559026213 : ℝ) + ((49238.603688387424631 : ℝ) + ((50196.561105854165201 : ℝ) + ((49783.747414975277699 : ℝ) + ((50597.494444687516045 : ℝ) + ((49968.187531721321951 : ℝ) + ((49429.020030663024094 : ℝ) + ((49882.042683472425595 : ℝ) + ((49198.476759924926553 : ℝ) + ((51167.047234356842736 : ℝ) + ((49238.552568482949433 : ℝ) + ((50214.889756231082040 : ℝ) + ((49495.152017591424706 : ℝ) + ((50255.031470491189656 : ℝ) + ((49715.686763557683850 : ℝ) + ((50259.091675138405957 : ℝ) + ((49178.304067690315851 : ℝ) + ((50660.188294153891921 : ℝ) + ((49073.958155156518206 : ℝ) + (50646.214080660811870 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_68_0_z3v8).2) (add_le_add ((win_68_1_z3v8).2) (add_le_add ((win_68_2_z3v8).2) (add_le_add ((win_68_3_z3v8).2) (add_le_add ((win_68_4_z3v8).2) (add_le_add ((win_68_5_z3v8).2) (add_le_add ((win_68_6_z3v8).2) (add_le_add ((win_68_7_z3v8).2) (add_le_add ((win_68_8_z3v8).2) (add_le_add ((win_68_9_z3v8).2) (add_le_add ((win_68_10_z3v8).2) (add_le_add ((win_68_11_z3v8).2) (add_le_add ((win_68_12_z3v8).2) (add_le_add ((win_68_13_z3v8).2) (add_le_add ((win_68_14_z3v8).2) (add_le_add ((win_68_15_z3v8).2) (add_le_add ((win_68_16_z3v8).2) (add_le_add ((win_68_17_z3v8).2) (add_le_add ((win_68_18_z3v8).2) ((win_68_19_z3v8).2))))))))))))))))))))
    have hc : ((50120.345672559028357 : ℝ) + ((49238.603688387426737 : ℝ) + ((50196.561105854167348 : ℝ) + ((49783.747414975279828 : ℝ) + ((50597.494444687518208 : ℝ) + ((49968.187531721324088 : ℝ) + ((49429.020030663026207 : ℝ) + ((49882.042683472427728 : ℝ) + ((49198.476759924928657 : ℝ) + ((51167.047234356844923 : ℝ) + ((49238.552568482951538 : ℝ) + ((50214.889756231084186 : ℝ) + ((49495.152017591426822 : ℝ) + ((50255.031470491191804 : ℝ) + ((49715.686763557685975 : ℝ) + ((50259.091675138408105 : ℝ) + ((49178.304067690317953 : ℝ) + ((50660.188294153894086 : ℝ) + ((49073.958155156520304 : ℝ) + (50646.214080660814035 : ℝ)))))))))))))))))))) ≤ (998318.595416 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
