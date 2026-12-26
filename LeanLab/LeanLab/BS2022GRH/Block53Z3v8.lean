import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB53AZ3v8
import LeanLab.BS2022GRH.ChunksB53BZ3v8
import LeanLab.BS2022GRH.ChunksB53CZ3v8
import LeanLab.BS2022GRH.ChunksB53DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_53_z3v8 : (999216.997623 : ℝ) ≤
    ∑ p ∈ (Ico 53000000 54000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 53000000 54000000).filter Nat.Prime, log (p : ℝ)) ≤ 999216.997624 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53000000) (b := 53050000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53050000) (b := 53100000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53100000) (b := 53150000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53150000) (b := 53200000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53200000) (b := 53250000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53250000) (b := 53300000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53300000) (b := 53350000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53350000) (b := 53400000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53400000) (b := 53450000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53450000) (b := 53500000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53500000) (b := 53550000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53550000) (b := 53600000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53600000) (b := 53650000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53650000) (b := 53700000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53700000) (b := 53750000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53750000) (b := 53800000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53800000) (b := 53850000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53850000) (b := 53900000) (c := 54000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 53900000) (b := 53950000) (c := 54000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_53_0_z3v8).1) (add_le_add ((win_53_1_z3v8).1) (add_le_add ((win_53_2_z3v8).1) (add_le_add ((win_53_3_z3v8).1) (add_le_add ((win_53_4_z3v8).1) (add_le_add ((win_53_5_z3v8).1) (add_le_add ((win_53_6_z3v8).1) (add_le_add ((win_53_7_z3v8).1) (add_le_add ((win_53_8_z3v8).1) (add_le_add ((win_53_9_z3v8).1) (add_le_add ((win_53_10_z3v8).1) (add_le_add ((win_53_11_z3v8).1) (add_le_add ((win_53_12_z3v8).1) (add_le_add ((win_53_13_z3v8).1) (add_le_add ((win_53_14_z3v8).1) (add_le_add ((win_53_15_z3v8).1) (add_le_add ((win_53_16_z3v8).1) (add_le_add ((win_53_17_z3v8).1) (add_le_add ((win_53_18_z3v8).1) ((win_53_19_z3v8).1))))))))))))))))))))
    have hc : (999216.997623 : ℝ) ≤ ((49926.075532139073682 : ℝ) + ((50444.551359248653265 : ℝ) + ((49842.435206340469623 : ℝ) + ((49453.667886085480213 : ℝ) + ((50523.702246839682940 : ℝ) + ((50686.499656703826109 : ℝ) + ((50404.498924105355006 : ℝ) + ((49054.904759788976229 : ℝ) + ((49947.164985828013142 : ℝ) + ((49042.261389073407186 : ℝ) + ((49970.208397646928523 : ℝ) + ((49581.318776523063463 : ℝ) + ((49850.894658575205847 : ℝ) + ((49889.063337027870791 : ℝ) + ((50461.265300789425408 : ℝ) + ((49769.696592760764359 : ℝ) + ((49006.827198677692716 : ℝ) + ((51181.268669409231391 : ℝ) + ((49546.038576422261948 : ℝ) + (50634.654169148291231 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_53_0_z3v8).2) (add_le_add ((win_53_1_z3v8).2) (add_le_add ((win_53_2_z3v8).2) (add_le_add ((win_53_3_z3v8).2) (add_le_add ((win_53_4_z3v8).2) (add_le_add ((win_53_5_z3v8).2) (add_le_add ((win_53_6_z3v8).2) (add_le_add ((win_53_7_z3v8).2) (add_le_add ((win_53_8_z3v8).2) (add_le_add ((win_53_9_z3v8).2) (add_le_add ((win_53_10_z3v8).2) (add_le_add ((win_53_11_z3v8).2) (add_le_add ((win_53_12_z3v8).2) (add_le_add ((win_53_13_z3v8).2) (add_le_add ((win_53_14_z3v8).2) (add_le_add ((win_53_15_z3v8).2) (add_le_add ((win_53_16_z3v8).2) (add_le_add ((win_53_17_z3v8).2) (add_le_add ((win_53_18_z3v8).2) ((win_53_19_z3v8).2))))))))))))))))))))
    have hc : ((49926.075532139075765 : ℝ) + ((50444.551359248655370 : ℝ) + ((49842.435206340471703 : ℝ) + ((49453.667886085482277 : ℝ) + ((50523.702246839685048 : ℝ) + ((50686.499656703828224 : ℝ) + ((50404.498924105357109 : ℝ) + ((49054.904759788978275 : ℝ) + ((49947.164985828015226 : ℝ) + ((49042.261389073409232 : ℝ) + ((49970.208397646930607 : ℝ) + ((49581.318776523065531 : ℝ) + ((49850.894658575207927 : ℝ) + ((49889.063337027872872 : ℝ) + ((50461.265300789427513 : ℝ) + ((49769.696592760766435 : ℝ) + ((49006.827198677694760 : ℝ) + ((51181.268669409233525 : ℝ) + ((49546.038576422264014 : ℝ) + (50634.654169148293343 : ℝ)))))))))))))))))))) ≤ (999216.997624 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
