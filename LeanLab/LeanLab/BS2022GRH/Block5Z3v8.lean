import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB5AZ3v8
import LeanLab.BS2022GRH.ChunksB5BZ3v8
import LeanLab.BS2022GRH.ChunksB5CZ3v8
import LeanLab.BS2022GRH.ChunksB5DZ3v8
import LeanLab.BS2022GRH.ChunksB5EZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_5_z3v8 : (998412.705197 : ℝ) ≤
    ∑ p ∈ (Ico 5000000 6000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 5000000 6000000).filter Nat.Prime, log (p : ℝ)) ≤ 998412.705198 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5000000) (b := 5050000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5050000) (b := 5100000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5100000) (b := 5150000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5150000) (b := 5200000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5200000) (b := 5250000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5250000) (b := 5300000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5300000) (b := 5350000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5350000) (b := 5400000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5400000) (b := 5450000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5450000) (b := 5500000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5500000) (b := 5550000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5550000) (b := 5555555) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5555555) (b := 5605555) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5605555) (b := 5655555) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5655555) (b := 5705555) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5705555) (b := 5755555) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5755555) (b := 5805555) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5805555) (b := 5855555) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5855555) (b := 5905555) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5905555) (b := 5955555) (c := 6000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_5_0_z3v8).1) (add_le_add ((win_5_1_z3v8).1) (add_le_add ((win_5_2_z3v8).1) (add_le_add ((win_5_3_z3v8).1) (add_le_add ((win_5_4_z3v8).1) (add_le_add ((win_5_5_z3v8).1) (add_le_add ((win_5_6_z3v8).1) (add_le_add ((win_5_7_z3v8).1) (add_le_add ((win_5_8_z3v8).1) (add_le_add ((win_5_9_z3v8).1) (add_le_add ((win_5_10_z3v8).1) (add_le_add ((win_5_11_z3v8).1) (add_le_add ((win_5_12_z3v8).1) (add_le_add ((win_5_13_z3v8).1) (add_le_add ((win_5_14_z3v8).1) (add_le_add ((win_5_15_z3v8).1) (add_le_add ((win_5_16_z3v8).1) (add_le_add ((win_5_17_z3v8).1) (add_le_add ((win_5_18_z3v8).1) (add_le_add ((win_5_19_z3v8).1) ((win_5_20_z3v8).1)))))))))))))))))))))
    have hc : (998412.705197 : ℝ) ≤ ((49406.606408097482509 : ℝ) + ((50272.035056815532539 : ℝ) + ((49856.020251350593671 : ℝ) + ((49609.037641054411737 : ℝ) + ((50707.304155533062614 : ℝ) + ((49763.352435282030513 : ℝ) + ((50041.451766904043680 : ℝ) + ((50071.677804807594872 : ℝ) + ((49806.990051206499405 : ℝ) + ((50053.621451226597465 : ℝ) + ((49353.305605805774677 : ℝ) + ((5388.840200305398945 : ℝ) + ((49897.653933982938447 : ℝ) + ((49817.558379230148109 : ℝ) + ((50141.597498770082603 : ℝ) + ((50076.348592638508263 : ℝ) + ((49341.452193719917136 : ℝ) + ((49991.835074925204686 : ℝ) + ((50362.232273764710658 : ℝ) + ((50592.146005301096168 : ℝ) + (43861.638417169695634 : ℝ))))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_5_0_z3v8).2) (add_le_add ((win_5_1_z3v8).2) (add_le_add ((win_5_2_z3v8).2) (add_le_add ((win_5_3_z3v8).2) (add_le_add ((win_5_4_z3v8).2) (add_le_add ((win_5_5_z3v8).2) (add_le_add ((win_5_6_z3v8).2) (add_le_add ((win_5_7_z3v8).2) (add_le_add ((win_5_8_z3v8).2) (add_le_add ((win_5_9_z3v8).2) (add_le_add ((win_5_10_z3v8).2) (add_le_add ((win_5_11_z3v8).2) (add_le_add ((win_5_12_z3v8).2) (add_le_add ((win_5_13_z3v8).2) (add_le_add ((win_5_14_z3v8).2) (add_le_add ((win_5_15_z3v8).2) (add_le_add ((win_5_16_z3v8).2) (add_le_add ((win_5_17_z3v8).2) (add_le_add ((win_5_18_z3v8).2) (add_le_add ((win_5_19_z3v8).2) ((win_5_20_z3v8).2)))))))))))))))))))))
    have hc : ((49406.606408097484678 : ℝ) + ((50272.035056815534688 : ℝ) + ((49856.020251350595789 : ℝ) + ((49609.037641054413840 : ℝ) + ((50707.304155533064762 : ℝ) + ((49763.352435282032620 : ℝ) + ((50041.451766904045797 : ℝ) + ((50071.677804807596989 : ℝ) + ((49806.990051206501510 : ℝ) + ((50053.621451226599579 : ℝ) + ((49353.305605805776760 : ℝ) + ((5388.840200305399173 : ℝ) + ((49897.653933982940552 : ℝ) + ((49817.558379230150209 : ℝ) + ((50141.597498770084715 : ℝ) + ((50076.348592638510372 : ℝ) + ((49341.452193719919213 : ℝ) + ((49991.835074925206789 : ℝ) + ((50362.232273764712775 : ℝ) + ((50592.146005301098294 : ℝ) + (43861.638417169697476 : ℝ))))))))))))))))))))) ≤ (998412.705198 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
