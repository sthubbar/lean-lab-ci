import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB93AZ3v8
import LeanLab.BS2022GRH.ChunksB93BZ3v8
import LeanLab.BS2022GRH.ChunksB93CZ3v8
import LeanLab.BS2022GRH.ChunksB93DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_93_z3v8 : (998850.764879 : ℝ) ≤
    ∑ p ∈ (Ico 93000000 94000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 93000000 94000000).filter Nat.Prime, log (p : ℝ)) ≤ 998850.764880 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93000000) (b := 93050000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93050000) (b := 93100000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93100000) (b := 93150000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93150000) (b := 93200000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93200000) (b := 93250000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93250000) (b := 93300000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93300000) (b := 93350000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93350000) (b := 93400000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93400000) (b := 93450000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93450000) (b := 93500000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93500000) (b := 93550000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93550000) (b := 93600000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93600000) (b := 93650000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93650000) (b := 93700000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93700000) (b := 93750000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93750000) (b := 93800000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93800000) (b := 93850000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93850000) (b := 93900000) (c := 94000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 93900000) (b := 93950000) (c := 94000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_93_0_z3v8).1) (add_le_add ((win_93_1_z3v8).1) (add_le_add ((win_93_2_z3v8).1) (add_le_add ((win_93_3_z3v8).1) (add_le_add ((win_93_4_z3v8).1) (add_le_add ((win_93_5_z3v8).1) (add_le_add ((win_93_6_z3v8).1) (add_le_add ((win_93_7_z3v8).1) (add_le_add ((win_93_8_z3v8).1) (add_le_add ((win_93_9_z3v8).1) (add_le_add ((win_93_10_z3v8).1) (add_le_add ((win_93_11_z3v8).1) (add_le_add ((win_93_12_z3v8).1) (add_le_add ((win_93_13_z3v8).1) (add_le_add ((win_93_14_z3v8).1) (add_le_add ((win_93_15_z3v8).1) (add_le_add ((win_93_16_z3v8).1) (add_le_add ((win_93_17_z3v8).1) (add_le_add ((win_93_18_z3v8).1) ((win_93_19_z3v8).1))))))))))))))))))))
    have hc : (998850.764879 : ℝ) ≤ ((49173.653315236598805 : ℝ) + ((50165.937918538100631 : ℝ) + ((49892.164061507197231 : ℝ) + ((50627.622405335322531 : ℝ) + ((49344.563803374045371 : ℝ) + ((49896.536509159886582 : ℝ) + ((50448.545299002065479 : ℝ) + ((50578.474618066148840 : ℝ) + ((49221.861159087840193 : ℝ) + ((50397.887536025055754 : ℝ) + ((50160.762716460591326 : ℝ) + ((49428.057370055207459 : ℝ) + ((50182.046895899836064 : ℝ) + ((49063.823605315140496 : ℝ) + ((50221.678459911699642 : ℝ) + ((49305.309322634900150 : ℝ) + ((50573.369750988754277 : ℝ) + ((50409.631010463881565 : ℝ) + ((50062.275877329545867 : ℝ) + (49696.563245577592770 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_93_0_z3v8).2) (add_le_add ((win_93_1_z3v8).2) (add_le_add ((win_93_2_z3v8).2) (add_le_add ((win_93_3_z3v8).2) (add_le_add ((win_93_4_z3v8).2) (add_le_add ((win_93_5_z3v8).2) (add_le_add ((win_93_6_z3v8).2) (add_le_add ((win_93_7_z3v8).2) (add_le_add ((win_93_8_z3v8).2) (add_le_add ((win_93_9_z3v8).2) (add_le_add ((win_93_10_z3v8).2) (add_le_add ((win_93_11_z3v8).2) (add_le_add ((win_93_12_z3v8).2) (add_le_add ((win_93_13_z3v8).2) (add_le_add ((win_93_14_z3v8).2) (add_le_add ((win_93_15_z3v8).2) (add_le_add ((win_93_16_z3v8).2) (add_le_add ((win_93_17_z3v8).2) (add_le_add ((win_93_18_z3v8).2) ((win_93_19_z3v8).2))))))))))))))))))))
    have hc : ((49173.653315236600872 : ℝ) + ((50165.937918538102740 : ℝ) + ((49892.164061507199328 : ℝ) + ((50627.622405335324659 : ℝ) + ((49344.563803374047446 : ℝ) + ((49896.536509159888680 : ℝ) + ((50448.545299002067599 : ℝ) + ((50578.474618066150966 : ℝ) + ((49221.861159087842262 : ℝ) + ((50397.887536025057872 : ℝ) + ((50160.762716460593434 : ℝ) + ((49428.057370055209536 : ℝ) + ((50182.046895899838173 : ℝ) + ((49063.823605315142557 : ℝ) + ((50221.678459911701753 : ℝ) + ((49305.309322634902222 : ℝ) + ((50573.369750988756402 : ℝ) + ((50409.631010463883683 : ℝ) + ((50062.275877329547970 : ℝ) + (49696.563245577594858 : ℝ)))))))))))))))))))) ≤ (998850.764880 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
