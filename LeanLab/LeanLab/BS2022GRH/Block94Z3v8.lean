import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB94AZ3v8
import LeanLab.BS2022GRH.ChunksB94BZ3v8
import LeanLab.BS2022GRH.ChunksB94CZ3v8
import LeanLab.BS2022GRH.ChunksB94DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_94_z3v8 : (1003506.854771 : ℝ) ≤
    ∑ p ∈ (Ico 94000000 95000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 94000000 95000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003506.854772 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94000000) (b := 94050000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94050000) (b := 94100000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94100000) (b := 94150000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94150000) (b := 94200000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94200000) (b := 94250000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94250000) (b := 94300000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94300000) (b := 94350000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94350000) (b := 94400000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94400000) (b := 94450000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94450000) (b := 94500000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94500000) (b := 94550000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94550000) (b := 94600000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94600000) (b := 94650000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94650000) (b := 94700000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94700000) (b := 94750000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94750000) (b := 94800000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94800000) (b := 94850000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94850000) (b := 94900000) (c := 95000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94900000) (b := 94950000) (c := 95000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_94_0_z3v8).1) (add_le_add ((win_94_1_z3v8).1) (add_le_add ((win_94_2_z3v8).1) (add_le_add ((win_94_3_z3v8).1) (add_le_add ((win_94_4_z3v8).1) (add_le_add ((win_94_5_z3v8).1) (add_le_add ((win_94_6_z3v8).1) (add_le_add ((win_94_7_z3v8).1) (add_le_add ((win_94_8_z3v8).1) (add_le_add ((win_94_9_z3v8).1) (add_le_add ((win_94_10_z3v8).1) (add_le_add ((win_94_11_z3v8).1) (add_le_add ((win_94_12_z3v8).1) (add_le_add ((win_94_13_z3v8).1) (add_le_add ((win_94_14_z3v8).1) (add_le_add ((win_94_15_z3v8).1) (add_le_add ((win_94_16_z3v8).1) (add_le_add ((win_94_17_z3v8).1) (add_le_add ((win_94_18_z3v8).1) ((win_94_19_z3v8).1))))))))))))))))))))
    have hc : (1003506.854771 : ℝ) ≤ ((50909.699565738871820 : ℝ) + ((50819.377134805862437 : ℝ) + ((49315.317759937161837 : ℝ) + ((49775.757950340209828 : ℝ) + ((50254.589050537427015 : ℝ) + ((50164.240591138908710 : ℝ) + ((49210.849382118429539 : ℝ) + ((50148.768988002259084 : ℝ) + ((49801.314441403060139 : ℝ) + ((50151.661229160707581 : ℝ) + ((50520.388469490989235 : ℝ) + ((49713.805563417677082 : ℝ) + ((50137.630364589559807 : ℝ) + ((50083.981412213092283 : ℝ) + ((49846.662510773628412 : ℝ) + ((49774.616602085979191 : ℝ) + ((51245.440263016133045 : ℝ) + ((50548.927219214579468 : ℝ) + ((50550.373863170860933 : ℝ) + (50533.452410451184287 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_94_0_z3v8).2) (add_le_add ((win_94_1_z3v8).2) (add_le_add ((win_94_2_z3v8).2) (add_le_add ((win_94_3_z3v8).2) (add_le_add ((win_94_4_z3v8).2) (add_le_add ((win_94_5_z3v8).2) (add_le_add ((win_94_6_z3v8).2) (add_le_add ((win_94_7_z3v8).2) (add_le_add ((win_94_8_z3v8).2) (add_le_add ((win_94_9_z3v8).2) (add_le_add ((win_94_10_z3v8).2) (add_le_add ((win_94_11_z3v8).2) (add_le_add ((win_94_12_z3v8).2) (add_le_add ((win_94_13_z3v8).2) (add_le_add ((win_94_14_z3v8).2) (add_le_add ((win_94_15_z3v8).2) (add_le_add ((win_94_16_z3v8).2) (add_le_add ((win_94_17_z3v8).2) (add_le_add ((win_94_18_z3v8).2) ((win_94_19_z3v8).2))))))))))))))))))))
    have hc : ((50909.699565738873959 : ℝ) + ((50819.377134805864572 : ℝ) + ((49315.317759937163909 : ℝ) + ((49775.757950340211919 : ℝ) + ((50254.589050537429127 : ℝ) + ((50164.240591138910818 : ℝ) + ((49210.849382118431606 : ℝ) + ((50148.768988002261191 : ℝ) + ((49801.314441403062231 : ℝ) + ((50151.661229160709688 : ℝ) + ((50520.388469490991357 : ℝ) + ((49713.805563417679170 : ℝ) + ((50137.630364589561912 : ℝ) + ((50083.981412213094387 : ℝ) + ((49846.662510773630505 : ℝ) + ((49774.616602085981281 : ℝ) + ((51245.440263016135197 : ℝ) + ((50548.927219214581591 : ℝ) + ((50550.373863170863056 : ℝ) + (50533.452410451186409 : ℝ)))))))))))))))))))) ≤ (1003506.854772 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
