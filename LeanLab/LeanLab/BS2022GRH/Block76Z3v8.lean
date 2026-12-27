import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB76AZ3v8
import LeanLab.BS2022GRH.ChunksB76BZ3v8
import LeanLab.BS2022GRH.ChunksB76CZ3v8
import LeanLab.BS2022GRH.ChunksB76DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_76_z3v8 : (997024.459758 : ℝ) ≤
    ∑ p ∈ (Ico 76000000 77000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 76000000 77000000).filter Nat.Prime, log (p : ℝ)) ≤ 997024.459759 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76000000) (b := 76050000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76050000) (b := 76100000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76100000) (b := 76150000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76150000) (b := 76200000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76200000) (b := 76250000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76250000) (b := 76300000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76300000) (b := 76350000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76350000) (b := 76400000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76400000) (b := 76450000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76450000) (b := 76500000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76500000) (b := 76550000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76550000) (b := 76600000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76600000) (b := 76650000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76650000) (b := 76700000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76700000) (b := 76750000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76750000) (b := 76800000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76800000) (b := 76850000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76850000) (b := 76900000) (c := 77000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76900000) (b := 76950000) (c := 77000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_76_0_z3v8).1) (add_le_add ((win_76_1_z3v8).1) (add_le_add ((win_76_2_z3v8).1) (add_le_add ((win_76_3_z3v8).1) (add_le_add ((win_76_4_z3v8).1) (add_le_add ((win_76_5_z3v8).1) (add_le_add ((win_76_6_z3v8).1) (add_le_add ((win_76_7_z3v8).1) (add_le_add ((win_76_8_z3v8).1) (add_le_add ((win_76_9_z3v8).1) (add_le_add ((win_76_10_z3v8).1) (add_le_add ((win_76_11_z3v8).1) (add_le_add ((win_76_12_z3v8).1) (add_le_add ((win_76_13_z3v8).1) (add_le_add ((win_76_14_z3v8).1) (add_le_add ((win_76_15_z3v8).1) (add_le_add ((win_76_16_z3v8).1) (add_le_add ((win_76_17_z3v8).1) (add_le_add ((win_76_18_z3v8).1) ((win_76_19_z3v8).1))))))))))))))))))))
    have hc : (997024.459758 : ℝ) ≤ ((49939.367235457519731 : ℝ) + ((49487.496586583817801 : ℝ) + ((49979.278269550724996 : ℝ) + ((50126.273292487602947 : ℝ) + ((49329.524116207999832 : ℝ) + ((49422.050930639082936 : ℝ) + ((49732.396689641640493 : ℝ) + ((50605.444636280792278 : ℝ) + ((49772.290381139238725 : ℝ) + ((49102.436296564234600 : ℝ) + ((50374.938727280168751 : ℝ) + ((49323.811729603372259 : ℝ) + ((50015.460848306235171 : ℝ) + ((49418.145961885190614 : ℝ) + ((49419.914598332163559 : ℝ) + ((49930.071597128564532 : ℝ) + ((50494.725063791056168 : ℝ) + ((49969.969135562867241 : ℝ) + ((50080.709517377402039 : ℝ) + (50500.154144567544159 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_76_0_z3v8).2) (add_le_add ((win_76_1_z3v8).2) (add_le_add ((win_76_2_z3v8).2) (add_le_add ((win_76_3_z3v8).2) (add_le_add ((win_76_4_z3v8).2) (add_le_add ((win_76_5_z3v8).2) (add_le_add ((win_76_6_z3v8).2) (add_le_add ((win_76_7_z3v8).2) (add_le_add ((win_76_8_z3v8).2) (add_le_add ((win_76_9_z3v8).2) (add_le_add ((win_76_10_z3v8).2) (add_le_add ((win_76_11_z3v8).2) (add_le_add ((win_76_12_z3v8).2) (add_le_add ((win_76_13_z3v8).2) (add_le_add ((win_76_14_z3v8).2) (add_le_add ((win_76_15_z3v8).2) (add_le_add ((win_76_16_z3v8).2) (add_le_add ((win_76_17_z3v8).2) (add_le_add ((win_76_18_z3v8).2) ((win_76_19_z3v8).2))))))))))))))))))))
    have hc : ((49939.367235457521854 : ℝ) + ((49487.496586583819905 : ℝ) + ((49979.278269550727120 : ℝ) + ((50126.273292487605077 : ℝ) + ((49329.524116208001929 : ℝ) + ((49422.050930639085036 : ℝ) + ((49732.396689641642607 : ℝ) + ((50605.444636280794429 : ℝ) + ((49772.290381139240840 : ℝ) + ((49102.436296564236686 : ℝ) + ((50374.938727280170891 : ℝ) + ((49323.811729603374355 : ℝ) + ((50015.460848306237296 : ℝ) + ((49418.145961885192713 : ℝ) + ((49419.914598332165659 : ℝ) + ((49930.071597128566653 : ℝ) + ((50494.725063791058313 : ℝ) + ((49969.969135562869364 : ℝ) + ((50080.709517377404166 : ℝ) + (50500.154144567546304 : ℝ)))))))))))))))))))) ≤ (997024.459759 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
