import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB85AZ3v8
import LeanLab.BS2022GRH.ChunksB85BZ3v8
import LeanLab.BS2022GRH.ChunksB85CZ3v8
import LeanLab.BS2022GRH.ChunksB85DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_85_z3v8 : (999754.421682 : ℝ) ≤
    ∑ p ∈ (Ico 85000000 86000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 85000000 86000000).filter Nat.Prime, log (p : ℝ)) ≤ 999754.421683 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85000000) (b := 85050000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85050000) (b := 85100000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85100000) (b := 85150000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85150000) (b := 85200000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85200000) (b := 85250000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85250000) (b := 85300000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85300000) (b := 85350000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85350000) (b := 85400000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85400000) (b := 85450000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85450000) (b := 85500000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85500000) (b := 85550000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85550000) (b := 85600000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85600000) (b := 85650000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85650000) (b := 85700000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85700000) (b := 85750000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85750000) (b := 85800000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85800000) (b := 85850000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85850000) (b := 85900000) (c := 86000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85900000) (b := 85950000) (c := 86000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_85_0_z3v8).1) (add_le_add ((win_85_1_z3v8).1) (add_le_add ((win_85_2_z3v8).1) (add_le_add ((win_85_3_z3v8).1) (add_le_add ((win_85_4_z3v8).1) (add_le_add ((win_85_5_z3v8).1) (add_le_add ((win_85_6_z3v8).1) (add_le_add ((win_85_7_z3v8).1) (add_le_add ((win_85_8_z3v8).1) (add_le_add ((win_85_9_z3v8).1) (add_le_add ((win_85_10_z3v8).1) (add_le_add ((win_85_11_z3v8).1) (add_le_add ((win_85_12_z3v8).1) (add_le_add ((win_85_13_z3v8).1) (add_le_add ((win_85_14_z3v8).1) (add_le_add ((win_85_15_z3v8).1) (add_le_add ((win_85_16_z3v8).1) (add_le_add ((win_85_17_z3v8).1) (add_le_add ((win_85_18_z3v8).1) ((win_85_19_z3v8).1))))))))))))))))))))
    have hc : (999754.421682 : ℝ) ≤ ((48695.301498083622962 : ℝ) + ((50796.662011556572443 : ℝ) + ((49720.985358036308540 : ℝ) + ((49923.442599948998459 : ℝ) + ((49468.528128437572478 : ℝ) + ((49871.853745431838612 : ℝ) + ((51206.588494082542841 : ℝ) + ((49491.556456063813908 : ℝ) + ((51191.604536074069258 : ℝ) + ((49622.569067521336986 : ℝ) + ((50847.864173795798077 : ℝ) + ((48840.356160310803546 : ℝ) + ((50211.826391608237586 : ℝ) + ((49884.635756010506892 : ℝ) + ((49904.510008222411326 : ℝ) + ((50216.639417794923276 : ℝ) + ((49962.492351838004902 : ℝ) + ((50183.305674188714076 : ℝ) + ((49746.440630159586305 : ℝ) + (49967.259223431314212 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_85_0_z3v8).2) (add_le_add ((win_85_1_z3v8).2) (add_le_add ((win_85_2_z3v8).2) (add_le_add ((win_85_3_z3v8).2) (add_le_add ((win_85_4_z3v8).2) (add_le_add ((win_85_5_z3v8).2) (add_le_add ((win_85_6_z3v8).2) (add_le_add ((win_85_7_z3v8).2) (add_le_add ((win_85_8_z3v8).2) (add_le_add ((win_85_9_z3v8).2) (add_le_add ((win_85_10_z3v8).2) (add_le_add ((win_85_11_z3v8).2) (add_le_add ((win_85_12_z3v8).2) (add_le_add ((win_85_13_z3v8).2) (add_le_add ((win_85_14_z3v8).2) (add_le_add ((win_85_15_z3v8).2) (add_le_add ((win_85_16_z3v8).2) (add_le_add ((win_85_17_z3v8).2) (add_le_add ((win_85_18_z3v8).2) ((win_85_19_z3v8).2))))))))))))))))))))
    have hc : ((48695.301498083625019 : ℝ) + ((50796.662011556574589 : ℝ) + ((49720.985358036310641 : ℝ) + ((49923.442599949000568 : ℝ) + ((49468.528128437574568 : ℝ) + ((49871.853745431840719 : ℝ) + ((51206.588494082545004 : ℝ) + ((49491.556456063815999 : ℝ) + ((51191.604536074071420 : ℝ) + ((49622.569067521339081 : ℝ) + ((50847.864173795800224 : ℝ) + ((48840.356160310805609 : ℝ) + ((50211.826391608239707 : ℝ) + ((49884.635756010508998 : ℝ) + ((49904.510008222413433 : ℝ) + ((50216.639417794925396 : ℝ) + ((49962.492351838007012 : ℝ) + ((50183.305674188716195 : ℝ) + ((49746.440630159588406 : ℝ) + (49967.259223431316322 : ℝ)))))))))))))))))))) ≤ (999754.421683 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
