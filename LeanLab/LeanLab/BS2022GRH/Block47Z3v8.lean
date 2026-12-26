import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB47AZ3v8
import LeanLab.BS2022GRH.ChunksB47BZ3v8
import LeanLab.BS2022GRH.ChunksB47CZ3v8
import LeanLab.BS2022GRH.ChunksB47DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_47_z3v8 : (997840.259936 : ℝ) ≤
    ∑ p ∈ (Ico 47000000 48000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 47000000 48000000).filter Nat.Prime, log (p : ℝ)) ≤ 997840.259937 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47000000) (b := 47050000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47050000) (b := 47100000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47100000) (b := 47150000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47150000) (b := 47200000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47200000) (b := 47250000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47250000) (b := 47300000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47300000) (b := 47350000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47350000) (b := 47400000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47400000) (b := 47450000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47450000) (b := 47500000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47500000) (b := 47550000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47550000) (b := 47600000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47600000) (b := 47650000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47650000) (b := 47700000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47700000) (b := 47750000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47750000) (b := 47800000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47800000) (b := 47850000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47850000) (b := 47900000) (c := 48000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 47900000) (b := 47950000) (c := 48000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_47_0_z3v8).1) (add_le_add ((win_47_1_z3v8).1) (add_le_add ((win_47_2_z3v8).1) (add_le_add ((win_47_3_z3v8).1) (add_le_add ((win_47_4_z3v8).1) (add_le_add ((win_47_5_z3v8).1) (add_le_add ((win_47_6_z3v8).1) (add_le_add ((win_47_7_z3v8).1) (add_le_add ((win_47_8_z3v8).1) (add_le_add ((win_47_9_z3v8).1) (add_le_add ((win_47_10_z3v8).1) (add_le_add ((win_47_11_z3v8).1) (add_le_add ((win_47_12_z3v8).1) (add_le_add ((win_47_13_z3v8).1) (add_le_add ((win_47_14_z3v8).1) (add_le_add ((win_47_15_z3v8).1) (add_le_add ((win_47_16_z3v8).1) (add_le_add ((win_47_17_z3v8).1) (add_le_add ((win_47_18_z3v8).1) ((win_47_19_z3v8).1))))))))))))))))))))
    have hc : (997840.259936 : ℝ) ≤ ((49429.989011975747348 : ℝ) + ((49114.970373032677780 : ℝ) + ((50814.069953155627231 : ℝ) + ((50322.386315752393784 : ℝ) + ((49424.197429798861334 : ℝ) + ((50363.754259410582601 : ℝ) + ((49818.900808528733580 : ℝ) + ((50210.716586205332598 : ℝ) + ((49223.919555246158383 : ℝ) + ((50835.364884452329112 : ℝ) + ((49742.419476779969587 : ℝ) + ((49833.764590403645241 : ℝ) + ((49553.861285644488000 : ℝ) + ((49645.220846246944196 : ℝ) + ((49595.105321707239076 : ℝ) + ((49721.809814374185795 : ℝ) + ((50449.755147446395306 : ℝ) + ((50717.991193121601437 : ℝ) + ((49394.614763409357209 : ℝ) + (49627.448320244629775 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_47_0_z3v8).2) (add_le_add ((win_47_1_z3v8).2) (add_le_add ((win_47_2_z3v8).2) (add_le_add ((win_47_3_z3v8).2) (add_le_add ((win_47_4_z3v8).2) (add_le_add ((win_47_5_z3v8).2) (add_le_add ((win_47_6_z3v8).2) (add_le_add ((win_47_7_z3v8).2) (add_le_add ((win_47_8_z3v8).2) (add_le_add ((win_47_9_z3v8).2) (add_le_add ((win_47_10_z3v8).2) (add_le_add ((win_47_11_z3v8).2) (add_le_add ((win_47_12_z3v8).2) (add_le_add ((win_47_13_z3v8).2) (add_le_add ((win_47_14_z3v8).2) (add_le_add ((win_47_15_z3v8).2) (add_le_add ((win_47_16_z3v8).2) (add_le_add ((win_47_17_z3v8).2) (add_le_add ((win_47_18_z3v8).2) ((win_47_19_z3v8).2))))))))))))))))))))
    have hc : ((49429.989011975749426 : ℝ) + ((49114.970373032679844 : ℝ) + ((50814.069953155629366 : ℝ) + ((50322.386315752395898 : ℝ) + ((49424.197429798863411 : ℝ) + ((50363.754259410584717 : ℝ) + ((49818.900808528735673 : ℝ) + ((50210.716586205334707 : ℝ) + ((49223.919555246160451 : ℝ) + ((50835.364884452331247 : ℝ) + ((49742.419476779971676 : ℝ) + ((49833.764590403647333 : ℝ) + ((49553.861285644490081 : ℝ) + ((49645.220846246946280 : ℝ) + ((49595.105321707241159 : ℝ) + ((49721.809814374187882 : ℝ) + ((50449.755147446397424 : ℝ) + ((50717.991193121603566 : ℝ) + ((49394.614763409359283 : ℝ) + (49627.448320244631858 : ℝ)))))))))))))))))))) ≤ (997840.259937 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
