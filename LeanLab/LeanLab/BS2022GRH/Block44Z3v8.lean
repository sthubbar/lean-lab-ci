import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB44AZ3v8
import LeanLab.BS2022GRH.ChunksB44BZ3v8
import LeanLab.BS2022GRH.ChunksB44CZ3v8
import LeanLab.BS2022GRH.ChunksB44DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_44_z3v8 : (999881.086799 : ℝ) ≤
    ∑ p ∈ (Ico 44000000 45000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 44000000 45000000).filter Nat.Prime, log (p : ℝ)) ≤ 999881.086800 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44000000) (b := 44050000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44050000) (b := 44100000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44100000) (b := 44150000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44150000) (b := 44200000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44200000) (b := 44250000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44250000) (b := 44300000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44300000) (b := 44350000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44350000) (b := 44400000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44400000) (b := 44450000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44450000) (b := 44500000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44500000) (b := 44550000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44550000) (b := 44600000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44600000) (b := 44650000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44650000) (b := 44700000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44700000) (b := 44750000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44750000) (b := 44800000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44800000) (b := 44850000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44850000) (b := 44900000) (c := 45000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 44900000) (b := 44950000) (c := 45000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_44_0_z3v8).1) (add_le_add ((win_44_1_z3v8).1) (add_le_add ((win_44_2_z3v8).1) (add_le_add ((win_44_3_z3v8).1) (add_le_add ((win_44_4_z3v8).1) (add_le_add ((win_44_5_z3v8).1) (add_le_add ((win_44_6_z3v8).1) (add_le_add ((win_44_7_z3v8).1) (add_le_add ((win_44_8_z3v8).1) (add_le_add ((win_44_9_z3v8).1) (add_le_add ((win_44_10_z3v8).1) (add_le_add ((win_44_11_z3v8).1) (add_le_add ((win_44_12_z3v8).1) (add_le_add ((win_44_13_z3v8).1) (add_le_add ((win_44_14_z3v8).1) (add_le_add ((win_44_15_z3v8).1) (add_le_add ((win_44_16_z3v8).1) (add_le_add ((win_44_17_z3v8).1) (add_le_add ((win_44_18_z3v8).1) ((win_44_19_z3v8).1))))))))))))))))))))
    have hc : (999881.086799 : ℝ) ≤ ((50055.176357561436913 : ℝ) + ((49424.729976691497255 : ℝ) + ((49375.113429545407322 : ℝ) + ((50364.096555678515013 : ℝ) + ((49663.129672055254787 : ℝ) + ((51162.836745324611462 : ℝ) + ((49070.871615726683245 : ℝ) + ((49954.416350103181744 : ℝ) + ((50239.365212296932368 : ℝ) + ((49502.923384101908788 : ℝ) + ((50245.774759904856736 : ℝ) + ((50724.532732759683909 : ℝ) + ((50164.105161398421739 : ℝ) + ((50396.315083763984409 : ℝ) + ((49959.098376186832202 : ℝ) + ((50437.913688281919732 : ℝ) + ((49084.518661992992478 : ℝ) + ((50215.255011909357884 : ℝ) + ((50006.995417774185015 : ℝ) + (49833.918606553811572 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_44_0_z3v8).2) (add_le_add ((win_44_1_z3v8).2) (add_le_add ((win_44_2_z3v8).2) (add_le_add ((win_44_3_z3v8).2) (add_le_add ((win_44_4_z3v8).2) (add_le_add ((win_44_5_z3v8).2) (add_le_add ((win_44_6_z3v8).2) (add_le_add ((win_44_7_z3v8).2) (add_le_add ((win_44_8_z3v8).2) (add_le_add ((win_44_9_z3v8).2) (add_le_add ((win_44_10_z3v8).2) (add_le_add ((win_44_11_z3v8).2) (add_le_add ((win_44_12_z3v8).2) (add_le_add ((win_44_13_z3v8).2) (add_le_add ((win_44_14_z3v8).2) (add_le_add ((win_44_15_z3v8).2) (add_le_add ((win_44_16_z3v8).2) (add_le_add ((win_44_17_z3v8).2) (add_le_add ((win_44_18_z3v8).2) ((win_44_19_z3v8).2))))))))))))))))))))
    have hc : ((50055.176357561439024 : ℝ) + ((49424.729976691499339 : ℝ) + ((49375.113429545409404 : ℝ) + ((50364.096555678517137 : ℝ) + ((49663.129672055256881 : ℝ) + ((51162.836745324613620 : ℝ) + ((49070.871615726685314 : ℝ) + ((49954.416350103183850 : ℝ) + ((50239.365212296934486 : ℝ) + ((49502.923384101910875 : ℝ) + ((50245.774759904858854 : ℝ) + ((50724.532732759686047 : ℝ) + ((50164.105161398423854 : ℝ) + ((50396.315083763986533 : ℝ) + ((49959.098376186834307 : ℝ) + ((50437.913688281921858 : ℝ) + ((49084.518661992994546 : ℝ) + ((50215.255011909360000 : ℝ) + ((50006.995417774187122 : ℝ) + (49833.918606553813671 : ℝ)))))))))))))))))))) ≤ (999881.086800 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
