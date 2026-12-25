import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB31AZ3v8
import LeanLab.BS2022GRH.ChunksB31BZ3v8
import LeanLab.BS2022GRH.ChunksB31CZ3v8
import LeanLab.BS2022GRH.ChunksB31DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_31_z3v8 : (998566.031259 : ℝ) ≤
    ∑ p ∈ (Ico 31000000 32000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 31000000 32000000).filter Nat.Prime, log (p : ℝ)) ≤ 998566.031260 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31000000) (b := 31050000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31050000) (b := 31100000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31100000) (b := 31150000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31150000) (b := 31200000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31200000) (b := 31250000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31250000) (b := 31300000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31300000) (b := 31350000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31350000) (b := 31400000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31400000) (b := 31450000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31450000) (b := 31500000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31500000) (b := 31550000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31550000) (b := 31600000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31600000) (b := 31650000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31650000) (b := 31700000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31700000) (b := 31750000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31750000) (b := 31800000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31800000) (b := 31850000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31850000) (b := 31900000) (c := 32000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31900000) (b := 31950000) (c := 32000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_31_0_z3v8).1) (add_le_add ((win_31_1_z3v8).1) (add_le_add ((win_31_2_z3v8).1) (add_le_add ((win_31_3_z3v8).1) (add_le_add ((win_31_4_z3v8).1) (add_le_add ((win_31_5_z3v8).1) (add_le_add ((win_31_6_z3v8).1) (add_le_add ((win_31_7_z3v8).1) (add_le_add ((win_31_8_z3v8).1) (add_le_add ((win_31_9_z3v8).1) (add_le_add ((win_31_10_z3v8).1) (add_le_add ((win_31_11_z3v8).1) (add_le_add ((win_31_12_z3v8).1) (add_le_add ((win_31_13_z3v8).1) (add_le_add ((win_31_14_z3v8).1) (add_le_add ((win_31_15_z3v8).1) (add_le_add ((win_31_16_z3v8).1) (add_le_add ((win_31_17_z3v8).1) (add_le_add ((win_31_18_z3v8).1) ((win_31_19_z3v8).1))))))))))))))))))))
    have hc : (998566.031259 : ℝ) ≤ ((49646.339833954621911 : ℝ) + ((49288.723138456636684 : ℝ) + ((50535.583788099737268 : ℝ) + ((49090.845233015695227 : ℝ) + ((50199.824855681793651 : ℝ) + ((49928.356085283445277 : ℝ) + ((50381.703445079080071 : ℝ) + ((49713.173718660630523 : ℝ) + ((49942.182359904040248 : ℝ) + ((49221.682624054273947 : ℝ) + ((49226.201370896847651 : ℝ) + ((51009.285567818151975 : ℝ) + ((49856.933682930743515 : ℝ) + ((50345.079563141055482 : ℝ) + ((49537.870573952620375 : ℝ) + ((49680.576572261436126 : ℝ) + ((50566.146596588501293 : ℝ) + ((50173.344070222619234 : ℝ) + ((50056.979112156667208 : ℝ) + (50165.199066848480005 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_31_0_z3v8).2) (add_le_add ((win_31_1_z3v8).2) (add_le_add ((win_31_2_z3v8).2) (add_le_add ((win_31_3_z3v8).2) (add_le_add ((win_31_4_z3v8).2) (add_le_add ((win_31_5_z3v8).2) (add_le_add ((win_31_6_z3v8).2) (add_le_add ((win_31_7_z3v8).2) (add_le_add ((win_31_8_z3v8).2) (add_le_add ((win_31_9_z3v8).2) (add_le_add ((win_31_10_z3v8).2) (add_le_add ((win_31_11_z3v8).2) (add_le_add ((win_31_12_z3v8).2) (add_le_add ((win_31_13_z3v8).2) (add_le_add ((win_31_14_z3v8).2) (add_le_add ((win_31_15_z3v8).2) (add_le_add ((win_31_16_z3v8).2) (add_le_add ((win_31_17_z3v8).2) (add_le_add ((win_31_18_z3v8).2) ((win_31_19_z3v8).2))))))))))))))))))))
    have hc : ((49646.339833954623967 : ℝ) + ((49288.723138456638724 : ℝ) + ((50535.583788099739361 : ℝ) + ((49090.845233015697260 : ℝ) + ((50199.824855681795729 : ℝ) + ((49928.356085283447344 : ℝ) + ((50381.703445079082156 : ℝ) + ((49713.173718660632580 : ℝ) + ((49942.182359904042314 : ℝ) + ((49221.682624054275984 : ℝ) + ((49226.201370896849687 : ℝ) + ((51009.285567818154085 : ℝ) + ((49856.933682930745577 : ℝ) + ((50345.079563141057565 : ℝ) + ((49537.870573952622424 : ℝ) + ((49680.576572261438180 : ℝ) + ((50566.146596588503384 : ℝ) + ((50173.344070222621308 : ℝ) + ((50056.979112156669277 : ℝ) + (50165.199066848482079 : ℝ)))))))))))))))))))) ≤ (998566.031260 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
