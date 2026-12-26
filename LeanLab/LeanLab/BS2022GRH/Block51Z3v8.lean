import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB51AZ3v8
import LeanLab.BS2022GRH.ChunksB51BZ3v8
import LeanLab.BS2022GRH.ChunksB51CZ3v8
import LeanLab.BS2022GRH.ChunksB51DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_51_z3v8 : (1000594.07467 : ℝ) ≤
    ∑ p ∈ (Ico 51000000 52000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 51000000 52000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000594.074671 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51000000) (b := 51050000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51050000) (b := 51100000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51100000) (b := 51150000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51150000) (b := 51200000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51200000) (b := 51250000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51250000) (b := 51300000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51300000) (b := 51350000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51350000) (b := 51400000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51400000) (b := 51450000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51450000) (b := 51500000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51500000) (b := 51550000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51550000) (b := 51600000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51600000) (b := 51650000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51650000) (b := 51700000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51700000) (b := 51750000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51750000) (b := 51800000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51800000) (b := 51850000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51850000) (b := 51900000) (c := 52000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 51900000) (b := 51950000) (c := 52000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_51_0_z3v8).1) (add_le_add ((win_51_1_z3v8).1) (add_le_add ((win_51_2_z3v8).1) (add_le_add ((win_51_3_z3v8).1) (add_le_add ((win_51_4_z3v8).1) (add_le_add ((win_51_5_z3v8).1) (add_le_add ((win_51_6_z3v8).1) (add_le_add ((win_51_7_z3v8).1) (add_le_add ((win_51_8_z3v8).1) (add_le_add ((win_51_9_z3v8).1) (add_le_add ((win_51_10_z3v8).1) (add_le_add ((win_51_11_z3v8).1) (add_le_add ((win_51_12_z3v8).1) (add_le_add ((win_51_13_z3v8).1) (add_le_add ((win_51_14_z3v8).1) (add_le_add ((win_51_15_z3v8).1) (add_le_add ((win_51_16_z3v8).1) (add_le_add ((win_51_17_z3v8).1) (add_le_add ((win_51_18_z3v8).1) ((win_51_19_z3v8).1))))))))))))))))))))
    have hc : (1000594.07467 : ℝ) ≤ ((48948.497842209226218 : ℝ) + ((50229.121136094505247 : ℝ) + ((50054.377123872176975 : ℝ) + ((49879.647483260724929 : ℝ) + ((50113.164803998048075 : ℝ) + ((49814.112294720691260 : ℝ) + ((50012.150913362580146 : ℝ) + ((51222.205163515656122 : ℝ) + ((49449.439358051876612 : ℝ) + ((49487.678588424320116 : ℝ) + ((50271.688583212361589 : ℝ) + ((50860.474570143718515 : ℝ) + ((49513.528413435746680 : ℝ) + ((49498.480208310595881 : ℝ) + ((50318.208984099086227 : ℝ) + ((50480.802089710364649 : ℝ) + ((51051.962045331896239 : ℝ) + ((49313.833721953111503 : ℝ) + ((50027.114531250073701 : ℝ) + (50047.586815489570393 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_51_0_z3v8).2) (add_le_add ((win_51_1_z3v8).2) (add_le_add ((win_51_2_z3v8).2) (add_le_add ((win_51_3_z3v8).2) (add_le_add ((win_51_4_z3v8).2) (add_le_add ((win_51_5_z3v8).2) (add_le_add ((win_51_6_z3v8).2) (add_le_add ((win_51_7_z3v8).2) (add_le_add ((win_51_8_z3v8).2) (add_le_add ((win_51_9_z3v8).2) (add_le_add ((win_51_10_z3v8).2) (add_le_add ((win_51_11_z3v8).2) (add_le_add ((win_51_12_z3v8).2) (add_le_add ((win_51_13_z3v8).2) (add_le_add ((win_51_14_z3v8).2) (add_le_add ((win_51_15_z3v8).2) (add_le_add ((win_51_16_z3v8).2) (add_le_add ((win_51_17_z3v8).2) (add_le_add ((win_51_18_z3v8).2) ((win_51_19_z3v8).2))))))))))))))))))))
    have hc : ((48948.497842209228265 : ℝ) + ((50229.121136094507348 : ℝ) + ((50054.377123872179068 : ℝ) + ((49879.647483260727015 : ℝ) + ((50113.164803998050171 : ℝ) + ((49814.112294720693343 : ℝ) + ((50012.150913362582237 : ℝ) + ((51222.205163515658264 : ℝ) + ((49449.439358051878679 : ℝ) + ((49487.678588424322185 : ℝ) + ((50271.688583212363690 : ℝ) + ((50860.474570143720641 : ℝ) + ((49513.528413435748750 : ℝ) + ((49498.480208310597950 : ℝ) + ((50318.208984099088330 : ℝ) + ((50480.802089710366759 : ℝ) + ((51051.962045331898373 : ℝ) + ((49313.833721953113564 : ℝ) + ((50027.114531250075791 : ℝ) + (50047.586815489572484 : ℝ)))))))))))))))))))) ≤ (1000594.074671 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
