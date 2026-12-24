import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB8AZ3v8
import LeanLab.BS2022GRH.ChunksB8BZ3v8
import LeanLab.BS2022GRH.ChunksB8CZ3v8
import LeanLab.BS2022GRH.ChunksB8DZ3v8
import LeanLab.BS2022GRH.ChunksB8EZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_8_z3v8 : (1000568.323773 : ℝ) ≤
    ∑ p ∈ (Ico 8000000 9000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 8000000 9000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000568.323774 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8000000) (b := 8050000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8050000) (b := 8100000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8100000) (b := 8150000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8150000) (b := 8200000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8200000) (b := 8250000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8250000) (b := 8300000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8300000) (b := 8350000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8350000) (b := 8400000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8400000) (b := 8450000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8450000) (b := 8500000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8500000) (b := 8550000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8550000) (b := 8600000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8600000) (b := 8650000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8650000) (b := 8700000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8700000) (b := 8750000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8750000) (b := 8800000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8800000) (b := 8850000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8850000) (b := 8888888) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8888888) (b := 8938888) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8938888) (b := 8988888) (c := 9000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_8_0_z3v8).1) (add_le_add ((win_8_1_z3v8).1) (add_le_add ((win_8_2_z3v8).1) (add_le_add ((win_8_3_z3v8).1) (add_le_add ((win_8_4_z3v8).1) (add_le_add ((win_8_5_z3v8).1) (add_le_add ((win_8_6_z3v8).1) (add_le_add ((win_8_7_z3v8).1) (add_le_add ((win_8_8_z3v8).1) (add_le_add ((win_8_9_z3v8).1) (add_le_add ((win_8_10_z3v8).1) (add_le_add ((win_8_11_z3v8).1) (add_le_add ((win_8_12_z3v8).1) (add_le_add ((win_8_13_z3v8).1) (add_le_add ((win_8_14_z3v8).1) (add_le_add ((win_8_15_z3v8).1) (add_le_add ((win_8_16_z3v8).1) (add_le_add ((win_8_17_z3v8).1) (add_le_add ((win_8_18_z3v8).1) (add_le_add ((win_8_19_z3v8).1) ((win_8_20_z3v8).1)))))))))))))))))))))
    have hc : (1000568.323773 : ℝ) ≤ ((49617.865224980252842 : ℝ) + ((49716.670225027132511 : ℝ) + ((49736.050099712960743 : ℝ) + ((50439.621706848209701 : ℝ) + ((50315.673038811447025 : ℝ) + ((49665.846952542089792 : ℝ) + ((50497.326299644856415 : ℝ) + ((49591.746992373804165 : ℝ) + ((49275.275330245189175 : ℝ) + ((50282.681231162828109 : ℝ) + ((50349.033949065975394 : ℝ) + ((50527.141122780150062 : ℝ) + ((49938.665104493154418 : ℝ) + ((50292.257513187485828 : ℝ) + ((50118.549418015580394 : ℝ) + ((50456.224806326257995 : ℝ) + ((49674.583466975896726 : ℝ) + ((38731.506479568469110 : ℝ) + ((50233.877923115680642 : ℝ) + ((49851.203834829021466 : ℝ) + (11256.523054218862960 : ℝ))))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_8_0_z3v8).2) (add_le_add ((win_8_1_z3v8).2) (add_le_add ((win_8_2_z3v8).2) (add_le_add ((win_8_3_z3v8).2) (add_le_add ((win_8_4_z3v8).2) (add_le_add ((win_8_5_z3v8).2) (add_le_add ((win_8_6_z3v8).2) (add_le_add ((win_8_7_z3v8).2) (add_le_add ((win_8_8_z3v8).2) (add_le_add ((win_8_9_z3v8).2) (add_le_add ((win_8_10_z3v8).2) (add_le_add ((win_8_11_z3v8).2) (add_le_add ((win_8_12_z3v8).2) (add_le_add ((win_8_13_z3v8).2) (add_le_add ((win_8_14_z3v8).2) (add_le_add ((win_8_15_z3v8).2) (add_le_add ((win_8_16_z3v8).2) (add_le_add ((win_8_17_z3v8).2) (add_le_add ((win_8_18_z3v8).2) (add_le_add ((win_8_19_z3v8).2) ((win_8_20_z3v8).2)))))))))))))))))))))
    have hc : ((49617.865224980255047 : ℝ) + ((49716.670225027134676 : ℝ) + ((49736.050099712962891 : ℝ) + ((50439.621706848211872 : ℝ) + ((50315.673038811449188 : ℝ) + ((49665.846952542091925 : ℝ) + ((50497.326299644858584 : ℝ) + ((49591.746992373806294 : ℝ) + ((49275.275330245191290 : ℝ) + ((50282.681231162830266 : ℝ) + ((50349.033949065977553 : ℝ) + ((50527.141122780152228 : ℝ) + ((49938.665104493156558 : ℝ) + ((50292.257513187487983 : ℝ) + ((50118.549418015582540 : ℝ) + ((50456.224806326260155 : ℝ) + ((49674.583466975898852 : ℝ) + ((38731.506479568470767 : ℝ) + ((50233.877923115682790 : ℝ) + ((49851.203834829023597 : ℝ) + (11256.523054218863442 : ℝ))))))))))))))))))))) ≤ (1000568.323774 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
