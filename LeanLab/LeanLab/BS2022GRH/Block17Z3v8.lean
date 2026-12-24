import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB17AZ3v8
import LeanLab.BS2022GRH.ChunksB17BZ3v8
import LeanLab.BS2022GRH.ChunksB17CZ3v8
import LeanLab.BS2022GRH.ChunksB17DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_17_z3v8 : (1001538.721166 : ℝ) ≤
    ∑ p ∈ (Ico 17000000 18000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 17000000 18000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001538.721167 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17000000) (b := 17050000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17050000) (b := 17100000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17100000) (b := 17150000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17150000) (b := 17200000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17200000) (b := 17250000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17250000) (b := 17300000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17300000) (b := 17350000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17350000) (b := 17400000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17400000) (b := 17450000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17450000) (b := 17500000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17500000) (b := 17550000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17550000) (b := 17600000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17600000) (b := 17650000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17650000) (b := 17700000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17700000) (b := 17750000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17750000) (b := 17800000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17800000) (b := 17850000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17850000) (b := 17900000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17900000) (b := 17950000) (c := 18000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_17_0_z3v8).1) (add_le_add ((win_17_1_z3v8).1) (add_le_add ((win_17_2_z3v8).1) (add_le_add ((win_17_3_z3v8).1) (add_le_add ((win_17_4_z3v8).1) (add_le_add ((win_17_5_z3v8).1) (add_le_add ((win_17_6_z3v8).1) (add_le_add ((win_17_7_z3v8).1) (add_le_add ((win_17_8_z3v8).1) (add_le_add ((win_17_9_z3v8).1) (add_le_add ((win_17_10_z3v8).1) (add_le_add ((win_17_11_z3v8).1) (add_le_add ((win_17_12_z3v8).1) (add_le_add ((win_17_13_z3v8).1) (add_le_add ((win_17_14_z3v8).1) (add_le_add ((win_17_15_z3v8).1) (add_le_add ((win_17_16_z3v8).1) (add_le_add ((win_17_17_z3v8).1) (add_le_add ((win_17_18_z3v8).1) ((win_17_19_z3v8).1))))))))))))))))))))
    have hc : (1001538.721166 : ℝ) ≤ ((50216.939199757042880 : ℝ) + ((50458.991208940397889 : ℝ) + ((49435.165275480875044 : ℝ) + ((48810.765715725145503 : ℝ) + ((50135.572134452801881 : ℝ) + ((50344.311640734565264 : ℝ) + ((50669.652609555898871 : ℝ) + ((49928.298198977441204 : ℝ) + ((50537.089205722172501 : ℝ) + ((50612.554930840387368 : ℝ) + ((50304.291677133027654 : ℝ) + ((50079.329304614844505 : ℝ) + ((49737.479354889080522 : ℝ) + ((49662.511364854488304 : ℝ) + ((49337.043393840537116 : ℝ) + ((50480.577570344019677 : ℝ) + ((49320.297506547375053 : ℝ) + ((50213.615309871693047 : ℝ) + ((50288.876302368443562 : ℝ) + (50965.359262297471337 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_17_0_z3v8).2) (add_le_add ((win_17_1_z3v8).2) (add_le_add ((win_17_2_z3v8).2) (add_le_add ((win_17_3_z3v8).2) (add_le_add ((win_17_4_z3v8).2) (add_le_add ((win_17_5_z3v8).2) (add_le_add ((win_17_6_z3v8).2) (add_le_add ((win_17_7_z3v8).2) (add_le_add ((win_17_8_z3v8).2) (add_le_add ((win_17_9_z3v8).2) (add_le_add ((win_17_10_z3v8).2) (add_le_add ((win_17_11_z3v8).2) (add_le_add ((win_17_12_z3v8).2) (add_le_add ((win_17_13_z3v8).2) (add_le_add ((win_17_14_z3v8).2) (add_le_add ((win_17_15_z3v8).2) (add_le_add ((win_17_16_z3v8).2) (add_le_add ((win_17_17_z3v8).2) (add_le_add ((win_17_18_z3v8).2) ((win_17_19_z3v8).2))))))))))))))))))))
    have hc : ((50216.939199757045031 : ℝ) + ((50458.991208940400051 : ℝ) + ((49435.165275480877162 : ℝ) + ((48810.765715725147593 : ℝ) + ((50135.572134452804028 : ℝ) + ((50344.311640734567419 : ℝ) + ((50669.652609555901039 : ℝ) + ((49928.298198977443340 : ℝ) + ((50537.089205722174663 : ℝ) + ((50612.554930840389533 : ℝ) + ((50304.291677133029805 : ℝ) + ((50079.329304614846646 : ℝ) + ((49737.479354889082648 : ℝ) + ((49662.511364854490427 : ℝ) + ((49337.043393840539225 : ℝ) + ((50480.577570344021834 : ℝ) + ((49320.297506547377160 : ℝ) + ((50213.615309871695192 : ℝ) + ((50288.876302368445709 : ℝ) + (50965.359262297473513 : ℝ)))))))))))))))))))) ≤ (1001538.721167 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
