import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB59AZ3v8
import LeanLab.BS2022GRH.ChunksB59BZ3v8
import LeanLab.BS2022GRH.ChunksB59CZ3v8
import LeanLab.BS2022GRH.ChunksB59DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_59_z3v8 : (998920.524425 : ℝ) ≤
    ∑ p ∈ (Ico 59000000 60000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 59000000 60000000).filter Nat.Prime, log (p : ℝ)) ≤ 998920.524426 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59000000) (b := 59050000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59050000) (b := 59100000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59100000) (b := 59150000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59150000) (b := 59200000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59200000) (b := 59250000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59250000) (b := 59300000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59300000) (b := 59350000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59350000) (b := 59400000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59400000) (b := 59450000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59450000) (b := 59500000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59500000) (b := 59550000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59550000) (b := 59600000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59600000) (b := 59650000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59650000) (b := 59700000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59700000) (b := 59750000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59750000) (b := 59800000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59800000) (b := 59850000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59850000) (b := 59900000) (c := 60000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 59900000) (b := 59950000) (c := 60000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_59_0_z3v8).1) (add_le_add ((win_59_1_z3v8).1) (add_le_add ((win_59_2_z3v8).1) (add_le_add ((win_59_3_z3v8).1) (add_le_add ((win_59_4_z3v8).1) (add_le_add ((win_59_5_z3v8).1) (add_le_add ((win_59_6_z3v8).1) (add_le_add ((win_59_7_z3v8).1) (add_le_add ((win_59_8_z3v8).1) (add_le_add ((win_59_9_z3v8).1) (add_le_add ((win_59_10_z3v8).1) (add_le_add ((win_59_11_z3v8).1) (add_le_add ((win_59_12_z3v8).1) (add_le_add ((win_59_13_z3v8).1) (add_le_add ((win_59_14_z3v8).1) (add_le_add ((win_59_15_z3v8).1) (add_le_add ((win_59_16_z3v8).1) (add_le_add ((win_59_17_z3v8).1) (add_le_add ((win_59_18_z3v8).1) ((win_59_19_z3v8).1))))))))))))))))))))
    have hc : (998920.524425 : ℝ) ≤ ((50656.422445313837023 : ℝ) + ((49674.644586085700784 : ℝ) + ((49265.391229117396669 : ℝ) + ((50001.445877720962572 : ℝ) + ((49431.112794763831402 : ℝ) + ((50203.058745031554040 : ℝ) + ((49865.341328113519275 : ℝ) + ((48793.710925157024245 : ℝ) + ((50657.632440638856212 : ℝ) + ((49943.980518496660342 : ℝ) + ((50537.084559100926835 : ℝ) + ((49536.908583641643106 : ℝ) + ((50380.677269544579970 : ℝ) + ((49416.204744688536974 : ℝ) + ((49919.857637966365938 : ℝ) + ((50781.694367794561677 : ℝ) + ((50425.934896762181167 : ℝ) + ((49765.689903232498027 : ℝ) + ((49463.562001189973608 : ℝ) + (50200.169571585974921 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_59_0_z3v8).2) (add_le_add ((win_59_1_z3v8).2) (add_le_add ((win_59_2_z3v8).2) (add_le_add ((win_59_3_z3v8).2) (add_le_add ((win_59_4_z3v8).2) (add_le_add ((win_59_5_z3v8).2) (add_le_add ((win_59_6_z3v8).2) (add_le_add ((win_59_7_z3v8).2) (add_le_add ((win_59_8_z3v8).2) (add_le_add ((win_59_9_z3v8).2) (add_le_add ((win_59_10_z3v8).2) (add_le_add ((win_59_11_z3v8).2) (add_le_add ((win_59_12_z3v8).2) (add_le_add ((win_59_13_z3v8).2) (add_le_add ((win_59_14_z3v8).2) (add_le_add ((win_59_15_z3v8).2) (add_le_add ((win_59_16_z3v8).2) (add_le_add ((win_59_17_z3v8).2) (add_le_add ((win_59_18_z3v8).2) ((win_59_19_z3v8).2))))))))))))))))))))
    have hc : ((50656.422445313839124 : ℝ) + ((49674.644586085702844 : ℝ) + ((49265.391229117398712 : ℝ) + ((50001.445877720964646 : ℝ) + ((49431.112794763833452 : ℝ) + ((50203.058745031556122 : ℝ) + ((49865.341328113521343 : ℝ) + ((48793.710925157026269 : ℝ) + ((50657.632440638858313 : ℝ) + ((49943.980518496662413 : ℝ) + ((50537.084559100928931 : ℝ) + ((49536.908583641645160 : ℝ) + ((50380.677269544582059 : ℝ) + ((49416.204744688539023 : ℝ) + ((49919.857637966368008 : ℝ) + ((50781.694367794563782 : ℝ) + ((50425.934896762183257 : ℝ) + ((49765.689903232500090 : ℝ) + ((49463.562001189975659 : ℝ) + (50200.169571585977002 : ℝ)))))))))))))))))))) ≤ (998920.524426 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
