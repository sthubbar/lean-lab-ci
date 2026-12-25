import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB25AZ3v8
import LeanLab.BS2022GRH.ChunksB25BZ3v8
import LeanLab.BS2022GRH.ChunksB25CZ3v8
import LeanLab.BS2022GRH.ChunksB25DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_25_z3v8 : (999372.786939 : ℝ) ≤
    ∑ p ∈ (Ico 25000000 26000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 25000000 26000000).filter Nat.Prime, log (p : ℝ)) ≤ 999372.786940 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25000000) (b := 25050000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25050000) (b := 25100000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25100000) (b := 25150000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25150000) (b := 25200000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25200000) (b := 25250000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25250000) (b := 25300000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25300000) (b := 25350000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25350000) (b := 25400000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25400000) (b := 25450000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25450000) (b := 25500000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25500000) (b := 25550000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25550000) (b := 25600000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25600000) (b := 25650000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25650000) (b := 25700000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25700000) (b := 25750000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25750000) (b := 25800000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25800000) (b := 25850000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25850000) (b := 25900000) (c := 26000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 25900000) (b := 25950000) (c := 26000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_25_0_z3v8).1) (add_le_add ((win_25_1_z3v8).1) (add_le_add ((win_25_2_z3v8).1) (add_le_add ((win_25_3_z3v8).1) (add_le_add ((win_25_4_z3v8).1) (add_le_add ((win_25_5_z3v8).1) (add_le_add ((win_25_6_z3v8).1) (add_le_add ((win_25_7_z3v8).1) (add_le_add ((win_25_8_z3v8).1) (add_le_add ((win_25_9_z3v8).1) (add_le_add ((win_25_10_z3v8).1) (add_le_add ((win_25_11_z3v8).1) (add_le_add ((win_25_12_z3v8).1) (add_le_add ((win_25_13_z3v8).1) (add_le_add ((win_25_14_z3v8).1) (add_le_add ((win_25_15_z3v8).1) (add_le_add ((win_25_16_z3v8).1) (add_le_add ((win_25_17_z3v8).1) (add_le_add ((win_25_18_z3v8).1) ((win_25_19_z3v8).1))))))))))))))))))))
    have hc : (999372.786939 : ℝ) ≤ ((49709.204946459266954 : ℝ) + ((50549.892141528578631 : ℝ) + ((50044.586252162814142 : ℝ) + ((49419.962755494721275 : ℝ) + ((48743.966399434004307 : ℝ) + ((49942.793998559900582 : ℝ) + ((50255.419511045695555 : ℝ) + ((50073.755664369298048 : ℝ) + ((49363.369202747682746 : ℝ) + ((50443.350223727551000 : ℝ) + ((50159.286694488587628 : ℝ) + ((49994.448972896175788 : ℝ) + ((50085.475824966562097 : ℝ) + ((49323.450476854630138 : ℝ) + ((50318.693100061009310 : ℝ) + ((50341.491873596676357 : ℝ) + ((50756.820412604346593 : ℝ) + ((49823.809647270449579 : ℝ) + ((49880.641606978077258 : ℝ) + (50142.367234068560484 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_25_0_z3v8).2) (add_le_add ((win_25_1_z3v8).2) (add_le_add ((win_25_2_z3v8).2) (add_le_add ((win_25_3_z3v8).2) (add_le_add ((win_25_4_z3v8).2) (add_le_add ((win_25_5_z3v8).2) (add_le_add ((win_25_6_z3v8).2) (add_le_add ((win_25_7_z3v8).2) (add_le_add ((win_25_8_z3v8).2) (add_le_add ((win_25_9_z3v8).2) (add_le_add ((win_25_10_z3v8).2) (add_le_add ((win_25_11_z3v8).2) (add_le_add ((win_25_12_z3v8).2) (add_le_add ((win_25_13_z3v8).2) (add_le_add ((win_25_14_z3v8).2) (add_le_add ((win_25_15_z3v8).2) (add_le_add ((win_25_16_z3v8).2) (add_le_add ((win_25_17_z3v8).2) (add_le_add ((win_25_18_z3v8).2) ((win_25_19_z3v8).2))))))))))))))))))))
    have hc : ((49709.204946459269035 : ℝ) + ((50549.892141528580747 : ℝ) + ((50044.586252162816237 : ℝ) + ((49419.962755494723343 : ℝ) + ((48743.966399434006347 : ℝ) + ((49942.793998559902673 : ℝ) + ((50255.419511045697658 : ℝ) + ((50073.755664369300143 : ℝ) + ((49363.369202747684811 : ℝ) + ((50443.350223727553110 : ℝ) + ((50159.286694488589726 : ℝ) + ((49994.448972896177879 : ℝ) + ((50085.475824966564191 : ℝ) + ((49323.450476854632200 : ℝ) + ((50318.693100061011414 : ℝ) + ((50341.491873596678462 : ℝ) + ((50756.820412604348715 : ℝ) + ((49823.809647270451662 : ℝ) + ((49880.641606978079343 : ℝ) + (50142.367234068562579 : ℝ)))))))))))))))))))) ≤ (999372.786940 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
