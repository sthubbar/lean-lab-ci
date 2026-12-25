import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB98AZ3v8
import LeanLab.BS2022GRH.ChunksB98BZ3v8
import LeanLab.BS2022GRH.ChunksB98CZ3v8
import LeanLab.BS2022GRH.ChunksB98DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_98_z3v8 : (996237.605223 : ℝ) ≤
    ∑ p ∈ (Ico 98000000 99000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 98000000 99000000).filter Nat.Prime, log (p : ℝ)) ≤ 996237.605224 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98000000) (b := 98050000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98050000) (b := 98100000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98100000) (b := 98150000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98150000) (b := 98200000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98200000) (b := 98250000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98250000) (b := 98300000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98300000) (b := 98350000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98350000) (b := 98400000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98400000) (b := 98450000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98450000) (b := 98500000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98500000) (b := 98550000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98550000) (b := 98600000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98600000) (b := 98650000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98650000) (b := 98700000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98700000) (b := 98750000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98750000) (b := 98800000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98800000) (b := 98850000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98850000) (b := 98900000) (c := 99000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 98900000) (b := 98950000) (c := 99000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_98_0_z3v8).1) (add_le_add ((win_98_1_z3v8).1) (add_le_add ((win_98_2_z3v8).1) (add_le_add ((win_98_3_z3v8).1) (add_le_add ((win_98_4_z3v8).1) (add_le_add ((win_98_5_z3v8).1) (add_le_add ((win_98_6_z3v8).1) (add_le_add ((win_98_7_z3v8).1) (add_le_add ((win_98_8_z3v8).1) (add_le_add ((win_98_9_z3v8).1) (add_le_add ((win_98_10_z3v8).1) (add_le_add ((win_98_11_z3v8).1) (add_le_add ((win_98_12_z3v8).1) (add_le_add ((win_98_13_z3v8).1) (add_le_add ((win_98_14_z3v8).1) (add_le_add ((win_98_15_z3v8).1) (add_le_add ((win_98_16_z3v8).1) (add_le_add ((win_98_17_z3v8).1) (add_le_add ((win_98_18_z3v8).1) ((win_98_19_z3v8).1))))))))))))))))))))
    have hc : (996237.605223 : ℝ) ≤ ((48817.145222396488270 : ℝ) + ((49756.948840049349581 : ℝ) + ((49905.553316709414712 : ℝ) + ((49649.310076467486883 : ℝ) + ((50184.352619646020508 : ℝ) + ((50148.931564397014153 : ℝ) + ((50095.114205099199260 : ℝ) + ((50262.133237192194582 : ℝ) + ((50613.227188433856520 : ℝ) + ((49068.563278970256412 : ℝ) + ((51241.799858156146581 : ℝ) + ((50009.992110880838386 : ℝ) + ((50158.627983470270978 : ℝ) + ((49589.378933871457855 : ℝ) + ((49609.159240645795494 : ℝ) + ((48690.107191237067831 : ℝ) + ((50421.874330587775393 : ℝ) + ((49594.836809030746423 : ℝ) + ((48730.932982937527531 : ℝ) + (49689.616233550932602 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_98_0_z3v8).2) (add_le_add ((win_98_1_z3v8).2) (add_le_add ((win_98_2_z3v8).2) (add_le_add ((win_98_3_z3v8).2) (add_le_add ((win_98_4_z3v8).2) (add_le_add ((win_98_5_z3v8).2) (add_le_add ((win_98_6_z3v8).2) (add_le_add ((win_98_7_z3v8).2) (add_le_add ((win_98_8_z3v8).2) (add_le_add ((win_98_9_z3v8).2) (add_le_add ((win_98_10_z3v8).2) (add_le_add ((win_98_11_z3v8).2) (add_le_add ((win_98_12_z3v8).2) (add_le_add ((win_98_13_z3v8).2) (add_le_add ((win_98_14_z3v8).2) (add_le_add ((win_98_15_z3v8).2) (add_le_add ((win_98_16_z3v8).2) (add_le_add ((win_98_17_z3v8).2) (add_le_add ((win_98_18_z3v8).2) ((win_98_19_z3v8).2))))))))))))))))))))
    have hc : ((48817.145222396490316 : ℝ) + ((49756.948840049351667 : ℝ) + ((49905.553316709416804 : ℝ) + ((49649.310076467488965 : ℝ) + ((50184.352619646022612 : ℝ) + ((50148.931564397016255 : ℝ) + ((50095.114205099201360 : ℝ) + ((50262.133237192196689 : ℝ) + ((50613.227188433858642 : ℝ) + ((49068.563278970258468 : ℝ) + ((51241.799858156148729 : ℝ) + ((50009.992110880840482 : ℝ) + ((50158.627983470273080 : ℝ) + ((49589.378933871459933 : ℝ) + ((49609.159240645797573 : ℝ) + ((48690.107191237069872 : ℝ) + ((50421.874330587777506 : ℝ) + ((49594.836809030748501 : ℝ) + ((48730.932982937529573 : ℝ) + (49689.616233550934684 : ℝ)))))))))))))))))))) ≤ (996237.605224 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
