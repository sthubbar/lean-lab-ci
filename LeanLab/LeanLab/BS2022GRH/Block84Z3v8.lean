import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB84AZ3v8
import LeanLab.BS2022GRH.ChunksB84BZ3v8
import LeanLab.BS2022GRH.ChunksB84CZ3v8
import LeanLab.BS2022GRH.ChunksB84DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_84_z3v8 : (996427.555433 : ℝ) ≤
    ∑ p ∈ (Ico 84000000 85000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 84000000 85000000).filter Nat.Prime, log (p : ℝ)) ≤ 996427.555434 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84000000) (b := 84050000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84050000) (b := 84100000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84100000) (b := 84150000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84150000) (b := 84200000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84200000) (b := 84250000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84250000) (b := 84300000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84300000) (b := 84350000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84350000) (b := 84400000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84400000) (b := 84450000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84450000) (b := 84500000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84500000) (b := 84550000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84550000) (b := 84600000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84600000) (b := 84650000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84650000) (b := 84700000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84700000) (b := 84750000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84750000) (b := 84800000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84800000) (b := 84850000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84850000) (b := 84900000) (c := 85000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84900000) (b := 84950000) (c := 85000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_84_0_z3v8).1) (add_le_add ((win_84_1_z3v8).1) (add_le_add ((win_84_2_z3v8).1) (add_le_add ((win_84_3_z3v8).1) (add_le_add ((win_84_4_z3v8).1) (add_le_add ((win_84_5_z3v8).1) (add_le_add ((win_84_6_z3v8).1) (add_le_add ((win_84_7_z3v8).1) (add_le_add ((win_84_8_z3v8).1) (add_le_add ((win_84_9_z3v8).1) (add_le_add ((win_84_10_z3v8).1) (add_le_add ((win_84_11_z3v8).1) (add_le_add ((win_84_12_z3v8).1) (add_le_add ((win_84_13_z3v8).1) (add_le_add ((win_84_14_z3v8).1) (add_le_add ((win_84_15_z3v8).1) (add_le_add ((win_84_16_z3v8).1) (add_le_add ((win_84_17_z3v8).1) (add_le_add ((win_84_18_z3v8).1) ((win_84_19_z3v8).1))))))))))))))))))))
    have hc : (996427.555433 : ℝ) ≤ ((49484.841982007847643 : ℝ) + ((48720.073626930831481 : ℝ) + ((50309.223489843166017 : ℝ) + ((49398.446836415730576 : ℝ) + ((49454.803684720616996 : ℝ) + ((49675.393489348026211 : ℝ) + ((50297.506839412294648 : ℝ) + ((50025.383965024693502 : ℝ) + ((50100.028977012885245 : ℝ) + ((51342.781732629208401 : ℝ) + ((48898.601313250429304 : ℝ) + ((49776.334142487068909 : ℝ) + ((49540.650952204461870 : ℝ) + ((49907.344558753434898 : ℝ) + ((50255.798853362749960 : ℝ) + ((50147.888043025652422 : ℝ) + ((49528.806625192975374 : ℝ) + ((49420.851447680185175 : ℝ) + ((49878.887935525636082 : ℝ) + (50263.906938392949132 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_84_0_z3v8).2) (add_le_add ((win_84_1_z3v8).2) (add_le_add ((win_84_2_z3v8).2) (add_le_add ((win_84_3_z3v8).2) (add_le_add ((win_84_4_z3v8).2) (add_le_add ((win_84_5_z3v8).2) (add_le_add ((win_84_6_z3v8).2) (add_le_add ((win_84_7_z3v8).2) (add_le_add ((win_84_8_z3v8).2) (add_le_add ((win_84_9_z3v8).2) (add_le_add ((win_84_10_z3v8).2) (add_le_add ((win_84_11_z3v8).2) (add_le_add ((win_84_12_z3v8).2) (add_le_add ((win_84_13_z3v8).2) (add_le_add ((win_84_14_z3v8).2) (add_le_add ((win_84_15_z3v8).2) (add_le_add ((win_84_16_z3v8).2) (add_le_add ((win_84_17_z3v8).2) (add_le_add ((win_84_18_z3v8).2) ((win_84_19_z3v8).2))))))))))))))))))))
    have hc : ((49484.841982007849735 : ℝ) + ((48720.073626930833541 : ℝ) + ((50309.223489843168144 : ℝ) + ((49398.446836415732664 : ℝ) + ((49454.803684720619086 : ℝ) + ((49675.393489348028311 : ℝ) + ((50297.506839412296774 : ℝ) + ((50025.383965024695616 : ℝ) + ((50100.028977012887362 : ℝ) + ((51342.781732629210571 : ℝ) + ((48898.601313250431371 : ℝ) + ((49776.334142487071013 : ℝ) + ((49540.650952204463963 : ℝ) + ((49907.344558753437007 : ℝ) + ((50255.798853362752084 : ℝ) + ((50147.888043025654541 : ℝ) + ((49528.806625192977467 : ℝ) + ((49420.851447680187263 : ℝ) + ((49878.887935525638189 : ℝ) + (50263.906938392951255 : ℝ)))))))))))))))))))) ≤ (996427.555434 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
