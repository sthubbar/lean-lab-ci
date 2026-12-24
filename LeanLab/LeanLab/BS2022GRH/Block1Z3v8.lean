import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.Chunks02Z3v8
import LeanLab.BS2022GRH.ChunksBlock1bZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_1_z3v8 : (1000103.547111 : ℝ) ≤
    ∑ p ∈ (Ico 1000000 2000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 1000000 2000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000103.547112 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1000000) (b := 1111111) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1111111) (b := 1234567) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1234567) (b := 1371741) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1371741) (b := 1524156) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1524156) (b := 1574156) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1574156) (b := 1624156) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1624156) (b := 1674156) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1674156) (b := 1724156) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1724156) (b := 1774156) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1774156) (b := 1824156) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1824156) (b := 1874156) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1874156) (b := 1924156) (c := 2000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 1924156) (b := 1974156) (c := 2000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add (win_122_z3v8).1 (add_le_add (win_123_z3v8).1 (add_le_add (win_124_z3v8).1 (add_le_add (win_125_z3v8).1 (add_le_add (win_1000_z3v8).1 (add_le_add (win_1001_z3v8).1 (add_le_add (win_1002_z3v8).1 (add_le_add (win_1003_z3v8).1 (add_le_add (win_1004_z3v8).1 (add_le_add (win_1005_z3v8).1 (add_le_add (win_1006_z3v8).1 (add_le_add (win_1007_z3v8).1 (add_le_add (win_1008_z3v8).1 (win_1009_z3v8).1)))))))))))))
    have hc : (1000103.547111 : ℝ) ≤ ((111493.439486830032218 : ℝ) + ((123295.186365794452210 : ℝ) + ((136995.192830919988680 : ℝ) + ((152986.984092641637147 : ℝ) + ((49658.399611821493899 : ℝ) + ((49540.381801360072492 : ℝ) + ((50119.235457689050194 : ℝ) + ((49750.153622420642737 : ℝ) + ((49822.209284122457775 : ℝ) + ((50135.978603254012360 : ℝ) + ((50390.194171000809498 : ℝ) + ((50107.491766585141263 : ℝ) + ((49719.200358223936482 : ℝ) + (26089.499658990764888 : ℝ)))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (win_122_z3v8).2 (add_le_add (win_123_z3v8).2 (add_le_add (win_124_z3v8).2 (add_le_add (win_125_z3v8).2 (add_le_add (win_1000_z3v8).2 (add_le_add (win_1001_z3v8).2 (add_le_add (win_1002_z3v8).2 (add_le_add (win_1003_z3v8).2 (add_le_add (win_1004_z3v8).2 (add_le_add (win_1005_z3v8).2 (add_le_add (win_1006_z3v8).2 (add_le_add (win_1007_z3v8).2 (add_le_add (win_1008_z3v8).2 (win_1009_z3v8).2)))))))))))))
    have hc : ((111493.439486830037197 : ℝ) + ((123295.186365794457675 : ℝ) + ((136995.192830919994706 : ℝ) + ((152986.984092641643827 : ℝ) + ((49658.399611821495980 : ℝ) + ((49540.381801360074563 : ℝ) + ((50119.235457689052286 : ℝ) + ((49750.153622420644808 : ℝ) + ((49822.209284122459845 : ℝ) + ((50135.978603254014439 : ℝ) + ((50390.194171000811584 : ℝ) + ((50107.491766585143333 : ℝ) + ((49719.200358223938533 : ℝ) + (26089.499658990765965 : ℝ)))))))))))))) ≤ (1000103.547112 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
