import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB38AZ3v8
import LeanLab.BS2022GRH.ChunksB38BZ3v8
import LeanLab.BS2022GRH.ChunksB38CZ3v8
import LeanLab.BS2022GRH.ChunksB38DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_38_z3v8 : (1003184.370755 : ℝ) ≤
    ∑ p ∈ (Ico 38000000 39000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 38000000 39000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003184.370756 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38000000) (b := 38050000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38050000) (b := 38100000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38100000) (b := 38150000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38150000) (b := 38200000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38200000) (b := 38250000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38250000) (b := 38300000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38300000) (b := 38350000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38350000) (b := 38400000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38400000) (b := 38450000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38450000) (b := 38500000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38500000) (b := 38550000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38550000) (b := 38600000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38600000) (b := 38650000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38650000) (b := 38700000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38700000) (b := 38750000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38750000) (b := 38800000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38800000) (b := 38850000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38850000) (b := 38900000) (c := 39000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 38900000) (b := 38950000) (c := 39000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_38_0_z3v8).1) (add_le_add ((win_38_1_z3v8).1) (add_le_add ((win_38_2_z3v8).1) (add_le_add ((win_38_3_z3v8).1) (add_le_add ((win_38_4_z3v8).1) (add_le_add ((win_38_5_z3v8).1) (add_le_add ((win_38_6_z3v8).1) (add_le_add ((win_38_7_z3v8).1) (add_le_add ((win_38_8_z3v8).1) (add_le_add ((win_38_9_z3v8).1) (add_le_add ((win_38_10_z3v8).1) (add_le_add ((win_38_11_z3v8).1) (add_le_add ((win_38_12_z3v8).1) (add_le_add ((win_38_13_z3v8).1) (add_le_add ((win_38_14_z3v8).1) (add_le_add ((win_38_15_z3v8).1) (add_le_add ((win_38_16_z3v8).1) (add_le_add ((win_38_17_z3v8).1) (add_le_add ((win_38_18_z3v8).1) ((win_38_19_z3v8).1))))))))))))))))))))
    have hc : (1003184.370755 : ℝ) ≤ ((50022.455923585296409 : ℝ) + ((50549.852159302602914 : ℝ) + ((50466.393591818996379 : ℝ) + ((50452.727058267715844 : ℝ) + ((49897.818553811732423 : ℝ) + ((51193.622046870606420 : ℝ) + ((49730.660702897999307 : ℝ) + ((49909.014355519267618 : ℝ) + ((50384.288538852147229 : ℝ) + ((49549.684012790503328 : ℝ) + ((49867.734354560534856 : ℝ) + ((50063.629493115186248 : ℝ) + ((49455.915971437573348 : ℝ) + ((50018.636331557866182 : ℝ) + ((50826.025722557030924 : ℝ) + ((50707.492896708490435 : ℝ) + ((49994.775408534023824 : ℝ) + ((50365.423994738195124 : ℝ) + ((50578.868036445339586 : ℝ) + (49149.351602150073016 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_38_0_z3v8).2) (add_le_add ((win_38_1_z3v8).2) (add_le_add ((win_38_2_z3v8).2) (add_le_add ((win_38_3_z3v8).2) (add_le_add ((win_38_4_z3v8).2) (add_le_add ((win_38_5_z3v8).2) (add_le_add ((win_38_6_z3v8).2) (add_le_add ((win_38_7_z3v8).2) (add_le_add ((win_38_8_z3v8).2) (add_le_add ((win_38_9_z3v8).2) (add_le_add ((win_38_10_z3v8).2) (add_le_add ((win_38_11_z3v8).2) (add_le_add ((win_38_12_z3v8).2) (add_le_add ((win_38_13_z3v8).2) (add_le_add ((win_38_14_z3v8).2) (add_le_add ((win_38_15_z3v8).2) (add_le_add ((win_38_16_z3v8).2) (add_le_add ((win_38_17_z3v8).2) (add_le_add ((win_38_18_z3v8).2) ((win_38_19_z3v8).2))))))))))))))))))))
    have hc : ((50022.455923585298537 : ℝ) + ((50549.852159302605064 : ℝ) + ((50466.393591818998525 : ℝ) + ((50452.727058267717989 : ℝ) + ((49897.818553811734545 : ℝ) + ((51193.622046870608596 : ℝ) + ((49730.660702898001422 : ℝ) + ((49909.014355519269740 : ℝ) + ((50384.288538852149371 : ℝ) + ((49549.684012790505434 : ℝ) + ((49867.734354560536976 : ℝ) + ((50063.629493115188375 : ℝ) + ((49455.915971437575449 : ℝ) + ((50018.636331557868308 : ℝ) + ((50826.025722557033083 : ℝ) + ((50707.492896708492589 : ℝ) + ((49994.775408534025947 : ℝ) + ((50365.423994738197263 : ℝ) + ((50578.868036445341734 : ℝ) + (49149.351602150075104 : ℝ)))))))))))))))))))) ≤ (1003184.370756 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
