import LeanLab.ExceptionalSet.PintzAlthofer2026Major
import LeanLab.GoldbachAverage.OddSum

/-! The odd frequencies of the von Mangoldt convolution.
Goldston and Suriajaya, proof of Theorem 7, page 20.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset ArithmeticFunction
open PintzAlthofer2026 (RΛ)

/-- The weighted squared coefficients at odd integers up to X have total at most a constant times X². -/
theorem short_odd_prime_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0) ≤ C * (X : ℝ) ^ (2 : ℝ) := by
  classical
  refine ⟨2048, by norm_num, 1, fun X hX => ?_⟩
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog := Real.log_natCast_nonneg X
  have hweight (m : ℕ) (hm : m ≤ X) : vonMangoldt m ≤ Real.log X := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simpa using hlog
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hm))
  have hodd (m : ℕ) (hm : m ≤ X) (ho : Odd m) : RΛ m ≤ 2 * Real.log X ^ 2 := by
    have hm1 : 1 ≤ m := by obtain ⟨j, hj⟩ := ho; omega
    have hpar := LeanLab.GoldbachAverage.G_odd_le m ho
    rw [LeanLab.GoldbachAverage.G_eq] at hpar
    calc RΛ m ≤ 2 * ∑ a ∈ (range (m + 1)).filter Even, vonMangoldt a * vonMangoldt (m - a) := hpar
      _ ≤ 2 * ∑ a ∈ (range (m + 1)).filter Even, vonMangoldt a * Real.log X := by
        gcongr with a _
        exact hweight _ ((Nat.sub_le _ _).trans hm)
      _ = 2 * ((∑ a ∈ (range (m + 1)).filter Even, vonMangoldt a) * Real.log X) := by rw [sum_mul]
      _ ≤ 2 * (Real.log X * Real.log X) := by
        have hs := (LeanLab.GoldbachAverage.sum_even_vonMangoldt_le m hm1).trans
          (Real.log_le_log (by exact_mod_cast hm1 : (0 : ℝ) < m) (by exact_mod_cast hm : (m : ℝ) ≤ X))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hlog) (by norm_num)
      _ = _ := by ring
  have hfourth : (2 * Real.log X ^ 2) ^ 2 ≤ 1024 * X := by
    have hl := Real.log_natCast_le_rpow_div X (by norm_num : (0 : ℝ) < 1 / 4)
    have hp : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (2 * Real.log X ^ 2) ^ 2 = 4 * Real.log X ^ 4 := by ring
      _ ≤ 4 * ((X : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) ^ 4 := by gcongr
      _ = 1024 * X := by rw [div_pow, hp]; ring
  rw [tsum_eq_sum (s := Icc (0 : ℤ) (X : ℤ)) (fun n hn => by
    rw [if_neg]; exact fun h => hn (mem_Icc.mpr ⟨h.1, h.2.1⟩))]
  calc _ ≤ ∑ _n ∈ Icc (0 : ℤ) (X : ℤ), (1024 : ℝ) * X := by
          apply sum_le_sum
          intro n hn
          split_ifs with h
          · have hm : n.toNat ≤ X := by omega
            have ho : Odd n.toNat := Nat.not_even_iff_odd.mp (fun he =>
              h.2.2 (mem_image.mpr ⟨n.toNat,
                mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩, Int.toNat_of_nonneg h.1⟩))
            have hr : 0 ≤ RΛ n.toNat := sum_nonneg fun _ _ =>
              mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
            have hw : RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X) ≤ RΛ n.toNat :=
              mul_le_of_le_one_right hr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
            exact (pow_le_pow_left₀ (mul_nonneg hr (Real.exp_pos _).le)
              (hw.trans (hodd _ hm ho)) 2).trans hfourth
          · positivity
    _ = ((X : ℝ) + 1) * (1024 * X) := by
          simp [Int.card_Icc, nsmul_eq_mul]
    _ ≤ 2048 * (X : ℝ) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          nlinarith [mul_nonneg (sub_nonneg.mpr hXr) (Nat.cast_nonneg (α := ℝ) X)]

end LeanLab.ExceptionalSet.Task737
