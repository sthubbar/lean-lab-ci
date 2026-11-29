import LeanLab.BhowmikGrimmelt2026.SPLIT_meanSquare38
import LeanLab.ExceptionalSet.PintzAlthofer2026Major

/-!
Odd frequencies in the off window energy. Pintz and Althöfer page 9 section 4.4.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026
open Finset ArithmeticFunction LeanLab.ExceptionalSet.PintzAlthofer2026

/-- The damped prime power convolution on odd indices has energy at most a constant
times X squared. This supplies the short prime input without a zero free hypothesis. -/
theorem odd_damped_prime_power_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (2 : ℝ) := by
  classical
  obtain ⟨C, hC, hodd⟩ := LeanLab.BhowmikGrimmelt2026.meanSquare38_odd_energy
  refine ⟨C, hC.le, 1, fun X hX => ?_⟩
  let S := (Icc 1 X).filter Odd
  have hsupp (n : ℤ) (h0 : 0 ≤ n) (hle : n ≤ (X : ℤ))
      (hne : n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))) :
      n ∈ S.image (fun k : ℕ => (k : ℤ)) := by
    have hc : (n.toNat : ℤ) = n := Int.toNat_of_nonneg h0
    have hn : n.toNat ≤ X := by omega
    have ho : Odd n.toNat := Nat.not_even_iff_odd.mp fun he =>
      hne (mem_image.mpr ⟨n.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩, hc⟩)
    have hp : 1 ≤ n.toNat := by obtain ⟨k, hk⟩ := ho; omega
    exact mem_image.mpr ⟨n.toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hn⟩, ho⟩, hc⟩
  rw [tsum_eq_sum (s := S.image (fun k : ℕ => (k : ℤ))) (fun n hn => by
    split_ifs with hc
    · exact False.elim (hn (hsupp n hc.1 hc.2.1 hc.2.2))
    · rfl)]
  rw [Finset.sum_image (by intro a _ b _ hab; exact Int.ofNat.inj hab)]
  calc
    _ ≤ ∑ n ∈ S, LeanLab.BhowmikGrimmelt2026.r2 n ^ 2 := by
      apply sum_le_sum
      intro n hn
      have hid : LeanLab.BhowmikGrimmelt2026.r2 n = RΛ n :=
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => vonMangoldt a * vonMangoldt b) n
      rw [hid]
      split_ifs
      · simp only [Int.toNat_natCast, mul_pow]
        have he : Real.exp (-(n : ℝ) / X) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [Real.exp_pos (-(n : ℝ) / X)])
      · exact sq_nonneg _
    _ ≤ _ := by simpa using hodd X hX

end LeanLab.ExceptionalSet.BG2026
