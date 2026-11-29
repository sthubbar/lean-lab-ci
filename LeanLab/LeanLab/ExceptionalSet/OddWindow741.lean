/-
The odd coefficients of the Goldbach convolution in the off-window energy.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.GoldbachAverage.OddSum
import LeanLab.ExceptionalSet.PintzAlthofer2026Major
import LeanLab.ExceptionalSet.PrimePowers385
import LeanLab.ExceptionalSet.Lu2010Bound12

namespace LeanLab.ExceptionalSet.OddWindow741

open Finset Real ArithmeticFunction PintzAlthofer2026

/-- The odd frequencies from zero to X contribute at most 5000 X² to the
exponentially weighted squared prime convolution. -/
theorem short_primes :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (2 : ℝ) := by
  classical
  refine ⟨5000, by norm_num, 1, ?_⟩
  intro X hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog4 : Real.log X ^ 4 ≤ 625 * X := by
    have hh := Lu2010Bound12.log_four_bound (x := X) (ε := 1) one_pos hX1
    norm_num at hh
    exact (pow_le_pow_left₀ hL (by linarith : Real.log X ≤ 1 + Real.log X) 4).trans hh
  have hodd {k : ℕ} (hk : k ≤ X) (ho : Odd k) : RΛ k ≤ 2 * Real.log X ^ 2 := by
    have hk1 : 1 ≤ k := by obtain ⟨j, hj⟩ := ho; omega
    have hs := LeanLab.GoldbachAverage.G_odd_le k ho
    rw [LeanLab.GoldbachAverage.G_eq] at hs
    have hm : ∑ a ∈ (range (k + 1)).filter Even, Λ a * Λ (k - a) ≤
        (∑ a ∈ (range (k + 1)).filter Even, Λ a) * Real.log X := by
      rw [sum_mul]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (BG2026.Supply385.weight_le_log hX (by omega)) vonMangoldt_nonneg
    have he := (LeanLab.GoldbachAverage.sum_even_vonMangoldt_le k hk1).trans
      (Real.log_le_log (by exact_mod_cast hk1 : 0 < (k : ℝ)) (by exact_mod_cast hk : (k : ℝ) ≤ (X : ℝ)))
    exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right he hL])
  let S := Icc (0 : ℤ) X
  rw [tsum_eq_sum (s := S) (fun n hn => by
    split_ifs with h
    · exact (hn (mem_Icc.mpr ⟨h.1, h.2.1⟩)).elim
    · rfl)]
  have hterm (n : ℤ) (hn : n ∈ S) :
      (if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2 else 0) ≤ 2500 * X := by
    split_ifs with h
    · have hk : n.toNat ≤ X := by omega
      have ho : Odd n.toNat := by
        apply Nat.not_even_iff_odd.mp
        intro hev
        exact h.2.2 (mem_image.mpr ⟨n.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), hev⟩,
          Int.toNat_of_nonneg h.1⟩)
      have hR : 0 ≤ RΛ n.toNat := sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
      have hd := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n.toNat)) (Nat.cast_nonneg X))
      have hbound := (mul_le_of_le_one_right hR hd).trans (hodd hk ho)
      have hsq := pow_le_pow_left₀ (mul_nonneg hR (Real.exp_pos _).le) hbound 2
      nlinarith
    · positivity
  calc _ ≤ ∑ _n ∈ S, (2500 : ℝ) * X := sum_le_sum hterm
    _ = ((X : ℝ) + 1) * (2500 * X) := by simp [S, Int.card_Icc]
    _ ≤ 5000 * (X : ℝ) ^ (2 : ℝ) := by norm_num; nlinarith [mul_self_le_mul_self (by positivity) hX1]

#print axioms short_primes

end LeanLab.ExceptionalSet.OddWindow741
