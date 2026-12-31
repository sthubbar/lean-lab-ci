/-
Teräväinen, arXiv:1611.08585v2, Lemma 8.2, pages 31 to 32.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.TypeIISquareExpansion
import LeanLab.PNTPort.Vinogradov.TypeII
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

open Finset LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- In the single modulus case, sum the geometric kernel at the rescaled rational phase. -/
theorem typeII_single_modulus_rational_bound {A B D c : ℤ} (hAB : A ≤ B) (hD : 0 < D)
    (hc : IsCoprime c D) (N : Finset ℤ) (l u : ℤ → ℤ) (J : ℕ)
    (hwidth : ∀ n₁ ∈ N, ∀ n₂ ∈ N, |n₁ - n₂| ≤ D * (J : ℤ))
    (a b : ℤ → ℂ) (ξ : ℝ) {p : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ))
    (hξ : |(D : ℝ) ^ 2 * ξ - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let Y := 1 + ((B : ℝ) - A) / (D : ℝ)
    ‖∑ m ∈ Ioc A B, a m *
      ∑ n ∈ N.filter (fun n => l n < m ∧ m ≤ u n ∧ m * n ≡ c [ZMOD D]),
        b n * e ((m : ℝ) * ((n : ℝ) * ξ))‖ ^ 2 ≤
      (∑ m ∈ Ioc A B, ‖a m‖ ^ 2) * (∑ n ∈ N, ‖b n‖ ^ 2) *
        (Y + 2 * (((2 * J + 1 : ℕ) : ℝ) / q + 1) * (4 * Y + q * (1 + Real.log q))) := by
  classical
  intro Y
  let I := Icc 1 (2 * J + 1)
  let f (j : ℕ) := D * ((J : ℤ) + 1 - (j : ℤ))
  let H := I.image f
  have hH : ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≡ n₂ [ZMOD D] → n₁ - n₂ ∈ H := by
    intro n₁ hn₁ n₂ hn₂ he
    obtain ⟨z, hz⟩ := he.symm.dvd
    have hzBound := hwidth n₁ hn₁ n₂ hn₂
    rw [hz, abs_mul, abs_of_pos hD] at hzBound
    have hJ : |z| ≤ (J : ℤ) := le_of_mul_le_mul_left hzBound hD
    have hJlo := (abs_le.mp hJ).1
    have hJhi := (abs_le.mp hJ).2
    let j := ((J : ℤ) + 1 - z).toNat
    have hj : (j : ℤ) = (J : ℤ) + 1 - z := Int.toNat_of_nonneg (by omega)
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, by
      dsimp [f]
      rw [hj, hz]
      ring⟩
  have hinj : Set.InjOn f (↑I : Set ℕ) := by
    intro i _ j _ hij
    have h := mul_left_cancel₀ hD.ne' hij
    omega
  have hY : 0 ≤ Y := by
    have hlen : 0 ≤ (B : ℝ) - A := sub_nonneg.mpr (by exact_mod_cast hAB)
    have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
    exact add_nonneg zero_le_one (div_nonneg hlen hDr.le)
  refine (typeII_single_modulus_difference_bound hAB hD hc N H l u hH a b ξ).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  change (∑ h ∈ I.image f, G Y ((D : ℝ) * ((h : ℝ) * ξ))) ≤ _
  rw [sum_image hinj]
  have hphase (j : ℕ) :
      (D : ℝ) * ((f j : ℝ) * ξ) = ((D : ℝ) ^ 2 * ξ) * (((J + 1 : ℕ) : ℝ) - j) := by
    dsimp [f]
    push_cast
    ring
  simp_rw [hphase]
  refine (sum_G_diff_le hY ((D : ℝ) ^ 2 * ξ) (show J + 1 ∈ I by simp [I]; omega)).trans ?_
  rw [add_le_add_iff_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_G_le hq hpq hξ (2 * J + 1) hY) (by norm_num)


/-- Group the positive frequency and the difference index in display 8.1. -/
theorem typeII_fold_frequency_difference (R J : ℕ) (F : ℕ → ℝ)
    (hF : ∀ n, 0 ≤ F n) :
    (∑ r ∈ Icc 1 R, ∑ j ∈ Icc 1 J,
      ((ArithmeticFunction.zeta ^ 3) j : ℝ) * F (r * j)) ≤
      ∑ n ∈ Icc 1 (R * J), ((ArithmeticFunction.zeta ^ 4) n : ℝ) * F n := by
  classical
  let S := Icc 1 R ×ˢ Icc 1 J
  let f (p : ℕ × ℕ) := p.1 * p.2
  have hmap : ∀ p ∈ S, f p ∈ Icc 1 (R * J) := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    obtain ⟨h₁l, h₁u⟩ := mem_Icc.mp h₁
    obtain ⟨h₂l, h₂u⟩ := mem_Icc.mp h₂
    exact mem_Icc.mpr ⟨Nat.mul_pos h₁l h₂l, Nat.mul_le_mul h₁u h₂u⟩
  rw [← sum_product']
  change (∑ p ∈ S, ((ArithmeticFunction.zeta ^ 3) p.2 : ℝ) * F (f p)) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_le_sum fun n hn => ?_
  have hn₀ : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  have hsub : S.filter (fun p => f p = n) ⊆ n.divisorsAntidiagonal :=
    fun p hp => Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2, hn₀⟩
  calc
    _ = ∑ p ∈ S.filter (fun p => f p = n), ((ArithmeticFunction.zeta ^ 3) p.2 : ℝ) * F n := by
      exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.zeta ^ 3) p.2 : ℝ) * F n :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (hF n)
    _ = _ := by
      rw [← sum_mul, ← Nat.cast_sum,
        show ArithmeticFunction.zeta ^ (4 : ℕ) = ArithmeticFunction.zeta * ArithmeticFunction.zeta ^ 3
          from pow_succ' _ _, ArithmeticFunction.mul_apply]
      congr 2
      exact sum_congr rfl fun p hp => by
        have hp₁ : p.1 ≠ 0 := by
          have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
          intro h
          simp [h] at he
          exact hn₀ he.symm
        rw [ArithmeticFunction.zeta_apply_ne hp₁, one_mul]

end LeanLab.Teravainen2016.P06
