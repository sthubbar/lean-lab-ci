/-
P0069 pages 26 and 32 to 33. Direct proofs for two existing lower supply statements.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312aCut1210
import LeanLab.BHP1997.Decomp312bFeed1122UpperSupply

namespace LeanLab.BHP1997.Task792LowerElementary

open Decomp312a Decomp312aCut1210 DecompC165b Decomp132 MinorantDefs1208 Regions1209
open Filter

/-- P0069 pages 32 and 33, displays 4.24 and 4.25.
The lower minorant stays below the prime indicator after the outer sift. -/
theorem lower_minorant_le_prime :
    type_of% Decomp312aCut1210.leaf_minorant_le_prime_on_I := by
  intro d ε _hε hε10
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (Decomp312bFeed1122.t131_eventually_left_end_I ε hε10.le)
  refine ⟨max X 4, ?_⟩
  intro x hx k hk
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hleft := hX x ((le_max_left _ _).trans hx)
  have hlo : x - 2 * x ^ (11 / 20 + ε) < (k : ℝ) :=
    Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hk).1
  have hhi : (k : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by linarith))
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hlower := lowerMinorant_le_primeWeight d.D4 lowerCut4 d.D6 d.z6 hk2 hhi
  have hprime : 0 ≤ primeWeight k := by unfold primeWeight; split_ifs <;> norm_num
  have hk0 : k ≠ 0 := by omega
  unfold section4SiftedFamily siftedWeight lowerC0
  rw [ite_eq_right hk0]
  split_ifs <;> simp only [mul_one, mul_zero]
  · exact hlower
  · exact hprime

/-- P0069 pages 26 and 32, displays 4.7 and 4.25.
The lower minorant and its tapered truncation have divisor exponent eight. -/
theorem lower_divisor_bounds : type_of% Decomp312aCut1210.leaf_lower_divisor_bounds := by
  intro d
  have hcard (k : ℕ) (hk : k ≠ 0) : (1 : ℝ) ≤ k.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
  have hcoeff (x : ℝ) (k : ℕ) : |lowerC0 d x k| ≤ 3 * (k.divisors.card : ℝ) ^ (7 : ℕ) := by
    by_cases hk : k = 0
    · subst k
      simp [lowerC0]
    rw [lowerC0, ite_eq_right hk]
    have h := lowerMinorant_abs_le d.D4 lowerCut4 d.D6 d.z6 x k
    have h5 : (k.divisors.card : ℝ) ^ (4 + 1 : ℕ) ≤ (k.divisors.card : ℝ) ^ (7 : ℕ) :=
      pow_le_pow_right₀ (hcard k hk) (by norm_num)
    have h1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) ^ (7 : ℕ) := one_le_pow₀ (hcard k hk)
    norm_num at h h5
    linarith only [h, h5, h1]
  have htrunc (k : ℕ) (hk : k ≠ 0) (z γ : ℝ) :
      |truncatedMobiusWeight k z γ| ≤ k.divisors.card := by
    let divisors := (Thm2.primorialBelow z).divisors.filter (fun d => d ∣ k ∧ (d : ℝ) ≤ γ)
    have hsub : divisors ⊆ k.divisors := by
      intro r hr
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr).2.1, hk⟩
    calc
      |truncatedMobiusWeight k z γ| ≤ ∑ r ∈ divisors, |(ArithmeticFunction.moebius r : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
      _ = (divisors.card : ℝ) := by simp
      _ ≤ k.divisors.card := by exact_mod_cast Finset.card_le_card hsub
  constructor
  · refine ⟨3, fun x k => ?_⟩
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    by_cases hk : k = 0
    · subst k
      simp [section4SiftedFamily, lowerC0]
    unfold section4SiftedFamily
    have hsift : |siftedWeight k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊| ≤ 1 := by
      unfold siftedWeight
      split_ifs <;> norm_num
    rw [abs_mul]
    calc
      _ ≤ |lowerC0 d x k| * 1 := mul_le_mul_of_nonneg_left hsift (abs_nonneg _)
      _ ≤ 3 * (k.divisors.card : ℝ) ^ (7 : ℕ) := by simpa using hcoeff x k
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (hcard k hk) (by norm_num)) (by norm_num)
  · refine ⟨3, fun x k => ?_⟩
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    by_cases hk : k = 0
    · subst k
      simp [lowerAux, lowerC0]
    have ht := Decomp528a.taper_bounds x k
    unfold lowerAux
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
    calc
      _ ≤ 1 * (|lowerC0 d x k| * |truncatedMobiusWeight k
          (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ d.g)|) :=
        mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ (3 * (k.divisors.card : ℝ) ^ (7 : ℕ)) * (k.divisors.card : ℝ) := by
        rw [one_mul]
        exact mul_le_mul (hcoeff x k) (htrunc k hk _ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring

end LeanLab.BHP1997.Task792LowerElementary
