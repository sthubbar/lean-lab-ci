import LeanLab.ExceptionalSet.EnlargedMajorArcLogCount
import LeanLab.ExceptionalSet.Supply480
import LeanLab.ExceptionalSet.Lu2010Singular

/-!
The finite count of small weighted Goldbach coefficients from their squared error.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026

open Finset ZMod
open LeanLab.ExceptionalSet.MV LeanLab.HeathBrown1985
open scoped ArithmeticFunction.vonMangoldt

/-- The small weighted convolution count is controlled by the prime-only squared error.
Source: P0029 page 13 after display 3.8 and the prime-only weight on page 4. -/
theorem small_convolution_card_le_prime_error {x : ℕ} (hx : 1 ≤ x) :
    ((((Icc (x / 2 + 1) x).filter (fun n : ℕ => Even n ∧
      ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)‖
        ≤ 3 * (x : ℝ) / 8)).card : ℕ) : ℝ) ≤
      (∑ n ∈ (range (x + 1)).filter Even, (Supply480.primeOnly n - n * Sing n) ^ 2) /
        ((x : ℝ) / 4) ^ 2 := by
  classical
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  let s := (Icc (x / 2 + 1) x).filter (fun n : ℕ => Even n ∧
    ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)‖
      ≤ 3 * (x : ℝ) / 8)
  let t := (range (x + 1)).filter Even
  have hs : s ⊆ t := by
    intro n hn
    obtain ⟨hnI, he, _⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hnI).2), he⟩
  have hprime (n : ℕ) (hnx : n ≤ x) : N2 x n = Supply480.primeOnly n := by
    rw [N2, sum_filter, Supply480.primeOnly]
    apply sum_congr rfl
    intro p hp
    have hpx : p ≤ x := (Nat.lt_succ_iff.mp (mem_range.mp hp)).trans hnx
    have hpxr : (p : ℝ) ≤ x := by exact_mod_cast hpx
    by_cases hpair : p.Prime ∧ (n - p).Prime
    · simp [hpair.1, hpair.2, hpxr, ArithmeticFunction.vonMangoldt_apply_prime]
    · have hcut : ¬ (p.Prime ∧ (n - p).Prime ∧ (p : ℝ) ≤ x) :=
        fun hp => hpair ⟨hp.1, hp.2.1⟩
      rw [ite_eq_right hcut, ite_eq_right hpair]
  have hlarge (n : ℕ) (hn : n ∈ s) : (x : ℝ) / 4 ≤ |Supply480.primeOnly n - n * Sing n| := by
    obtain ⟨hnI, _, hsmall⟩ := mem_filter.mp hn
    obtain ⟨hnlow, hnx⟩ := mem_Icc.mp hnI
    rw [norm_logPrimes_convolution_eq_N2 hnx, hprime n hnx] at hsmall
    have hhalf : (x : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (show x < 2 * n by omega)
    have hmain : ((x : ℝ) / 2) * (13 / 10) ≤ (n : ℝ) * Sing n :=
      mul_le_mul (by linarith) (Lu2010Singular.singular_product_ge_thirteen_tenths n)
        (by norm_num) (Nat.cast_nonneg _)
    linarith [neg_le_abs (Supply480.primeOnly n - n * Sing n)]
  exact Supply385.count_from_energy (by positivity) hs hlarge le_rfl

/-- The von Mangoldt error bound of P0029 page 13 display 3.8 controls the small
weighted prime convolution count once the proper prime powers are removed.
CONDITIONAL ON the displayed weighted energy bound at x. -/
theorem small_convolution_card_le_weighted_energy
    {x : ℕ} (hx : 1 ≤ x) {p C : ℝ}
    (hp : 5 / 2 ≤ p)
    (henergy : ∑ n ∈ (range (x + 1)).filter Even, (Supply385.error n) ^ 2 ≤
      C * (x : ℝ) ^ p) :
    ((((Icc (x / 2 + 1) x).filter (fun n : ℕ => Even n ∧
      ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)‖
        ≤ 3 * (x : ℝ) / 8)).card : ℕ) : ℝ) ≤ 16 * (2 * C + 262144) * (x : ℝ) ^ (p - 2) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hprime := Supply480.prime_energy_of_weighted_energy hx
    ((range (x + 1)).filter Even) (filter_subset _ _) hp henergy
  calc
    _ ≤ (∑ n ∈ (range (x + 1)).filter Even, (Supply480.primeOnly n - n * Sing n) ^ 2) /
        ((x : ℝ) / 4) ^ 2 := small_convolution_card_le_prime_error hx
    _ ≤ (2 * C + 262144) * (x : ℝ) ^ p / ((x : ℝ) / 4) ^ 2 :=
      div_le_div_of_nonneg_right hprime (sq_nonneg _)
    _ = _ := by
      rw [Real.rpow_sub hx0, Real.rpow_two]
      field_simp
      ring

end LeanLab.ExceptionalSet.BG2026
