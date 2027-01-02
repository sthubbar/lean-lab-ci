/-
P0069 page 11, display 3.1, and pages 49 to 50, Lemma 34.
The divisor bound for the two large-prime dyadic bands.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04KeptDivisor967

namespace LeanLab.BHP1997.DecompC165d
open DecompC165b

/-- At most thirty-two distinct prime factors of an integer up to twice Y
can lie above the sixteenth root of Y. -/
theorem lemma34_large_prime_count {Y : ℝ} (hY : 2 ≤ Y) {m : ℕ}
    (hm : 0 < m) (hmY : (m : ℝ) ≤ 2 * Y) (S : Finset ℕ)
    (hS : S ⊆ m.primeFactors) (hlarge : ∀ p ∈ S, Y ^ (1 / 16 : ℝ) ≤ (p : ℝ)) :
    S.card ≤ 32 := by
  have hY0 : 0 < Y := by linarith
  have hd : (∏ p ∈ S, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset S m.primeFactors id hS).trans (Nat.prod_primeFactors_dvd m)
  have hprod : (∏ p ∈ S, (p : ℝ)) ≤ (m : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hm hd
  have hpowprod : (Y ^ (1 / 16 : ℝ)) ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hlarge
  have hbase : 1 < Y ^ (1 / 16 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hpow : (Y ^ (1 / 16 : ℝ)) ^ 32 = Y ^ 2 := by
    rw [← Real.rpow_natCast (Y ^ (1 / 16 : ℝ)) 32, ← Real.rpow_mul hY0.le]
    norm_num [Real.rpow_two]
  by_contra! h
  have hlt := pow_lt_pow_right₀ hbase h
  rw [hpow] at hlt
  exact (not_lt_of_ge (by nlinarith : 2 * Y ≤ Y ^ 2))
    (hlt.trans_le (hpowprod.trans (hprod.trans hmY)))

/-- A divisor filter and any prime filter contained in the large band preserve
the divisor coefficient bound of display 3.1, uniformly in the filters. -/
theorem lemma34_large_prime_block_coeff_abs_le {Y : ℝ} (hY : 2 ≤ Y) {m : ℕ}
    (hm : 0 < m) (hmY : (m : ℝ) ≤ 2 * Y) (a : ℕ → ℝ) {B C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, |a n| ≤ C * (n.divisors.card : ℝ) ^ B)
    (P : ℕ → Prop) [DecidablePred P] (Q : ℕ → ℕ → Prop) [∀ n, DecidablePred (Q n)]
    (hQ : ∀ n p, Q n p → Y ^ (1 / 16 : ℝ) ≤ (p : ℝ)) :
    |∑ n ∈ m.divisors.filter P, a n * ∑ p ∈ (m / n).primeFactors.filter (Q n),
      upperRough (m / n / p) (p : ℝ)| ≤
      32 * C * (m.divisors.card : ℝ) ^ (max B 0 + 1) := by
  let D := m.divisors.filter P
  let τ := (m.divisors.card : ℝ)
  let S (n : ℕ) := (m / n).primeFactors.filter (Q n)
  let b (n : ℕ) := ∑ p ∈ S n, upperRough (m / n / p) (p : ℝ)
  have hτ : 0 < τ := by
    change (0 : ℝ) < (m.divisors.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  have hD : (D.card : ℝ) ≤ τ := Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hterm (n : ℕ) (hn : n ∈ D) : |a n * b n| ≤ C * τ ^ max B 0 * 32 := by
    have hnm := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn).1
    have hn0 := Nat.pos_of_dvd_of_pos hnm hm
    have hnτ : (n.divisors.card : ℝ) ≤ τ :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hm.ne' hnm))
    have hnτ1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn0.ne'⟩
    have ha' : |a n| ≤ C * τ ^ max B 0 :=
      (ha n).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hnτ1 (le_max_left _ _)).trans
          (Real.rpow_le_rpow (by positivity) hnτ (le_max_right _ _))) hC)
    have hS : S n ⊆ m.primeFactors :=
      (Finset.filter_subset _ _).trans (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hnm) hm.ne')
    have hcard := lemma34_large_prime_count hY hm hmY (S n) hS
      (fun p hp => hQ n p (Finset.mem_filter.mp hp).2)
    have hb : |b n| ≤ 32 := (route1207_abs_sum_le_card _ _
      (fun p _ => route1207_upperRough_abs _ _)).trans (by exact_mod_cast hcard)
    rw [abs_mul]
    exact mul_le_mul ha' hb (abs_nonneg _) (mul_nonneg hC (by positivity))
  change |∑ n ∈ D, a n * b n| ≤ 32 * C * τ ^ (max B 0 + 1)
  calc
    _ ≤ ∑ n ∈ D, |a n * b n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ D, C * τ ^ max B 0 * 32 := Finset.sum_le_sum hterm
    _ = (D.card : ℝ) * (C * τ ^ max B 0 * 32) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ τ * (C * τ ^ max B 0 * 32) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by rw [Real.rpow_add hτ, Real.rpow_one]; ring

end LeanLab.BHP1997.DecompC165d
