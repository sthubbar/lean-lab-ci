/-
Split of the sealed leaf `leaf_kept_prime_sieve` of `LeanLab.BHP1997.Fable1129M1Kept`.
The sealed statement is unchanged; the sealed declaration is neither imported nor used.

The target is the prefix uniform estimate for the one prime sieve coefficient `oneSieve ε`,
the second sum of display 5.15. One Buchstab step at the logarithmic cutoff
w = exp((log x)^(9/10)) writes `upperRough (m / p1) (Z^c1)` as its value at w minus the
sum over new primes p with w <= p < Z^c1, and that remainder splits in two according as
p is at least Y^epsilon or below Y^epsilon.

* Leaf 1 is the main term with the lower cutoff w.
* Leaf 2 is the large prime remainder, with the new prime at least Y^epsilon.
* Leaf 3 is the small prime remainder, with the new prime below Y^epsilon.

The assembly combines the three prefix bounds with `prefix52_add`, `prefix52_neg` and
`prefix52_congr` along the proved one-step Buchstab identity. No step uses the sealed leaf.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept
import LeanLab.BHP1997.Fable1129M1KeptFull
import LeanLab.BHP1997.Fable1129M1Lemma34
import LeanLab.BHP1997.Prep1122KeptLemma33Pieces52

namespace LeanLab.BHP1997.Fable1129M1Kept
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Cut Fable1129M1KeptFull Fable1129M1Lemma34
open scoped BigOperators
open MeasureTheory

/-- The logarithmic sieve cutoff is eventually below the final level. -/
private theorem prime_sieve_cutoff_eventually {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤
        scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε) := by
  refine ⟨Real.exp (10 ^ 20), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (10 ^ 20 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (10 ^ 20)) hx
    rwa [Real.log_exp] at h
  have hL0 : 0 ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have h32pow : ((32 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
    norm_num
  have hbase : (32 : ℝ) ^ (10 : ℕ) ≤ Real.log x := by
    have hc : (32 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (20 : ℕ) := by norm_num
    exact hc.trans hL
  have h32root : 32 ≤ Real.log x ^ (1 / 10 : ℝ) := by
    rw [← h32pow]
    exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hfactor : Real.log x =
      Real.log x ^ (1 / 10 : ℝ) * Real.log x ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hsmall : Real.log x ^ (9 / 10 : ℝ) ≤ Real.log x / 32 := by
    have hm := mul_le_mul_of_nonneg_right h32root
      (Real.rpow_nonneg hL0 (9 / 10 : ℝ))
    rw [← hfactor] at hm
    nlinarith
  have hc1 : 1 / 16 ≤ (1+7*(2*(1/16-1/10^5)))/15-ε := by
    norm_num
    linarith
  have hc1pos : 0 < (1+7*(2*(1/16-1/10^5)))/15-ε :=
    lt_of_lt_of_le (by norm_num) hc1
  have ha : 1 / 2 ≤ 11 / 20 + ε := by linarith
  have haL : Real.log x / 2 ≤ (11 / 20 + ε) * Real.log x := by
    have hm := mul_nonneg (sub_nonneg.mpr ha) hL0
    nlinarith
  have hprod : Real.log x / 32 ≤
      ((11 / 20 + ε) * Real.log x) * ((1+7*(2*(1/16-1/10^5)))/15-ε) := by
    have hm := mul_le_mul haL hc1 (by norm_num)
      (by positivity : (0 : ℝ) ≤ (11 / 20 + ε) * Real.log x)
    nlinarith
  have hlog4 : 0 ≤ Real.log 4 * ((1+7*(2*(1/16-1/10^5)))/15-ε) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) hc1pos.le
  have hlogZ : Real.log (scaleZ ε x) = Real.log 4 + (11 / 20 + ε) * Real.log x := by
    unfold scaleZ shortY
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
  have hzpos : 0 < scaleZ ε x := by
    unfold scaleZ shortY
    positivity
  have hmain : Real.log x ^ (9 / 10 : ℝ) ≤
      Real.log (scaleZ ε x) * ((1+7*(2*(1/16-1/10^5)))/15-ε) := by
    rw [hlogZ]
    nlinarith
  rw [Real.rpow_def_of_pos hzpos]
  exact Real.exp_le_exp.mpr hmain

/-- Buchstab's identity for the one prime sieve coefficient, with the remainder split at `y`. -/
private theorem prime_sieve_buchstab_terms {ε x w y : ℝ}
    (hw : w ≤ scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) (m : ℕ) :
    oneSieve ε x m =
      (∑ p1 ∈ m.divisors,
        if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
        then upperRough (m / p1) w else 0) -
      (∑ p1 ∈ m.divisors,
        if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
        then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ y ≤ (p : ℝ)),
          upperRough (m / p1 / p) (p : ℝ) else 0) -
      (∑ p1 ∈ m.divisors,
        if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
        then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ (p : ℝ) < y),
          upperRough (m / p1 / p) (p : ℝ) else 0) := by
  unfold oneSieve
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  by_cases hc : p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
  · simp only [if_pos hc]
    have hsplit :
        (∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ y ≤ (p : ℝ)),
          upperRough (m / p1 / p) (p : ℝ)) +
        (∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ (p : ℝ) < y),
          upperRough (m / p1 / p) (p : ℝ)) =
        ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          w ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)),
          upperRough (m / p1 / p) (p : ℝ) := by
      simpa only [Finset.filter_filter, and_assoc, not_le] using
        (Finset.sum_filter_add_sum_filter_not
          (s := (m / p1).primeFactors.filter (fun p : ℕ =>
            w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))
          (p := fun p : ℕ => y ≤ (p : ℝ))
          (f := fun p : ℕ => upperRough (m / p1 / p) (p : ℝ)))
    rw [upper_rough_buchstab_step (m / p1) hw, ← hsplit]
    ring
  · rw [if_neg hc, if_neg hc, if_neg hc, if_neg hc]
    ring

/-- The main Buchstab family is at most the count of primes `p1 ≥ Z^c1` that divide `m`,
hence at most 10 on J for `x ≥ 1`. -/
theorem logBounded_kept_prime_sieve_main_t13540 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0 (fun x m => ∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then upperRough (m / p1) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) else 0) :=
  logBounded_of_const fun x hx m hm => by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p1 _ => ?_)).trans
      ((bigPrime_count_le hε hε8 hx hm).trans (by norm_num))
    by_cases c : p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
    · rw [if_pos c, if_pos ⟨c.1, c.2.1⟩, abs_of_nonneg (upperRough_nonneg _ _)]
      exact upperRough_le_one_kf _ _
    · rw [if_neg c, abs_zero]; split_ifs <;> norm_num

/-- On J for large x the number of prime factors of `m` is at most `3 log x`. -/
theorem card_primeFactors_le_three_log_t13540 {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : 3 ≤ x) {m : ℕ} (hm : m ∈ rightInterval ε x) :
    (m.primeFactors.card : ℝ) ≤ 3 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hYx : x ^ (11 / 20 + ε) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 11 / 20 + ε ≤ 1)
    rwa [Real.rpow_one] at this
  have hmY : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
  have hmx : (m : ℝ) ≤ x ^ 2 := by nlinarith
  have hm1 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hlm : Real.log m ≤ 2 * Real.log x := by
    have := Real.log_le_log hm1 hmx
    rwa [Real.log_pow] at this
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hc := card_primeFactors_mul_log_two_le m hm0
  have hcard : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  nlinarith

/-- A remainder family after the Buchstab split is at most `10` times `ω(m)`. -/
theorem abs_kept_prime_sieve_remainder_le_t13540 {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : 1 ≤ x) {m : ℕ} (hm : m ∈ rightInterval ε x) (P : ℕ → Prop) [DecidablePred P] :
    |∑ p1 ∈ m.divisors,
        if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
        then ∑ p ∈ (m / p1).primeFactors.filter P, upperRough (m / p1 / p) (p : ℝ)
        else 0| ≤
      10 * (m.primeFactors.card : ℝ) := by
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p1 hp1 => ?_)).trans ?_
  · by_cases c : p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
    · rw [if_pos c]
      have hp1m : p1 ∣ m := Nat.dvd_of_mem_divisors hp1
      have hdiv : m / p1 ∣ m := Nat.div_dvd_of_dvd hp1m
      have hsub : (m / p1).primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hdiv hm0
      have hcard : ((m / p1).primeFactors.filter P).card ≤ m.primeFactors.card :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card hsub)
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)).trans ?_
      · rw [abs_of_nonneg (upperRough_nonneg _ _)]
        exact upperRough_le_one_kf _ _
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hcard
    · rw [if_neg c, abs_zero]
      exact Nat.cast_nonneg _
  · have h10 := bigPrime_count_le hε hε8 hx hm
    have hnn : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
    have hsum : (∑ p1 ∈ m.divisors,
        if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
        then (m.primeFactors.card : ℝ) else 0) ≤
        10 * (m.primeFactors.card : ℝ) := by
      have heq : (∑ p1 ∈ m.divisors,
          if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
          then (m.primeFactors.card : ℝ) else 0) =
          (∑ p1 ∈ m.divisors,
            if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 then (1 : ℝ) else 0) *
            (m.primeFactors.card : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        split_ifs <;> simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right h10 hnn
    refine (Finset.sum_le_sum fun p1 hp1 => ?_).trans hsum
    by_cases c : p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
    · rw [if_pos c, if_pos c]
      have hp1m : p1 ∣ m := Nat.dvd_of_mem_divisors hp1
      have hdiv : m / p1 ∣ m := Nat.div_dvd_of_dvd hp1m
      have hsub : (m / p1).primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hdiv hm0
      have hcard : ((m / p1).primeFactors.filter P).card ≤ m.primeFactors.card :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card hsub)
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)).trans ?_
      · rw [abs_of_nonneg (upperRough_nonneg _ _)]
        exact upperRough_le_one_kf _ _
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hcard
    · rw [if_neg c, if_neg c, abs_zero]

theorem logBounded_kept_prime_sieve_large_prime_t13540 {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 1 (fun x m => ∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (m / p1 / p) (p : ℝ) else 0) := by
  refine ⟨30, fun x hx m hm => ?_⟩
  have hx3 : 3 ≤ x := le_trans (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hL : 1 ≤ Real.log x := by
    have hx0 : 0 < x := by linarith
    rw [Real.le_log_iff_exp_le hx0]
    have h3 : Real.exp 1 < 3 :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
    linarith
  have hω := card_primeFactors_le_three_log_t13540 hε hε8 hx3 hm
  have habs := abs_kept_prime_sieve_remainder_le_t13540 hε hε8 hx1 hm
    (fun p : ℕ =>
      (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
        (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ))
  rw [Real.rpow_one]
  nlinarith

theorem logBounded_kept_prime_sieve_small_prime_t13540 {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 1 (fun x m => ∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (m / p1 / p) (p : ℝ) else 0) := by
  refine ⟨30, fun x hx m hm => ?_⟩
  have hx3 : 3 ≤ x := le_trans (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hL : 1 ≤ Real.log x := by
    have hx0 : 0 < x := by linarith
    rw [Real.le_log_iff_exp_le hx0]
    have h3 : Real.exp 1 < 3 :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
    linarith
  have hω := card_primeFactors_le_three_log_t13540 hε hε8 hx3 hm
  have habs := abs_kept_prime_sieve_remainder_le_t13540 hε hε8 hx1 hm
    (fun p : ℕ =>
      (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
        (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
      (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε)
  rw [Real.rpow_one]
  nlinarith

/-- A well-spaced block bound on `T0^{1/2} ≤ |t| ≤ Y` gives display 5.2 for the full sum
on that wider range. Same unit-block and consecutive-block summation as
`DecompC165d.upD52_gbig_of_wellspaced`, with the lower height required by the prefix cut. -/
theorem full52_half_of_wellspaced_t13540 {ε : ℝ} (c : ℝ → ℕ → ℝ)
    (hws : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp ((1 / 2 : ℝ) * Real.log x ^ (1 / 3 : ℝ)) ≤ a ∧
          b ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ a ∧
          b ≤ -Real.exp ((1 / 2 : ℝ) * Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Full52 ε (1 / 2) c := by
  intro A hA
  obtain ⟨C, hC⟩ := hws A hA
  refine ⟨max (12 * max C 0) (max C 1), fun x hx q hq1 hqQ => ?_⟩
  have hxC : C ≤ x := (le_max_left C 1).trans (hx.trans' (le_max_right _ _))
  have hx1 : 1 ≤ x := (le_max_right C 1).trans (hx.trans' (le_max_right _ _))
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set Y := x ^ (11 / 20 + ε) with hYdef
  set T1 := Real.exp ((1 / 2 : ℝ) * Real.log x ^ (1 / 3 : ℝ)) with hT1def
  set T2 := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hT2def
  set Lg := Real.log x ^ (-A) with hLg
  set F : ℝ → ℝ := fun t => ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
    with hFdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hL0 : 0 ≤ Lg := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hQ1 : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hqQ
  have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hT2 : 0 < T2 := by rw [hT2def]; positivity
  have hT1 : 0 ≤ T1 := (Real.exp_pos _).le
  have hFc : Continuous F := kept52_continuous ε x q (c x)
  have hF0 : ∀ t, 0 ≤ F t := fun t => sq_nonneg _
  set M := max C 0 with hM
  have hV : 0 ≤ 2 * (M * Y * Lg) := by positivity
  have hblock : ∀ a b : ℝ, a ≤ b → b - a ≤ T2 →
      ((T1 ≤ a ∧ b ≤ Y) ∨ (-Y ≤ a ∧ b ≤ -T1)) → ∫ t in a..b, F t ≤ 2 * (M * Y * Lg) := by
    intro a b hab hba hrange
    have h1 := kept52_block_le_two_wellspaced F hFc hF0 hab
      (hC x hxC q hq1 hqQ a b hab hba hrange)
    have h2 : C * Y * Lg ≤ M * Y * Lg :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY0.le) hL0
    linarith
  have hpos : ∫ t in T1..Y, F t / (T2 ^ 2 + t ^ 2) ≤ 3 * (2 * (M * Y * Lg)) / T2 ^ 2 :=
    kept52_block_sum F hFc hF0 hT1 hT2 hV fun a b ha hab hb hba =>
      hblock a b hab hba (Or.inl ⟨ha, hb⟩)
  have hneg : ∫ t in -Y..-T1, F t / (T2 ^ 2 + t ^ 2) ≤ 3 * (2 * (M * Y * Lg)) / T2 ^ 2 := by
    have hc := intervalIntegral.integral_comp_neg (a := T1) (b := Y)
      (fun t => F t / (T2 ^ 2 + t ^ 2))
    simp only [neg_sq] at hc
    rw [← hc]
    refine kept52_block_sum (fun t => F (-t)) (hFc.comp continuous_neg) (fun t => hF0 _)
      hT1 hT2 hV fun a b ha hab hb hba => ?_
    have hc2 := intervalIntegral.integral_comp_neg (a := a) (b := b) F
    rw [hc2]
    exact hblock (-b) (-a) (by linarith) (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
  have hmain : 3 * (2 * (M * Y * Lg)) / T2 ^ 2 + 3 * (2 * (M * Y * Lg)) / T2 ^ 2 =
      12 * M * (Y / T2 ^ 2) * Lg := by ring
  have hfin : 12 * M * (Y / T2 ^ 2) * Lg ≤ max (12 * M) (max C 1) * (Y / T2 ^ 2) * Lg :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hL0
  have hκ : Real.exp ((1 / 2 : ℝ) * Real.log x ^ (1 / 3 : ℝ)) = T1 := hT1def.symm
  simp only [hκ]
  calc _ ≤ 3 * (2 * (M * Y * Lg)) / T2 ^ 2 + 3 * (2 * (M * Y * Lg)) / T2 ^ 2 :=
        add_le_add hneg hpos
    _ = 12 * M * (Y / T2 ^ 2) * Lg := hmain
    _ ≤ _ := hfin

/-- Prefix display 5.2 from a well-spaced bound at the lower height and a logarithmic size
bound. CONDITIONAL on the well-spaced hypothesis. -/
theorem prefix52_of_wellspaced_half_t13540 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {b : ℝ → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hb : LogBounded52 ε B b)
    (hws : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a bnds : ℝ, a ≤ bnds → bnds - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp ((1 / 2 : ℝ) * Real.log x ^ (1 / 3 : ℝ)) ≤ a ∧
          bnds ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ a ∧
          bnds ≤ -Real.exp ((1 / 2 : ℝ) * Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ bnds) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Prefix52 ε b :=
  prefix52_of_full52 hε hε8 hB (full52_half_of_wellspaced_t13540 b hws) hb

/-- LEAF: 1 of 3, the main term of the one-step Buchstab decomposition of the one prime sieve
coefficient. With w = exp((log x)^(9/10)) eventually below Z^c1, this bounds the coefficient
that uses upperRough at w. Non-vacuous: at m = 0 or m = 1 the divisor sum is empty, and at
q = 1 the principal character has value one at every unit. -/
theorem leaf_kept_prime_sieve_main (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fun x m => ∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then upperRough (m / p1) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) else 0) := by
  refine prefix52_of_wellspaced_half_t13540 hε hε8 (B := 0) le_rfl
    (logBounded_kept_prime_sieve_main_t13540 hε hε8) ?_
  -- Attempt 1: `kept52_mvt_lemma1` gives a well-spaced bound with no arbitrary log saving.
  -- Attempt 2: `upD52_leaf_f_lemma30` is still open, and even if closed it is at height T0,
  -- while the prefix cut needs T0^{1/2}.
  -- Attempt 3: `kept52_wellspaced` is the upperKept coefficient, a type mismatch here.
  -- Remaining: Lemma 30 at height T0^{1/2} for this prime-indicator family.
  sorry

/-- LEAF: 2 of 3, the large prime remainder of the one-step Buchstab decomposition of the one
prime sieve coefficient. The new prime in the remainder is at least Y^epsilon. Non-vacuous:
at m = 0 the divisor sum is empty, and every filter carries w <= p. -/
theorem leaf_kept_prime_sieve_large_prime (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fun x m => ∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (m / p1 / p) (p : ℝ) else 0) := by
  refine prefix52_of_wellspaced_half_t13540 hε hε8 (B := 1) (by norm_num)
    (logBounded_kept_prime_sieve_large_prime_t13540 hε hε8) ?_
  -- Attempt 1: mean value without a log saving.
  -- Attempt 2: `upD52_leaf_g_big_lemma33` is still open and uses height T0 and cutoff Y^c1.
  -- Attempt 3: Lemma 5 display 3.2 for the new prime polynomial is still `kept52_prime_32` sorry.
  sorry

/-- LEAF: 3 of 3, the small prime remainder of the one-step Buchstab decomposition of the one
prime sieve coefficient. The new prime in the remainder is below Y^epsilon. Non-vacuous:
at m = 0 the divisor sum is empty, and every filter carries w <= p. -/
theorem leaf_kept_prime_sieve_small_prime (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fun x m => ∑ p1 ∈ m.divisors,
      if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
      then ∑ p ∈ (m / p1).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (m / p1 / p) (p : ℝ) else 0) := by
  refine prefix52_of_wellspaced_half_t13540 hε hε8 (B := 1) (by norm_num)
    (logBounded_kept_prime_sieve_small_prime_t13540 hε hε8) ?_
  -- Attempt 1: mean value without a log saving.
  -- Attempt 2: `upD52_leaf_g_small_iterate` is still open and uses height T0.
  -- Attempt 3: the Lemma 13 case ii iteration is not formalized for this remainder.
  sorry

/-- The three prefix bounds assemble along the proved one-step Buchstab identity. -/
theorem leaf_kept_prime_sieve_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (oneSieve ε) := by
  have hf := leaf_kept_prime_sieve_main h4 h9 hε hε8
  have hg := leaf_kept_prime_sieve_large_prime h4 h9 hε hε8
  have hk := leaf_kept_prime_sieve_small_prime h4 h9 hε hε8
  have hsum := prefix52_add hf (prefix52_neg (prefix52_add hg hk))
  obtain ⟨X, hX⟩ := prime_sieve_cutoff_eventually hε hε8
  refine prefix52_congr hsum ⟨X, fun x hx m _ => ?_⟩
  have hxb := hX x hx
  have hid := prime_sieve_buchstab_terms
    (w := Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    (y := (x ^ (11 / 20 + ε)) ^ ε) hxb m
  rw [hid]
  ring

end LeanLab.BHP1997.Fable1129M1Kept
