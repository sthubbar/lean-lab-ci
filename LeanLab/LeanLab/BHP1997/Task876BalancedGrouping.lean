/-
P0069 page 12 displays 3.6 to 3.8 and page 48 Lemma 33.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Thm4Exponents
import LeanLab.BHP1997.Decomp514a

namespace LeanLab.BHP1997.Task876

/-- The squared polynomial of a balanced two prime product has four factors.
If each exponent relative to Y squared lies between 23 over 100 and 27
over 100, a grouping into three nonempty blocks fails at least one
exponent condition of Theorem 4 on page 12. Here a and b count the
factors in the first two blocks. -/
theorem balanced_square_grouping_outside_theorem4 {α₁ α₂ θ ε : ℝ}
    (hθ : θ < 7 / 12) (hε : 0 ≤ ε)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 4)
    (hα₁ : (a : ℝ) * (23 / 100) ≤ α₁ ∧ α₁ ≤ (a : ℝ) * (27 / 100))
    (hα₂ : (b : ℝ) * (23 / 100) ≤ α₂ ∧ α₂ ≤ (b : ℝ) * (27 / 100)) :
    ¬ (|α₁ - α₂| < 2 * θ - 1 - ε ∧ 1 - (α₁ + α₂) < Thm4.gam θ - ε) := by
  rintro ⟨hdiff, hsum⟩
  have hgamma := Thm4.gam_le_one θ
  obtain ⟨hlower, hupper⟩ := abs_lt.mp hdiff
  have hgroups : (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
  rcases hgroups with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num at hα₁ hα₂
    linarith [hα₁.2, hα₂.2]
  · norm_num at hα₁ hα₂
    linarith [hα₁.2, hα₂.1]
  · norm_num at hα₁ hα₂
    linarith [hα₁.1, hα₂.2]

example :
    ¬ (|(1 / 4 : ℝ) - 1 / 2| < 2 * (17 / 32) - 1 - (1 / 10 ^ 9) ∧
      1 - (1 / 4 + 1 / 2) < Thm4.gam (17 / 32) - 1 / 10 ^ 9) :=
  balanced_square_grouping_outside_theorem4 (a := 1) (b := 2)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num)

open Classical Decomp132 DecompC165d LowerShortC165
open scoped BigOperators

/-- On a product of two distinct primes above the exponent line of E2,
the raw lower coefficient is zero. The prime term vanishes, E2 excludes
the only ordered pair and E4 requires four distinct prime factors.
This uses display 5.15 on page 50 and the E2 and E4 restrictions on page 51. -/
theorem rawLower_eq_zero_of_two_primes_above_E2 (ε x : ℝ) {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hrp : r < p)
    (habove : 1 < expo ε x p + 2 * expo ε x r) :
    rawLower ε x (p * r) = 0 := by
  have hdiv (s : ℕ) (hs : s ∈ (p * r).divisors) (hprime : s.Prime) :
      s = p ∨ s = r :=
    ((hprime.dvd_mul).mp (Nat.dvd_of_mem_divisors hs)).imp
      (Nat.prime_dvd_prime_iff_eq hprime hp).mp (Nat.prime_dvd_prime_iff_eq hprime hr).mp
  have htwo : lowerTwoTerms ε x (p * r) = 0 := by
    unfold lowerTwoTerms
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    apply ite_eq_right
    rintro ⟨hpa, hpb, hba, _, hE2⟩
    have hra := hdiv a ha hpa
    have hrb := hdiv b hb hpb
    have hap : a = p := by omega
    have hbr : b = r := by omega
    subst a
    subst b
    exact (not_le_of_gt habove) hE2.2.2.2.1
  have hfour : lowerFourTerms ε x (p * r) = 0 := by
    unfold lowerFourTerms
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
      Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun _ _ => ?_
    apply ite_eq_right
    rintro ⟨hpa, hpb, hpc, _, hba, hcb, _, _, _⟩
    have hra := hdiv a ha hpa
    have hrb := hdiv b hb hpb
    have hrc := hdiv c hc hpc
    omega
  have hprime : primeWeight (p * r) = 0 := by
    unfold primeWeight
    rw [ite_eq_right (Nat.not_prime_mul hp.ne_one hr.ne_one)]
  simp [rawLower, hprime, htwo, hfour]


set_option maxRecDepth 512 in
example :
    rawLower (1 / 10 ^ 9) ((10000 : ℝ) ^ (1 / (11 / 20 + 1 / 10 ^ 9) : ℝ)) (103 * 101) = 0 := by
  refine rawLower_eq_zero_of_two_primes_above_E2
    (1 / 10 ^ 9) ((10000 : ℝ) ^ (1 / (11 / 20 + 1 / 10 ^ 9) : ℝ))
    (p := 103) (r := 101) (by norm_num) (by norm_num) (by omega) ?_
  have hy : ((10000 : ℝ) ^ (1 / (11 / 20 + 1 / 10 ^ 9) : ℝ)) ^
      (11 / 20 + 1 / 10 ^ 9 : ℝ) = 10000 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10000)]
    norm_num
  have hz : scaleZ (1 / 10 ^ 9) ((10000 : ℝ) ^ (1 / (11 / 20 + 1 / 10 ^ 9) : ℝ)) = 40000 := by
    rw [scaleZ, shortY, hy]
    norm_num
  simp only [expo, hz, Nat.cast_ofNat]
  rw [← mul_div_assoc, ← add_div, one_lt_div (Real.log_pos (by norm_num))]
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 40000)
    (by norm_num : (40000 : ℝ) < 103 * 101 ^ (2 : ℕ))
  simpa only [Real.log_mul (by norm_num : (103 : ℝ) ≠ 0)
    (by norm_num : (101 : ℝ) ^ (2 : ℕ) ≠ 0), Real.log_pow, Nat.cast_ofNat] using hlog

end LeanLab.BHP1997.Task876
