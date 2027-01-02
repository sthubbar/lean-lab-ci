/-
P0069 page 53. The h coefficient and its representation for Lemma 34.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312

namespace LeanLab.BHP1997.DecompC165d

open Classical DecompC165b

/-- P0069 page 53: h_m is the Lemma 34 coefficient with `a_n` the indicator of the primes
`Y^c1 <= n < Y^c4`; such `n` are below the cutoff `Y^(1/2 + theta2/4 - 2 eps)` of Lemma 34. PROVED. -/
theorem route1207_h_convolution {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperH ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
            (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hk0 : k ≠ 0 := by
    unfold rightInterval at hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := by linarith
  have hc : upperC4 ε ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
    unfold upperC4
    norm_num at hε8 ⊢
    linarith
  have hpow : (x ^ (11 / 20 + ε)) ^ upperC4 ε ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hY1 hc
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  unfold upperH
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hpp, hpk, hk0'⟩, hlo, hhi⟩
    exact ⟨⟨⟨hpk, hk0'⟩, le_trans hhi.le hpow⟩, hpp, hlo, hhi⟩
  · rintro ⟨⟨⟨hpk, hk0'⟩, _⟩, hpp, hlo, hhi⟩
    exact ⟨⟨hpp, hpk, hk0'⟩, hlo, hhi⟩

/-- P0069 page 53. A positive power of a prime between the two cutoffs
has h coefficient one. -/
theorem p04_upperH_prime_power (ε Y : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ)
    (hlo : Y ^ upperC1 ε ≤ (p : ℝ)) (hhi : (p : ℝ) < Y ^ upperC4 ε) :
    upperH ε Y (p ^ (k + 1)) = 1 := by
  rw [upperH, Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp,
    Finset.filter_singleton, ite_eq_left ⟨hlo, hhi⟩, Finset.sum_singleton,
    pow_succ, Nat.mul_div_cancel _ hp.pos, upperRough, ite_eq_left]
  intro r hr
  by_cases hk : k = 0
  · subst k
    simp at hr
  · rw [Nat.primeFactors_prime_pow hk hp, Finset.mem_singleton] at hr
    exact hr ▸ hlo

end LeanLab.BHP1997.DecompC165d
