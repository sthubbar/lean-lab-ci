/-
Fable reset burst 2026-11-29, session S17, step coremodel1129-p3.
Proof of the LEAF prime_fourier_abel1129p3 of SPLIT_prime_fourier_core_model1129p3, the
summation by parts identity for the damped prime series, P0093 page 160 display 5.5 read
with partial summation. The proof is the Cauchy product of the prime series with the
geometric series: the n th coefficient of the product is pi(n) times r to the n.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_prime_fourier_core_model1129p3

namespace LeanLab.Linnik1951

/-- The prime counting function as a sum of indicators over the range up to n. -/
theorem primeCounting_eq_sum1129p3 (n : ℕ) :
    ((Nat.primeCounting n : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (n + 1), (if k.Prime then (1 : ℂ) else 0) := by
  rw [Finset.sum_boole]
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- Twin of the leaf prime_fourier_abel1129p3 with its exact statement, read by type_of%,
with a full proof. -/
theorem prime_fourier_abel_twin1129p3 : type_of% @prime_fourier_abel1129p3 := by
  intro N hN z
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨w, hw⟩ : ∃ w : ℂ,
      w = ((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hw]
  have hwre : w.re = 1 / (N : ℝ) := by rw [hw]; simp
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = Complex.exp (-w) := ⟨_, rfl⟩
  rw [← hr]
  have hrn : ‖r‖ = Real.exp (-(1 / (N : ℝ))) := by
    rw [hr, Complex.norm_exp, Complex.neg_re, hwre]
  have hr1 : ‖r‖ < 1 := by
    have : 0 < 1 / (N : ℝ) := by positivity
    rw [hrn]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
  have hr_ne : 1 - r ≠ 0 := by
    intro h
    have h1 : r = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hr1
    exact lt_irrefl _ hr1
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, a = fun n : ℕ => if n.Prime then r ^ n else 0 := ⟨_, rfl⟩
  -- the prime series as a series over all natural numbers
  have hterm : ∀ p : Nat.Primes,
      (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I) = r ^ (p : ℕ) := by
    intro p
    rw [hr, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, hw]
    congr 1
    push_cast
    ring
  have hS : primeFourier111 N z = ∑' n : ℕ, a n := by
    unfold primeFourier111
    rw [tsum_congr hterm]
    refine (tsum_subtype {n : ℕ | n.Prime} (fun n => r ^ n)).trans (tsum_congr fun n => ?_)
    rw [ha]
    by_cases hn : n.Prime <;> simp [Set.indicator, hn]
  -- summability
  have hgn : Summable (fun n : ℕ => ‖r ^ n‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg r) hr1
  have han : Summable (fun n : ℕ => ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgn
    rw [ha]
    by_cases hn : n.Prime <;> simp [hn]
  -- the Cauchy product
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm han hgn
  have hcoef : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), a k * r ^ (n - k) =
      ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n := by
    intro n
    rw [primeCounting_eq_sum1129p3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ha]
    by_cases hp : k.Prime
    · simp only [hp, ite_true, one_mul]
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    · simp [hp]
  rw [tsum_congr hcoef, tsum_geometric_of_norm_lt_one hr1] at hprod
  rw [hS, ← hprod]
  field_simp

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.primeCounting_eq_sum1129p3
#print axioms LeanLab.Linnik1951.prime_fourier_abel_twin1129p3
