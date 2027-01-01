/-
P0069 page 50. Divisor regrouping for the small prime iteration of Lemma 34.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

namespace LeanLab.BHP1997.DecompC165d

open scoped BigOperators

/-- Regroup the factorization \(m = n d r\) by the product \(k = n d\).
This is the divisor regrouping used in the iteration on P0069 page 50. -/
theorem l34s_reassociate_divisors {A : Type*} [AddCommMonoid A] (m : ℕ) (f : ℕ → ℕ → ℕ → A) :
    (∑ n ∈ m.divisors, ∑ d ∈ (m / n).divisors, f n d (m / n / d)) =
      ∑ k ∈ m.divisors, ∑ n ∈ k.divisors, f n (k / n) (m / k) := by
  classical
  calc
    _ = ∑ n ∈ m.divisors, ∑ k ∈ m.divisors.filter (n ∣ ·), f n (k / n) (m / k) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hnm, hm⟩ := Nat.mem_divisors.mp hn
      have hn0 := Nat.pos_of_mem_divisors hn
      refine Finset.sum_nbij' (fun d => n * d) (fun k => k / n) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_of_dvd_div hnm (Nat.dvd_of_mem_divisors hd), hm⟩,
            dvd_mul_right ..⟩
      · intro k hk
        apply Nat.mem_divisors.mpr
        exact ⟨Nat.div_dvd_div (Finset.mem_filter.mp hk).2
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1),
          (Nat.div_ne_zero_iff_of_dvd hnm).mpr ⟨hm, hn0.ne'⟩⟩
      · intro d _
        exact Nat.mul_div_cancel_left d hn0
      · intro k hk
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
      · intro d _
        rw [Nat.mul_div_cancel_left d hn0, Nat.div_div_eq_div_mul]
    _ = _ := by
      apply Finset.sum_comm'
      intro n k
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨_, hm⟩, ⟨hkm, _⟩, hnk⟩ =>
        ⟨⟨hnk, fun hk => hm (Nat.eq_zero_of_zero_dvd (hk ▸ hkm))⟩, hkm, hm⟩,
        fun ⟨⟨hnk, _⟩, hkm, hm⟩ => ⟨⟨hnk.trans hkm, hm⟩, ⟨hkm, hm⟩, hnk⟩⟩

/-- Regroup the two small primes at the constant rough cutoff into their product with the
initial index. This is the next constant-cutoff term on P0069 page 50, proof of Lemma 34. -/
theorem l34s_two_prime_regroup (m : ℕ) (F : ℕ → Prop) (P : ℕ → ℕ → Prop)
    [DecidablePred F] [∀ p, DecidablePred (P p)] (a ψ : ℕ → ℝ) :
    (∑ n ∈ m.divisors.filter F, a n * ∑ p ∈ (m / n).primeFactors,
      ∑ q ∈ (m / n / p).primeFactors.filter (P p), ψ (m / n / p / q)) =
      ∑ k ∈ m.divisors, (∑ n ∈ k.divisors, ∑ p ∈ (k / n).divisors,
        if F n ∧ p.Prime ∧ (k / n / p).Prime ∧ P p (k / n / p)
          then a n else 0) * ψ (m / k) := by
  classical
  let coeff (n p q : ℕ) : ℝ := if F n ∧ p.Prime ∧ q.Prime ∧ P p q then a n else 0
  calc
    _ = ∑ n ∈ m.divisors, ∑ p ∈ (m / n).divisors, ∑ q ∈ (m / n / p).divisors,
        coeff n p q * ψ (m / n / p / q) := by
      simp only [Nat.primeFactors_eq_to_filter_divisors_prime, Finset.filter_filter,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hF : F n
      · simp only [hF, ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        by_cases hP : p.Prime
        · simp only [hP, ite_true, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          by_cases hqP : q.Prime ∧ P p q <;> simp [coeff, hF, hP, hqP]
        · simp [coeff, hP]
      · simp [coeff, hF]
    _ = ∑ n ∈ m.divisors, ∑ d ∈ (m / n).divisors,
        (∑ p ∈ d.divisors, coeff n p (d / p)) * ψ (m / n / d) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simpa only [Finset.sum_mul] using
        l34s_reassociate_divisors (m / n) (fun p q r => coeff n p q * ψ r)
    _ = _ := by
      simpa only [coeff, Finset.sum_mul] using
        l34s_reassociate_divisors m
          (fun n d r => (∑ p ∈ d.divisors, coeff n p (d / p)) * ψ r)

end LeanLab.BHP1997.DecompC165d
