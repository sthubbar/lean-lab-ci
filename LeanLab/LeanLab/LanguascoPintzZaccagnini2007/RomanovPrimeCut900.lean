import LeanLab.LanguascoPintzZaccagnini2007.RomanovOrder856

/-!
Khalfalah and Pintz 2006 pages 140 and 141, displays 75 to 78.
Exact order sums when the primes are restricted to an odd integer's prime factors.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped Classical

/-- The cumulative divisor weight with restricted prime factors is a product over
the allowed primes whose order divides the period. -/
theorem romanov_restricted_cumulative900 {D e : ℕ} (hD : Odd D) (he : 0 < e) :
    (∑ d ∈ D.divisors.filter (fun d => OddSqf d ∧ xi d ∣ e), fd d) =
      ∏ p ∈ D.primeFactors.filter (fun p => xi p ∣ e), (1 + 1 / ((p : ℝ) - 2)) := by
  let N : ℕ := 2 ^ e - 1
  have hN : N ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow he.ne')
  have hG : Odd (D.gcd N) := hD.of_dvd_nat (Nat.gcd_dvd_left D N)
  have hset : D.divisors.filter (fun d => OddSqf d ∧ xi d ∣ e) =
      (D.gcd N).divisors.filter OddSqf := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdD, _⟩, hds, hde⟩
      exact ⟨⟨Nat.dvd_gcd hdD ((romanov_order_dvd_iff856 hds.2.1 e).1 hde), hG.pos.ne'⟩, hds⟩
    · rintro ⟨⟨hdG, _⟩, hds⟩
      exact ⟨⟨hdG.trans (Nat.gcd_dvd_left _ _), hD.pos.ne'⟩, hds,
        (romanov_order_dvd_iff856 hds.2.1 e).2 (hdG.trans (Nat.gcd_dvd_right _ _))⟩
  have hprimes : (D.gcd N).primeFactors = D.primeFactors.filter (fun p => xi p ∣ e) := by
    rw [Nat.primeFactors_gcd hD.pos.ne' hN]
    ext p
    simp only [mem_inter, mem_filter]
    refine and_congr_right fun hp => ?_
    have hodd : Odd p := hD.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rw [romanov_order_dvd_iff856 hodd e]
    exact ⟨Nat.dvd_of_mem_primeFactors, fun h => Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, h, hN⟩⟩
  rw [hset, romanov_odd_divisor_product856 hG.pos hG, hprimes]

/-- Möbius inversion of the restricted products gives the exact order weight
without factoring any Mersenne number. The allowed primes are those dividing D. -/
theorem romanov_restricted_exact_order900 {D m : ℕ} (hD : Odd D) (hm : 0 < m) :
    (∑ d ∈ D.divisors.filter (fun d => OddSqf d ∧ xi d = m), fd d) =
      ∑ p ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℝ) *
        (∏ q ∈ D.primeFactors.filter (fun q => xi q ∣ p.2), (1 + 1 / ((q : ℝ) - 2))) := by
  have hc (e : ℕ) (he : 0 < e) :
      (∑ r ∈ e.divisors, ∑ d ∈ D.divisors.filter (fun d => OddSqf d ∧ xi d = r), fd d) =
        ∏ p ∈ D.primeFactors.filter (fun p => xi p ∣ e), (1 + 1 / ((p : ℝ) - 2)) := by
    let F := D.divisors.filter (fun d => OddSqf d ∧ xi d ∣ e)
    have hmap : ∀ d ∈ F, xi d ∈ e.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2.2, he.ne'⟩
    rw [← romanov_restricted_cumulative900 hD he]
    change _ = ∑ d ∈ F, fd d
    rw [← sum_fiberwise_of_maps_to hmap fd]
    refine sum_congr rfl fun r hr => sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [F, mem_filter]
    constructor
    · rintro ⟨hd, hs, hxi⟩
      exact ⟨⟨hd, hs, hxi ▸ Nat.dvd_of_mem_divisors hr⟩, hxi⟩
    · rintro ⟨⟨hd, hs, _⟩, hxi⟩
      exact ⟨hd, hs, hxi⟩
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hc) m hm).symm

#print axioms romanov_restricted_cumulative900
#print axioms romanov_restricted_exact_order900

end LeanLab.LPZ2007
