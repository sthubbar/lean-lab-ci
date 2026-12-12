/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.VDecayQuadratic1122d
import LeanLab.Teravainen2016.SelbergIdentity

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The two valid support facts in the lab y variable calculation on page 15.
Every divisor of the sieving product is squarefree, and its prime factors
exceed w, including at small w. -/
theorem selberg_divisor_support_all {w d : ℕ} {z : ℝ} (hd : d ∣ envelopingPrimeProduct w z) :
    Squarefree d ∧ ∀ p ∈ d.primeFactors, w < p := by
  constructor
  · apply Squarefree.squarefree_of_dvd hd
    unfold envelopingPrimeProduct
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hpq)
    · intro p hp
      exact (mem_filter.mp hp).2.1.prime.squarefree
  · intro p hp
    exact efs_prime_gt (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hd)

/-- The y variable change at the large w and positive cutoff of Teräväinen,
page 15, and Ramaré and Ruzsa, Section 4.1. Both original finite sums retain
the cutoff. -/
theorem selberg_y_form_large {w d : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z)
    (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingG w d z =
      (∑ m ∈ (envelopingPrimeProduct w z).divisors.filter (fun m => d ∣ m ∧ (m:ℝ) ≤ z),
        envelopingH w m) / envelopingDensity w d := by
  apply (eq_div_iff (vdq_density_pos hd).ne').mpr
  rw [mul_comm,sum_filter]
  exact sel_gG w hw z hz (Nat.mem_divisors.mpr ⟨hd,envelopingPrimeProduct_ne_zero _ _⟩)

/-- Ramaré and Ruzsa, Section 4.1, formula 4.1.15. The signed diagonal identity on page 16 after the change to the truncated y sums. -/
theorem signed_selberg_y_collapse {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    envelopingG w 1 z *
        ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              ((ArithmeticFunction.moebius d1 : ℝ) * ((∑ m ∈ (envelopingPrimeProduct w z).divisors.filter (fun m => d1 ∣ m ∧ (m:ℝ) ≤ z), envelopingH w m) / envelopingDensity w d1) /
                  envelopingG w 1 z) *
                ((ArithmeticFunction.moebius d2 : ℝ) * ((∑ m ∈ (envelopingPrimeProduct w z).divisors.filter (fun m => d2 ∣ m ∧ (m:ℝ) ≤ z), envelopingH w m) / envelopingDensity w d2) /
                  envelopingG w 1 z) *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0) =
      (-1 : ℝ) ^ q.primeFactors.card / (envelopingDensity w q * envelopingG w 1 z) *
        ∑ n ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          envelopingH w n *
            ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
              (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
                envelopingH w a * envelopingH w b *
                  ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
              else 0) := by
  rw [← vdq_selberg_diagonal hw hz hq]
  congr 1
  apply sum_congr rfl
  intro d1 hd1
  apply sum_congr rfl
  intro d2 hd2
  simp only [envelopingRho, ← selberg_y_form_large hw hz (Nat.dvd_of_mem_divisors hd1),
    ← selberg_y_form_large hw hz (Nat.dvd_of_mem_divisors hd2)]

end LeanLab.Teravainen2016
