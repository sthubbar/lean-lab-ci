import LeanLab.Teravainen2016.VDecayQuadratic1122d
import LeanLab.Teravainen2016.SelbergIdentity

open Finset
open scoped Classical
namespace LeanLab.Teravainen2016.SelbergCollapse

private theorem collapse_omega_ne {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : envelopingOmega w p ≠ 0 := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hwp : w < p := efs_prime_gt hpp (Nat.dvd_of_mem_primeFactors hp)
  unfold envelopingOmega
  rw [if_neg (by omega)]
  split_ifs <;> norm_num

/-- Page 16: the density `g` at a nonzero divisor of `P` is nonzero. -/
private theorem collapse_density_ne {w : ℕ} {z : ℝ} {d : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) : envelopingDensity w d ≠ 0 := by
  unfold envelopingDensity
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have home : (envelopingOmega w p : ℝ) ≠ 0 := by
    exact_mod_cast collapse_omega_ne (Nat.primeFactors_mono hd (envelopingPrimeProduct_ne_zero w z) hp)
  exact div_ne_zero home hpne

/-- The y sum is the filtered sum used in the diagonal calculation on page 16. -/
noncomputable def ySum (w : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ (envelopingPrimeProduct w z).divisors.filter (fun m => d ∣ m ∧ (m : ℝ) ≤ z),
    envelopingH w m

/-- The y form of G holds on the sieve range. -/
theorem y_form {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingG w d z = ySum w z d / envelopingDensity w d := by
  rw [eq_div_iff (collapse_density_ne hd), mul_comm]
  simpa [ySum, sum_filter] using sel_gG w hw z hz (Nat.mem_divisors.mpr ⟨hd, envelopingPrimeProduct_ne_zero w z⟩)

/-- The Selberg diagonal after substitution of the y variables. -/
theorem y_collapse {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    envelopingG w 1 z *
        ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              ((ArithmeticFunction.moebius d1 : ℝ) * (ySum w z d1 / envelopingDensity w d1) /
                  envelopingG w 1 z) *
                ((ArithmeticFunction.moebius d2 : ℝ) * (ySum w z d2 / envelopingDensity w d2) /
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
  rw [← y_form hw hz (Nat.dvd_of_mem_divisors hd1), ← y_form hw hz (Nat.dvd_of_mem_divisors hd2)]
  rfl

#print axioms y_form
#print axioms y_collapse
end LeanLab.Teravainen2016.SelbergCollapse
