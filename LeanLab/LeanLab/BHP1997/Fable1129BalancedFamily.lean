/-
P0069 Baker Harman Pintz 1997, page 50 display 5.15 against page 32 display 4.24 and page 1,
J = (Y, 2Y]. CLOUD S5, burst fable-20261129, step balanced-family, stacked on
Fable1129M1Kept.lean. RECORD UNIT: small certificates for the obstruction written up in
notes/fable-20261129/BHP1997-balanced-family.md.

Display 5.15 is printed "As in (4.24)" with `Y^c1 ≤ p1 < Y^(1/2)`, so its right side is
`ψ(m, Y^(1/2))`. On the short interval of display 4.24, inside `(x - 2Y, x]` with sieving limit
`x^(1/2)`, that is the prime indicator. On the dyadic `J = (Y, 2Y]` it is not: it is 1 on every
product `m = p p'` of two primes with `Y^(1/2) ≤ p ≤ p'`. This file PROVES

* concrete instances at `Y = 100` and `Y = 10000`;
* the general fact for two primes `p ≤ p'` with `Y ≤ p^2`, also in the lab's indicators
  `upperRough`, `rough` and `primeWeight`;
* that the lab's two prime sum `twoSum P` of Fable1129M1Kept.lean has coefficient 1 on a product
  `m = p1 p2`, `p2 < p1`, with exponents in `P`, while `primeWeight m = 0`; the case of the kept
  family REST of `rawLower_kept_identity`.

No new definitions, no open leaves. Nothing here refutes a sealed statement of the lab; the
status words are in the notes. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129BalancedFamily
open Classical Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Fable1129M1Kept
open scoped BigOperators

/-! ### The general fact -/

/-- P0069 page 50 display 5.15 and page 32 display 4.24: a prime factor of a product of two
primes `p ≤ p'` is at least `p`, and the product is not prime. The elementary core of every
certificate below. -/
theorem two_prime_factors {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hle : p ≤ p') :
    (∀ r : ℕ, r.Prime → r ∣ p * p' → p ≤ r) ∧ ¬ (p * p').Prime := by
  refine ⟨fun r hr hd => ?_, Nat.not_prime_mul hp.ne_one hp'.ne_one⟩
  rcases hr.dvd_mul.1 hd with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hr hp).1 h).ge
  · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hr hp').1 h).ge

/-- P0069 page 50 display 5.15 and page 32 display 4.24: for primes `p ≤ p'` with `Y ≤ p^2`,
as happens for `m = p p'` in `J = (Y, 2Y]` with both primes at least `Y^(1/2)`, every prime
factor of `p p'` is at least `Y^(1/2)` and `p p'` is not prime. So "no prime factor below
`Y^(1/2)`" does not imply "prime" on J. -/
theorem balanced_product_factors {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hle : p ≤ p')
    {Y : ℝ} (hY : Y ≤ (p : ℝ) ^ 2) :
    (∀ r : ℕ, r.Prime → r ∣ p * p' → Real.sqrt Y ≤ (r : ℝ)) ∧ ¬ (p * p').Prime := by
  obtain ⟨h1, h2⟩ := two_prime_factors hp hp' hle
  refine ⟨fun r hr hd => ?_, h2⟩
  have hpr : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1 r hr hd
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg r, hY.trans ?_⟩
  exact pow_le_pow_left₀ (Nat.cast_nonneg p) hpr 2

/-- P0069 page 50 display 5.15 and page 32 display 4.24, in the lab's indicators: for primes
`p ≤ p'` with `Y ≤ p^2`, the printed right side `ψ(m, Y^(1/2))` of 5.15, here `upperRough`, is 1
at `m = p p'`, and so is `ψ(m, p)`, here `rough`, while the prime indicator `primeWeight m`
is 0. -/
theorem printed_515_rhs_ne_primeWeight {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hle : p ≤ p')
    {Y : ℝ} (hY : Y ≤ (p : ℝ) ^ 2) :
    upperRough (p * p') (Real.sqrt Y) = 1 ∧ rough (p * p') p = 1 ∧ primeWeight (p * p') = 0 := by
  obtain ⟨h1, h2⟩ := balanced_product_factors hp hp' hle hY
  refine ⟨?_, ?_, ?_⟩
  · unfold upperRough
    rw [if_pos]
    intro r hr
    exact h1 r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  · unfold rough
    rw [if_pos]
    exact (two_prime_factors hp hp' hle).1
  · unfold primeWeight
    rw [if_neg h2]

/-! ### Concrete instances on `(Y, 2Y]` -/

/-- P0069 page 50 display 5.15 and page 32 display 4.24, `Y = 100`, `Y^(1/2) = 10`:
`m = 121 = 11 * 11` lies in `(100, 200]`, every prime factor is at least 10, and 121 is not
prime. -/
theorem cert_Y100_m121 :
    (100 : ℕ) < 121 ∧ (121 : ℕ) ≤ 200 ∧ (∀ r : ℕ, r.Prime → r ∣ 121 → 10 ≤ r) ∧
      ¬ Nat.Prime 121 := by
  have e : (121 : ℕ) = 11 * 11 := by norm_num
  have h := two_prime_factors Nat.prime_eleven Nat.prime_eleven le_rfl
  refine ⟨by norm_num, by norm_num, fun r hr hd => ?_, ?_⟩
  · have := h.1 r hr (e ▸ hd)
    omega
  · rw [e]; exact h.2

/-- P0069 page 50 display 5.15 and page 32 display 4.24, `Y = 100`, `Y^(1/2) = 10`:
`m = 143 = 11 * 13` lies in `(100, 200]`, every prime factor is at least 10, and 143 is not
prime. -/
theorem cert_Y100_m143 :
    (100 : ℕ) < 143 ∧ (143 : ℕ) ≤ 200 ∧ (∀ r : ℕ, r.Prime → r ∣ 143 → 10 ≤ r) ∧
      ¬ Nat.Prime 143 := by
  have e : (143 : ℕ) = 11 * 13 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h := two_prime_factors Nat.prime_eleven h13 (by norm_num)
  refine ⟨by norm_num, by norm_num, fun r hr hd => ?_, ?_⟩
  · have := h.1 r hr (e ▸ hd)
    omega
  · rw [e]; exact h.2

/-- P0069 page 50 display 5.15 and page 32 display 4.24, `Y = 10000`, `Y^(1/2) = 100`:
`m = 10403 = 101 * 103` lies in `(10000, 20000]`, every prime factor is at least 100, and
10403 is not prime. -/
theorem cert_Y10000_m10403 :
    (10000 : ℕ) < 10403 ∧ (10403 : ℕ) ≤ 20000 ∧ (∀ r : ℕ, r.Prime → r ∣ 10403 → 100 ≤ r) ∧
      ¬ Nat.Prime 10403 := by
  have e : (10403 : ℕ) = 101 * 103 := by norm_num
  have h101 : Nat.Prime 101 := by norm_num
  have h103 : Nat.Prime 103 := by norm_num
  have h := two_prime_factors h101 h103 (by norm_num)
  refine ⟨by norm_num, by norm_num, fun r hr hd => ?_, ?_⟩
  · have := h.1 r hr (e ▸ hd)
    omega
  · rw [e]; exact h.2

/-- P0069 page 50 display 5.15 and page 32 display 4.24, `Y = 100`, in the lab's indicators:
at `m = 143 = 11 * 13` the printed right side `ψ(m, Y^(1/2))` is 1 and the prime indicator
is 0. -/
theorem cert_Y100_printed_rhs :
    upperRough (11 * 13) (Real.sqrt 100) = 1 ∧ primeWeight (11 * 13) = 0 := by
  have h13 : Nat.Prime 13 := by norm_num
  have h := printed_515_rhs_ne_primeWeight (Y := 100) Nat.prime_eleven h13 (by norm_num)
    (by norm_num)
  exact ⟨h.1, h.2.2⟩

/-! ### The lab's two prime sum on a product of two primes -/

/-- P0069 page 50 display 5.15, third sum, against page 32 display 4.24: two primes `q2 < q1`
whose product divides a product `p1 p2` of two primes `p2 < p1` are `p1` and `p2`. -/
theorem prime_pair_of_dvd {p1 p2 q1 q2 : ℕ} (h1 : p1.Prime) (h2 : p2.Prime) (h21 : p2 < p1)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hlt : q2 < q1) (hd : q1 * q2 ∣ p1 * p2) :
    q1 = p1 ∧ q2 = p2 := by
  have a1 : q1 ∣ p1 * p2 := (Dvd.intro _ rfl).trans hd
  have a2 : q2 ∣ p1 * p2 := (Dvd.intro_left _ rfl).trans hd
  have b1 : q1 = p1 ∨ q1 = p2 := (hq1.dvd_mul.1 a1).imp
    (Nat.prime_dvd_prime_iff_eq hq1 h1).1 (Nat.prime_dvd_prime_iff_eq hq1 h2).1
  have b2 : q2 = p1 ∨ q2 = p2 := (hq2.dvd_mul.1 a2).imp
    (Nat.prime_dvd_prime_iff_eq hq2 h1).1 (Nat.prime_dvd_prime_iff_eq hq2 h2).1
  omega

/-- P0069 page 50 display 5.15, third sum, against page 32 display 4.24: on a product
`m = p1 p2` of two primes `p2 < p1` whose exponent pair lies in the region `P`, the lab's two
prime sum `twoSum P` is 1, the single term `ψ(1, p2)`, while the prime indicator
`primeWeight m` is 0. -/
theorem twoSum_two_prime_product (P : ℝ → ℝ → Prop) (ε x : ℝ) {p1 p2 : ℕ} (h1 : p1.Prime)
    (h2 : p2.Prime) (h21 : p2 < p1) (hP : P (expo ε x p1) (expo ε x p2)) :
    twoSum P ε x (p1 * p2) = 1 ∧ primeWeight (p1 * p2) = 0 := by
  have hm : p1 * p2 ≠ 0 := (Nat.mul_pos h1.pos h2.pos).ne'
  refine ⟨?_, ?_⟩
  · unfold twoSum
    rw [Finset.sum_eq_single p1]
    · rw [Finset.sum_eq_single p2]
      · rw [if_pos ⟨h1, h2, h21, dvd_rfl, hP⟩, Nat.div_self (Nat.mul_pos h1.pos h2.pos)]
        unfold rough
        rw [if_pos]
        intro r hr hr1
        exact absurd (Nat.dvd_one.1 hr1) hr.ne_one
      · intro b _ hb
        rw [if_neg]
        rintro ⟨_, hb2, hlt, hd, _⟩
        exact hb (prime_pair_of_dvd h1 h2 h21 h1 hb2 hlt hd).2
      · intro h
        exact absurd (Nat.mem_divisors.2 ⟨Dvd.intro_left _ rfl, hm⟩) h
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      rintro ⟨hb1, hc2, hlt, hd, _⟩
      exact hb (prime_pair_of_dvd h1 h2 h21 hb1 hc2 hlt hd).1
    · intro h
      exact absurd (Nat.mem_divisors.2 ⟨Dvd.intro _ rfl, hm⟩) h
  · unfold primeWeight
    rw [if_neg (Nat.not_prime_mul h1.ne_one h2.ne_one)]

/-- P0069 page 50 display 5.15 against page 32 display 4.24: the kept family REST of
`Fable1129M1Kept.rawLower_kept_identity`, the family of `leaf_kept_two_prime_product`, has
coefficient 1 on a product `m = p1 p2` of two primes `p2 < p1` whose exponent pair lies in its
region, which has `β1 + 2 β2 > 1`, while `primeWeight m = 0`. -/
theorem kept_rest_two_prime_product (ε x : ℝ) {p1 p2 : ℕ} (h1 : p1.Prime) (h2 : p2.Prime)
    (h21 : p2 < p1)
    (hP : pairBase ε (expo ε x p1) (expo ε x p2) ∧ ¬regionD ε (expo ε x p1) (expo ε x p2) ∧
      ¬upperPairRegion ε (expo ε x p1) (expo ε x p2) ∧ ¬regionQ1 ε (expo ε x p1) (expo ε x p2) ∧
      ¬regionQ2 ε (expo ε x p1) (expo ε x p2) ∧ ¬(expo ε x p1 + 2 * expo ε x p2 ≤ 1)) :
    twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ ¬regionQ2 ε a b ∧ ¬(a+2*b ≤ 1)) ε x (p1 * p2) = 1 ∧
      primeWeight (p1 * p2) = 0 :=
  twoSum_two_prime_product _ ε x h1 h2 h21 hP

end LeanLab.BHP1997.Fable1129BalancedFamily
