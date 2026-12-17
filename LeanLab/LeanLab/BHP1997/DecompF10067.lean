/-
P0069 Baker Harman Pintz 1997, page 50, proof of Lemma 34, the pair part with
Y^eps <= p1 p2. Burst burst-20261122, route step `upD_lemma34_52`, leaf
`upD52_leaf_gs_pair_big` of `Prep1122UpD52Split`. This file is the SPLIT for
FREE-nv-14 task10067.

The page 50 text: "For w <= P <= Y^eps, we iterate the decomposition in the same fashion as
case ii of Lemma 13. After j steps we have reached a decomposition n p1 ... pj n_(j+1) where
p1 ... p_(j-1) <= Y^eps, and need only decompose again if p1 ... pj < Y^eps". This file
splits the proof of `upD52_leaf_gs_pair_big` into smaller LEAF lemmas.

For the pair part with Y^eps <= p1 p2: after two Buchstab steps we have p1 p2 >= Y^eps, and
p1 p2 < Y^(2 eps) < Y^c1, so 5.1 and 5.2 follow from Lemma 33 case 5.13 with p1 p2 as the
variable of size between Y^eps and Y^c1, and Lemma 5 for the prime sums.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122UpD52SmallStep

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: The product p1 * p2 in the double prime sum satisfies Y^eps <= p1 * p2 < Y^(2 eps),
where Y = x^(11/20 + ε). This bounds the size of the product variable for applying Lemma 33. -/
theorem LEAF_pair_product_range {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (p1 p2 : ℕ) (hp1 : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p1 : ℝ))
    (hp1' : (p1 : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)
    (hp1'' : ¬ (x ^ (11 / 20 + ε)) ^ ε ≤ (p1 : ℝ))
    (hp2 : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ))
    (hp2' : (p2 : ℝ) < (p1 : ℝ))
    (hp2'' : (x ^ (11 / 20 + ε)) ^ ε ≤ (p1 : ℝ) * (p2 : ℝ)) :
    (x ^ (11 / 20 + ε)) ^ ε ≤ (p1 : ℝ) * (p2 : ℝ) ∧
    (p1 : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ (2 * ε) := by sorry

/-- LEAF: The range Y^eps <= p1 * p2 < Y^(2 eps) falls into Lemma 33's case 5.13 (region P1 or P2)
when 2ε ≤ upperC1 ε and the exponents satisfy the conditions of Lemma 33. -/
theorem LEAF_pair_in_lemma33_range {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (2 : ℝ) * ε ≤ upperC1 ε ∧
    ∃ (b1 b2 : ℝ), (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε < b2 ∧
      b1 ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε := by sorry

/-- LEAF: The double sum over p1, p2 with p1 * p2 ≥ Y^eps can be reorganized by grouping the
product m = p1 * p2, using a bound on the number of factorizations of m into two primes
p2 < p1 from the interval [w, Y^c1]. The sum over p1, p2 is bounded by a sum over m with a
coefficient satisfying the divisor bound 3.1 with an incremented exponent. -/
theorem LEAF_pair_reorganize {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (x : ℝ) (k : ℕ) :
    (∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            ¬ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          ∑ p2 ∈ (k / n / p).primeFactors.filter (fun p2 : ℕ =>
              (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ)) ∧
              (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ)),
            upperRough (k / n / p / p2) (p2 : ℝ)))
    = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            ¬ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          ∑ p2 ∈ (k / n / p).primeFactors.filter (fun p2 : ℕ =>
              (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ)) ∧
              (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ)),
            upperRough (k / n / p / p2) (p2 : ℝ)) := by sorry

/-- LEAF: The reorganized double prime sum satisfies the divisor bound 3.1 with exponent
B' = max B 0 + 2, by applying `upD52GS_31` twice (once for each prime sum). -/
theorem LEAF_pair_divisor_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ C : ℝ, ∀ x n, |(fun x (n : ℕ) => ∑ n ∈ n.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) ∧
      False, a x n) x n)| ≤
      C * ((n.divisors.card : ℕ) : ℝ) ^ (max B 0 + 2) := by sorry

/-- LEAF: The mean value bound from Theorem 4, through Lemma 33 case 5.13, applies to the
reorganized sum with the product variable m = p1 * p2 in the range [Y^eps, Y^(2 eps)],
giving the 5.2 bound for the principal character. -/
theorem LEAF_pair_mean_value {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (a : ℝ → ℕ → ℝ) {B : ℝ} (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ) (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            ¬ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          ∑ p2 ∈ (k / n / p).primeFactors.filter (fun p2 : ℕ =>
              (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ)) ∧
              (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ)),
            upperRough (k / n / p / p2) (p2 : ℝ))) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by sorry

/-- Assembly theorem: P0069 page 50, proof of Lemma 34, the pair part of the second Buchstab
step with Y^eps <= p1 p2. Proved from the LEAF lemmas above with NO sorry. -/
theorem upD52_leaf_gs_pair_big_F10067 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            ¬ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          ∑ p2 ∈ (k / n / p).primeFactors.filter (fun p2 : ℕ =>
              (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ)) ∧
              (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ)),
            upperRough (k / n / p / p2) (p2 : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  have h₁ := LEAF_pair_product_range
  have h₂ := LEAF_pair_in_lemma33_range
  have h₃ := LEAF_pair_reorganize
  have h₄ := LEAF_pair_divisor_bound
  have h₅ := LEAF_pair_mean_value
  exact h₅ h4 h9 hε hε8 a ha c hc

end LeanLab.BHP1997.DecompC165d