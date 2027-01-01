/-
Split of the leaf l34s_g_big_lemma33 of Prep1122Lemma34Split51 into three leaf theorems along
the divisor cut of the outer sum over n: the low sub-range n <= Y^(1/2), the middle sub-range
Y^(1/2) < n <= Y^(1/2+d) and the top sub-range Y^(1/2+d) < n <= Y^(1/2+2d), where
d = (2 * (1/16 - 1/10^5)) / 8 - eps and Y = x^(11/20+eps). Each leaf is the 5.1 estimate for the
g-big part with the divisor filter restricted to one sub-range; the assembly
l34s_g_big_lemma33_split proves the exact statement of that leaf from the three leaves and the
union step l34s_add of Prep1122Lemma34Split51, since the three sub-ranges form a disjoint
partition of the cut range for x >= 1. Conditional on Theorem 4 and Lemma 9.
No new definition, abbrev, structure, instance or notation; no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122Lemma34Split51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: step 1 of the split of the g-big estimate, the low sub-range of the divisor cut:
divisors n of m with (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ), with the inner prime factor
sum over (x ^ (11 / 20 + ε)) ^ ε ≤ p < (x ^ (11 / 20 + ε)) ^ upperC1 ε. This is the part of
g_big with the smallest n cut, where the Lemma 5 bound on the prime polynomial and the Lemma 33
case 5.13 estimate apply. The statement has the shape of 5.1 with the exceptional set E and its
size. Conditional on Theorem 4 and Lemma 9. HARD. -/
theorem l34s_g_big_lemma33_low (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ} (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1), ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖∑ m ∈ rightInterval ε x, ((∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)), a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε), upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤ C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: step 2 of the split of the g-big estimate, the middle sub-range of the divisor cut:
divisors n of m with (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) and
(n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε), with the inner
prime factor sum over (x ^ (11 / 20 + ε)) ^ ε ≤ p < (x ^ (11 / 20 + ε)) ^ upperC1 ε. This is
the middle piece of the n cut for the g-big part. The statement has the shape of 5.1 with the
exceptional set E and its size. Conditional on Theorem 4 and Lemma 9. HARD. -/
theorem l34s_g_big_lemma33_mid (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ} (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1), ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖∑ m ∈ rightInterval ε x, ((∑ n ∈ m.divisors.filter (fun n : ℕ => (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)), a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε), upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤ C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: step 3 of the split of the g-big estimate, the top sub-range of the divisor cut:
divisors n of m with (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) <
(n : ℝ) and (n : ℝ) ≤
(x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε), with the inner prime
factor sum over (x ^ (11 / 20 + ε)) ^ ε ≤ p < (x ^ (11 / 20 + ε)) ^ upperC1 ε. This is the top
piece of the n cut for the g-big part. The statement has the shape of 5.1 with the exceptional
set E and its size. Conditional on Theorem 4 and Lemma 9. HARD. -/
theorem l34s_g_big_lemma33_high (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ} (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1), ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖∑ m ∈ rightInterval ε x, ((∑ n ∈ m.divisors.filter (fun n : ℕ => (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)), a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε), upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤ C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by
  sorry

/-- Page 43, 5.1 with the exceptional set E and its size: the g-big input of Lemma 34, exactly
the statement of that leaf. Proved from the three LEAFs above and `l34s_add` of
Prep1122Lemma34Split51: the g-big coefficient splits as low + mid + high over the ternary
divisor cut, and `l34s_add` passes 5.1 through each binary step. Conditional on Theorem 4 and
Lemma 9. -/
theorem l34s_g_big_lemma33_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ} (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1), ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖∑ m ∈ rightInterval ε x, ((∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)), a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε), upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤ C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A') := by
  have hbound : (1 / 10 ^ 8 : ℝ) ≤ (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 := by norm_num
  have h12 := l34s_add (ε := ε)
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
        a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
          upperRough (m / n / p : ℕ) (p : ℝ))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
        a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
          upperRough (m / n / p : ℕ) (p : ℝ))
    (fun x m => (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
        a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
          upperRough (m / n / p : ℕ) (p : ℝ)) +
      ∑ n ∈ m.divisors.filter (fun n : ℕ =>
      (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
      a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
        upperRough (m / n / p : ℕ) (p : ℝ))
    ⟨1, fun x _ m _ => rfl⟩
    (l34s_g_big_lemma33_low h4 h9 hε hε8 a ha)
    (l34s_g_big_lemma33_mid h4 h9 hε hε8 a ha)
  refine l34s_add (ε := ε) _ (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
          upperRough (m / n / p : ℕ) (p : ℝ)) _
    ⟨1, fun x hx m _ => ?_⟩ h12 (l34s_g_big_lemma33_high h4 h9 hε hε8 a ha)
  show (∑ n ∈ m.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
        upperRough (m / n / p : ℕ) (p : ℝ)) =
    ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
        a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
          upperRough (m / n / p : ℕ) (p : ℝ)) +
      (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)),
        a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
          upperRough (m / n / p : ℕ) (p : ℝ))) +
      (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
          upperRough (m / n / p : ℕ) (p : ℝ))
  have hY : 1 ≤ (x ^ (11 / 20 + ε)) := Real.one_le_rpow hx (by linarith)
  have hlo : (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by nlinarith [hbound, hε, hε8])
  have hmd : (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by nlinarith [hbound, hε, hε8])
  have hset1 : m.divisors.filter (fun n : ℕ => (n : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) =
      m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)) ∪
        m.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
            (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hnS, hn⟩
      by_cases h : (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)
      · exact Or.inl ⟨hnS, h⟩
      · exact Or.inr ⟨hnS, lt_of_not_ge h, hn⟩
    · rintro (⟨hnS, h⟩ | ⟨hnS, h1, h2⟩)
      · exact ⟨hnS, h.trans hlo⟩
      · exact ⟨hnS, h2⟩
  have hset2 : m.divisors.filter (fun n : ℕ => (n : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) =
      m.divisors.filter (fun n : ℕ => (n : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) ∪
        m.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
            (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hnS, hn⟩
      by_cases h : (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)
      · exact Or.inl ⟨hnS, h⟩
      · exact Or.inr ⟨hnS, lt_of_not_ge h, hn⟩
    · rintro (⟨hnS, h⟩ | ⟨hnS, h1, h2⟩)
      · exact ⟨hnS, h.trans hmd⟩
      · exact ⟨hnS, h2⟩
  have hd1 : Disjoint
      (m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)))
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact absurd hn2.2.1 (not_lt.mpr hn1.2)
  have hd2 : Disjoint
      (m.divisors.filter (fun n : ℕ => (n : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)))
      (m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact absurd hn2.2.1 (not_lt.mpr hn1.2)
  rw [hset2, Finset.sum_union hd2, hset1, Finset.sum_union hd1]

end LeanLab.BHP1997.DecompC165d
