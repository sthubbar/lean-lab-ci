import LeanLab.Halupczok2012.Statements

/-!
Halupczok journal Theorem 1.1 on page 332 with the printed singular series on page 342.
Source https://doi.org/10.5802/jtnb.839.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Task804Theorem1

open Finset
open scoped Classical

/-- Page 332, the weighted sum for two independently restricted prime variables. -/
noncomputable def ternSumTwoAP (n : ℕ) (X1 X2 Y : ℝ) (q1 q2 : ℕ) (a1 a2 : ℤ) : ℝ :=
  ∑ r ∈ ((range (n + 1)) ×ˢ (range (n + 1))).filter (fun r =>
      r.1.Prime ∧ r.2.Prime ∧ r.1 + r.2 ≤ n ∧ (n - r.1 - r.2).Prime ∧
      X1 < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ X1 + Y ∧ X2 < (r.2 : ℝ) ∧ (r.2 : ℝ) ≤ X2 + Y ∧
      (r.1 : ℤ) ≡ a1 [ZMOD q1] ∧ (r.2 : ℤ) ≡ a2 [ZMOD q2]),
    Real.log r.1 * Real.log r.2 * Real.log ((n - r.1 - r.2 : ℕ) : ℝ)

/-- Page 342, the printed Euler product with cases A, B, C, D and F. -/
noncomputable def twoAPSeriesPrinted (n q1 q2 : ℕ) (a1 a2 : ℤ) : ℝ :=
  if 1 < Nat.gcd (Nat.gcd q1 q2) ((n : ℤ) - (a1 + a2)).natAbs then 0 else
    (1 / (2 * (q1.totient : ℝ) * q2.totient)) * ∏' p : Nat.Primes,
      if (p : ℕ) ∣ q1 then
        if (p : ℕ) ∣ q2 then
          (p : ℝ) / ((p : ℝ) - 1)
        else if ((p : ℕ) : ℤ) ∣ (n - a1) then
          (p : ℝ) / ((p : ℝ) - 1)
        else 1 - 1 / ((p : ℝ) - 1) ^ 2
      else if (p : ℕ) ∣ q2 then
        if ((p : ℕ) : ℤ) ∣ (n - a2) then
          (p : ℝ) / ((p : ℝ) - 1)
        else 1 - 1 / ((p : ℝ) - 1) ^ 2
      else if (p : ℕ) ∣ n then
        1 - 1 / ((p : ℝ) - 1) ^ 2
      else 1 + 1 / ((p : ℝ) - 1) ^ 3

/-- Page 332 Theorem 1.1 with the printed main term on page 342.
The large parameter constants are explicit. This declaration states the paper result. -/
def Theorem1Printed : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
    ∀ ε1 ε2 : ℝ, 0 < ε1 → 0 < ε2 →
    ∃ Y0 : ℝ, 3 ≤ Y0 ∧
    ∀ cN c1 c2 cQ1 cQ2 : ℝ, 0 < cN → 0 < c1 → 0 < c2 → 0 < cQ1 → 0 < cQ2 →
    ∀ a1 a2 : ℤ, ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (X1 X2 Y Q1 Q2 : ℝ),
      Y0 ≤ Y → X1 + X2 + 2 * Y ≤ n → Odd n → (n : ℝ) ≤ cN * X1 * Y →
      Y ≤ X2 → c1 * ((n : ℝ) - X1) ^ (2 / 3 + ε1) ≤ Y →
      Y ≤ X1 → c2 * X1 ^ (3 / 5 + ε2) ≤ Y →
      1 ≤ Q1 → Q1 ≤ cQ1 * Y * X1 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      1 ≤ Q2 → Q2 ≤ cQ2 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      (a1 : ℝ) ≤ (n : ℝ) - X1 - Y →
      ∑ q1 ∈ Icc 1 ⌊Q1⌋₊, ∑ q2 ∈ Icc 1 ⌊Q2⌋₊,
        |ternSumTwoAP n X1 X2 Y q1 q2 a1 a2 - twoAPSeriesPrinted n q1 q2 a1 a2 * Y ^ 2| ≤
        C * Y ^ 2 * Real.log Y ^ (-A)

/-- Page 332 with both moduli equal to 1. Both congruences then hold for every
prime. The weighted sum is the same as in the one progression formula. -/
theorem ternSumTwoAP_one_one (n : ℕ) (X1 X2 Y : ℝ) (a1 a2 : ℤ) :
    ternSumTwoAP n X1 X2 Y 1 1 a1 a2 = ternSum n X1 Y X2 Y 1 a1 := by
  simp [ternSumTwoAP, ternSum, Int.ModEq]

/-- Page 342 with both moduli equal to 1. The printed prefactor leaves half
the singular series of the one progression theorem with trivial modulus. -/
theorem twoAPSeriesPrinted_one_one (n : ℕ) (a1 a2 : ℤ) :
    twoAPSeriesPrinted n 1 1 a1 a2 = T n 1 a1 / 2 := by
  have hp (p : Nat.Primes) : ¬ (p : ℕ) ∣ 1 := fun hd => p.2.ne_one (Nat.dvd_one.mp hd)
  simp [twoAPSeriesPrinted, T, hp, ite_not, div_eq_mul_inv, mul_comm]
  apply tprod_congr
  intro p
  by_cases h : (p : ℕ) ∣ n <;> simp [h]

end LeanLab.Halupczok2012.Task804Theorem1
