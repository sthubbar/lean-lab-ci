/-
Decomposition (SPLIT) of `s208_leaf_block_lemma32` in `LeanLab.BHP1997.S208UpD52BlockSplit`
(FREE-nv-5 task8485): the one interval well spaced mean square bound for the block coefficient
h_m of P0069 Lemma 32 with j = 8, displays 5.10 to 5.12, case 5.13 of Lemma 33, applied on
page 49. The target's height-range hypothesis is a disjunction of a positive and a negative
range, `exp(L^(1/3)) <= u, v <= Y` or `-Y <= u, v <= -exp(L^(1/3))`; the cut is made exactly
there. Each leaf keeps every hypothesis of the target and replaces the disjunction by one of
its two branches, so each leaf is strictly easier than the target and does not assume it.
Non-vacuity: for large x, q = 1, u = exp(L^(1/3)), v = min Y (u + Y/(q sieveQ)) lies in the
positive branch, and its negation lies in the negative branch; S = {u} is well spaced.

The assembly `s208_leaf_block_lemma32_F8485` has the exact statement of the target and is
proved from the two leaves with no sorry: the constant is `|C1| + |C2| + 2`, which dominates
both leaf constants, and the case split on the range disjunction sends every admissible
interval to its branch; one monotonicity step in the constant moves the leaf bound up to the
common constant, using `0 <= x^(11/20+ε)` and `0 <= (log x)^(-A)` for `x >= 1`.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S208UpD52BlockSplit

namespace LeanLab.BHP1997.DecompF8485
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators

/-- LEAF 1 of 2. Step: the positive height branch of the range disjunction,
`Real.exp (Real.log x ^ (1/3)) <= u` and `v <= x^(11/20+ε)`, the interval inside
`T0 <= t <= Y`. This is the target restricted to its positive branch: every hypothesis of the
target is kept unchanged and the range disjunction is replaced by its positive disjunct, so
this leaf says strictly less than the target and cannot assume it. Not vacuous: for large x,
q = 1 and u = exp(L^(1/3)), v = u + Y/(q sieveQ) clipped below Y satisfy every hypothesis,
and S = {u} is 1-well-spaced. -/
theorem s208_leaf_block_lemma32_F8485_pos (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ))
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      (Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)  := by
  sorry


/-- LEAF 2 of 2. Step: the negative height branch of the range disjunction,
`-x^(11/20+ε) <= u` and `v <= -Real.exp (Real.log x ^ (1/3))`, the interval inside
`-Y <= t <= -T0`. This is the target restricted to its negative branch: every hypothesis of the
target is kept unchanged and the range disjunction is replaced by its negative disjunct, so
this leaf says strictly less than the target and cannot assume it. Not vacuous: for large x,
q = 1 and v = -exp(L^(1/3)), u = v - Y/(q sieveQ) clipped above -Y satisfy every hypothesis,
and S = {v} is 1-well-spaced. -/
theorem s208_leaf_block_lemma32_F8485_neg (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ))
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)  := by
  sorry


/-- Assembly: the exact statement of `s208_leaf_block_lemma32`, proved from the two branch
leaves `s208_leaf_block_lemma32_F8485_pos` and `s208_leaf_block_lemma32_F8485_neg` with no
sorry. The constant is `|C₁| + |C₂| + 2`; the case split on the range disjunction sends every
admissible interval to its branch, and one monotonicity step in the constant closes the goal. -/
theorem s208_leaf_block_lemma32_F8485 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ))
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ P : ℕ,
      (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
      (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)  := by
  intro A hA
  obtain ⟨C₁, hC₁⟩ :=
    s208_leaf_block_lemma32_F8485_pos h4 h9 hε hε8 a ha c hc H5 A hA
  obtain ⟨C₂, hC₂⟩ :=
    s208_leaf_block_lemma32_F8485_neg h4 h9 hε hε8 a ha c hc H5 A hA
  refine ⟨|C₁| + |C₂| + 2, ?_⟩
  intro x hx P hP hPc q hq1 hqQ u v huv hlen hrange S hS hsp
  have hC₁x : C₁ ≤ x := by linarith [le_abs_self C₁, abs_nonneg C₂]
  have hC₂x : C₂ ≤ x := by linarith [le_abs_self C₂, abs_nonneg C₁]
  have hx1 : (1 : ℝ) ≤ x := by linarith [abs_nonneg C₁, abs_nonneg C₂]
  have hx0 : (0 : ℝ) < x := by linarith
  have hY : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0.le _
  have hL : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hmono : ∀ C C' : ℝ, C ≤ C' →
      C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        C' * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    fun C C' h => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hY) hL
  have hC₁m : C₁ ≤ |C₁| + |C₂| + 2 := by linarith [le_abs_self C₁, abs_nonneg C₂]
  have hC₂m : C₂ ≤ |C₁| + |C₂| + 2 := by linarith [le_abs_self C₂, abs_nonneg C₁]
  rcases hrange with h | h
  · exact le_trans (hC₁ x hC₁x P hP hPc q hq1 hqQ u v huv hlen h S hS hsp) (hmono C₁ _ hC₁m)
  · exact le_trans (hC₂ x hC₂x P hP hPc q hq1 hqQ u v huv hlen h S hS hsp) (hmono C₂ _ hC₂m)

end LeanLab.BHP1997.DecompF8485
