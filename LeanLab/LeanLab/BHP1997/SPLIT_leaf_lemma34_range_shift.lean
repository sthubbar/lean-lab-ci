/-
Split of the leaf `leaf_lemma34_range_shift` of
`LeanLab.BHP1997.Fable1129M1Lemma34Three` into two well-spaced tail leaves, with a
sorry-free assembly. The sealed statement is unchanged; the sealed declaration is neither
imported nor used.

The target asks for display 5.2 (the full two-tail integral bound, `Full52Paper`) for the
range-shift family `c` of `leaf_lemma34_range_shift`, where `n` runs over the window
`Y^(1/2 + theta2/4 - 2 eps) < n <= Z^(1/2 + theta2/4 - 2 eps)` with `Z = 4Y`.

The split uses the PROVED reduction `DecompC165d.upD52_gbig_of_wellspaced`, which turns the
integral bound into a well-spaced block estimate on the two tails. It then separates the two
disjuncts of the tail range condition:

* Leaf 1 is the positive tail, `exp((log x)^(1/3)) <= u <= v <= x^(11/20+eps)`.
* Leaf 2 is the negative tail, `-x^(11/20+eps) <= u <= v <= -exp((log x)^(1/3))`.

The assembly takes the maximum of the two leaf constants and one and applies the reduction.
No step uses the sealed leaf.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Lemma34Three

namespace LeanLab.BHP1997.Fable1129M1Lemma34Three
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Kept Fable1129M1Lemma34
open scoped BigOperators
open MeasureTheory

/-- LEAF: 1 of 2, the positive tail of the well-spaced block estimate for the range-shift
family. With the same coefficient family, divisor bound and coefficient identity as the
target, this is the case where the short interval `[u, v]` lies in the positive tail
`exp((log x)^(1/3)) <= u <= v <= x^(11/20+eps)`. It isolates the squared Dirichlet polynomial
bound over every unit-spaced finite set in one such interval, which is the analytic input
`upD52_gbig_of_wellspaced` consumes. Non-vacuous: at `a = 0` the identity gives `c = 0`, and
both sides vanish; the empty set `S` makes the sum zero; at `x = 1` the window collapses to
the empty set of divisors. -/
theorem leaf_range_shift_wellspaced_positive_m4v9 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      (Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: 2 of 2, the negative tail of the well-spaced block estimate for the range-shift
family. With the same coefficient family, divisor bound and coefficient identity as the
target, this is the case where the short interval `[u, v]` lies in the negative tail
`-x^(11/20+eps) <= u <= v <= -exp((log x)^(1/3))`. It isolates the squared Dirichlet
polynomial bound over every unit-spaced finite set in one such interval. Non-vacuous: at
`a = 0` the identity gives `c = 0`, and both sides vanish; the empty set `S` makes the sum
zero; at `x = 1` the window collapses to the empty set of divisors. -/
theorem leaf_range_shift_wellspaced_negative_m4v9 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The range-shift split statement, assembled from the two tail leaves with no sorry.
`upD52_gbig_of_wellspaced` reduces `Full52Paper` to the well-spaced block estimate; the
positive and negative leaves supply the two disjuncts of the tail condition, and the
constant is the maximum of the two leaf constants and one. -/
theorem leaf_lemma34_range_shift_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    Full52Paper ε c := by
  refine upD52_gbig_of_wellspaced c ?_
  intro A hA
  obtain ⟨Cpos, hpos⟩ :=
    leaf_range_shift_wellspaced_positive_m4v9 h4 h9 hε hε8 a ha c hc A hA
  obtain ⟨Cneg, hneg⟩ :=
    leaf_range_shift_wellspaced_negative_m4v9 h4 h9 hε hε8 a ha c hc A hA
  refine ⟨max (max Cpos Cneg) 1, ?_⟩
  intro x hx q hq1 hq2 u v huv hlen hcond S hS1 hS2
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hxCpos : Cpos ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxCneg : Cneg ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
  have hL0 : 0 ≤ Real.log x ^ (-A) :=
    Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hCp : Cpos ≤ max (max Cpos Cneg) 1 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hCn : Cneg ≤ max (max Cpos Cneg) 1 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  rcases hcond with hp | hn
  · refine (hpos x hxCpos q hq1 hq2 u v huv hlen hp S hS1 hS2).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCp hY0) hL0
  · refine (hneg x hxCneg q hq1 hq2 u v huv hlen hn S hS1 hS2).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCn hY0) hL0

end LeanLab.BHP1997.Fable1129M1Lemma34Three
