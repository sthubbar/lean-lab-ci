/-
Decomposition of the Lemma 34 sieve-base shift.

The assembly first rewrites the difference of the two rough-number coefficients by
Buchstab's identity. It then applies the existing reduction from a well-spaced block
estimate to the two tail integrals. The block estimate uses the positive-height leaf
and the reflection argument.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Lemma34
import LeanLab.BHP1997.SPLIT_leaf_lemma34_base_shift_wellspaced_F9661

namespace LeanLab.BHP1997.Fable1129M1Lemma34
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- LEAF: Pages 49 and 50, the Buchstab identity for the extra sieve block. For nonnegative
`x`, the difference between sifting at `Y^c1` and at `Z^c1` is the sum over prime divisors
`p` in the intermediate block, with the remaining cofactor sifted at `p`. -/
theorem leaf_lemma34_base_shift_buchstab_F9661 {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * (upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) -
          upperRough (k / n) (scaleZ ε x ^ upperC1 ε))) :
    ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, c x k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ upperC1 ε),
          upperRough (k / n / p) (p : ℝ) := by
  intro x hx k
  rw [hc]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx _
  have hc1 : 0 ≤ upperC1 ε := by
    unfold upperC1
    norm_num
    linarith
  rw [upper_rough_buchstab_step (k / n) (show
    (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ scaleZ ε x ^ upperC1 ε by
      unfold scaleZ shortY
      exact Real.rpow_le_rpow hY (by linarith) hc1)]
  ring

/-- LEAF: Pages 48 to 50, Lemma 33 applied to the extra prime block. On every unit-spaced
set in one short interval of either tail, the squared Dirichlet polynomial with the expanded
Buchstab coefficient has the required logarithmic saving. This isolates the discrete analytic
estimate before the kernel sum passes to the two tail integrals.
CONDITIONAL on the positive-height block estimate and the cited hypotheses. -/
theorem leaf_lemma34_base_shift_wellspaced_F9661 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, c x k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ upperC1 ε),
          upperRough (k / n / p) (p : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact leaf_lemma34_base_shift_wellspaced_F9661_split h4 h9 hε hε8 a ha c hc

/-- The Lemma 34 base shift assembled from the Buchstab identity and the well-spaced block
estimate. CONDITIONAL on the two leaves above and on the hypotheses Theorem 4 and Lemma 9. -/
theorem leaf_lemma34_base_shift_F9661 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * (upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) -
          upperRough (k / n) (scaleZ ε x ^ upperC1 ε))) :
    Full52Paper ε c := by
  refine upD52_gbig_of_wellspaced c
    (leaf_lemma34_base_shift_wellspaced_F9661 h4 h9 hε hε8 a ha c ?_)
  intro x hx k
  exact leaf_lemma34_base_shift_buchstab_F9661 hε hε8 a c hc x hx k

end LeanLab.BHP1997.Fable1129M1Lemma34
