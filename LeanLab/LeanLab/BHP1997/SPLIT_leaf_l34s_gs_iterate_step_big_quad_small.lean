/-
Split of `leaf_l34s_gs_iterate_step_big_quad_small` into smaller leaves.
The quadruple-prime atom below the cutoff has an empty p4 range: for x >= 1 the sifting
threshold is at least one, the p3 range requires the triple product to be at least Z, and
the p4 range requires the four-prime product to be below Z. The leaves record the empty p4
sum, the vanishing of the inner sum, and the cardinality bound for the empty exceptional set.
The assembly proves the unchanged statement from these leaves. No new definition and no
existing statement changed.
-/
import LeanLab.BHP1997.SPLIT_leaf_l34s_gs_iterate_step_big

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step one of the vanishing proof for the quadruple-prime atom below the cutoff.
The p4 range filter is empty: for x >= 1 the threshold exp(log x ^ (9 / 10)) is at least 1,
while the p3 filter demands Z <= p * p2 * p3 and the p4 filter demands
p * p2 * p3 * p4 < Z with p4 >= 1. -/
theorem leaf_l34s_gs_iterate_step_big_quad_small_p4_sum_eq_zero_q9w4
    (ε x : ℝ) (hx : 1 ≤ x) (m n p p2 p3 : ℕ)
    (hZ : (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)) :
    (∑ p4 ∈ (m / n / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
          (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
      upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ)) = 0 := by
  sorry

/-- LEAF: Step two, the full inner divisor and prime sum of the quadruple-prime atom below the
cutoff vanishes pointwise for x >= 1, because every p3 term in the filter has Z <= p*p2*p3 and
the p4 sum over it is empty. -/
theorem leaf_l34s_gs_iterate_step_big_quad_small_inner_eq_zero_q9w4
    (ε : ℝ) (a : ℝ → ℕ → ℝ) (x : ℝ) (hx : 1 ≤ x) (m : ℕ) :
    (∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
          Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
            (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
          ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
          Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
          ∑ p4 ∈ (m / n / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
          Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
            (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
          upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ) : ℝ) = 0 := by
  sorry

/-- LEAF: Step three, the cardinality bound for the empty exceptional set, reduced to
nonnegativity of the q and logarithm factors for x >= 1. -/
theorem leaf_l34s_gs_iterate_step_big_quad_small_empty_card_q9w4
    (x : ℝ) (hx : 1 ≤ x) (q : ℕ) (hq : 1 ≤ q) (A : ℝ) :
    ((∅ : Finset (DirichletCharacter ℂ q)).card : ℝ) ≤
      1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  sorry

theorem leaf_l34s_gs_iterate_step_big_quad_small_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                        (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
                      ∑ p4 ∈ (m / n / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
                        (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine ⟨fun _ _ _ => ∅, fun A hA A' hA' => ⟨1, fun x hx q hq1 hq2 => ?_⟩⟩
  constructor
  · simpa using leaf_l34s_gs_iterate_step_big_quad_small_empty_card_q9w4 x hx q hq1 A
  · have hterm : ∀ m ∈ rightInterval ε x,
        ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
            (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
          a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
              Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
            ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
              Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
              ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
              Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
                (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
              ∑ p4 ∈ (m / n / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
              Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
                (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
              upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ) : ℝ) : ℂ) = 0 := by
      intro m hm
      exact_mod_cast leaf_l34s_gs_iterate_step_big_quad_small_inner_eq_zero_q9w4 ε a x hx m
    have hsumχ : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
        (∅ : Finset (DirichletCharacter ℂ q))).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                  (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                  ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                      (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
                    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
                    ∑ p4 ∈ (m / n / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
                    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
                      (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) = 0 := by
      refine Finset.sum_eq_zero (fun χ hχ => ?_)
      have hzero : (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                  (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                  ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                      (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
                    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
                    ∑ p4 ∈ (m / n / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
                    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
                      (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) = 0 := by
        have hinner : ∀ t : ℝ, (∑ m ∈ rightInterval ε x,
            ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
              a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                  Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                  Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                    (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                  ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
                  Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
                    (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
                  ∑ p4 ∈ (m / n / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
                  Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
                    (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                  upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ) : ℝ) : ℂ) *
              χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) = 0 := by
          intro t
          refine Finset.sum_eq_zero (fun m hm => ?_)
          rw [hterm m hm]
          simp
        simp_rw [hinner]
        simp
      exact hzero
    rw [hsumχ]
    have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    simpa using mul_nonneg (div_nonneg hY.le (sq_nonneg
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)))) (Real.rpow_nonneg hlog (-A'))


end LeanLab.BHP1997.DecompC165d
