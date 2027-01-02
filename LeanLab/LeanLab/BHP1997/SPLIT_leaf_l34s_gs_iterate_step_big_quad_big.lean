/-
Split of `leaf_l34s_gs_iterate_step_big_quad_big` into two smaller leaves.
One further Buchstab level unfolded inside the big quadruple-prime atom:
the variable-threshold rough indicator at p4 is written at the constant threshold
w = exp(log x ^ (9 / 10)) minus the quintuple-prime atom with one more prime p5
below p4. The leaves carry the analytic estimates; the assembly joins them by the
proved one-step identity below. No new definition and no existing statement changed.
-/
import LeanLab.BHP1997.SPLIT_leaf_l34s_gs_iterate_step_big

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory


/-- LEAF: Step one of one Buchstab level unfolded inside the big quadruple-prime atom. The
terminal atom of the unfold: the sifting indicator on the quadruple-prime sum is taken at the
fixed threshold exp(log x ^ (9 / 10)) instead of at p4, while the p4 range still carries the
big condition on the four-prime product. This is the constant-threshold regime where the
Lemma 33 treatment applies as it does to the parent atom. CONDITIONAL on Theorem 4 and
Lemma 9. HARD. -/

theorem leaf_l34s_gs_iterate_step_big_quad_big_terminal_q7m4 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
                      upperRough (m / n / p / p2 / p3 / p4 : ℕ) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: Step two of one Buchstab level unfolded inside the big quadruple-prime atom. The
quintuple-prime atom of the unfold with one more prime p5 below p4, the p4 filter still
carrying the four-prime product cutoff, the next-level big case, with the same Lemma 33
treatment available. CONDITIONAL on Theorem 4 and Lemma 9. HARD. -/

theorem leaf_l34s_gs_iterate_step_big_quad_big_quint_q7m4 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
                      ∑ p5 ∈ (m / n / p / p2 / p3 / p4).primeFactors.filter (fun p5 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p5 : ℝ) ∧ (p5 : ℝ) < (p4 : ℝ)),
                      upperRough (m / n / p / p2 / p3 / p4 / p5 : ℕ) (p5 : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

theorem l34s_gs_step_quad_inner_q7m4 (l : ℕ) (w Z : ℝ) :
    (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
          w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
          ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
            w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
            ∑ p4 ∈ (l / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
              w ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
                Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
              upperRough (l / p / p2 / p3 / p4 : ℕ) (p4 : ℝ)) =
    (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
          w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
          ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
            w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
            ∑ p4 ∈ (l / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
              w ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
                Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
              upperRough (l / p / p2 / p3 / p4 : ℕ) w) -
    (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
          w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
          ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
            w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
            ∑ p4 ∈ (l / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
              w ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
                Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
              ∑ p5 ∈ (l / p / p2 / p3 / p4).primeFactors.filter (fun p5 : ℕ =>
                w ≤ (p5 : ℝ) ∧ (p5 : ℝ) < (p4 : ℝ)),
                upperRough (l / p / p2 / p3 / p4 / p5 : ℕ) (p5 : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p2 hp2 => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p3 hp3 => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p4 hp4 => ?_)
  have hw4 : w ≤ (p4 : ℝ) := (Finset.mem_filter.mp hp4).2.1
  rw [upper_rough_buchstab_step (l / p / p2 / p3 / p4) hw4]

theorem l34s_gs_iterate_step_big_quad_identity_q7m4 (ε : ℝ) (a : ℝ → ℕ → ℝ) (x : ℝ) (m : ℕ) :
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
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
                      upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ)) =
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
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
                      upperRough (m / n / p / p2 / p3 / p4 : ℕ) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) +
      -    (∑ n ∈ m.divisors.filter (fun n : ℕ =>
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
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
                      ∑ p5 ∈ (m / n / p / p2 / p3 / p4).primeFactors.filter (fun p5 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p5 : ℝ) ∧ (p5 : ℝ) < (p4 : ℝ)),
                      upperRough (m / n / p / p2 / p3 / p4 / p5 : ℕ) (p5 : ℝ)) := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [l34s_gs_step_quad_inner_q7m4 (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ((x ^ (11 / 20 + ε)) ^ ε)]
  ring

/-- Assembly of the two leaves by the one-step Buchstab identity above. The statement is
unchanged from the target. CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem leaf_l34s_gs_iterate_step_big_quad_big_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
                      upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine l34s_add _ _ _ ⟨0, fun x _ m _ =>
      l34s_gs_iterate_step_big_quad_identity_q7m4 ε a x m⟩
    (leaf_l34s_gs_iterate_step_big_quad_big_terminal_q7m4 h4 h9 hε hε8 a ha)
    (l34s_neg _ (leaf_l34s_gs_iterate_step_big_quad_big_quint_q7m4 h4 h9 hε hε8 a ha))

end LeanLab.BHP1997.DecompC165d
