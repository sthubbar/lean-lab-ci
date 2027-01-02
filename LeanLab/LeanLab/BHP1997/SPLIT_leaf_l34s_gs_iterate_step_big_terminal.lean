/-
Split of the terminal big triple-prime step bound into two leaves over the two halves of the
divisor range, below and above the square-root threshold of the long variable. No new definition
and no existing statement changed.
-/
import LeanLab.BHP1997.SPLIT_leaf_l34s_gs_iterate_step_big

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Lower half of the divisor range in the terminal big triple-prime step. The
exceptional set has the required cardinality bound and the weighted character integral sum,
with the divisor n of m restricted to the range below the square-root threshold of the long
variable. This is the first half of the range split, strictly narrower than the full divisor
filter. -/
theorem leaf_l34s_gs_terminal_n_low_z8m3 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                        (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
                      upperRough (m / n / p / p2 / p3 : ℕ) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: Upper half of the divisor range in the terminal big triple-prime step. The
exceptional set has the required cardinality bound and the weighted character integral sum,
with the divisor n of m restricted to the range above the square-root threshold and below the
full upper endpoint. This is the second half of the range split, strictly narrower than the
full divisor filter. -/
theorem leaf_l34s_gs_terminal_n_high_z8m3 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                    (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
                  (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                        (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
                      upperRough (m / n / p / p2 / p3 : ℕ) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- Assembly of the two divisor-range leaves by the additive combination principle l34s_add.
The union of the two exceptional sets keeps the cardinality bound and the integral sum over
the union complement is bounded by the two pieces. The statement is unchanged from the
target. -/
theorem leaf_l34s_gs_iterate_step_big_terminal_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                      upperRough (m / n / p / p2 / p3 : ℕ) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  let term : ℝ → ℕ → ℕ → ℝ := fun x m n =>
    a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
      ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
          (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
          Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
          upperRough (m / n / p / p2 / p3 : ℕ) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
  let u : ℝ → ℕ → ℝ := fun x m =>
    ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ)), term x m n
  let v : ℝ → ℕ → ℝ := fun x m =>
    ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) < (n : ℝ) ∧
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)), term x m n
  let w : ℝ → ℕ → ℝ := fun x m =>
    ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
          (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)), term x m n
  have hw : ∃ C0 : ℝ, ∀ x : ℝ, C0 ≤ x → ∀ m ∈ rightInterval ε x, w x m = u x m + v x m := by
    refine ⟨1, ?_⟩
    intro x hx m hm
    have hx1 : 1 ≤ x := hx
    have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
    have hc : (1 / 2 : ℝ) ≤
        1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
      have h2e : 2 * ε ≤ 2 / 10 ^ 8 := by linarith
      have hconst : (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 = 31245 / 1000000 := by norm_num
      linarith
    have hle : (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hY1 hc
    let Y := x ^ (11 / 20 + ε)
    let c := 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε
    have hle' : Y ^ (1 / 2 : ℝ) ≤ Y ^ c := hle
    have hfilt : m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ c) =
        m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ (1 / 2 : ℝ)) ∪
        m.divisors.filter (fun n : ℕ => Y ^ (1 / 2 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ Y ^ c) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hmem, hnc⟩
        by_cases hlow : (n : ℝ) ≤ Y ^ (1 / 2 : ℝ)
        · left
          exact ⟨hmem, hlow⟩
        · right
          exact ⟨hmem, lt_of_not_ge hlow, hnc⟩
      · rintro (⟨hmem, hlow⟩ | ⟨hmem, hlow, hnc⟩)
        · exact ⟨hmem, le_trans hlow hle'⟩
        · exact ⟨hmem, hnc⟩
    have hdisj : Disjoint (m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ (1 / 2 : ℝ)))
        (m.divisors.filter (fun n : ℕ => Y ^ (1 / 2 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ Y ^ c)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact (not_lt_of_ge h1.2) h2.2.1
    have hsum : ∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ c), term x m n =
        ∑ n ∈ m.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ (1 / 2 : ℝ)), term x m n +
        ∑ n ∈ m.divisors.filter (fun n : ℕ => Y ^ (1 / 2 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ Y ^ c),
          term x m n := by
      conv_lhs => rw [hfilt]
      exact Finset.sum_union hdisj
    simpa [w, u, v, Y, c] using hsum
  exact l34s_add (ε := ε) u v w hw
    (leaf_l34s_gs_terminal_n_low_z8m3 h4 h9 hε hε8 a ha)
    (leaf_l34s_gs_terminal_n_high_z8m3 h4 h9 hε hε8 a ha)


end LeanLab.BHP1997.DecompC165d
