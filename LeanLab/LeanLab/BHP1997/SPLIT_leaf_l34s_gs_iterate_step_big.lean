/-
Split of `leaf_l34s_gs_iterate_step_big` into three smaller leaves.
One step of Buchstab unfolding applied to the sifting indicator in the big triple-prime atom:
it equals the constant-threshold atom minus the quadruple-prime atoms split at the cutoff for
the four-prime product. The leaves carry the analytic estimates; the assembly joins them by the
proved one-step identity below. No new definition and no existing statement changed.
-/
import LeanLab.BHP1997.Lemma34Glue51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step one of one Buchstab level unfolded inside the big triple-prime atom. The
terminal atom of the unfold: the sifting indicator on the triple-prime sum is taken at the
fixed threshold exp(log x ^ (9 / 10)) instead of at p3, with the p3 range still bounded below by
the big condition on the triple product. This is the regime in which the product has already
left the small range, so the Lemma 33 treatment applies as it does to the parent atom.
CONDITIONAL on Theorem 4 and Lemma 9. HARD. -/
theorem leaf_l34s_gs_iterate_step_big_terminal (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  sorry

/-- LEAF: Step two of one Buchstab level unfolded inside the big triple-prime atom. The
quadruple-prime atom of the unfold with one more prime p4 below p3, the four-prime product
still above the cutoff, the next-level big case, with the same Lemma 33 treatment available.
CONDITIONAL on Theorem 4 and Lemma 9. HARD. -/
theorem leaf_l34s_gs_iterate_step_big_quad_big (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  sorry

/-- Page 50. At a three-prime crossing, the two-prime prefix is below the
cutoff. The grouped divisor bound reaches beta minus half of epsilon. -/
theorem l34s_gs_crossed_three_prime_support {Y ε β n p1 p2 p3 : ℝ}
    (hY : 0 < Y) (hn : n ≤ Y ^ (β - 2 * ε)) (hp3 : 0 < p3)
    (h32 : p3 < p2) (h21 : p2 < p1) (hpair : p1 * p2 < Y ^ ε) :
    p1 * p2 * p3 < Y ^ (3 * ε / 2) ∧
      n * (p1 * p2 * p3) < Y ^ (β - ε / 2) := by
  have hp2 : 0 < p2 := hp3.trans h32
  have hp1 : 0 < p1 := hp2.trans h21
  have hsquare : p3 ^ 2 < Y ^ ε := by
    rw [pow_two]
    exact (mul_lt_mul (h32.trans h21) h32.le hp3 hp1.le).trans hpair
  have hthird : p3 < Y ^ (ε / 2) := by
    have h := Real.lt_sqrt_of_sq_lt hsquare
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le,
      show ε * (1 / (2 : ℝ)) = ε / 2 by ring] at h
  have hproduct : p1 * p2 * p3 < Y ^ (3 * ε / 2) := by
    rw [show 3 * ε / 2 = ε + ε / 2 by ring, Real.rpow_add hY]
    exact mul_lt_mul hpair hthird.le hp3 (Real.rpow_nonneg hY.le _)
  refine ⟨hproduct, ?_⟩
  calc
    n * (p1 * p2 * p3) ≤ Y ^ (β - 2 * ε) * (p1 * p2 * p3) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ < Y ^ (β - 2 * ε) * Y ^ (3 * ε / 2) :=
      mul_lt_mul_of_pos_left hproduct (Real.rpow_pos_of_pos hY _)
    _ = Y ^ (β - ε / 2) := by
      rw [← Real.rpow_add hY]
      congr 1
      ring

/-- Page 50, the product cutoff in the proof of Lemma 34. After a third-prime
crossing, the four-prime product is still below the square of the cutoff.
The grouped divisor is therefore below the power with exponent beta. -/
theorem l34s_gs_crossed_four_prime_support {Y ε β n p1 p2 p3 p4 : ℝ}
    (hY : 0 < Y) (hn : n ≤ Y ^ (β - 2 * ε)) (hp4 : 1 ≤ p4)
    (h43 : p4 < p3) (h32 : p3 < p2) (h21 : p2 < p1)
    (hpair : p1 * p2 < Y ^ ε) (hcross : Y ^ ε ≤ p1 * p2 * p3) :
    Y ^ ε ≤ p1 * p2 * p3 * p4 ∧ p1 * p2 * p3 * p4 < (Y ^ ε) ^ 2 ∧
      n * (p1 * p2 * p3 * p4) < Y ^ β := by
  have hp4pos : 0 < p4 := zero_lt_one.trans_le hp4
  have hp3pos : 0 < p3 := hp4pos.trans h43
  have hp2pos : 0 < p2 := hp3pos.trans h32
  have hp1pos : 0 < p1 := hp2pos.trans h21
  have hsmallPair : p3 * p4 < p1 * p2 :=
    mul_lt_mul (h32.trans h21) (h43.trans h32).le hp4pos hp1pos.le
  have hlower : Y ^ ε ≤ p1 * p2 * p3 * p4 :=
    hcross.trans (le_mul_of_one_le_right (by positivity) hp4)
  have hupper : p1 * p2 * p3 * p4 < (Y ^ ε) ^ 2 := by
    rw [mul_assoc (p1 * p2) p3 p4, pow_two]
    exact mul_lt_mul hpair (hsmallPair.trans hpair).le (mul_pos hp3pos hp4pos)
      (Real.rpow_nonneg hY.le _)
  refine ⟨hlower, hupper, ?_⟩
  calc
    n * (p1 * p2 * p3 * p4) ≤ Y ^ (β - 2 * ε) * (p1 * p2 * p3 * p4) :=
      mul_le_mul_of_nonneg_right hn ((Real.rpow_pos_of_pos hY ε).le.trans hlower)
    _ < Y ^ (β - 2 * ε) * (Y ^ ε) ^ 2 :=
      mul_lt_mul_of_pos_left hupper (Real.rpow_pos_of_pos hY _)
    _ = Y ^ β := by
      rw [pow_two, ← Real.rpow_add hY, ← Real.rpow_add hY]
      congr 1
      ring

/-- Page 50. The below-cutoff four-prime term after a crossing at the third
prime is zero. The fourth prime is at least one. -/
theorem l34s_gs_quad_small_zero (l : ℕ) (w Z : ℝ) :
    (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
      ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
        w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
      ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
        w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
      ∑ p4 ∈ (l / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
        w ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧
          (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < Z),
      upperRough (l / p / p2 / p3 / p4) p4) = 0 := by
  refine Finset.sum_eq_zero fun p _ =>
    Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 hp3 =>
      Finset.sum_eq_zero fun p4 hp4 => ?_
  have hp4Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp4).1
  have hp4one : (1 : ℝ) ≤ p4 := by exact_mod_cast hp4Prime.one_le
  have hprev := (Finset.mem_filter.mp hp3).2.2.2
  have hnext := (Finset.mem_filter.mp hp4).2.2.2
  exact (not_lt_of_ge (hprev.trans (le_mul_of_one_le_right (by positivity) hp4one)) hnext).elim

/-- Page 50. The below-cutoff four-prime coefficient and its character energy
are zero. CONDITIONAL on Theorem 4 and Lemma 9 in the sealed signature. -/
theorem leaf_l34s_gs_iterate_step_big_quad_small (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  refine ⟨fun _ _ _ => ∅, fun _ _ _ _ => ⟨0, fun _ _ _ _ _ => ?_⟩⟩
  simp only [l34s_gs_quad_small_zero, mul_zero, Finset.sum_const_zero]
  simp

/-- One Buchstab step on the inner triple-prime atom of the big atom: the indicator at the
smallest prime equals the constant-threshold indicator minus the quadruple-prime atoms split at
the cutoff. The atom is unfolded one level and the four-prime product is split at Z. -/
theorem l34s_gs_step_big_inner (l : ℕ) (w Z : ℝ) :
    (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
          w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
          ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
            w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
            upperRough (l / p / p2 / p3 : ℕ) (p3 : ℝ)) =
      (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
          w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
          ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
            w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
            upperRough (l / p / p2 / p3 : ℕ) w) +
      -(((∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
          w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
          ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
            w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
            ∑ p4 ∈ (l / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
              w ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
              upperRough (l / p / p2 / p3 / p4 : ℕ) (p4 : ℝ))) +
        ((∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
          w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
          ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
            w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
            ∑ p4 ∈ (l / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
              w ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < Z),
              upperRough (l / p / p2 / p3 / p4 : ℕ) (p4 : ℝ)))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p2 hp2 => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p3 hp3 => ?_)
  have hw3 : w ≤ (p3 : ℝ) := (Finset.mem_filter.mp hp3).2.1
  rw [upper_rough_buchstab_step (l / p / p2 / p3) hw3]
  have hs : (∑ p4 ∈ (l / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
        w ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ)),
        upperRough (l / p / p2 / p3 / p4 : ℕ) (p4 : ℝ)) =
      (∑ p4 ∈ (l / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
          w ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)),
        upperRough (l / p / p2 / p3 / p4 : ℕ) (p4 : ℝ)) +
      (∑ p4 ∈ (l / p / p2 / p3).primeFactors.filter (fun p4 : ℕ =>
          w ≤ (p4 : ℝ) ∧ (p4 : ℝ) < (p3 : ℝ) ∧ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) < Z),
        upperRough (l / p / p2 / p3 / p4 : ℕ) (p4 : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p4 _ => ?_)
    by_cases h1 : w ≤ (p4 : ℝ) <;> by_cases h2 : (p4 : ℝ) < (p3 : ℝ) <;>
      rcases le_or_gt Z ((p : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ)) with h3 | h3 <;>
      first
        | simp [h1, h2, h3, not_lt.mpr h3]
        | simp [h1, h2, h3, not_le.mpr h3]
  rw [hs]; ring

/-- Buchstab one-step identity for the inner sum of the big atom: it equals the terminal
constant-threshold atom minus the two quadruple-prime atoms, split at the cutoff of the
four-prime product. Proved from the one-step unfold above. -/
theorem l34s_gs_iterate_step_big_identity (ε : ℝ) (a : ℝ → ℕ → ℝ) (x : ℝ) (m : ℕ) :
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
                      upperRough (m / n / p / p2 / p3 : ℕ) (p3 : ℝ) : ℝ) =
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
                      upperRough (m / n / p / p2 / p3 : ℕ) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) +
      -(((∑ n ∈ m.divisors.filter (fun n : ℕ =>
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
                      upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ) : ℝ)) +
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
                      upperRough (m / n / p / p2 / p3 / p4 : ℕ) (p4 : ℝ) : ℝ))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [l34s_gs_step_big_inner (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    ((x ^ (11 / 20 + ε)) ^ ε)]
  ring

/-- Assembly of the three leaves by the one-step Buchstab identity above. The statement is
unchanged from the target. CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem leaf_l34s_gs_iterate_step_big_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                      upperRough (m / n / p / p2 / p3 : ℕ) (p3 : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine l34s_add _ _ _ ⟨0, fun x _ m _ => l34s_gs_iterate_step_big_identity ε a x m⟩
    (leaf_l34s_gs_iterate_step_big_terminal h4 h9 hε hε8 a ha)
    (l34s_neg _ (l34s_add _ _ _ ⟨0, fun _ _ _ _ => rfl⟩
      (leaf_l34s_gs_iterate_step_big_quad_big h4 h9 hε hε8 a ha)
      (leaf_l34s_gs_iterate_step_big_quad_small h4 h9 hε hε8 a ha)))

end LeanLab.BHP1997.DecompC165d
