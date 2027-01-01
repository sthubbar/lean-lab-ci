/-
Split of `leaf_l34s_gs_iterate` of SPLIT_l34s_g_small_iterate into three smaller leaves.
The target asserts display 5.1 for the inner sum over n p1 p2 n2 = m with w <= p2 < p1 < Y^eps
and p1 p2 < Y^eps, the part of the iteration that unfolds further.
Buchstab's identity applied once to the inner indicator psi(m / n / p1 / p2, p2) gives
psi = psi(., w) - sum over p3 of psi(. / p3, p3). The atoms of that one unfolded step are:
* `leaf_l34s_gs_iterate_psi_w`, the fully rough atom with the constant sifting threshold w, the
  terminal atom of the iteration where no Buchstab variable remains to unfold;
* `leaf_l34s_gs_iterate_step_big`, the triple-prime atom with (x ^ (11 / 20 + eps)) ^ eps <= p p2 p3,
  the big terminal case, to which the Lemma 33 treatment of case 5.13 applies, with no further
  decomposition;
* `leaf_l34s_gs_iterate_step_small`, the triple-prime atom with p p2 p3 < (x ^ (11 / 20 + eps)) ^ eps,
  one explicit Buchstab level below the target, the next iteration step, with p3 < p2 < p and
  n p p2 p3 < Y ^ (1 / 2 + theta2 / 4 - eps), the regime in which the iteration terminates after
  finitely many steps.
`leaf_l34s_gs_iterate_split` proves exactly the statement of `leaf_l34s_gs_iterate` from the three
leaves by the proved identity `l34s_gs_iterate_identity`, `l34s_add` and `l34s_neg`.
The constant-cutoff term uses the general Lemma 30 estimate. Two analytic leaves remain open.
CONDITIONAL on Theorem 4 and Lemma 9.
No new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_l34s_gs_lemma30
import LeanLab.BHP1997.Lemma34Iteration980

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- CONDITIONAL on Theorem 4, Lemma 9 and the general Lemma 30 estimate.
Page 50, the small-prime iteration, one Buchstab level unfolded from
`leaf_l34s_gs_iterate`. The fully rough atom of the step: the terms n p1 p2 n2 = m with
w <= p2 < p1 < Y ^ eps and p1 p2 < Y ^ eps, the inner indicator taken at the constant
threshold w = exp(log x ^ (9 / 10)) instead of p2. This is the terminal atom of the Buchstab
iteration: no prime variable remains in the sifting threshold, so the Lemma 30 treatment applies
as it does to f_m, reindexed by k = n p1 p2, with coefficient 3.1 and support n p1 p2 <
Y ^ (1 / 2 + theta2 / 4). CONDITIONAL on Theorem 4 and Lemma 9. HARD. -/
theorem leaf_l34s_gs_iterate_psi_w (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                      upperRough (m / n / p / p2 : ℕ) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let W (x : ℝ) := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let θ₂ : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
  let F (x : ℝ) (n : ℕ) := (n : ℝ) ≤ (Y x) ^ (1 / 2 + θ₂ / 4 - 2 * ε)
  let P (x : ℝ) (p q : ℕ) :=
    (W x ≤ (p : ℝ) ∧ (p : ℝ) < (Y x) ^ ε) ∧
      (W x ≤ (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ∧ (p : ℝ) * (q : ℝ) < (Y x) ^ ε)
  let b (x : ℝ) (k : ℕ) := ∑ n ∈ k.divisors, ∑ p ∈ (k / n).divisors,
    if F x n ∧ p.Prime ∧ (k / n / p).Prime ∧ P x p (k / n / p) then a x n else 0
  have hcoeff : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (|B| + 2) := by
    obtain ⟨C, hC⟩ := ha
    refine ⟨|C|, fun x k => ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simpa [b] using mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0)
        (|B| + 2))
    let τ : ℝ := k.divisors.card
    have hτ : 1 ≤ τ := by
      dsimp [τ]
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩)
    have hterm (n : ℕ) (hn : n ∈ k.divisors) : |a x n| ≤ |C| * τ ^ |B| := by
      obtain ⟨hnd, _⟩ := Nat.mem_divisors.mp hn
      have hn0 : n ≠ 0 := (Nat.pos_of_mem_divisors hn).ne'
      have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩)
      have h2 : (n.divisors.card : ℝ) ≤ τ := by
        dsimp [τ]
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hk hnd)
      have h3 : (n.divisors.card : ℝ) ^ B ≤ τ ^ |B| :=
        (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self B)).trans
          (Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (abs_nonneg B))
      exact (hC x n).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg C)))
    have hnn : 0 ≤ |C| * τ ^ |B| := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
    have hinner (n : ℕ) (hn : n ∈ k.divisors) :
        |∑ p ∈ (k / n).divisors,
          if F x n ∧ p.Prime ∧ (k / n / p).Prime ∧ P x p (k / n / p) then a x n else 0|
          ≤ τ * (|C| * τ ^ |B|) := by
      have hcard : ((k / n).divisors.card : ℝ) ≤ τ := by
        dsimp [τ]
        exact_mod_cast Finset.card_le_card
          (Nat.divisors_subset_of_dvd hk (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hn)))
      calc
        _ ≤ ∑ _p ∈ (k / n).divisors, |C| * τ ^ |B| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          split_ifs <;> simp [hterm n hn, hnn]
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard hnn
    calc
      |b x k| ≤ ∑ _n ∈ k.divisors, τ * (|C| * τ ^ |B|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hinner)
      _ = |C| * τ ^ (|B| + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_add (by linarith : 0 < τ), Real.rpow_two]
        change τ * (τ * (|C| * τ ^ |B|)) = _
        ring
  have hsupp : ∀ x : ℝ, 0 < x → ∀ k : ℕ,
      (Y x) ^ (1 / 2 + θ₂ / 4 - ε) < (k : ℝ) → b x k = 0 := by
    intro x hx k hk
    refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun p hp => ?_
    rw [ite_eq_right_iff]
    rintro ⟨hnle, _, _, _, hpq⟩
    have hY : 0 < Y x := Real.rpow_pos_of_pos hx _
    have hfact : (k : ℝ) = (n : ℝ) * ((p : ℝ) * ((k / n / p : ℕ) : ℝ)) := by
      exact_mod_cast (show k = n * (p * (k / n / p)) by
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp),
          Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hn)])
    have hpow : 1 / 2 + θ₂ / 4 - ε = (1 / 2 + θ₂ / 4 - 2 * ε) + ε := by ring
    have hle : (k : ℝ) < (Y x) ^ (1 / 2 + θ₂ / 4 - ε) := by
      rw [hfact, hpow, Real.rpow_add hY]
      exact (mul_le_mul_of_nonneg_right hnle (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_lt
        (mul_lt_mul_of_pos_left hpq.2.2 (Real.rpow_pos_of_pos hY _))
    exact (lt_asymm hk hle).elim
  have hregroup (x : ℝ) (m : ℕ) :
      (∑ n ∈ m.divisors.filter (F x), a x n * ∑ p ∈ (m / n).primeFactors.filter
          (fun p : ℕ => W x ≤ (p : ℝ) ∧ (p : ℝ) < (Y x) ^ ε),
        ∑ q ∈ (m / n / p).primeFactors.filter
          (fun q : ℕ => W x ≤ (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ∧ (p : ℝ) * (q : ℝ) < (Y x) ^ ε),
          upperRough (m / n / p / q) (W x)) =
        ∑ k ∈ m.divisors, b x k * upperRough (m / k) (W x) := by
    change _ = ∑ k ∈ m.divisors, (∑ n ∈ k.divisors, ∑ p ∈ (k / n).divisors,
      if F x n ∧ p.Prime ∧ (k / n / p).Prime ∧ P x p (k / n / p) then a x n else 0) *
        upperRough (m / k) (W x)
    rw [← l34s_two_prime_regroup m (F x) (P x) (a x) (fun r => upperRough r (W x))]
    refine Finset.sum_congr rfl fun n hn => congrArg (fun r : ℝ => a x n * r) ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hP : W x ≤ (p : ℝ) ∧ (p : ℝ) < (Y x) ^ ε <;> simp [P, hP]
  dsimp only [F, Y, W, θ₂] at hregroup
  simpa only [← hregroup] using leaf_l34s_lemma30_gen h4 h9 hε hε8 b hcoeff hsupp

/-- LEAF: page 50, the g_small iteration, one Buchstab level unfolded from
`leaf_l34s_gs_iterate`. The triple-prime atom of the step with (x ^ (11 / 20 + eps)) ^ eps <=
p1 p2 p3: with p1 p2 < Y ^ eps and w <= p3 < p2 the total product satisfies
Y ^ eps <= p1 p2 p3 < Y ^ (3 eps), the big terminal case of the first iterated step, to which the
Lemma 33 treatment of case 5.13 on page 48 and page 43 applies with the page 19 exceptional set
and its size from page 3, as for the sibling big atom `leaf_l34s_gs_lemma33`. No further
decomposition is needed in this range. CONDITIONAL on Theorem 4 and Lemma 9. HARD. -/
theorem leaf_l34s_gs_iterate_step_big (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  sorry

/-- LEAF: page 50, the g_small iteration, one Buchstab level unfolded from
`leaf_l34s_gs_iterate`. The triple-prime atom of the step with p1 p2 p3 < (x ^ (11 / 20 + eps)) ^ eps:
the next iteration step in the fashion of case (ii) of Lemma 13 on page 29, one explicit Buchstab
level below the target, with n p1 p2 p3 < Y ^ (1 / 2 + theta2 / 4 - eps), the regime in which the
iteration terminates after O(L ^ (1 / 10)) steps, with the Lemma 33 and Lemma 30 treatments
available once the product leaves the small range. CONDITIONAL on Theorem 4 and Lemma 9. HARD. -/
theorem leaf_l34s_gs_iterate_step_small (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                        (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      upperRough (m / n / p / p2 / p3 : ℕ) (p3 : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- One Buchstab step on the inner sifting indicator of `leaf_l34s_gs_iterate`, for a fixed
`l = m / n`. Splits the middle-prime sum into the fully rough atom at threshold `w` and the two
triple-prime atoms split at the cutoff `Z` for `p * p2 * p3`. PROVED from
`upper_rough_buchstab_step`. -/
theorem l34s_gsi_inner (l : ℕ) (w Z : ℝ) :
    (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
          w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
          upperRough (l / p / p2 : ℕ) (p2 : ℝ)) =
      (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
          w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
          upperRough (l / p / p2 : ℕ) w) +
      -((∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
            ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
              w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
              ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
                w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
                upperRough (l / p / p2 / p3 : ℕ) (p3 : ℝ)) +
        (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z),
            ∑ p2 ∈ (l / p).primeFactors.filter (fun p2 : ℕ =>
              w ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧ (p : ℝ) * (p2 : ℝ) < Z),
              ∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
                w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) < Z),
                upperRough (l / p / p2 / p3 : ℕ) (p3 : ℝ))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p2 hp2 => ?_)
  have hw2 : w ≤ (p2 : ℝ) := (Finset.mem_filter.mp hp2).2.1
  rw [upper_rough_buchstab_step (l / p / p2) hw2]
  have hs : (∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
        w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ)),
        upperRough (l / p / p2 / p3 : ℕ) (p3 : ℝ)) =
      (∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
          w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ Z ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
        upperRough (l / p / p2 / p3 : ℕ) (p3 : ℝ)) +
      (∑ p3 ∈ (l / p / p2).primeFactors.filter (fun p3 : ℕ =>
          w ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) < Z),
        upperRough (l / p / p2 / p3 : ℕ) (p3 : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p3 _ => ?_)
    by_cases h1 : w ≤ (p3 : ℝ) <;> by_cases h2 : (p3 : ℝ) < (p2 : ℝ) <;>
      rcases le_or_gt Z ((p : ℝ) * (p2 : ℝ) * (p3 : ℝ)) with h3 | h3 <;>
      first
        | simp [h1, h2, h3, not_lt.mpr h3]
        | simp [h1, h2, h3, not_le.mpr h3]
  rw [hs]; ring

/-- Buchstab one-step identity for the inner sum of `leaf_l34s_gs_iterate`: it equals the fully
rough atom minus the two triple-prime atoms, split at the cutoff (x ^ (11 / 20 + ε)) ^ ε.
PROVED from `l34s_gsi_inner`. -/
theorem l34s_gs_iterate_identity (ε : ℝ) (a : ℝ → ℕ → ℝ) (x : ℝ) (m : ℕ) :
    (∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                        (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      upperRough (m / n / p / p2 : ℕ) (p2 : ℝ) : ℝ) =
      (∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                        (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      upperRough (m / n / p / p2 : ℕ) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) +
      -((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                        (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
                        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ) * (p3 : ℝ)),
                      upperRough (m / n / p / p2 / p3 : ℕ) (p3 : ℝ) : ℝ) +
        (∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    ∑ p2 ∈ (m / n / p).primeFactors.filter (fun p2 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ) ∧
                        (p : ℝ) * (p2 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      ∑ p3 ∈ (m / n / p / p2).primeFactors.filter (fun p3 : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p3 : ℝ) ∧ (p3 : ℝ) < (p2 : ℝ) ∧
                        (p : ℝ) * (p2 : ℝ) * (p3 : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                      upperRough (m / n / p / p2 / p3 : ℕ) (p3 : ℝ) : ℝ)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [l34s_gsi_inner (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    ((x ^ (11 / 20 + ε)) ^ ε)]
  ring

/-- page 50, the g_small iteration. Exactly the statement of the leaf of
SPLIT_l34s_g_small_iterate for the same name stem. PROVED from the three leaves above by the
Buchstab one-step identity `l34s_gs_iterate_identity`, `l34s_add` and `l34s_neg`. CONDITIONAL on
Theorem 4 and Lemma 9. -/
theorem leaf_l34s_gs_iterate_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                      upperRough (m / n / p / p2 : ℕ) (p2 : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine l34s_add _ _ _ ⟨0, fun x _ m _ => l34s_gs_iterate_identity ε a x m⟩
    (leaf_l34s_gs_iterate_psi_w h4 h9 hε hε8 a ha)
    (l34s_neg _ (l34s_add _ _ _ ⟨0, fun _ _ _ _ => rfl⟩
      (leaf_l34s_gs_iterate_step_big h4 h9 hε hε8 a ha)
      (leaf_l34s_gs_iterate_step_small h4 h9 hε hε8 a ha)))

end LeanLab.BHP1997.DecompC165d
