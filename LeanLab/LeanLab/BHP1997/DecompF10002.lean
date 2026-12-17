/-
SPLIT of `upslack_piece_j_mean_square` for FREE-nv-15 task10002.

The argument on pages 43, 49 and 53 of P0069 first applies Lemma 34 to the two-prime
coefficient `j_m`. This gives display 5.1 and the exceptional-set count. Lemma 29 then turns
the vertical mean square over the non-principal characters outside the exceptional set into
the short-window mean square. The assembly below combines exactly those two estimates. Its
constant and threshold are the maxima of the two inputs, enlarged to ensure `3 ≤ x`.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackLemma29
import LeanLab.BHP1997.Route1207UpslackPieceSplit

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: The Lemma 34 estimate on page 49 for the two-prime coefficient on page 53. There is
one exceptional family for which the cardinality bound and display 5.1 on page 43 hold with
every pair of positive logarithmic exponents. This is the vertical-integral input, before any
short-window integration. Proved by applying the Buchstab identity on J to the two-prime
coefficient `a_n` (the count of factorisations n = p1 p2 with Y^c1 <= p2 < p1 < Y^c4) through
`l34s_lemma34_51`, whose representation input is the reindexing `route1207_j_convolution` of
the double prime sum and whose coefficient input is d(n)^-1-times the two-prime count. -/
theorem leaf_f10002_j_lemma34_51
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((upperJ ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  exact l34s_lemma34_51 h4 h9 hε hε8
    (fun x n => ∑ p1 ∈ n.primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
        if (n / p1).Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ ((n / p1 : ℕ) : ℝ) ∧
            ((n / p1 : ℕ) : ℝ) < (p1 : ℝ) then (1 : ℝ) else 0)
    (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 1)
    ⟨1, fun x n => by
      rw [Real.rpow_one, one_mul]
      refine le_trans (route1207_abs_sum_le_card _ _ (fun p _ => ?_)) ?_
      · split_ifs <;> simp
      · exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) (route1207_omega_le_d n)⟩
    (fun x hx k hk => route1207_j_convolution x hx k hk)

/-- LEAF: The non-principal case of Lemma 29 on pages 43 and 44. Given display 5.1 outside a
chosen exceptional family and the divisor estimate for the coefficient, the short-window mean
square has every negative logarithmic power saving. This is one estimate with the exceptional
family already supplied. This is the shared Lemma 29 leaf over F, registered as
`route1207_lemma29_nonprincipal` of Route1207UpslackPieceSplit; this leaf states it for an
arbitrary coefficient with the divisor bound and passes it through. -/
theorem leaf_f10002_lemma29_nonprincipal
    (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (h51 : ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact route1207_lemma29_nonprincipal b hε hb E h51

/-- LEAF: The divisor estimate for the two-prime coefficient on page 53. Its absolute value is
at most the square of the number of divisors of the index. This is the coefficient-size input
needed by the short-window estimate. -/
theorem leaf_f10002_j_divisor_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (n : ℕ),
      |(fun (x : ℝ) (m : ℕ) => upperJ ε (x ^ (11 / 20 + ε)) m) x n| ≤
        C * ((n.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  exact route1207_j_bound ε
/-- The two-prime short-window mean square, assembled from display 5.1 and Lemma 29. -/
theorem upslack_piece_j_mean_square_F10002
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q), ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧ ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1, ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((upperJ ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := leaf_f10002_j_lemma34_51 h4 h9 hε hε8
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA A hA
  obtain ⟨C2, hC2⟩ := leaf_f10002_lemma29_nonprincipal
    (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) hε
    (leaf_f10002_j_divisor_bound ε) E
    (fun A hA A' hA' => (hE A hA A' hA').imp
      fun C hC x hx q hq hqQ => (hC x hx q hq hqQ).2) A hA
  refine ⟨max (max C1 C2) 3, fun x hx q hq hqQ => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have h1x : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h2x : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h1M : C1 ≤ max (max C1 C2) 3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2M : C2 ≤ max (max C1 C2) 3 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨?_, fun z hz1 hz2 => ?_⟩
  · refine le_trans (hC1 x h1x q hq hqQ).1 ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1M (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hL0 _)
  · refine le_trans (hC2 x h2x q hq hqQ z hz1 hz2) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2M (sq_nonneg _)) hY0) hLA

end LeanLab.BHP1997.DecompC165d
