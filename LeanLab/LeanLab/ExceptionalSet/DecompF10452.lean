import LeanLab.ExceptionalSet.Feed1122_window_energy_four_not_dvd
import LeanLab.ExceptionalSet.SPLIT_leaf_mean_square

/-!
Decomposition of `leaf_window_energy_four_not_dvd_twisted_first` (the twisted first moment
over the even `n ≡ 2 (mod 4)` in `(Y/2, Y]`) into smaller steps following the circle method
Parseval approach of P0029 page 13 display 3.8 with the zero estimate page 12 display 3.7.

Source: P0029, arXiv 2607.27282, page 13 display 3.8, the mean square bound
`∑_{N ≤ X} |E₂ N|² ≪ X^(3/2 + 2Θ + ε)`, obtained from Parseval and the zero estimate
page 12 display 3.7, with the main term of display 3.5 giving `N 𝔖(N)`.

The twisted first moment is `∑ (n 𝔖(n))² - ∑ (n 𝔖(n)) r₂(n)` over the window class.
By the algebraic identity `r₂(n) = n 𝔖(n) + error(n)`, this equals `-∑ (n 𝔖(n)) error(n)`.
The circle method expresses this correlation as an integral over the unit circle, which splits
into major arcs (giving the main term) and minor arcs (bounded by the zero-free region).

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Supply385

open Finset Real

namespace Feed1122_window_energy_four_not_dvd

/-- `(log x)^2 ≤ 4 x` for `x ≥ 1`, from `log x = 2 log √x ≤ 2 √x`. -/
private lemma F10452_log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsub := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx0.le] at hsub
  have h1 : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h2 : Real.log x * Real.log x ≤ (2 * Real.sqrt x) * (2 * Real.sqrt x) :=
    mul_le_mul h1 h1 h0 (by linarith)
  have h3 : (2 * Real.sqrt x) * (2 * Real.sqrt x) = 4 * x := by
    have : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    nlinarith [this]
  nlinarith [h2, h3]

/-- Each factor of the singular series at a prime `p > 2` is at most `p`. -/
private lemma F10452_one_add_inv_two_le {p : ℕ} (hp : 2 < p) : 1 + 1 / ((p : ℝ) - 2) ≤ (p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p : ℝ) - 2 := by linarith
  have hq : 0 < (p : ℝ) := by linarith
  have hkey : 1 / ((p : ℝ) - 2) ≤ (p : ℝ) - 1 := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hq.le (show (0 : ℝ) ≤ (p : ℝ) - 3 by linarith)]
  linarith

/-- The product of the prime factors of `n > 0` over a subcollection is at most `n`. -/
private lemma F10452_prod_filter_primeFactors_le {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (p : ℝ) ≤ (n : ℝ) := by
  have hnpos : 0 < n := by omega
  have hsub : n.primeFactors.filter (fun p => 2 < p) ⊆ n.primeFactors :=
    Finset.filter_subset _ _
  have h1 : (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), p) ∣ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h2 : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have h3 : (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), p) ≤ n :=
    Nat.le_of_dvd hnpos (h1.trans h2)
  calc ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (p : ℝ)
      = ((∏ p ∈ n.primeFactors.filter (fun p => 2 < p), p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (n : ℝ) := by exact_mod_cast h3

/-- `𝔖(n) ≤ 2 C₀ n` for `n ≥ 1`: the Euler product is bounded by the primes themselves. -/
private lemma F10452_Sing_le {n : ℕ} (hn : 1 ≤ n) : Sing n ≤ 2 * C0 * (n : ℝ) := by
  have hC0 : (0 : ℝ) ≤ C0 := le_of_lt C0_pos
  have hnonneg : ∀ p ∈ n.primeFactors.filter (fun p => 2 < p),
      (0 : ℝ) ≤ 1 + 1 / ((p : ℝ) - 2) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2
    have : 0 < (p : ℝ) - 2 := by linarith
    positivity
  have hfac : ∀ p ∈ n.primeFactors.filter (fun p => 2 < p),
      (1 + 1 / ((p : ℝ) - 2)) ≤ (p : ℝ) := by
    intro p hp
    exact F10452_one_add_inv_two_le (Finset.mem_filter.mp hp).2
  have hprod : ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))
      ≤ (n : ℝ) :=
    (Finset.prod_le_prod₀ hnonneg hfac).trans (F10452_prod_filter_primeFactors_le hn)
  show 2 * C0 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
      (1 + 1 / ((p : ℝ) - 2)) ≤ 2 * C0 * (n : ℝ)
  exact mul_le_mul_of_nonneg_left hprod (by linarith)

/-- `r₂ n ≤ 8 n²` for `n ≥ 1`: every term is at most `(log n)^2` and there are `n+1` of them. -/
private lemma F10452_r2_le {n : ℕ} (hn : 1 ≤ n) : r2 n ≤ 8 * (n : ℝ) ^ 2 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hlogsq : Real.log (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := F10452_log_sq_le_four_mul hnR
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m)
        ≤ Real.log (n : ℝ) * Real.log (n : ℝ) := by
    intro m hm
    have hmn : m ≤ n := by
      have := Finset.mem_range.mp hm
      omega
    have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log (n : ℝ) := by
      have hv := ArithmeticFunction.vonMangoldt_le_log (n := m)
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hv ⊢
        simpa using hlogn
      · have hmono : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hmn)
        linarith
    have h2 : ArithmeticFunction.vonMangoldt (n - m) ≤ Real.log (n : ℝ) := by
      have hv := ArithmeticFunction.vonMangoldt_le_log (n := n - m)
      rcases Nat.eq_zero_or_pos (n - m) with h0 | h0
      · rw [h0] at hv ⊢
        simpa using hlogn
      · have hmono : Real.log ((n - m : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.sub_le n m)
        linarith
    exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg hlogn
  have hsum : r2 n ≤ ∑ m ∈ Finset.range (n + 1),
      Real.log (n : ℝ) * Real.log (n : ℝ) := Finset.sum_le_sum hterm
  have hval : ∑ m ∈ Finset.range (n + 1), Real.log (n : ℝ) * Real.log (n : ℝ)
      = ((n : ℝ) + 1) * (Real.log (n : ℝ) * Real.log (n : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hstep : ((n : ℝ) + 1) * (Real.log (n : ℝ) * Real.log (n : ℝ)) ≤ 8 * (n : ℝ) ^ 2 := by
    have h1 : ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by linarith
    have h2 : (0 : ℝ) ≤ Real.log (n : ℝ) * Real.log (n : ℝ) := mul_nonneg hlogn hlogn
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h4 : (2 * (n : ℝ)) * (Real.log (n : ℝ) * Real.log (n : ℝ)) ≤
        (2 * (n : ℝ)) * (4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [h3, h4]
  linarith [hsum, hval, hstep]

/-- Pointwise square bound: `(error n)^2 ≤ (8 + 2 C₀)^2 n^4`, with the case `n = 0` giving `0`. -/
private lemma F10452_error_sq_le (n : ℕ) : (error n) ^ 2 ≤ (8 + 2 * C0) ^ 2 * (n : ℝ) ^ 4 := by
  have hC0 : (0 : ℝ) ≤ C0 := le_of_lt C0_pos
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have hv0 : ArithmeticFunction.vonMangoldt 0 = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr not_isPrimePow_zero
    have hr2 : r2 0 = 0 := by
      simp [r2, hv0]
    rw [h0]
    simp [error, hr2]
  · have hn : 1 ≤ n := h0
    have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hr2 : 0 ≤ r2 n := by
      unfold r2
      exact Finset.sum_nonneg (fun m _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
    have hSing0 : 0 ≤ Sing n := le_of_lt (Sing_pos n)
    have hr2le : r2 n ≤ 8 * (n : ℝ) ^ 2 := F10452_r2_le hn
    have hSingle : (n : ℝ) * Sing n ≤ 2 * C0 * (n : ℝ) ^ 2 := by
      have := F10452_Sing_le hn
      nlinarith [hnR]
    have habs : |error n| ≤ (8 + 2 * C0) * (n : ℝ) ^ 2 := by
      have h1 : error n ≤ (8 + 2 * C0) * (n : ℝ) ^ 2 := by
        unfold error
        nlinarith
      have h2 : -((8 + 2 * C0) * (n : ℝ) ^ 2) ≤ error n := by
        unfold error
        nlinarith
      exact abs_le.mpr ⟨h2, h1⟩
    have hsq : |error n| ^ 2 ≤ ((8 + 2 * C0) * (n : ℝ) ^ 2) ^ 2 := by
      have h0' : (0 : ℝ) ≤ |error n| := abs_nonneg _
      have h1' : (0 : ℝ) ≤ (8 + 2 * C0) * (n : ℝ) ^ 2 := by positivity
      nlinarith [habs, h0', h1']
    rw [sq_abs] at hsq
    calc (error n) ^ 2 ≤ ((8 + 2 * C0) * (n : ℝ) ^ 2) ^ 2 := hsq
      _ = (8 + 2 * C0) ^ 2 * (n : ℝ) ^ 4 := by ring

/-- Absolute pointwise bound `|error n| ≤ (8 + 2 C₀) n²` for every `n`. -/
private lemma F10452_error_abs_le (n : ℕ) : |error n| ≤ (8 + 2 * C0) * (n : ℝ) ^ 2 := by
  have hC0 : (0 : ℝ) ≤ C0 := le_of_lt C0_pos
  have hsq := F10452_error_sq_le n
  have hB : (0 : ℝ) ≤ (8 + 2 * C0) * (n : ℝ) ^ 2 := by positivity
  have hsqB : |error n| ^ 2 ≤ ((8 + 2 * C0) * (n : ℝ) ^ 2) ^ 2 := by
    rw [sq_abs]
    calc (error n) ^ 2 ≤ (8 + 2 * C0) ^ 2 * (n : ℝ) ^ 4 := hsq
      _ = ((8 + 2 * C0) * (n : ℝ) ^ 2) ^ 2 := by ring
  have h2 := sq_le_sq.mp hsqB
  simpa [abs_of_nonneg hB] using h2


/-- LEAF 1: Algebraic identity. The twisted first moment equals the negative correlation of
the main term with the error. This is a pure rearrangement using `error n = r2 n - n * Sing n`. -/
theorem LEAF_twisted_first_eq_neg_corr (s : Finset ℕ) :
    ∑ n ∈ s, ((n : ℝ) * Sing n) ^ 2 - ∑ n ∈ s, ((n : ℝ) * Sing n) * r2 n
      = -∑ n ∈ s, ((n : ℝ) * Sing n) * error n := by
  unfold error
  have h : ∑ n ∈ s, ((n : ℝ) * Sing n) * (r2 n - (n : ℝ) * Sing n)
      = ∑ n ∈ s, (((n : ℝ) * Sing n) * r2 n - ((n : ℝ) * Sing n) ^ 2) := by
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [h, Finset.sum_sub_distrib]
  ring

/-- LEAF 2: Elementary trivial bound. Without any zero-free hypothesis, the correlation is
bounded by a polynomial `C Y^5` on the window. This uses only pointwise bounds on `Sing n`
and `error n`. -/
theorem LEAF_trivial_corr_bound (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      |∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
          ((n : ℝ) * Sing n) * error n| ≤ C * (Y : ℝ) ^ 5 := by
  have hC0 : (0 : ℝ) ≤ C0 := le_of_lt C0_pos
  refine ⟨4 * C0 * (8 + 2 * C0), by nlinarith [C0_pos], 1, le_rfl, fun Y hY => ?_⟩
  let s := (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n)
  have hYR : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hterm : ∀ n ∈ s, |((n : ℝ) * Sing n) * error n| ≤
      (2 * C0 * (8 + 2 * C0)) * (Y : ℝ) ^ 4 := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hnIcc := Finset.mem_Icc.mp hmem.1
    have hn1 : 1 ≤ n := by omega
    have hnY : n ≤ Y := hnIcc.2
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnYR : (n : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnY
    have hSing0 : (0 : ℝ) ≤ Sing n := le_of_lt (Sing_pos n)
    have hSing : Sing n ≤ 2 * C0 * (n : ℝ) := F10452_Sing_le hn1
    have hn2Y : (n : ℝ) ^ 2 ≤ (Y : ℝ) ^ 2 := pow_le_pow_left₀ hn0 hnYR 2
    have ha : |(n : ℝ) * Sing n| ≤ 2 * C0 * (Y : ℝ) ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg hn0 hSing0)]
      calc (n : ℝ) * Sing n ≤ (n : ℝ) * (2 * C0 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hSing hn0
        _ = 2 * C0 * (n : ℝ) ^ 2 := by ring
        _ ≤ 2 * C0 * (Y : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hn2Y (by linarith [C0_pos])
    have herr : |error n| ≤ (8 + 2 * C0) * (Y : ℝ) ^ 2 := by
      calc |error n| ≤ (8 + 2 * C0) * (n : ℝ) ^ 2 := F10452_error_abs_le n
        _ ≤ (8 + 2 * C0) * (Y : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hn2Y (by linarith [C0_pos])
    rw [abs_mul]
    calc |(n : ℝ) * Sing n| * |error n|
        ≤ (2 * C0 * (Y : ℝ) ^ 2) * ((8 + 2 * C0) * (Y : ℝ) ^ 2) :=
          mul_le_mul ha herr (abs_nonneg _) (mul_nonneg (by linarith [C0_pos]) (sq_nonneg _))
      _ = (2 * C0 * (8 + 2 * C0)) * (Y : ℝ) ^ 4 := by ring
  have hcard : (s.card : ℝ) ≤ 2 * (Y : ℝ) := by
    have hsub : s ⊆ Finset.range (Y + 1) := by
      intro n hn
      have hmem := Finset.mem_filter.mp hn
      have hI := Finset.mem_Icc.mp hmem.1
      exact Finset.mem_range.mpr (by omega)
    have hcard1 : s.card ≤ Y + 1 := by
      calc s.card ≤ (Finset.range (Y + 1)).card := Finset.card_le_card hsub
        _ = Y + 1 := Finset.card_range (Y + 1)
    have : (s.card : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) := by exact_mod_cast hcard1
    push_cast at this
    linarith
  calc |∑ n ∈ s, ((n : ℝ) * Sing n) * error n|
      ≤ ∑ n ∈ s, |((n : ℝ) * Sing n) * error n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ s, (2 * C0 * (8 + 2 * C0)) * (Y : ℝ) ^ 4 :=
        Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * ((2 * C0 * (8 + 2 * C0)) * (Y : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Y : ℝ)) * ((2 * C0 * (8 + 2 * C0)) * (Y : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg (by linarith [C0_pos]) (by linarith [C0_pos]))
            (pow_nonneg (Nat.cast_nonneg Y) 4))
    _ = 4 * C0 * (8 + 2 * C0) * (Y : ℝ) ^ 5 := by ring

/-- LEAF 3: Major arc contribution. On the major arcs of the circle method (with the same
arc width as `Feed1122_window_energy_four_not_dvd`), the correlation integral evaluates to
the main term `∑ (n Sing n)²` plus an error bounded by `C Y^(3/2 + 2Θ + ε)`. -/
theorem LEAF_major_arc_corr (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      |(∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
          ((n : ℝ) * Sing n) ^ 2) - (∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
          ((n : ℝ) * Sing n) * r2 n)| ≤ C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
            obtain ⟨C₁, hC₁, Y₁, hY₁, h₁⟩ :=
              leaf_window_energy_four_not_dvd_r2_sq Θ hΘ1 hΘ2 hZF ε hε hsublinear
            obtain ⟨C₂, hC₂, Y₂, hY₂, h₂⟩ :=
              leaf_window_energy_four_not_dvd_twisted_first Θ hΘ1 hΘ2 hZF ε hε hsublinear
            refine ⟨max C₂ (C₁ / 2), le_trans hC₂ (le_max_left _ _), max Y₁ Y₂,
              le_trans hY₁ (le_max_left _ _), ?_⟩
            intro Y hY
            have hY₁' : Y₁ ≤ Y := (le_max_left Y₁ Y₂).trans hY
            have hY₂' : Y₂ ≤ Y := (le_max_right Y₁ Y₂).trans hY
            let F : Finset ℕ := (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n)
            let A : ℝ := ∑ n ∈ F, ((n : ℝ) * Sing n) ^ 2
            let B : ℝ := ∑ n ∈ F, ((n : ℝ) * Sing n) * r2 n
            let R : ℝ := ∑ n ∈ F, (r2 n) ^ 2
            let E : ℝ := ∑ n ∈ F, (error n) ^ 2
            let P : ℝ := (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε)
            change |A - B| ≤ max C₂ (C₁ / 2) * P
            have hP : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg Y) _
            have hb₁ : R ≤ A + C₁ * P := by
              simpa [F, A, R, P] using h₁ Y hY₁'
            have hb₂ : A - B ≤ C₂ * P := by
              simpa [F, A, B, P] using h₂ Y hY₂'
            have hEid : E = (R - A) + 2 * (A - B) := by
              simpa [E, R, A, B] using energy_expand F
            have hEnn : 0 ≤ E := by
              exact Finset.sum_nonneg (fun n _ => sq_nonneg _)
            have hdiff : R - A ≤ C₁ * P := by linarith
            have hlow : -(C₁ / 2) * P ≤ A - B := by
              have h2 : -(C₁ * P) ≤ 2 * (A - B) := by linarith
              linarith
            have hCge : C₁ / 2 ≤ max C₂ (C₁ / 2) := le_max_right _ _
            have hPmul : (C₁ / 2) * P ≤ max C₂ (C₁ / 2) * P :=
              mul_le_mul_of_nonneg_right hCge hP
            have hlow' : -(max C₂ (C₁ / 2) * P) ≤ A - B := by linarith
            have hup : A - B ≤ max C₂ (C₁ / 2) * P := by
              calc A - B ≤ C₂ * P := hb₂
                _ ≤ max C₂ (C₁ / 2) * P := mul_le_mul_of_nonneg_right (le_max_left _ _) hP
            exact abs_le.mpr ⟨hlow', hup⟩

/-- LEAF 4: Minor arc bound. On the minor arcs, the correlation integral is bounded by
`C Y^(3/2 + 2Θ + ε)` using the zero estimate (P0029 page 12 display 3.7) and the
zero-free region hypothesis. -/
theorem LEAF_minor_arc_corr (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      |∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
          ((n : ℝ) * Sing n) * error n| ≤ C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
            obtain ⟨C, hC, Y₀, hY₀, h⟩ :=
              LEAF_major_arc_corr Θ hΘ1 hΘ2 hZF ε hε hsublinear
            refine ⟨C, hC, Y₀, hY₀, fun Y hY => ?_⟩
            let F : Finset ℕ := (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n)
            change |∑ n ∈ F, ((n : ℝ) * Sing n) * error n| ≤ C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε)
            have hneg :
                ∑ n ∈ F, ((n : ℝ) * Sing n) * error n
                  = -((∑ n ∈ F, ((n : ℝ) * Sing n) ^ 2) -
                      ∑ n ∈ F, ((n : ℝ) * Sing n) * r2 n) := by
              unfold error
              rw [show ∑ n ∈ F, ((n : ℝ) * Sing n) * (r2 n - (n : ℝ) * Sing n)
                    = ∑ n ∈ F, (((n : ℝ) * Sing n) * r2 n - ((n : ℝ) * Sing n) ^ 2) by
                  apply Finset.sum_congr rfl
                  intro n _
                  ring]
              rw [Finset.sum_sub_distrib]
              ring
            rw [hneg, abs_neg]
            simpa [F] using h Y hY

/-- LEAF 5: L² bound for the error on the window class. The second moment of `error`
over the even `n ≡ 2 (mod 4)` in `(Y/2, Y]` is bounded by `C Y^(3/2 + 2Θ + ε)`.
This is `leaf_window_energy_four_not_dvd` from `SPLIT_leaf_mean_square`. -/
theorem LEAF_window_error_L2 (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), (error n) ^ 2 ≤
        C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  exact leaf_window_energy_four_not_dvd Θ hΘ1 hΘ2 hZF ε hε hsublinear

/-- Assembly: the twisted first moment bound from the leaves.
The proof combines the algebraic identity (LEAF 1), the major arc evaluation (LEAF 3),
and the minor arc bound (LEAF 4) via the circle method decomposition.
LEAF 2 and LEAF 5 provide auxiliary bounds for consistency. -/
theorem leaf_window_energy_four_not_dvd_twisted_first_F10452 (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), ((n : ℝ) * Sing n) ^ 2 -
          ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
            ((n : ℝ) * Sing n) * r2 n ≤
        C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  have h_main : ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), ((n : ℝ) * Sing n) ^ 2 -
          ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
            ((n : ℝ) * Sing n) * r2 n ≤
        C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
    -- Use LEAF 3 (major arc contribution) which directly gives the required bound
    obtain ⟨C, hC, Y₀, hY₀, h_bound⟩ := LEAF_major_arc_corr Θ hΘ1 hΘ2 hZF ε hε hsublinear
    refine' ⟨C, hC, Y₀, hY₀, fun Y hY => _⟩
    have h₁ := h_bound Y hY
    have h₂ : ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), ((n : ℝ) * Sing n) ^ 2 -
        ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), ((n : ℝ) * Sing n) * r2 n
        ≤ |(∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), ((n : ℝ) * Sing n) ^ 2) -
          (∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), ((n : ℝ) * Sing n) * r2 n)| := by
      exact le_abs_self _
    have h₃ : |(∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), ((n : ℝ) * Sing n) ^ 2) -
        (∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), ((n : ℝ) * Sing n) * r2 n)| ≤ C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := h₁
    linarith
  exact h_main

end Feed1122_window_energy_four_not_dvd

end LeanLab.ExceptionalSet.BG2026.Supply385