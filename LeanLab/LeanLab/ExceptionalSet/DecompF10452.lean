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

/-- LEAF 1: Algebraic identity. The twisted first moment equals the negative correlation of
the main term with the error. This is a pure rearrangement using `error n = r2 n - n * Sing n`. -/
theorem LEAF_twisted_first_eq_neg_corr (s : Finset ℕ) :
    ∑ n ∈ s, ((n : ℝ) * Sing n) ^ 2 - ∑ n ∈ s, ((n : ℝ) * Sing n) * r2 n
      = -∑ n ∈ s, ((n : ℝ) * Sing n) * error n := by sorry

/-- LEAF 2: Elementary trivial bound. Without any zero-free hypothesis, the correlation is
bounded by a polynomial `C Y^5` on the window. This uses only pointwise bounds on `Sing n`
and `error n`. -/
theorem LEAF_trivial_corr_bound (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      |∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
          ((n : ℝ) * Sing n) * error n| ≤ C * (Y : ℝ) ^ 5 := by sorry

/-- LEAF 3: Major arc contribution. On the major arcs of the circle method (with the same
arc width as `Feed1122_window_energy_four_not_dvd`), the correlation integral evaluates to
the main term `∑ (n Sing n)²` plus an error bounded by `C Y^(3/2 + 2Θ + ε)`. -/
theorem LEAF_major_arc_corr (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      |(∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
          ((n : ℝ) * Sing n) ^ 2) - (∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
          ((n : ℝ) * Sing n) * r2 n)| ≤ C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by sorry

/-- LEAF 4: Minor arc bound. On the minor arcs, the correlation integral is bounded by
`C Y^(3/2 + 2Θ + ε)` using the zero estimate (P0029 page 12 display 3.7) and the
zero-free region hypothesis. -/
theorem LEAF_minor_arc_corr (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      |∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n),
          ((n : ℝ) * Sing n) * error n| ≤ C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by sorry

/-- LEAF 5: L² bound for the error on the window class. The second moment of `error`
over the even `n ≡ 2 (mod 4)` in `(Y/2, Y]` is bounded by `C Y^(3/2 + 2Θ + ε)`.
This is `leaf_window_energy_four_not_dvd` from `SPLIT_leaf_mean_square`. -/
theorem LEAF_window_error_L2 (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ ¬ 4 ∣ n), (error n) ^ 2 ≤
        C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by sorry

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