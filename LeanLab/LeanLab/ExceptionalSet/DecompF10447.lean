import LeanLab.ExceptionalSet.Feed1122_window_energy_four_dvd

/-!
Split of `leaf_window_energy_four_dvd_twisted_first` for FREE-nv-3 task10447.

Write `A n = n * Sing n` and `E n = r2 n - A n`.  The pointwise identity
`A^2 - A * r2 = E^2 / 2 - (r2^2 - A^2) / 2` reduces the twisted first moment to
the window error energy and the excess of the second moment of `r2` over the
second moment of its main term.  The source of the error-energy input is P0029,
page 13 display 3.8.  The assembly combines the two estimates with one common
threshold and the average of their constants.

AI wrote the Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Supply385

open Finset Real

/-- LEAF: The error-energy step bounds the sum of squared arithmetic errors on
the even multiples of four in one upper-half window by the required power. -/
theorem leaf_window_error_energy_F10447 (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ 4 ∣ n), (error n) ^ 2 ≤
        C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  sorry

/-- LEAF: The second-moment excess step bounds the sum of `r2 n` squared by the
squared main-term sum plus the required power on the same window class. -/
theorem leaf_window_r2_excess_F10447 (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ 4 ∣ n), (r2 n) ^ 2 ≤
        ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ 4 ∣ n), ((n : ℝ) * Sing n) ^ 2 +
          C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  sorry

/-- LEAF: The finite algebraic step rewrites the twisted first moment as half
the squared error energy minus half the second-moment excess on any finite set. -/
theorem leaf_twisted_first_expand_F10447 (s : Finset ℕ) :
    ∑ n ∈ s, ((n : ℝ) * Sing n) ^ 2 - ∑ n ∈ s, ((n : ℝ) * Sing n) * r2 n =
      (1 / 2) * ∑ n ∈ s, (error n) ^ 2 -
        (1 / 2) * ((∑ n ∈ s, (r2 n) ^ 2) - ∑ n ∈ s, ((n : ℝ) * Sing n) ^ 2) := by
  sorry

/-- Assembly of the twisted first-moment bound from the two moment estimates. -/
theorem leaf_window_energy_four_dvd_twisted_first_F10447 (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4) (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℕ, 1 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y → ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ 4 ∣ n), ((n : ℝ) * Sing n) ^ 2 - ∑ n ∈ (Finset.Icc (Y / 2 + 1) Y).filter (fun n => Even n ∧ 4 ∣ n), ((n : ℝ) * Sing n) * r2 n ≤ C * (Y : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨C₁, hC₁, Y₁, hY₁, h₁⟩ := leaf_window_error_energy_F10447 Θ hΘ1 hΘ2 hZF ε hε hsublinear
  obtain ⟨C₂, hC₂, Y₂, hY₂, h₂⟩ := leaf_window_r2_excess_F10447 Θ hΘ1 hΘ2 hZF ε hε hsublinear
  refine ⟨(C₁ + C₂) / 2, by positivity, max Y₁ Y₂, le_max_of_le_left hY₁, fun Y hY => ?_⟩
  have ha := h₁ Y ((le_max_left _ _).trans hY)
  have hb := h₂ Y ((le_max_right _ _).trans hY)
  rw [leaf_twisted_first_expand_F10447]
  linarith

end LeanLab.ExceptionalSet.BG2026.Supply385
