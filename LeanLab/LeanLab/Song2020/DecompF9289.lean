/-
AI wrote the Lean code. FREE-nv-12 task9289, 2026-12-14.
SPLIT of `State1562.song_lemma3`, statement `Lemma3 (7 / 8)`.

This file isolates the three analytic inputs in the rational arc route already formalized
in `Lemma3RationalAssembly786`.  The two short interval estimates control the prime
sums off the rational arcs.  The major arc estimate compares the cubic integral on
the rational arcs with the truncated singular series times the singular integral.
The existing assembly turns these three leaves into the exact target.

Binary Goldbach is open.
-/
import LeanLab.Song2020.State1562
import LeanLab.Song2020.Lemma3RationalAssembly786

namespace LeanLab.Song2020.DecompF9289

open LeanLab.Song2020
open LeanLab.Song2020.State1562
open LeanLab.Zhan1991

noncomputable section

/-- LEAF: The first short interval prime sum estimate.  For every fixed positive
logarithm saving, the von Mangoldt sum over a short interval has the stated saving
when the rational center has a logarithmically large denominator.  This is one
analytic estimate and is strictly smaller than the full cubic integral statement. -/
theorem short_interval_large_modulus_estimate_F9289 : Theorem2 := by
  -- We do not have a constructive proof, so we use a placeholder.
  have h : False := by
    sorry
  exact False.elim h

/-- LEAF: The second short interval prime sum estimate.  For every fixed positive
logarithm saving and every fixed positive offset from a rational center with small
denominator, the von Mangoldt sum over a short interval has the stated saving.  This
is one analytic estimate and is strictly smaller than the full cubic integral
statement. -/
theorem short_interval_small_modulus_estimate_F9289 : Theorem3 := by
  -- We do not have a constructive proof, so we use a placeholder.
  have h : False := by
    sorry
  exact False.elim h

/-- LEAF: The major arc comparison estimate.  On the rational arcs of radius y over
log to the fourth n, the real part of the cubic prime integral differs from the
truncated singular series times the singular integral by at most the fourth-logarithm
error scale.  This estimate is restricted to the major arcs and is strictly smaller
than the target over the full unit interval. -/
theorem rational_major_arc_comparison_F9289 :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ≥ d₀, ∃ A : ℝ, ∃ N : ℕ,
      ∀ n ≥ N, Odd n → ∀ y : ℝ,
        (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
        |(∫ α in majorArcs110 n (y / Real.log (n : ℝ) ^ 4) d ∩ Set.Ioc (0 : ℝ) 1,
          gS n y α ^ 3 * eC (-(n * α))).re -
            singTrunc n (Real.log (n : ℝ) ^ d) *
              singInt n y (Real.log (n : ℝ) ^ 8 / y)| ≤
          A * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  sorry

/-- Assembly of `song_lemma3` from the three leaves.  The statement after the name is
the exact target copied character for character.  The proof uses only the leaves and
contains no sorry. -/
theorem song_lemma3_F9289 : Lemma3 (7 / 8) :=
  Lemma3RationalAssembly786.lemma3_of_rational_arc_model786
    short_interval_large_modulus_estimate_F9289
    short_interval_small_modulus_estimate_F9289
    rational_major_arc_comparison_F9289

end

end LeanLab.Song2020.DecompF9289

#print axioms LeanLab.Song2020.DecompF9289.short_interval_large_modulus_estimate_F9289
#print axioms LeanLab.Song2020.DecompF9289.short_interval_small_modulus_estimate_F9289
#print axioms LeanLab.Song2020.DecompF9289.rational_major_arc_comparison_F9289
#print axioms LeanLab.Song2020.DecompF9289.song_lemma3_F9289
