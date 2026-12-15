/-
Split of the open mean-square estimate in Feed578aL16.
The new file isolates the analytic second-moment input from the finite
window-length bookkeeping used by the assembly.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Feed578aL16

namespace LeanLab.Languasco2004.DecompF9525
open Finset Real Decomp279a Decomp316a Source565 Decomp578a Feed578aL16
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: The finite-window second moment of the trilinear remainder has one
extra unit of window length.  This is the analytic estimate for the square
sum.  The small parameter range and the extra unit make this input weaker
than the final uniform statement. -/
theorem LEAF_trilinear_window_second_moment
    (ε B : ℝ) (hε : 0 < ε) (hε₀ : ε < 1 / 12) (hB : 0 < B)
    (P Q R : ℝ → ℝ) (a b c : ℝ → ℕ → ℝ)
    (hPQR : ∀ N : ℝ, 2 ≤ N →
      (localization N ε) ^ (16 / 135 : ℝ) ≤ R N ∧ R N ≤ Q N ∧
      (localization N ε) ^ (16 / 135 : ℝ) ≤ P N ∧
      P N ≤ (localization N ε) ^ (89 / 462 : ℝ) ∧
      (localization N ε) ^ (16 / 135 : ℝ) ≤ Q N ∧ Q N ≤ P N)
    (habc : ∀ N : ℝ, ∀ m : ℕ, |a N m| ≤ 1 ∧ |b N m| ≤ 1 ∧ |c N m| ≤ 1) :
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ n ∈ window N ε,
        |trilinearRemainder N (localization N ε) (P N) (Q N) (R N) n (a N) (b N) (c N)| ^ 2 ≤
      C * (windowLength N ε + 1) * (localization N ε) ^ 2 / log N ^ B := by
  sorry

/-- LEAF: The basic window has length at least one, so one extra length unit
is at most one further copy of the window length.  This is finite interval
bookkeeping and contains no analytic estimate. -/
theorem LEAF_window_length_add_one_le_two_mul (N ε : ℝ)
    (hN : 2 ≤ N) (hε : 0 ≤ ε) :
    windowLength N ε + 1 ≤ 2 * windowLength N ε := by
  have hA : 1 ≤ windowLength N ε := by
    unfold windowLength
    exact Real.one_le_rpow hN (by positivity)
  linarith

/-- The mean-square statement with the exact requested constants.
Its proof uses the analytic second-moment leaf and the finite
window-length leaf. -/
theorem lemma16_mean_square_F9525 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∀ P Q R : ℝ → ℝ, ∀ a b c : ℝ → ℕ → ℝ,
      (∀ N : ℝ, 2 ≤ N →
        (localization N ε) ^ (16 / 135 : ℝ) ≤ R N ∧ R N ≤ Q N ∧
        (localization N ε) ^ (16 / 135 : ℝ) ≤ P N ∧
        P N ≤ (localization N ε) ^ (89 / 462 : ℝ) ∧
        (localization N ε) ^ (16 / 135 : ℝ) ≤ Q N ∧ Q N ≤ P N) →
      (∀ N : ℝ, ∀ m : ℕ, |a N m| ≤ 1 ∧ |b N m| ≤ 1 ∧ |c N m| ≤ 1) →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∑ n ∈ window N ε,
        |trilinearRemainder N (localization N ε) (P N) (Q N) (R N) n (a N) (b N) (c N)| ^ 2 ≤
      C * windowLength N ε * (localization N ε) ^ 2 / log N ^ B := by
  refine ⟨1 / 12, by norm_num, ?_⟩
  intro ε B hε hε₀ hB P Q R a b c hPQR habc
  obtain ⟨C, N₀, hC⟩ :=
    LEAF_trilinear_window_second_moment ε B hε (hε₀.trans_le (by norm_num)) hB
      P Q R a b c hPQR habc
  refine ⟨2 * C, max N₀ 2, ?_⟩
  intro N hN
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN2 : (2 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hleaf := hC N hN0
  have hlen := LEAF_window_length_add_one_le_two_mul N ε hN2 hε.le
  calc
    ∑ n ∈ window N ε,
        |trilinearRemainder N (localization N ε) (P N) (Q N) (R N) n (a N) (b N) (c N)| ^ 2 ≤
        C * (windowLength N ε + 1) * (localization N ε) ^ 2 / log N ^ B := hleaf
    _ ≤ C * (2 * windowLength N ε) * (localization N ε) ^ 2 / log N ^ B := by
      gcongr
    _ = 2 * C * windowLength N ε * (localization N ε) ^ 2 / log N ^ B := by ring

#print axioms LEAF_trilinear_window_second_moment
#print axioms LEAF_window_length_add_one_le_two_mul
#print axioms lemma16_mean_square_F9525
end
end LeanLab.Languasco2004.DecompF9525
