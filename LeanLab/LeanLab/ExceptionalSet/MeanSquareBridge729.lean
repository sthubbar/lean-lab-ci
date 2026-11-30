import LeanLab.BhowmikGrimmelt2026.Prep1121BGFinish
import LeanLab.ExceptionalSet.Decomp522a

/-!
Match the two existing encodings of P0029 page 13 display 3.8.
The weighted counts differ only by finite reindexing.
The even singular series agree by the proved Ramanujan Euler product.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Supply729

open Finset ArithmeticFunction
open LeanLab.ExceptionalSet.BG2026.Supply385

/-- The two encodings of the weighted error agree at every positive even index.
Source: P0029 page 4 weighted count, page 6 singular series and page 13 display 3.8. -/
theorem error_eq_E2_even729 (n : ℕ) (hn : 1 ≤ n) (he : Even n) :
    error n = LeanLab.BhowmikGrimmelt2026.E2 n := by
  have hr : LeanLab.BhowmikGrimmelt2026.r2 n = r2 n := by
    unfold LeanLab.BhowmikGrimmelt2026.r2 r2
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b) n
  have hram (q : ℕ) (hq : 1 ≤ q) :
      (LeanLab.BhowmikGrimmelt2026.ramanujan q (n : ℤ)).re =
        LeanLab.HeathBrown1985.ramanujan q n := by
    have hc : LeanLab.BhowmikGrimmelt2026.ramanujan q (n : ℤ) =
        (LeanLab.HeathBrown1985.ramanujan q n : ℂ) := by
      rw [LeanLab.BhowmikGrimmelt2026.ramanujan,
        ← LeanLab.PNTPort.Vinogradov.ramanujan_sum hq n]
      apply Finset.sum_congr rfl
      intro a ha
      unfold LeanLab.BhowmikGrimmelt2026.ee LeanLab.PNTPort.LargeSieve.e
      congr 1
      push_cast
      ring
    simpa only [Complex.ofReal_re] using congrArg Complex.re hc
  have hs : LeanLab.BhowmikGrimmelt2026.singular n = Sing n := by
    rw [← Decomp522a.singular_series_eq n hn he]
    unfold LeanLab.BhowmikGrimmelt2026.singular
    apply tsum_congr
    intro q
    by_cases hq : q = 0
    · subst q
      simp
    · rw [LeanLab.Routes.R5060.bS_apply (by omega : 1 ≤ q), hram q (by omega)]
      ring
  unfold error LeanLab.BhowmikGrimmelt2026.E2
  rw [hr, hs]

#print axioms error_eq_E2_even729

/-- Transport the proved even mean square estimate to the existing weighted error.
Source: P0029 page 13 display 3.8. The zero free hypothesis remains explicit. -/
theorem even_error_energy729 (Θ : ℝ) (_hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ (Finset.range (X + 1)).filter Even, (error n) ^ 2 ≤
        C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  have hZ : LeanLab.BhowmikGrimmelt2026.ZeroBound Θ := by
    intro q inst χ s hs h0 h1
    by_contra hn
    exact (hZF q χ s (lt_of_not_ge hn) (by intro h; simpa [h] using h1)) hs
  obtain ⟨C, hE⟩ := LeanLab.BhowmikGrimmelt2026.mean_square150_even_part_of
    (LeanLab.BhowmikGrimmelt2026.major_arc_uniform_of150
      LeanLab.BhowmikGrimmelt2026.davenport_integer_half_formula592)
    LeanLab.BhowmikGrimmelt2026.hardy_critical_line_zero150
    LeanLab.BhowmikGrimmelt2026.arc_tails_sup150 Θ hΘ2 hZ ε hε
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro X hX
  have hv0 : ArithmeticFunction.vonMangoldt 0 = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr not_isPrimePow_zero
  have hs : (∑ n ∈ (Finset.range (X + 1)).filter Even, (error n) ^ 2) =
      ∑ n ∈ (Finset.Icc 1 X).filter Even, (error n) ^ 2 := by
    symm
    apply Finset.sum_subset
    · intro n hn
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
      have hnx := (Finset.mem_Icc.mp hn).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he⟩
    · intro n hn hnot
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
      have hnx := Finset.mem_range.mp hn
      by_cases hz : n = 0
      · subst n
        simp [error, r2, hv0]
      · exact False.elim (hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, he⟩))
  calc
    _ = ∑ n ∈ (Finset.Icc 1 X).filter Even, (error n) ^ 2 := hs
    _ = ∑ n ∈ (Finset.Icc 1 X).filter Even,
        (LeanLab.BhowmikGrimmelt2026.E2 n) ^ 2 := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
      rw [error_eq_E2_even729 n (Finset.mem_Icc.mp hn).1 he]
    _ ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := hE X hX
    _ ≤ max 0 C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg X) _)

#print axioms even_error_energy729

end LeanLab.ExceptionalSet.BG2026.Supply729
