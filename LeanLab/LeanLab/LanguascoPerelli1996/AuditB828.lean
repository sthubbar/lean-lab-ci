import LeanLab.LanguascoPerelli1996.Theorem2Data597
import LeanLab.LanguascoPerelli1996.B.Statements

/-!
P0071 page 350 gives the lower stopping point X over four.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.LanguascoPerelli1996
open Finset ArithmeticFunction

/-- LEAF P0071 page 350 before Theorem 2. Class EASY.
The two stopped prime polynomials already differ at scale sixteen and at phase zero. -/
theorem alternate_stopping_polynomial_diff : S 16 0 ≠ B.S 16 0 := by
  have hmain : S 16 0 = ((∑ n ∈ Icc 4 32, Λ n : ℝ) : ℂ) := by
    rw [S, show ⌈(16 : ℝ) / 4⌉₊ = 4 by norm_num, show ⌊2 * (16 : ℝ)⌋₊ = 32 by norm_num]
    simp [e, Complex.ofReal_sum]
  have halt : B.S 16 0 = ((∑ n ∈ Icc 16 32, Λ n : ℝ) : ℂ) := by
    rw [B.S, show ⌈(16 : ℝ)⌉₊ = 16 by norm_num, show ⌊2 * (16 : ℝ)⌋₊ = 32 by norm_num]
    simp [B.e, Complex.ofReal_sum]
  have hprime : 0 < Λ 5 := by
    rw [vonMangoldt_apply_prime (by norm_num : Nat.Prime 5)]
    exact Real.log_pos (by norm_num)
  have hstrict : (∑ n ∈ Icc 16 32, Λ n) < ∑ n ∈ Icc 4 32, Λ n := by
    calc
      _ < ∑ n ∈ insert 5 (Icc 16 32), Λ n := by
        rw [sum_insert (by simp : 5 ∉ Icc (16 : ℕ) 32)]
        linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (by intro n hn; simp only [mem_insert, mem_Icc] at hn ⊢; omega)
        (fun _ _ _ => vonMangoldt_nonneg)
  intro h
  have hr := congrArg Complex.re (hmain.symm.trans (h.trans halt))
  exact (ne_of_gt hstrict) (by simpa only [Complex.ofReal_re] using hr)

end LeanLab.LanguascoPerelli1996
