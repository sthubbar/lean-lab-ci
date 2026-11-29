import LeanLab.HelfgottMajor.SPLIT_tail_mellin_small_shift_bound

/-!
The zero-shift tail mass of P0014 Lemma 4.5, pages 40 to 42.
The proof uses unit shells and the faster untwisted Mellin decay.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp269c

open Prep1121TailRepair

/-- The exact zero-shift Mellin mass bound of P0014 Lemma 4.5 on pages 40 to 42.
The Gamma decay of display 3.3 and a Jensen count per unit shell give the
bound without a sharp density comparison. -/
theorem tail_mellin_zero_shift_bound
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => SplitGaussian123.mellinMassTerm χ 0 ρ.val) ∧
    (∑' ρ : TailIdx χ T, SplitGaussian123.mellinMassTerm χ 0 ρ.val) ≤
      4.226 * TailIntegral123.expTailIntegral q T := by
  exact tail_mellin_small_shift_bound q χ 0 T (by norm_num; linarith) (by simpa using hT)

end LeanLab.HelfgottMajor.Decomp269c
