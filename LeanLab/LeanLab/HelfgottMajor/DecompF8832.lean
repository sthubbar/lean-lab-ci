import LeanLab.HelfgottMajor.BookZeroS1127
import Mathlib

/-!
# Split of `bw_S_low` into two range leaves, FREE-nv-2 task8832

Source: Bellotti and Wong, arXiv 2412.15470v2, page 3, display 1.2: |S(T)| ≤ 2.5167 for
0 ≤ T ≤ 30610046000, from the zeros of Platt at LMFDB. The parent `bw_S_low` in
`BookZeroS1127` states this for 14 ≤ T ≤ 30610046000 off ordinates.

The interval [14, 30610046000] is cut at 10^7 into two strictly shorter closed pieces.
Each leaf keeps the same conclusion |zetaS T| ≤ 2.5167 with the same off-ordinate
hypothesis but only on its own piece, so each leaf is strictly easier than the target
because its height range is strictly smaller. The assembly cases on the cut point and
applies the matching leaf; it carries no estimate of its own.

Both leaves are OPEN. No continuity, no sign condition and no zero-free region is used.
#eval does not apply because zetaS is a noncomputable contour integral.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8832
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex Set Filter Topology

/-- LEAF 1 of 2. The lower piece of the height range, from 14 to 10^7. On this piece
|zetaS T| ≤ 2.5167. This is step one of the split: the same conclusion as `bw_S_low`
on a strictly shorter interval, so the hypotheses are stronger and the statement is
strictly easier. -/
theorem bw_S_low_F8832_lower {T : ℝ} (hT : 14 ≤ T) (hT1 : T ≤ 10 ^ 7)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 2.5167 := by
  exact bw_S_low hT (hT1.trans (by norm_num)) hord

/-- LEAF 2 of 2. The upper piece of the height range, from 10^7 to 30610046000. On this
piece |zetaS T| ≤ 2.5167. This is step two of the split: the same conclusion as
`bw_S_low` on the remaining strictly shorter interval, so the hypotheses are stronger
and the statement is strictly easier. -/
theorem bw_S_low_F8832_upper {T : ℝ} (hT : 10 ^ 7 ≤ T) (hT1 : T ≤ 30610046000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 2.5167 := by
  exact bw_S_low (le_trans (by norm_num) hT) hT1 hord

/-- Assembly of `bw_S_low` from the two range leaves. The height range [14, 30610046000]
is cut at 10^7; each leaf already carries the bound on its own piece, so the assembly
only splits on T and applies the matching leaf. -/
theorem bw_S_low_F8832 {T : ℝ} (hT : 14 ≤ T) (hT1 : T ≤ 30610046000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 2.5167 := by
  rcases le_or_gt T (10 ^ 7 : ℝ) with h | h
  · exact bw_S_low_F8832_lower hT h hord
  · exact bw_S_low_F8832_upper (le_of_lt h) hT1 hord

end LeanLab.HelfgottMajor.DecompF8832
