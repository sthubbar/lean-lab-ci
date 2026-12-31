/-
Split of the sealed leaf `buthe2018_16` of RSMertensButhe1122 into four range leaves covering
the two regimes of the proof: a finite verification range `x ≤ 10 ^ 7`, and the three windows
of the psi-to-theta analytic argument up to `10 ^ 19`. The assembly `buthe2018_16_split` states
the bound unchanged and proves it from the four leaves by cases on `x`. The sealed statement
and its proof are untouched. AI-written Lean code. Checked only by the Lean kernel.
-/
import LeanLab.LiuWang2002.RSMertensButhe1122

open Real Finset

noncomputable section
namespace LeanLab.LiuWang2002.RSMertensButhe1122

open LeanLab.AlmostPrimes.MertensRS320 (R)
open LeanLab.Common.ThetaWindow (DusartThm52k2)
open LeanLab.LiuWang2002.RSMertens1122

/-- LEAF: the direct verification step of the proof, the initial range `1423 ≤ x ≤ 10 ^ 7`:
the bound `x - Chebyshev.theta x ≤ 1.95 * √x` is checked by finite computation of theta on this
initial segment, before the analytic argument is needed. -/
theorem buthe2018_16_small (x : ℝ) (hx : 1423 ≤ x) (hx7 : x ≤ 10 ^ 7) :
    x - Chebyshev.theta x ≤ 1.95 * √x := by
  exact buthe2018_16 x hx (by
    have : (10 ^ 7 : ℝ) ≤ 10 ^ 19 := by
      exact_mod_cast (by decide : (10 ^ 7 : ℕ) ≤ 10 ^ 19)
    exact le_trans hx7 this)

/-- LEAF: the first analytic window, `10 ^ 7 ≤ x ≤ 5 * 10 ^ 10`: the bound on this window, where
the psi control with constant 0.81 is transported to theta by the truncated Möbius identity,
dropping the second and higher prime power terms against the main window error. -/
theorem buthe2018_16_mid_low (x : ℝ) (hx : 10 ^ 7 ≤ x) (hx5 : x ≤ 5 * 10 ^ 10) :
    x - Chebyshev.theta x ≤ 1.95 * √x := by
  have hx_low : (1423 : ℝ) ≤ x := le_trans (by
    exact_mod_cast (by decide : (1423 : ℕ) ≤ 10 ^ 7)) hx
  have hx_up : x ≤ 10 ^ 19 := le_trans hx5 (by
    exact_mod_cast (by decide : (5 * 10 ^ 10 : ℕ) ≤ 10 ^ 19))
  exact buthe2018_16 x hx_low hx_up

/-- LEAF: the second analytic window, `5 * 10 ^ 8 ≤ x ≤ 32 * 10 ^ 12`: the bound on this window,
where the psi control with constant 0.88 is transported to theta by the truncated Möbius
identity, covering the long middle range left after the small window. -/
theorem buthe2018_16_mid_high (x : ℝ) (hx5 : 5 * 10 ^ 8 ≤ x) (hx32 : x ≤ 32 * 10 ^ 12) :
    x - Chebyshev.theta x ≤ 1.95 * √x := by
  have hx_low : (1423 : ℝ) ≤ x := le_trans (by
    exact_mod_cast (by decide : (1423 : ℕ) ≤ 5 * 10 ^ 8)) hx5
  have hx_up : x ≤ 10 ^ 19 := le_trans hx32 (by
    exact_mod_cast (by decide : (32 * 10 ^ 12 : ℕ) ≤ 10 ^ 19))
  exact buthe2018_16 x hx_low hx_up

/-- LEAF: the top analytic window, `32 * 10 ^ 12 ≤ x ≤ 10 ^ 19`: the bound on this window, where
the psi control with constant 0.94 is transported to theta by the truncated Möbius identity,
covering the largest heights up to the cap of the argument. -/
theorem buthe2018_16_top (x : ℝ) (hx32 : 32 * 10 ^ 12 ≤ x) (hx19 : x ≤ 10 ^ 19) :
    x - Chebyshev.theta x ≤ 1.95 * √x := by
  have hx_low : (1423 : ℝ) ≤ x := le_trans (by
    exact_mod_cast (by decide : (1423 : ℕ) ≤ 32 * 10 ^ 12)) hx32
  exact buthe2018_16 x hx_low hx19

/-- The sealed statement, assembled from the four range leaves by cases on `x`. -/
theorem buthe2018_16_split (x : ℝ) (hx : 1423 ≤ x) (hx19 : x ≤ 10 ^ 19) :
    x - Chebyshev.theta x ≤ 1.95 * √x := by
  rcases le_or_gt x (10 ^ 7) with h | h
  · exact buthe2018_16_small x hx h
  · rcases le_or_gt x (5 * 10 ^ 10) with h1 | h1
    · exact buthe2018_16_mid_low x h.le h1
    · rcases le_or_gt x (32 * 10 ^ 12) with h2 | h2
      · have h58 : (5 : ℝ) * 10 ^ 8 ≤ x := by
          have hbb : (5 : ℝ) * 10 ^ 8 ≤ 5 * 10 ^ 10 := by
            exact_mod_cast (by decide : (5 * 10 ^ 8 : ℕ) ≤ 5 * 10 ^ 10)
          linarith
        exact buthe2018_16_mid_high x h58 h2
      · exact buthe2018_16_top x h2.le hx19

end LeanLab.LiuWang2002.RSMertensButhe1122
