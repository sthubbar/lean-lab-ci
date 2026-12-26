import LeanLab.LPZ2007.SPLIT_Eq25_major_to_R3
import LeanLab.LPZ2007.IwaniecFaithful

/-!
Job AIWA, W11000. Faithful Iwaniec input for the LPZ2007 route, kept as the AIWA consumer API.

Iwaniec, Invent. Math. 23 [1974], page 97, Theorem 2, as printed: with q at least 3,
d the radical of q, l = log q(|t| + 3) and theta inverse = 4*10^4 (log d + (l log 2l)^{3/4}),
at most one character chi other than the principal one mod q has a zero rho with
Re rho > 1 - theta; that character is real and the zero is real and simple.

Main now carries the same faithful Iwaniec statement in `LeanLab.LPZ2007.IwaniecFaithful`
with the cited leaf `LeanLab.LPZ2007.iwaniec_faithful`. This file reuses the lab definitions
`rad`, `thetaInv`, `IsRealChar`, `CorrectedRegion` and `correctedRegion_of_faithful` from
that file rather than declaring them again, and keeps the AIWA theorem names on top.
AI wrote this Lean code. Goldbach is open.
-/

open Real

noncomputable section
namespace LeanLab.LPZ2007.IwaniecFaithful

open LeanLab.LPZ2007

/-- The faithful Iwaniec 1974 Theorem 2 statement, definitionally main's
`LeanLab.LPZ2007.IwaniecFaithful`. -/
def IwaniecTheorem2 : Prop := _root_.LeanLab.LPZ2007.IwaniecFaithful

/-- CONDITIONAL on main's cited leaf `LeanLab.LPZ2007.iwaniec_faithful`: Iwaniec 1974,
Theorem 2, page 97, as printed. -/
theorem iwaniecTheorem2 : IwaniecTheorem2 := by
  unfold IwaniecTheorem2
  exact _root_.LeanLab.LPZ2007.iwaniec_faithful

/-- ROUTE BRIDGE, proved: the faithful Iwaniec Theorem 2 implies the corrected region that
`eq25_major_of_integrated_modes`, and `IwB3Fix1122` for the Corollary 4.2 branch, consume. -/
theorem correctedRegion_of_theorem2 (h : IwaniecTheorem2) : CorrectedRegion :=
  correctedRegion_of_faithful h

/-- The route input as consumed, from the cited faithful theorem. CONDITIONAL ON
`iwaniecTheorem2` only, which rests on main's cited leaf `iwaniec_faithful`. -/
theorem correctedRegion_of_theorem2_wired : CorrectedRegion :=
  correctedRegion_of_theorem2 iwaniecTheorem2

/-- Consumer 1. `Eq25Split.eq25_major_to_R3` with the faithful input in place of `iwaniec`.
The conclusion is the statement of `eq25_major_to_R3`, character for character. -/
theorem eq25_major_to_R3_faithful (h : IwaniecTheorem2) :
    ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
      ‖RMpp k X P N - ((∑ ν ∈ tuples k ⌊Lp X⌋₊,
          ((N - pow2sum ν : ℕ) : ℝ) * sing (N - pow2sum ν) : ℝ) : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  exact eq25_major_of_integrated_modes jutila (correctedRegion_of_theorem2 h)
    eq25_integer_mode_expansion

end LeanLab.LPZ2007.IwaniecFaithful
