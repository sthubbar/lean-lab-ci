import LeanLab.LPZ2007.SPLIT_iwaniec_faithful
import LeanLab.LPZ2007.SPLIT_leaf_isRealChar
import LeanLab.LPZ2007.IwaniecSimplicity939

/-!
Split of `leaf_order_eq_one` in `LeanLab.LPZ2007.SPLIT_iwaniec_faithful`.
The three leaves separate the realness of the exceptional character, the reality
of its zero, and the nonvanishing of the derivative at a real zero of a real
character; the assembly derives the analytic order from the derivative criterion.

AI wrote this Lean code. Goldbach is open.
-/

noncomputable section

namespace LeanLab.LPZ2007

namespace IwaniecFaithful

/-- LEAF: step one, a nonprincipal character modulo `q ≥ 3` with a zero in the
exceptional region is real valued.
CONDITIONAL ON leaf_distinct_chars_no_zeros. -/
theorem leaf_exceptional_char_real {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    ∀ a, (χ a).im = 0 := by
  exact LeanLab.LPZ2007.leaf_isRealChar_split hq χ ρ hχ hre hzero

/-- LEAF: step two, a zero of a nonprincipal character in the exceptional region
is real, so its imaginary part is zero. -/
theorem leaf_exceptional_zero_real {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    ρ.im = 0 := by
  sorry

/-- LEAF: step three, at a real zero in the exceptional region of a real valued
nonprincipal character, the derivative of the L function does not vanish. -/
theorem leaf_real_zero_deriv_ne_zero {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hreal : ∀ a, (χ a).im = 0) (him : ρ.im = 0)
    (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    deriv (Lfun χ) ρ ≠ 0 := by
  exact real_exceptional_zero_deriv_ne_zero_t939 hq χ ρ hχ hreal him hre hzero

/-- Assembly of the three leaves into the sealed statement. -/
theorem leaf_order_eq_one_split {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    analyticOrderNatAt (Lfun χ) ρ = 1 := by
  haveI : NeZero q := ⟨by omega⟩
  have hq0 : q ≠ 0 := by omega
  have hreal : ∀ a, (χ a).im = 0 :=
    leaf_exceptional_char_real hq χ ρ hχ hre hzero
  have him : ρ.im = 0 :=
    leaf_exceptional_zero_real hq χ ρ hχ hre hzero
  have hderiv : deriv (Lfun χ) ρ ≠ 0 :=
    leaf_real_zero_deriv_ne_zero hq χ ρ hχ hreal him hre hzero
  have hLfun : Lfun χ = DirichletCharacter.LFunction (N := q) χ := by
    funext s
    simp [Lfun, hq0]
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction (N := q) χ) :=
    DirichletCharacter.differentiable_LFunction (N := q) hχ
  have hanalytic : AnalyticAt ℂ (Lfun χ) ρ := by
    rw [hLfun]
    exact hdiff.analyticAt ρ
  have horder : analyticOrderAt (Lfun χ) ρ = 1 :=
    hanalytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hderiv
  rw [analyticOrderNatAt, horder]
  rfl

end IwaniecFaithful

end LeanLab.LPZ2007
