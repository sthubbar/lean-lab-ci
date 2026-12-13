/-
The Polya-Vinogradov input of Wu page 121.
Split of the MEDIUM LEAF `leaf_wu_hb_S_long_variable`, Split118WuR2DyadicHBS.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 121, the case "il existe au moins un k' tel
que N_k' at least y log^(-6A - lambda - 68) x". ROUTE BURST burst-20261212, session S2, KEEP GOING
on target Cai2002, branch claude/Cai2002-S2-b1212-p2, stacked on claude/Cai2002-S2-b1212. See
notes/burst-20261212/Cai2002-S2-b1212-p2.md.

* LEAF `leaf_wu_hb_pv_interval`, class EASY, cited: Wu [17], the Polya-Vinogradov inequality for
  a primitive character mod f, and its partial summation against log n, "Par sommation par
  parties et l'inegalite de Polya-Vinogradov".

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBDefs

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993 page 121, citing [17] for the Polya-Vinogradov inequality: for a primitive
chi mod f, f at least 2, every sum of chi(n) over an interval a < n at most b of integers is at
most C sqrt f log f, and by partial summation against log n the sum of chi(n) log n is at most
C sqrt f log f (1 + log (b + 1)). Class EASY, a cited classical bound. -/
theorem leaf_wu_hb_pv_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ), 2 ≤ f → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive →
      ∀ a b : ℕ,
        ‖∑ n ∈ Ioc a b, χ (n : ZMod f)‖ ≤ C * Real.sqrt f * Real.log f ∧
        ‖∑ n ∈ Ioc a b, χ (n : ZMod f) * (Real.log n : ℂ)‖ ≤
          C * Real.sqrt f * Real.log f * (1 + Real.log (b + 1)) := by
  sorry

end LeanLab.Cai2002
