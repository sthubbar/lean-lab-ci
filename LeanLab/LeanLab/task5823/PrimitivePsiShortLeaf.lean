/-
P0088 Kumchev and Liu 2007, arXiv 0801.0130, page 15, the assertion behind hypothesis
(A1.2) of page 5: a short interval form of the Siegel-Walfisz bound, which the paper says
can be established by the same methods as Huxley's method on primes in short intervals.
No proof is printed there.

Open Math OS repair of the rejected branch free-nv-4/task5823, OMOS lomos
20261208T1421Z, gate lmerge 20261204T0357Zw. The branch added a blocked step inline in
KumchevLiu2007/SPLIT_thetaChi_short.lean, inside the proof of primitive_psi_short, as
`have h_blocked : False := by sorry`, so that existing file went from 2 unproved steps to
3 and the gate rejected the branch (count in changed files 2 before, 3 after). An
existing file may never gain one, so the step is stated here as its own LEAF and the
declaration of the existing file is proved from it. No existing statement changed, and
the existing file now carries one such step fewer than main.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Split1122A12Corr

namespace LeanLab.Task5823

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, the cited short interval Siegel-Walfisz theorem for primitive
nonprincipal characters, by the methods of Huxley 1972 and Huxley 1975, Acta Arith. 26: for
chi primitive and nonprincipal of conductor d at most (log X)^B, the sum of Lambda(m) chi(m)
over [u, v) in the window [X - Y, X), Y = X^(7/12 + eps/2), is at most C Y (log X)^(-A). The
proof combines the truncated explicit formula for psi(x, chi), Huxley's zero density estimate
of exponent 12/5 for L(s, chi), the Vinogradov-Korobov zero free region and Siegel's theorem
for a possible exceptional real zero, which makes C ineffective. Class HARD, citation wall. -/
theorem primitive_psi_short_leaf :
    ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log X ^ B →
      ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive → ψ ≠ 1 → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * ψ m)‖ ≤
          C * windowY X ε * Real.log X ^ (-A) := by
  sorry

end LeanLab.Task5823
