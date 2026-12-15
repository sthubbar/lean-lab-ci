/-
P0045 Languasco, Pintz, Zaccagnini 2007, Section 3 p.4: the minor arc bound
`S(α) ≪ X^{4/5} L⁴` on `𝔪`, PROVED from the lab's Vinogradov bound.

Unit U-1228, T1 PROVE, PC run 20261020T1203Z-6833.

Route:
* `minor_dirichlet`: every `α ∈ 𝔪` has a reduced `a/q` with `P < q ≤ X/P` and `|α − a/q| ≤ 1/q²`,
  by Dirichlet with `Q = ⌊X/P⌋`; a `q ≤ P` would put `α` on a major arc, since `P(P+1) ≤ X`.
* The lab's `PNTPort.Vinogradov.vinogradov_minor`, PROVED, gives
  `|S(α)| ≤ 300 (N/√q + N^{4/5} + √(Nq)) (1 + log N)⁴` with `N = ⌊X⌋`.
* `minorBound_proved : MinorBound`: with `P ≥ X^{0.4}`, `N/√q ≤ X/√P ≤ X^{4/5}` and
  `√(Nq) ≤ X/√P ≤ X^{4/5}`, so `|S(α)| ≤ 14400 X^{4/5} L⁴`. The paper cites its Lemma 6.3 for this.
* `eq7_proved`, `minorL2_proved`: the paper's (7) and its L² bound, PROVED unconditional.
* `mainJ_twoC0_of_eq25`: the repaired P0045 Theorem on `J(X)`, constant `2c₀ C(k, N)`,
  CONDITIONAL ON the repaired (25), the major arc analysis, ONLY.

KNOWN mathematics. AI wrote this Lean code. Checked only by the Lean kernel.
Binary Goldbach is OPEN; nothing here is Goldbach.
-/
import Mathlib
import LeanLab.LPZ2007.RgUpperProof
import LeanLab.PNTPort.Vinogradov.MinorArcs
import LeanLab.LPZ2007.MinorBoundCore839

namespace LeanLab.LPZ2007.MinorBoundProof

open Finset Real LeanLab.LPZ2007 LeanLab.LPZ2007.ExceptionalOfSup LeanLab.LPZ2007.MinorBessel

noncomputable section

/-- **The repaired P0045 Theorem on `J(X)`**, constant `2c₀ C(k, N)`, CONDITIONAL ON the repaired
(25) only, the major arc analysis. -/
theorem mainJ_twoC0_of_eq25 (h25 : Eq25C (fun k N => twoC0 * Ckn k N)) : MainJ_twoC0 :=
  RgUpperProof.mainJ_twoC0_of_two_inputs minorBound_proved h25

/-- The printed Theorem with the printed constant `C(k, N)`, CONDITIONAL ON the printed (25), which
F-0038 says is false; kept to show where the error enters. -/
theorem mainJ_of_eq25 (h25 : Eq25) : MainJ :=
  mainJC_of_sec5 Ckn RgUpperProof.eq3_proved eq7_proved h25

end

end LeanLab.LPZ2007.MinorBoundProof
