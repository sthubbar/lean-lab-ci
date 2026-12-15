/-
P0045 Languasco, Pintz, Zaccagnini 2007, (3) p.3: the circle method identity behind
`R''_k(N) = R''_𝔐(N) + R''_𝔪(N) + O(N L^{k−1/2} log log N)`.

Unit U-1225, T1 PROVE, PC run 20261020T1203Z-6833.

Source: P0045 preprint p.3. With `S(α) = Σ_{m ≤ X} Λ(m) e(mα)` and `G(α) = Σ_{ν ≤ L'} e(2^ν α)`,
`∫_{Q⁻¹}^{1+Q⁻¹} S² G^k e(−Nα) dα` counts the representations with every `ν ≤ L' = L − √L`;
(3) adds the error from the `ν` in `(L', L]`.

What is here, PROVED unconditional unless said:
* `int_e`: `∫_a^{a+1} e(nx) dx = [n = 0]` for every integer `n` and real `a`.
* `Gx_pow`: `G(α)^k = Σ_{ν ∈ [1, L']^k} e((2^{ν₁} + ... + 2^{ν_k}) α)`.
* `circle_identity`: `∫_a^{a+1} S² G^k e(−Nα) dα = R'_k(N)`, the count with `ν ∈ [1, L']^k`,
  `Rpp'`, for every `a`.
* `majorArcs_subset`: for `P > 0` and `P(P + 1) ≤ X` the major arcs lie in `[P/X, 1 + P/X]`;
  `prange_ok`: this holds for `X ≥ 64` and `P ∈ [X^0.4, X^0.41]`.
* `split_identity`: `R''_𝔐(N) + R''_𝔪(N) = R'_k(N)` under that condition.
* `TailBound`: `|R''_k(N) − R'_k(N)| ≪ N L^{k−1/2} log log N`, the part of (3) that the paper
  takes from the bound `R(n) ≪ n log log n`. `eq3_of_tail`: `TailBound → Eq3`, so the cited (3) is
  replaced by this purely arithmetic input. CONDITIONAL ON `TailBound`, as an implication.
* `RgUpper`: the classical bound quoted on p.3, every `R_X(n)` with `n ≤ N` is `≤ C N log log N`
  for `N ≥ 16`, cited. `tail_of_rgUpper`: `RgUpper → TailBound`, by `R''_k − R'_k` as a sum over
  `ν ∈ [1,L]^k \ [1,L']^k`, at most `⌊L⌋^k − ⌊L'⌋^k ≤ 2k L^{k−1/2}` such `ν`, `pow_sub_pow_le`.
* `eq3_of_rgUpper`: the cited (3) now follows from `RgUpper` alone.
* `mainJ_twoC0_of_inputs`: the repaired P0045 Theorem, constant `2c₀ C(k, N)`, from three
  classical inputs: `RgUpper`, the minor arc sup bound `MinorBound` and the repaired (25).

KNOWN mathematics. AI wrote this Lean code. Checked only by the Lean kernel.
Binary Goldbach is OPEN; nothing here is Goldbach.
-/
import Mathlib
import LeanLab.LPZ2007.MinorBessel
import LeanLab.LPZ2007.MainSigma
import LeanLab.LPZ2007.Eq3ReduceCore839

namespace LeanLab.LPZ2007.Eq3Reduce

open Finset Real MeasureTheory LeanLab.LPZ2007 LeanLab.LPZ2007.MinorBessel
open LeanLab.LPZ2007.ExceptionalOfSup
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

/-- **The repaired P0045 Theorem on `J(X)`**, constant `2c₀ C(k, N)`, as an implication from
three classical inputs: `RgUpper`, the minor arc sup bound `MinorBound` and the repaired (25). -/
theorem mainJ_twoC0_of_inputs (hR : RgUpper) (hm : MinorBound)
    (h25 : Eq25C (fun k N => twoC0 * Ckn k N)) : MainJ_twoC0 :=
  mainJ_twoC0_of_minorBound (eq3_of_rgUpper hR) hm h25

end

end LeanLab.LPZ2007.Eq3Reduce
