/-
P0045 Languasco, Pintz, Zaccagnini 2007: the quoted bound `R(n) ≪ n log log n`, in the weak form
`RgUpper` used by `tail_of_rgUpper`, PROVED from the lab's own Selberg sieve.

Unit U-1226, T1 PROVE, PC run 20261020T1203Z-6833.

Route, all lab or Mathlib results:
* `Rg_le_T`: `R_X(n) ≤ T(n) = Σ_{m<n} Λ(m) Λ(n − m)`.
* `T_le`: `T(n) ≤ log² n · r(n) + 2 log n (ψ(n) − θ(n))`, prime pairs plus prime power terms, the
  second sum reflected by `m ↦ n − m`.
* `r(n) ≤ C N/log² N · ∏_{p ∣ n}(1 + 1/p)` for `1 ≤ n ≤ N`: the lab's `SchnirelmannGoldbach.S1u_holds`.
* `∏_{p ∣ n}(1 + 1/p) ≤ e^{13} log y` when `ω(n) ≤ y`: the lab's `Romanov.singProd_le_log`, with
  `y = max(⌊log₂ N⌋, 2)` since `2^{ω(n)} ≤ n`.
* `ψ(n) − θ(n) ≤ 2√n log n`: Mathlib's `Chebyshev.psi_sub_theta_le`; `log N ≤ 4 N^{1/4}`.
* `rgUpper : RgUpper`, PROVED unconditional. With Eq3Reduce, `eq3_proved : Eq3`, the cited (3) of
  P0045 is now a theorem, and `mainJ_twoC0_of_two_inputs`: the repaired P0045 Theorem is
  CONDITIONAL ON `MinorBound` and the repaired (25) only.

KNOWN mathematics. AI wrote this Lean code. Checked only by the Lean kernel.
Binary Goldbach is OPEN; this is an UPPER bound for the number of representations.
-/
import Mathlib
import LeanLab.LPZ2007.Eq3Reduce
import LeanLab.SchnirelmannGoldbach.S1.Final
import LeanLab.Romanov.SingProd
import LeanLab.LPZ2007.RgUpperCore839

namespace LeanLab.LPZ2007.RgUpperProof

open Finset Real LeanLab.LPZ2007 LeanLab.LPZ2007.Eq3Reduce LeanLab.LPZ2007.MinorBessel
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

/-- **The repaired P0045 Theorem on `J(X)`**, constant `2c₀ C(k, N)`, CONDITIONAL ON two inputs
only: the minor arc sup bound `MinorBound`, from the paper's Lemma 6.3, and the repaired (25),
the major arc analysis. -/
theorem mainJ_twoC0_of_two_inputs (hm : MinorBound)
    (h25 : Eq25C (fun k N => twoC0 * Ckn k N)) : MainJ_twoC0 :=
  mainJ_twoC0_of_inputs rgUpper hm h25

end

end LeanLab.LPZ2007.RgUpperProof
