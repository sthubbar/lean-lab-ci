/-
P0069 Baker Harman Pintz 1997, page 43 display 5.2. WIRING file, AI wrote the Lean code.
Goldbach is OPEN; nothing here changes that.

Two files of the same burst each state display 5.2 for the principal character and the full
sum over J:

* `Fable1129M1Lemma34.Full52Paper ε b`, with lower height `exp(L^(1/3))`;
* `Fable1129M1Cut.Full52 ε κ b`, with lower height `exp(κ L^(1/3))`.

At `κ = 1` they differ only by the factor `1 * Real.log x ^ (1/3)`. This file proves
`full52Paper_iff : Full52Paper ε b ↔ Full52 ε 1 b` and restates the four Lemma 34 family
theorems of `Fable1129M1Lemma34` and `Fable1129M1Lemma34Three` as `Full52 ε 1 <family>`.

No sorry, no definition, no LEAF in this file. The four corollaries inherit the open leaves
of the theorems they restate.

WIRING GAP, stated plainly: everything here is at `κ = 1`, the paper's height `T0`.
`Fable1129M1Cut.prefix52_of_full52` needs `Full52 ε (1/2) b`, the LOWER height
`exp(L^(1/3)/2)`, and `Fable1129M1Cut.full52_mono` goes only from small `κ` to large. So these
corollaries do NOT feed `prefix52_of_full52`. The gap stays open until the lab Lemma 34
theorem `DecompC165d.upD52_lemma34_52` is restated at the lower height.
-/
import LeanLab.BHP1997.Fable1129M1Cut
import LeanLab.BHP1997.Fable1129M1Lemma34Three

namespace LeanLab.BHP1997.Fable1129M1Bridge
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Kept
open Fable1129M1Lemma34 (Full52Paper)
open Fable1129M1Cut (Full52)
open scoped BigOperators
open MeasureTheory

/-- P0069 page 43 display 5.2, full sum over J: the two lab statements of it agree at the
paper's lower height `T0 = exp(L^(1/3))`, that is at `κ = 1`. -/
theorem full52Paper_iff {ε : ℝ} {b : ℝ → ℕ → ℝ} : Full52Paper ε b ↔ Full52 ε 1 b := by
  unfold Fable1129M1Lemma34.Full52Paper Fable1129M1Cut.Full52
  simp only [one_mul]

/-- `Fable1129M1Lemma34.full52_kept_sieve` restated as `Full52 ε 1`: P0069 page 50 display
5.15 first term with page 49 Lemma 34, display 5.2 at the paper's height `κ = 1` for
`ψ(m, Z^c1)`. Same hypotheses and same open leaves as the theorem it restates. -/
theorem full52_one_kept_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    Full52 ε 1 (fun x m =>
      upperRough m (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :=
  full52Paper_iff.mp (Fable1129M1Lemma34.full52_kept_sieve h4 h9 hε hε8)

/-- `Fable1129M1Lemma34.full52_kept_prime_sieve` restated as `Full52 ε 1`: display 5.2 at the
paper's height `κ = 1` for `Σ_{p1 n2 = m} ψ(n2, Z^c1)`, P0069 pages 49 to 50. -/
theorem full52_one_kept_prime_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    Full52 ε 1 (oneSieve ε) :=
  full52Paper_iff.mp (Fable1129M1Lemma34.full52_kept_prime_sieve h4 h9 hε hε8)

/-- `Fable1129M1Lemma34.full52_kept_D_sieve` restated as `Full52 ε 1`: display 5.2 at the
paper's height `κ = 1` for `Σ_D ψ(m/(p1 p2), Z^c1)`, P0069 page 51. -/
theorem full52_one_kept_D_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    Full52 ε 1 (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε) :=
  full52Paper_iff.mp (Fable1129M1Lemma34.full52_kept_D_sieve h4 h9 hε hε8)

/-- `Fable1129M1Lemma34Three.full52_kept_D_three_sieve` restated as `Full52 ε 1`: display 5.2
at the paper's height `κ = 1` for `Σ ψ(m/(p1 p2 p3), Z^c1)` over D with
`β1 + β2 + β3 ≤ 1/2 + θ2/4 - 2ε`, P0069 page 51. -/
theorem full52_one_kept_D_three_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    Full52 ε 1 (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) :=
  full52Paper_iff.mp (Fable1129M1Lemma34Three.full52_kept_D_three_sieve h4 h9 hε hε8)

end LeanLab.BHP1997.Fable1129M1Bridge
