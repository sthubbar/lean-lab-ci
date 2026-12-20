/-
BHP1997, P0069 page 52 display 5.22, split of the open leaf `route1129_leaf_522` of
Route1129ConditionIvSpecific.lean. This file holds the two LEAF statements that the branch
free-nv-13/task11054 had added as inline `have ... := by sorry` subgoals inside the existing
proof of `route1129_leaf_522`; they are moved here as LEAF declarations and the existing step is
proved from them in Route1129ConditionIvSpecific.lean with its statement unchanged.

The Perron integral `H(y)` and the Dirichlet polynomial `G(s)` of route1129G and route1129H are
written out in full below, so this module stays below Route1129ConditionIvSpecific.lean in the
import graph and defines no new declaration other than the two LEAF statements.

Paper: Baker, Harman and Pintz 1997, P0069 page 52, displays 5.20 to 5.23. The first LEAF is the
integrability of the squared norm of `z H(y) - sum_{m in J, y <= m <= y+yz} v / L'`: `z H(y)` is
a compact-segment parametric integral of a continuous integrand in `y` on the positive reals and
the window sum is a bounded step function of `y`. The second LEAF is the mean square bound
display 5.22 itself, `int ||z H(y) - sum v / L'||^2 <= C (qQ)^2 Y (log x)^(-A)`, from 5.20 and
5.21, the local density hypothesis hDpre and the bounded family. Both are open analytic inputs;
the first is elementary, the second is HARD.

No new definition. No existing statement touched.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1121UpslackRoute

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
open MeasureTheory

set_option maxHeartbeats 2000000

/-- LEAF: P0069 page 52 display 5.22, integrability clause: for the specific upper family
`(v / D) b1`, `z * H(y)` is the compact-segment Perron integral of the Dirichlet polynomial
`G` and the window sum over `J` with `y <= m <= y + y z` is a bounded step function of `y`, so
the squared norm of their difference is interval integrable on `[Y/2, 3Y]`. The Perron
integral `route1129H` and `route1129G` of Route1129ConditionIvSpecific are written out in full
here. MEDIUM. -/
theorem route1129_leaf_522_integrable
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ x : ℝ, ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        IntervalIntegrable (fun y => ‖z * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              (∑ m ∈ rightInterval ε x,
                (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  sorry

/-- LEAF: P0069 page 52 display 5.22, "and consequently", from 5.20 and 5.21: the mean square
over `y` of `z H(y) - sum_{m in J, y <= m <= y+yz} v / L'` is at most
`C (q Q)^2 Y (log x)^(-A)`, with the local density hypothesis hDpre on `D` and the specific
upper family `(v / D) b1`. The Perron integral `route1129H` and `route1129G` of
Route1129ConditionIvSpecific are written out in full here. HARD. -/
theorem route1129_leaf_522_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖z * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                  ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
                    (∑ m ∈ rightInterval ε x,
                      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
                ∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

end LeanLab.BHP1997.DecompC165d
