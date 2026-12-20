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
5.21, the local density hypothesis hDpre and the bounded family. The integrability clause follows
from continuity and boundedness on the window. The mean square bound remains open.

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
  clear hc hDc
  intro x q _ _ z _ _
  let Y := x ^ (11 / 20 + ε)
  by_cases hY : 0 < Y
  swap
  · have hfloor : ⌊2 * Y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hempty : rightInterval ε x = ∅ := by
      simp [rightInterval, show ⌊2 * x ^ (11 / 20 + ε)⌋₊ = 0 from hfloor]
    simp [hempty]
  let a := Y / 2
  let b := 3 * Y
  let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let J := rightInterval ε x
  let s := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I
  let G := fun t : ℝ => ∑ m ∈ J,
    (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s t
  let H := fun y : ℝ => (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T)..T, G t * (y : ℂ) ^ s t)
  let c₀ := ((v / Real.log Y : ℝ) : ℂ)
  let W := fun y : ℝ => ∑ _m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c₀
  change IntervalIntegrable (fun y => ‖H y - W y‖ ^ 2) volume a b
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hG : Continuous G := by
    apply continuous_finsetSum
    intro m hm
    have hm₁ := (Finset.mem_Ioc.mp hm).1
    have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    exact continuous_const.div (hs.const_cpow (Or.inl hm₀))
      (fun _ => Complex.cpow_ne_zero_iff.2 (Or.inl hm₀))
  let F : ℝ → ℝ → ℂ := fun y t => G t * ((max y a : ℝ) : ℂ) ^ s t
  have hF : Continuous F.uncurry := by
    change Continuous (fun p : ℝ × ℝ => G p.2 * ((max p.1 a : ℝ) : ℂ) ^ s p.2)
    exact (hG.comp continuous_snd).mul
      (Continuous.cpow (by fun_prop) (hs.comp continuous_snd)
        (fun p => Complex.ofReal_mem_slitPlane.2 (ha.trans_le (le_max_right p.1 a))))
  have hH : ContinuousOn H (Set.Icc a b) := by
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF (-T) T
    have h' : Continuous (fun y : ℝ => (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, F y t)) := continuous_const.mul (continuous_const.mul h)
    refine h'.continuousOn.congr (fun y hy => ?_)
    simp only [H, F, max_eq_left hy.1]
  have hW : Measurable W := by
    have hrewrite : W = fun y : ℝ => ∑ m ∈ J,
        if y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z then c₀ else 0 := by
      funext y
      simp only [W, Finset.sum_filter]
    rw [hrewrite]
    exact Finset.measurable_sum J fun m _ =>
      Measurable.ite ((measurableSet_le measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add (measurable_id.mul_const z))))
        measurable_const measurable_const
  have hWb (y : ℝ) : ‖W y‖ ≤ ∑ m ∈ J, ‖c₀‖ := by
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have hmeas : AEStronglyMeasurable (fun y => H y - W y) (volume.restrict (Set.Icc a b)) :=
    (hH.aestronglyMeasurable measurableSet_Icc).sub hW.aestronglyMeasurable
  refine Integrable.of_bound ((continuous_pow 2).comp_aestronglyMeasurable hmeas.norm)
    ((M + ∑ m ∈ J, ‖c₀‖) ^ 2) ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc (fun y hy => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (hM y hy) (hWb y))) 2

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
