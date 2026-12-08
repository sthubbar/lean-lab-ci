import LeanLab.HelfgottMajor.SPLIT_leaf_moment_low_mass_lower_half

/-!
Split of the open leaf `leaf_low_mass_lower_half_far_high` of
`SPLIT_leaf_moment_low_mass_lower_half.lean`.

The target bounds the multiplicity weighted squared Gaussian Mellin mass carried by the zeros
`ρ` of `L χ` in the strip `0 < re ρ < 1` with `|im ρ| ≤ 1` that also satisfy
`re ρ ≤ 1 / 4` and `1 / 2 < |im ρ|`, by `Sec45.nTwo / 8`.

This split cuts the far high cell at the inner real line `re ρ = 1 / 8`, into two sub-cells:

- the left sub-cell: `re ρ ≤ 1 / 8` with `1 / 2 < |im ρ|`;
- the right sub-cell: `1 / 8 < re ρ ≤ 1 / 4` with `1 / 2 < |im ρ|`.

Each sub-cell is one leaf and carries one sixteenth `Sec45.nTwo / 16` of the squared `L2`
energy.  The two sixteenths add up to `Sec45.nTwo / 8`.  The cut is a partition of one
weighted sum.  The equality `re ρ = 1 / 8` falls in the left sub-cell, so no zero is lost.

The assembly `leaf_low_mass_lower_half_far_high_F7035` is the pointwise decomposition of the
far high indicator into the two sub-cell indicators, carried out on the finite index set
supplied by `leaf_moment_window_finite`.  It uses only the three leaves and has no `sorry`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompJ1153
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- LEAF. Indicator decomposition.  On the finite zero window, the weighted mass of the far
high cell with `re ρ ≤ 1 / 8` plus the weighted mass with `1 / 8 < re ρ` equals the weighted
mass of the whole far high cell.  This is the exact partition used by the assembly. -/
theorem far_high_real_split_F7035 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ : ℝ)
    [Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1}] :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 2 < |ρ.val.im|}) ∩
          {ρ | ρ.val.re ≤ 1 / 8})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 2 < |ρ.val.im|}) ∩
            {ρ | ¬ ρ.val.re ≤ 1 / 8})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      = ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 2 < |ρ.val.im|})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ := by
  classical
  rw [tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ρ _
  by_cases hs : ρ.val.re ≤ 1 / 8 <;>
    simp [Set.indicator, hs, and_or_left, and_or_right]

/-- LEAF. Left real sub-cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`,
`re ρ ≤ 1 / 8` and `1 / 2 < |im ρ|` carry at most one sixteenth `Sec45.nTwo / 16` of the
squared `L2` energy.  This is the part of the far high cell closer to the real axis. -/
theorem leaf_far_high_left_of_one_eighth_F7035 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 2 < |ρ.val.im|}) ∩
          {ρ | ρ.val.re ≤ 1 / 8})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 16 := by
  sorry

/-- LEAF. Right real sub-cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`,
`1 / 8 < re ρ ≤ 1 / 4` and `1 / 2 < |im ρ|` carry at most one sixteenth
`Sec45.nTwo / 16` of the squared `L2` energy.  This is the part of the far high cell
closer to the critical line. -/
theorem leaf_far_high_right_of_one_eighth_F7035 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 2 < |ρ.val.im|}) ∩
          {ρ | 1 / 8 < ρ.val.re})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 16 := by
  sorry

/-- Assembly of the split.  Cut the far high cell at the inner line `re ρ = 1 / 8` and
bound the two sub-cells by one sixteenth `Sec45.nTwo / 16` each.  The two sixteenths give
`Sec45.nTwo / 8`. -/
theorem leaf_low_mass_lower_half_far_high_F7035 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 2 < |ρ.val.im|})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 8 := by
  classical
  haveI : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1} := (leaf_moment_window_finite q χ 1).fintype
  have hsplit := far_high_real_split_F7035 q χ δ
  have hleft := leaf_far_high_left_of_one_eighth_F7035 q χ δ T
  have hright := leaf_far_high_right_of_one_eighth_F7035 q χ δ T
  have hcompl : ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
      ρ.re < 1 ∧ |ρ.im| ≤ 1} | ¬ ρ.val.re ≤ 1 / 8}) = {ρ | 1 / 8 < ρ.val.re} := by
    ext x
    show ¬ x.val.re ≤ 1 / 8 ↔ 1 / 8 < x.val.re
    exact not_le
  rw [hcompl] at hsplit
  linarith

end LeanLab.HelfgottMajor.DecompJ1153
