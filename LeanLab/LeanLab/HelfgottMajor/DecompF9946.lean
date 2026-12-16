import LeanLab.HelfgottMajor.SPLIT_leaf_moment_low_mass_lower_half

/-!
Split of the open leaf `leaf_low_mass_lower_half_far_high` of
`SPLIT_leaf_moment_low_mass_lower_half.lean`.

The target bounds the multiplicity weighted squared Gaussian Mellin mass carried by the zeros
`ρ` of `L χ` in the strip `0 < re ρ < 1` with `|im ρ| ≤ 1` that also satisfy `re ρ ≤ 1/4`
and `1/2 < |im ρ|`, by one quarter `Sec45.nTwo / 8` of the squared `L2` energy; this is the
far cell of the lower half, on the side of the real cut away from the critical line and at a
height above `1/2`.

This split cuts the far high cell at the inner real line `re ρ = 1/8`, the midpoint of `0`
and `1/4`, into two sub-cells:

- the lower sub-cell: `re ρ ≤ 1/8` with `1/2 < |im ρ|`;
- the upper sub-cell: `1/8 < re ρ ≤ 1/4` with `1/2 < |im ρ|`.

The two leaves request the bound `Sec45.nTwo / 16` each; these budgets add up to
`Sec45.nTwo / 8`.  The cut at `1/8` is a partition of one weighted sum: every zero of the far
high cell has `re ρ ≤ 1/8` or `1/8 < re ρ`, and `re ρ = 1/8` falls in the lower sub-cell, so no
zero is lost.  Both quantitative estimates remain open.

The assembly `leaf_low_mass_lower_half_far_high_F9946` below is the pointwise decomposition of
the far high cell indicator into the two sub-cell indicators, carried out on the finite index
set supplied by `leaf_moment_window_finite`; it uses only the two leaves and no `sorry`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompJ1153
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- LEAF. Lower far-high sub-cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`,
`re ρ ≤ 1/8` and `1/2 < |im ρ|` carry at most one sixteenth `Sec45.nTwo / 16` of the squared
`L2` energy; this is the part of the far high cell closest to the imaginary axis, furthest
from the critical line.  It says nothing about the sub-cell with `1/8 < re ρ`. -/
theorem leaf_far_high_below_one_eighth_F9946 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | 1 / 2 < |ρ.val.im|})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 16 := by
  sorry

/-- LEAF. Upper far-high sub-cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`,
`1/8 < re ρ ≤ 1/4` and `1/2 < |im ρ|` carry at most one sixteenth `Sec45.nTwo / 16` of the
squared `L2` energy; this is the part of the far high cell adjacent to the line `re ρ = 1/4`.
It says nothing about the sub-cell with `re ρ ≤ 1/8`. -/
theorem leaf_far_high_above_one_eighth_F9946 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩
          {ρ | 1 / 2 < |ρ.val.im|})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 16 := by
  sorry

/-- Assembly of the split: cut the far high cell `re ρ ≤ 1/4`, `1/2 < |im ρ|` at the inner
line `re ρ = 1/8` and bound the two sub-cells by one sixteenth `Sec45.nTwo / 16` each; two
sixteenths give one quarter `Sec45.nTwo / 8`. -/
theorem leaf_low_mass_lower_half_far_high_F9946 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 2 < |ρ.val.im|})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 8 := by
  classical
  haveI : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1} := (leaf_moment_window_finite q χ 1).fintype
  have h₁ := leaf_far_high_below_one_eighth_F9946 q χ δ T
  have h₂ := leaf_far_high_above_one_eighth_F9946 q χ δ T
  have hsum :
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | 1 / 2 < |ρ.val.im|})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩
            {ρ | 1 / 2 < |ρ.val.im|})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      = ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 2 < |ρ.val.im|})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ := by
    rw [tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ρ _ => _)
    intro ρ _
    have h₁ : Set.indicator ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | ρ.val.re ≤ 1 / 8} ∩
        {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1} | 1 / 2 < |ρ.val.im|}) _ ρ +
        Set.indicator (({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
              0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | ρ.val.re ≤ 1 / 4} ∩
            {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
              |ρ.im| ≤ 1} | 1 / 8 < ρ.val.re}) ∩
          {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
            |ρ.im| ≤ 1} | 1 / 2 < |ρ.val.im|}) _ ρ =
        Set.indicator ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
              0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | ρ.val.re ≤ 1 / 4} ∩
          {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
            |ρ.im| ≤ 1} | 1 / 2 < |ρ.val.im|}) _ ρ := by
      by_cases him : 1 / 2 < |ρ.val.im| <;>
        by_cases h₈ : ρ.val.re ≤ 1 / 8 <;>
          by_cases h₄ : ρ.val.re ≤ 1 / 4 <;>
            simp [Set.indicator_apply, him, h₈, h₄] <;>
            norm_num <;>
            (try { linarith }) <;>
            (try {
              have h₄' : ρ.val.re ≤ 1 / 4 := by linarith [h₈]
              contradiction
            })
    exact h₁
  calc
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 2 < |ρ.val.im|})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | 1 / 2 < |ρ.val.im|})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
        + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
            |ρ.im| ≤ 1},
          Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩
              {ρ | 1 / 2 < |ρ.val.im|})
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
              ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) := by rw [hsum]
    _ ≤ Sec45.nTwo / 16 + Sec45.nTwo / 16 := by linarith [h₁, h₂]
    _ = Sec45.nTwo / 8 := by norm_num

end LeanLab.HelfgottMajor.DecompJ1153
