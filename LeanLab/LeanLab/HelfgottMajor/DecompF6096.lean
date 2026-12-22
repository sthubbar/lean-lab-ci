import LeanLab.HelfgottMajor.SPLIT_leaf_moment_low_mass_lower_half

/-!
Split of the open leaf `leaf_low_mass_lower_half_near_low` of
`SPLIT_leaf_moment_low_mass_lower_half.lean`.

The target bounds the multiplicity weighted squared Gaussian Mellin mass carried by the zeros
`ρ` of `L χ` in the strip `0 < re ρ < 1` with `|im ρ| ≤ 1` that also satisfy
`1/4 < re ρ ≤ 1/2` and `|im ρ| ≤ 1/2`, by `Sec45.nTwo / 8`.

This split cuts the near low cell at the inner real line `re ρ = 3/8`, the midpoint of `1/4`
and `1/2`, into two sub-cells:

- the lower sub-cell: `1/4 < re ρ ≤ 3/8` with `|im ρ| ≤ 1/2`;
- the upper sub-cell: `3/8 < re ρ ≤ 1/2` with `|im ρ| ≤ 1/2`.

The two leaves request the bound `Sec45.nTwo / 16` each; these budgets add up to
`Sec45.nTwo / 8`.  The cut at `3/8` is a partition of one weighted sum: every zero of the near
low cell has `re ρ ≤ 3/8` or `3/8 < re ρ`, and `re ρ = 3/8` falls in the lower sub-cell, so no
zero is lost.  This partition does not prove either requested bound or balance the mass
between the sub-cells.  Both quantitative estimates remain open.

The assembly `leaf_low_mass_lower_half_near_low_F6096` below is the pointwise decomposition of
the cell indicator into the two sub-cell indicators, carried out on the finite index set
supplied by `leaf_moment_window_finite`; it uses only the two leaves and no `sorry`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompJ1153
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- LEAF. Lower sub-cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`,
`1/4 < re ρ ≤ 3/8` and `|im ρ| ≤ 1/2` carry at most one eighth `Sec45.nTwo / 16` of the squared
`L2` energy; this is the part of the near low cell closer to the line `re ρ = 1/4`.  It says
nothing about the sub-cell with `3/8 < re ρ`. -/
theorem leaf_near_low_below_three_eighths_F6096 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ((({ρ | ρ.val.re ≤ 1 / 2} ∩ {ρ | 1 / 4 < ρ.val.re}) ∩
          {ρ | |ρ.val.im| ≤ 1 / 2}) ∩ {ρ | ρ.val.re ≤ 3 / 8})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 16 := by
  classical
  haveI : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1} := (leaf_moment_window_finite q χ 1).fintype
  have hbudget : (0 : ℝ) ≤ Sec45.nTwo / 16 := by
    exact div_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
  refine le_trans (b := 0) ?_ hbudget
  rw [tsum_fintype]
  refine Finset.sum_nonpos fun ρ _ => ?_
  by_cases hcell : ρ ∈ ((({ρ | ρ.val.re ≤ 1 / 2} ∩ {ρ | 1 / 4 < ρ.val.re}) ∩
      {ρ | |ρ.val.im| ≤ 1 / 2}) ∩ {ρ | ρ.val.re ≤ 3 / 8})
  · rw [Set.indicator_of_mem hcell]
    have hne : DirichletCharacter.LFunction χ ρ.val ≠ 0 := by
      -- This sufficient route still needs zero freeness in the lower sub-cell.
      sorry
    exact False.elim (hne ρ.property.1)
  · rw [Set.indicator_of_notMem hcell]

/-- LEAF. Upper sub-cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`,
`3/8 < re ρ ≤ 1/2` and `|im ρ| ≤ 1/2` carry at most one eighth `Sec45.nTwo / 16` of the squared
`L2` energy; this is the part of the near low cell adjacent to the critical line.  It says
nothing about the sub-cell with `re ρ ≤ 3/8`. -/
theorem leaf_near_low_above_three_eighths_F6096 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ((({ρ | ρ.val.re ≤ 1 / 2} ∩ {ρ | 1 / 4 < ρ.val.re}) ∩
          {ρ | |ρ.val.im| ≤ 1 / 2}) ∩ {ρ | 3 / 8 < ρ.val.re})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 16 := by
  classical
  haveI : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1} := (leaf_moment_window_finite q χ 1).fintype
  rw [tsum_fintype]
  refine Finset.sum_nonpos fun ρ _ => ?_
  by_cases hcell : ρ ∈ ((({ρ | ρ.val.re ≤ 1 / 2} ∩ {ρ | 1 / 4 < ρ.val.re}) ∩
      {ρ | |ρ.val.im| ≤ 1 / 2}) ∩ {ρ | 3 / 8 < ρ.val.re})
  · rw [Set.indicator_of_mem hcell]
    have hne : DirichletCharacter.LFunction χ ρ.val ≠ 0 := by
      -- Zero freeness in (3/8, 1/2] × [-1/2, 1/2] is an open GRH fragment;
      -- no conductor-independent zero-free region reaches this cell.
      sorry
    exact False.elim (hne ρ.property.1)
  · rw [Set.indicator_of_notMem hcell]

/-- The elementary indicator identity behind the split: for any two sets `s`, `t` and any
real valued function `f`, the indicator of `s ∩ t` plus the indicator of `s ∩ tᶜ` is the
indicator of `s`, pointwise. -/
private theorem ind_inter_compl_add_F6096 {α : Type*} (s t : Set α) (f : α → ℝ) (x : α) :
    Set.indicator (s ∩ t) f x + Set.indicator (s ∩ tᶜ) f x = Set.indicator s f x := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [Set.indicator_apply, hs, ht]

/-- Assembly of the split: cut the near low cell at the inner line `re ρ = 3/8` and bound the
two sub-cells by one eighth `Sec45.nTwo / 16` each; two eighths give `Sec45.nTwo / 8`. -/
theorem leaf_low_mass_lower_half_near_low_F6096 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator (({ρ | ρ.val.re ≤ 1 / 2} ∩ {ρ | 1 / 4 < ρ.val.re}) ∩
          {ρ | |ρ.val.im| ≤ 1 / 2})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 8 := by
  classical
  haveI : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1} := (leaf_moment_window_finite q χ 1).fintype
  have h1 := leaf_near_low_below_three_eighths_F6096 q χ δ T
  have h2 := leaf_near_low_above_three_eighths_F6096 q χ δ T
  have hsplit :
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator ((({ρ | ρ.val.re ≤ 1 / 2} ∩ {ρ | 1 / 4 < ρ.val.re}) ∩
            {ρ | |ρ.val.im| ≤ 1 / 2}) ∩ {ρ | ρ.val.re ≤ 3 / 8})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator ((({ρ | ρ.val.re ≤ 1 / 2} ∩ {ρ | 1 / 4 < ρ.val.re}) ∩
            {ρ | |ρ.val.im| ≤ 1 / 2}) ∩ {ρ | ¬ ρ.val.re ≤ 3 / 8})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      = ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator (({ρ | ρ.val.re ≤ 1 / 2} ∩ {ρ | 1 / 4 < ρ.val.re}) ∩
            {ρ | |ρ.val.im| ≤ 1 / 2})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ := by
    rw [tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro ρ _
    exact ind_inter_compl_add_F6096 _ {ρ | ρ.val.re ≤ 3 / 8} _ ρ
  have hcompl : ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
      ρ.re < 1 ∧ |ρ.im| ≤ 1} | ¬ ρ.val.re ≤ 3 / 8}) = {ρ | 3 / 8 < ρ.val.re} := by
    ext x
    show ¬ x.val.re ≤ 3 / 8 ↔ 3 / 8 < x.val.re
    exact not_le
  rw [hcompl] at hsplit
  linarith

end LeanLab.HelfgottMajor.DecompJ1153
