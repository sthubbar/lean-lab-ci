import LeanLab.HelfgottMajor.SPLIT_leaf_high_mass_bounded_height_le

/-!
Split of the open leaf `leaf_high_mass_absolute_box_le` of
`SPLIT_leaf_high_mass_bounded_height_le.lean`.

The target bounds the discrete Plancherel mass carried by the zeros `ρ` of `L χ` in the strip
`0 < re ρ < 1` with absolute height `1 < |im ρ| ≤ 100`, each zero weighted by its analytic
multiplicity and the squared Mellin norm of the Gaussian profile at `ρ`, by one quarter of
the log weighted energy `Sec45.nLog`.

This split cuts the absolute height box at height 50.  The low half `1 < |im ρ| ≤ 50` has the
smaller height range and the larger Mellin mass; the high half `50 < |im ρ| ≤ 100` has the
larger height range but exponentially smaller Mellin norm.  Each leaf is a sub-sum of the
target's sum, so neither leaf contains the target.  The assembly below is the pointwise
partition of the indicator of `1 < |im ρ| ≤ 100` into the indicators of the two halves, and
uses only the two leaves and no `sorry`.

Degenerate values: `T ≤ 1` makes every sum empty; a window holding no zero gives `0` on each
leaf's left against a positive right side; `δ = 0` changes nothing since the box is absolute;
a negative `δ` enters only through `|δ|` in `gaussianMellin`; no division by a variable
occurs, `2`, `4`, `8` and `50` are nonzero literals, and the only coercion is the
multiplicity, a natural number, cast to `ℝ`.  Splitting `Sec45.nLog / 4` into two eighths is
exact in `ℝ`, so the addition in the assembly loses nothing.
-/

namespace LeanLab.HelfgottMajor.DecompJ1153
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- LEAF. Low half of the absolute height box.  The part of the target's box with absolute
height `1 < |im ρ| ≤ 50` is at most one eighth of the log weighted energy `Sec45.nLog`.  The
height of this half is half of the target's box and does not depend on `δ`, so the estimate
needs only the number of zeros in a box of that fixed height against the size of the Mellin
transform there; it says nothing about the zeros above height 50. -/
theorem leaf_high_mass_absolute_box_low_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T},
      Set.indicator ({ρ | |ρ.val.im| ≤ 50} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ)
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nLog / 8 := by sorry

/-- LEAF. High half of the absolute height box.  The part of the target's box with absolute
height `50 < |im ρ| ≤ 100` is at most one eighth of the log weighted energy `Sec45.nLog`.
Above height 50 the Gaussian Mellin norm is exponentially smaller, so this leaf carries
content only through the exponential decay sampled at the zeros of the upper half; it says
nothing about the zeros of height at most 50. -/
theorem leaf_high_mass_absolute_box_high_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T},
      Set.indicator ({ρ | 50 < |ρ.val.im|} ∩ {ρ | |ρ.val.im| ≤ 100})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nLog / 8 := by sorry

/-- Assembly of the split: on the band `1 < |im ρ|` the indicator of the target's box
`|im ρ| ≤ 100` is the sum of the indicators of the low half `1 < |im ρ| ≤ 50` and of the
high half `50 < |im ρ| ≤ 100`; so the target's sum is the sum of the two half sums, and
bounding each half by one eighth of `Sec45.nLog` and adding gives the target's quarter. -/
theorem leaf_high_mass_absolute_box_le_F6004 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T},
      Set.indicator ({ρ | |ρ.val.im| ≤ 100} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ)
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nLog / 4 := by
  classical
  haveI : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ T} := (leaf_moment_window_finite q χ T).fintype
  have hsplit :
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ T},
        Set.indicator ({ρ | |ρ.val.im| ≤ 100} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ)
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
        = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
              |ρ.im| ≤ T},
            Set.indicator ({ρ | |ρ.val.im| ≤ 50} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ)
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
          + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
                |ρ.im| ≤ T},
              Set.indicator ({ρ | 50 < |ρ.val.im|} ∩ {ρ | |ρ.val.im| ≤ 100})
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
                  ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) := by
    rw [tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro ρ _
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq]
    by_cases h1 : |(ρ.val : ℂ).im| ≤ 1
    · have h2 : ¬ (50 : ℝ) < |(ρ.val : ℂ).im| := by linarith
      have h3 : ¬ (100 : ℝ) < |(ρ.val : ℂ).im| := by linarith
      have h4 : |(ρ.val : ℂ).im| ≤ 50 := by linarith
      simp [h1, h2, h3, h4]
    · have h1' : ¬ |(ρ.val : ℂ).im| ≤ 1 := h1
      by_cases h2 : |(ρ.val : ℂ).im| ≤ 50
      · have h3 : ¬ (50 : ℝ) < |(ρ.val : ℂ).im| := not_lt.mpr h2
        have h4 : |(ρ.val : ℂ).im| ≤ 100 := by linarith
        simp [h1, h2, h3, h4]
      · have h2' : (50 : ℝ) < |(ρ.val : ℂ).im| := not_le.mp h2
        by_cases h3 : |(ρ.val : ℂ).im| ≤ 100
        · have h4 : ¬ |(ρ.val : ℂ).im| ≤ 50 := not_le.mp h2
          simp [h1, h2, h2', h3, h4]
        · have h3' : ¬ |(ρ.val : ℂ).im| ≤ 100 := not_le.mp h3
          have h4 : ¬ |(ρ.val : ℂ).im| ≤ 50 := not_le.mp h2
          simp [h1, h2, h2', h3, h3', h4]
  rw [hsplit]
  linarith [leaf_high_mass_absolute_box_low_le q χ δ T,
    leaf_high_mass_absolute_box_high_le q χ δ T]

end LeanLab.HelfgottMajor.DecompJ1153
