import LeanLab.HelfgottMajor.SPLIT_leaf_high_mass_bounded_height_le

/-!
Decomposition of the fixed height box estimate for task FREE-nv-7 task8958.

The fixed height box is split at height `50`.  The two resulting height bands are proper
subboxes of the original band, and each is assigned half of the quarter bound.  The band
identity is elementary.  The two analytic band estimates remain the work items.

AI wrote the Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompJ1153
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b

#eval decide ((1 : ℝ) < |(20 : ℝ)| ∧ |(20 : ℝ)| ≤ 50)
#eval decide ((50 : ℝ) < |(20 : ℝ)| ∧ |(20 : ℝ)| ≤ 100)

/-- LEAF. Band identity.  The fixed height box above height one is the disjoint union of the
band from height one through height fifty and the band from height fifty through height one
hundred. -/
theorem leaf_absolute_box_band_decomposition_F8958
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T},
      Set.indicator ({ρ | |ρ.val.im| ≤ 100} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ)
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) =
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ T},
        Set.indicator ({ρ | 1 < |ρ.val.im| ∧ |ρ.val.im| ≤ 50})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) +
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ T},
        Set.indicator ({ρ | 50 < |ρ.val.im| ∧ |ρ.val.im| ≤ 100})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) := by
  classical
  haveI : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ T} := (leaf_moment_window_finite q χ T).fintype
  rw [tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ρ _
  simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq]
  by_cases h1 : |(ρ.val : ℂ).im| ≤ 1
  · have hlo : ¬ (1 : ℝ) < |(ρ.val : ℂ).im| := by linarith
    have hmid : ¬ (50 : ℝ) < |(ρ.val : ℂ).im| := by linarith
    simp [h1, hlo, hmid]
  · by_cases h2 : |(ρ.val : ℂ).im| ≤ 50
    · have hhi : ¬ (50 : ℝ) < |(ρ.val : ℂ).im| := not_lt.mpr h2
      have h100 : |(ρ.val : ℂ).im| ≤ 100 := by linarith
      simp [h1, h2, hhi, h100]
    · have hlo : (1 : ℝ) < |(ρ.val : ℂ).im| := not_le.mp h1
      have hhi : ¬ (50 : ℝ) < |(ρ.val : ℂ).im| := not_le.mp h2
      have h100 : |(ρ.val : ℂ).im| ≤ 100 := ρ.2.2.2.2
      simp [h1, h2, hlo, hhi, h100]

/-- LEAF. Low band estimate.  The zeros in the fixed height band from height one through
height fifty carry at most half of the quarter bound. -/
theorem leaf_absolute_box_low_band_le_F8958
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T},
      Set.indicator ({ρ | 1 < |ρ.val.im| ∧ |ρ.val.im| ≤ 50})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
      Sec45.nLog / 8 := by
  sorry

/-- LEAF. High band estimate.  The zeros in the fixed height band from height fifty through
height one hundred carry at most half of the quarter bound. -/
theorem leaf_absolute_box_high_band_le_F8958
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T},
      Set.indicator ({ρ | 50 < |ρ.val.im| ∧ |ρ.val.im| ≤ 100})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
      Sec45.nLog / 8 := by
  sorry

/-- The fixed height box estimate, assembled from the band identity and the two band
estimates. -/
theorem leaf_high_mass_absolute_box_le_F8958 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}, Set.indicator ({ρ | |ρ.val.im| ≤ 100} ∩ {ρ | |ρ.val.im| ≤ 1}ᶜ) (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤ Sec45.nLog / 4 := by
  rw [leaf_absolute_box_band_decomposition_F8958 q χ δ T]
  have hlo := leaf_absolute_box_low_band_le_F8958 q χ δ T
  have hhi := leaf_absolute_box_high_band_le_F8958 q χ δ T
  linarith

end LeanLab.HelfgottMajor.DecompJ1153
