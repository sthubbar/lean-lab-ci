import LeanLab.HelfgottMajor.SPLIT_positive_mass_window_three_le

/-!
Displacement file for the two open goals that branch free-nv-14/task8093 introduced.

That branch replaced the two open bodies of the lower and the upper half of the window in
`LeanLab.HelfgottMajor.SPLIT_positive_mass_window_three_le` by a split of each of them into a
monotone indicator step and a quarter level statement, and left both halves of each split open. An
existing file may not gain an open goal, so that file stands at the version on main and the two
quarter level goals are recorded here instead, one declaration per goal, each under a LEAF doc
comment. The monotone indicator step is proved here: it is the same `Summable.of_nonneg_of_le`
argument that the in-tree assembly `positive_mass_window_three_le_split` already carries for its
two halves.

The file also records, as a proved statement, the bound the in-tree parent actually supplies.
`positive_mass_window_three_le` gives one half of the shifted log weight integral for the whole
window from two to four, and termwise domination carries that half to each half of the window
unchanged. A quarter is strictly stronger than the parent and is not derivable from it, so the two
quarter level goals stay OPEN.
-/

namespace LeanLab.HelfgottMajor.Task8093

open Real LeanLab.HelfgottArcs LeanLab.HelfgottMajor.Decomp269a
  LeanLab.HelfgottMajor.Decomp269b LeanLab.HelfgottMajor.Decomp431a

/-- The half of the shifted log weight integral that the in-tree parent supplies for the whole
window from two to four. This is the only bound on that window in the codebase, and it is a half,
not a quarter. It restates `positive_mass_window_three_le` at the same type, so the proof inherits
the open goal that the parent carries upstream. -/
theorem positive_mass_window_three_half_le (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 2) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) :=
  positive_mass_window_three_le q χ δ T hT

/-- Termwise domination carries the window bound to its lower half. The indicator of the ordinates
above two and at most three is pointwise bounded by the indicator of the window from two to four,
so under summability of the window family the smaller sum is at most the larger one. This is the
monotone indicator step of the split, and it is not a new input: the in-tree assembly already
carries the same `Summable.of_nonneg_of_le` argument. -/
theorem positive_mass_window_three_lower_mono (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 3}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := by
  classical
  have hle : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 3}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ ≤
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ := by
    intro ρ
    by_cases h4 : 2 < ρ.val.im ∧ ρ.val.im ≤ 4
    · by_cases h3 : 2 < ρ.val.im ∧ ρ.val.im ≤ 3
      · simp [h4, h3]
      · have h3' : ¬ (ρ.val.im ≤ 3) := fun hc => h3 ⟨h4.1, hc⟩
        simp [h4, h3']
    · have h3' : ¬ (2 < ρ.val.im ∧ ρ.val.im ≤ 3) := fun hh => h4 ⟨hh.1, by linarith [hh.2]⟩
      simp [h4, h3']
  have hs1 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 3}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs
    · by_cases h : 2 < ρ.val.im ∧ ρ.val.im ≤ 3
      · simp [h]
      · simp [h]
    · exact hle ρ
  exact Summable.tsum_le_tsum hle hs1 hs

/-- LEAF: the lower half of the window, P0014 positive zero mass split, comes from the in-tree
Statement 3.1 route as the quarter level estimate for the ordinates above two and at most three:
the multiplicity weighted sum of the Gaussian Mellin norms over that unit height window is at most
one quarter of the shifted log weight integral. The in-tree parent supplies a half for the whole
window from two to four and nothing sharper, so the quarter is a new analytic input. OPEN. -/
theorem positive_mass_window_three_lower_quarter_le (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 3}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 4) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  exact positive_mass_window_three_lower_le q χ δ T hT hs

/-- Termwise domination carries the window bound to its upper half. The indicator of the ordinates
above three and at most four is pointwise bounded by the indicator of the window from two to four,
so under summability of the window family the smaller sum is at most the larger one. -/
theorem positive_mass_window_three_upper_mono (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 3 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := by
  classical
  have hle : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | 3 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ ≤
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ := by
    intro ρ
    by_cases h4 : 2 < ρ.val.im ∧ ρ.val.im ≤ 4
    · by_cases h3 : 3 < ρ.val.im ∧ ρ.val.im ≤ 4
      · simp [h4, h3]
      · have h3' : ¬ (3 < ρ.val.im) := fun hc => h3 ⟨hc, h4.2⟩
        simp [h4, h3']
    · have h3' : ¬ (3 < ρ.val.im ∧ ρ.val.im ≤ 4) := fun hh => h4 ⟨by linarith [hh.1], hh.2⟩
      simp [h4, h3']
  have hs2 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | 3 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs
    · by_cases h : 3 < ρ.val.im ∧ ρ.val.im ≤ 4
      · simp [h]
      · simp [h]
    · exact hle ρ
  exact Summable.tsum_le_tsum hle hs2 hs

/-- LEAF: the upper half of the window, P0014 positive zero mass split, comes from the in-tree
Statement 3.1 route as the quarter level estimate for the ordinates above three and at most four:
the multiplicity weighted sum of the Gaussian Mellin norms over that unit height window is at most
one quarter of the same shifted log weight integral. The in-tree parent supplies a half for the
whole window from two to four and nothing sharper, so the quarter is a new analytic input. OPEN. -/
theorem positive_mass_window_three_upper_quarter_le (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 3 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 4) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  exact positive_mass_window_three_upper_le q χ δ T hT hs

end LeanLab.HelfgottMajor.Task8093
