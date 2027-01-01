import LeanLab.task8093.PositiveMassWindowThreeSplit

/-!
Split of `positive_mass_window_three_lower_quarter_le` in
`LeanLab.task8093.PositiveMassWindowThreeSplit` into three leaves.

The statement being split bounds the nonnegative, multiplicity weighted sum of the Gaussian
Mellin norms attached to the positive zeros of a Dirichlet `L`-function in the strip
`0 < re < 1` and below height `T`, restricted to the lower unit ordinate band `(2, 3]`, by one
quarter of the shifted log weight derivative norm integral over the height interval `[1, T]`.

The split cuts the band `(2, 3]` at its midpoint `5 / 2` and charges the zero mass of each half
one eighth of the integral. An eighth plus an eighth is the quarter of the statement being split,
and each half carries half of the band's ordinates against half of what the whole band is
allowed, which is what makes both half leaves strictly easier than the statement being split.

The assembly is the identity of sums over the two halves plus the addition of the two half
bounds. It has no sorry of its own. All three leaves are OPEN, and the two half bounds carry the
analytic content.
-/

namespace LeanLab.HelfgottMajor.Task8093

open Real LeanLab.HelfgottArcs LeanLab.HelfgottMajor.Decomp269a
  LeanLab.HelfgottMajor.Decomp269b LeanLab.HelfgottMajor.Decomp431a

/-- LEAF 1 of 3, the window decomposition. Given the summability of the window family, the sum
over the ordinates above two and at most three is the sum over the ordinates above two and at
most five halves, plus the sum over the ordinates above five halves and at most three. As a
statement this is the additivity of the zero sum over a disjoint cut of the band, and it is the
identity of sums that the assembly spends. -/
theorem positive_mass_window_three_lower_band_split (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 3}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) =
      ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 5 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 5 / 2 < ρ.val.im ∧ ρ.val.im ≤ 3}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) := by
  classical
  have hlow_le : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 5 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ ≤
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ := by
    intro ρ
    by_cases h4 : 2 < ρ.val.im ∧ ρ.val.im ≤ 4
    · by_cases h : 2 < ρ.val.im ∧ ρ.val.im ≤ 5 / 2
      · simp [h4, h]
      · rw [Set.indicator_of_notMem (show ρ ∉ {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 5 / 2} from h)
            (fun ρ => ‖mellinMassTerm χ δ ρ.val‖),
          Set.indicator_of_mem (show ρ ∈ {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4} from h4)
            (fun ρ => ‖mellinMassTerm χ δ ρ.val‖)]
        exact norm_nonneg _
    · have h : ¬ (2 < ρ.val.im ∧ ρ.val.im ≤ 5 / 2) := fun hh => h4 ⟨hh.1, by linarith [hh.2]⟩
      simp [h4, h]
  have hs1 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 5 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs
    · by_cases h : 2 < ρ.val.im ∧ ρ.val.im ≤ 5 / 2
      · simp [h]
      · simp [h]
    · exact hlow_le ρ
  have hhigh_le : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | 5 / 2 < ρ.val.im ∧ ρ.val.im ≤ 3}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ ≤
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ := by
    intro ρ
    by_cases h4 : 2 < ρ.val.im ∧ ρ.val.im ≤ 4
    · by_cases h : 5 / 2 < ρ.val.im ∧ ρ.val.im ≤ 3
      · simp [h4, h]
      · simp [h4, h]
    · have h : ¬ (5 / 2 < ρ.val.im ∧ ρ.val.im ≤ 3) :=
        fun hh => h4 ⟨by linarith [hh.1], by linarith [hh.2]⟩
      simp [h4, h]
  have hs2 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | 5 / 2 < ρ.val.im ∧ ρ.val.im ≤ 3}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs
    · by_cases h : 5 / 2 < ρ.val.im ∧ ρ.val.im ≤ 3
      · simp [h]
      · simp [h]
    · exact hhigh_le ρ
  rw [← Summable.tsum_add hs1 hs2]
  apply tsum_congr
  intro ρ
  simp only [Set.indicator_apply, Pi.add_apply]
  by_cases h1 : 2 < ρ.val.im ∧ ρ.val.im ≤ 5 / 2
  · have h3 : 2 < ρ.val.im ∧ ρ.val.im ≤ 3 := ⟨h1.1, by linarith [h1.2]⟩
    have h2 : ¬ (5 / 2 < ρ.val.im ∧ ρ.val.im ≤ 3) := fun hh => by linarith [h1.2, hh.1]
    simp [h1, h2, h3]
  · by_cases h2 : 5 / 2 < ρ.val.im ∧ ρ.val.im ≤ 3
    · have h3 : 2 < ρ.val.im ∧ ρ.val.im ≤ 3 := ⟨by linarith [h2.1], h2.2⟩
      simp [h1, h2, h3]
    · have h3 : ¬ (2 < ρ.val.im ∧ ρ.val.im ≤ 3) := by
        intro hh
        by_cases hle : ρ.val.im ≤ 5 / 2
        · exact h1 ⟨hh.1, hle⟩
        · exact h2 ⟨by linarith, hh.2⟩
      simp [h1, h2, h3]

/-- LEAF 2 of 3, the lower half of the band. The multiplicity weighted sum of the Gaussian
Mellin norms over the zeros whose ordinate lies above two and at most five halves is at most
one eighth of the shifted log weight derivative norm integral over the height interval. This
half carries the smaller ordinates of the band and only half of its ordinates, so it is charged
half of the share the whole band is allowed, an eighth against the quarter of the statement
being split. -/
theorem positive_mass_window_three_lower_band_low_half_le (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 2 < ρ.val.im ∧ ρ.val.im ≤ 5 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 8) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  sorry

/-- LEAF 3 of 3, the upper half of the band. The multiplicity weighted sum of the Gaussian
Mellin norms over the zeros whose ordinate lies above five halves and at most three is at most
one eighth of the same shifted log weight derivative norm integral over the height interval.
This half has the same length as the lower one and is charged the same eighth, so the two halves
together spend only the quarter of the statement being split. -/
theorem positive_mass_window_three_lower_band_high_half_le (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 5 / 2 < ρ.val.im ∧ ρ.val.im ≤ 3}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 8) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  sorry

/-- The two halves add up to the bound of `positive_mass_window_three_lower_quarter_le`. The
band `(2, 3]` cuts at five halves into two disjoint halves, the decomposition leaf makes that
cut an identity of sums, and the two shares of one eighth each add up to the one quarter of the
statement being split. -/
theorem positive_mass_window_three_lower_quarter_le_split (q : ℕ) [NeZero q]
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
  refine (le_of_eq (positive_mass_window_three_lower_band_split q χ δ T hs)).trans ?_
  refine (add_le_add
    (positive_mass_window_three_lower_band_low_half_le q χ δ T hT)
    (positive_mass_window_three_lower_band_high_half_le q χ δ T hT)).trans (le_of_eq ?_)
  ring

end LeanLab.HelfgottMajor.Task8093
