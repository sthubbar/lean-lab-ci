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
  sorry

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
