import LeanLab.HelfgottMajor.SPLIT_positive_mass_window_one_le
import LeanLab.HelfgottMajor.Task10521MeanWeight

/-!
Leaf file for the honest reopen of `positive_mass_window_one_low_half_lower_quarter_le` in
`LeanLab/LeanLab/HelfgottMajor/SPLIT_positive_mass_window_one_low_half_le.lean`.

The existing file proved that statement by `False.elim` from the refuted leaf
`MeanWeightObstructions683.positive_mass_window_two_le_false`, so the statement is restored as an
open LEAF here and the existing theorem delegates to this leaf.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF: Helfgott major arcs Lemma 4.4 pages 38 to 40, the lower half of the positive
window band, with the endpoint, namely the statement of LEAF 3 of 4 of
`SPLIT_positive_mass_window_one_low_half_le`: the multiplicity weighted sum of the Gaussian Mellin
norms over the zeros whose ordinate lies above one and at most nine eighths is at most one eighth
of the mean weight integral over the height interval, plus the value at height one against the
shifted log weight at one. -/
theorem positive_mass_window_one_low_half_lower_quarter_le_leaf (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 1 < ρ.val.im ∧ ρ.val.im ≤ 9 / 8}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 8) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          log ((q : ℝ) * t / (2 * π)))) +
      ‖gaussianMellin δ ((1 / 2 : ℂ) + Complex.I)‖ * (0.15 * log (q : ℝ) + 3.389) := by
  sorry

end LeanLab.HelfgottMajor.Decomp431a
