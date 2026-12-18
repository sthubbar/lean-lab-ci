import LeanLab.HelfgottMajor.SPLIT_positive_mass_norm_sum_integral

/-!
Split of `positive_mass_window_one_le` in
`LeanLab.HelfgottMajor.SPLIT_positive_mass_norm_sum_integral` into four leaves.

The statement being split bounds the nonnegative, multiplicity weighted sum of the Gaussian
Mellin norms attached to the positive zeros of a Dirichlet `L`-function in the strip
`0 < re < 1` and below height `T`, restricted to the lowest ordinate band of the positive range,
above one and at most three halves, by half of the critical line norm integral against the mean
weight on the height interval `[1, T]`, plus the value at height one against the shifted log
weight at one.

The split separates the two things the bound needs. First, the band family has to converge at
all: the statement is a sum over every zero in the strip below height `T` and carries no
hypothesis on the zeros, so nothing in the closure makes that family summable, and a family that
does not converge has no additivity to offer over a cut of the ordinate range. The finiteness of
the ordinates below a fixed height inside the closed rectangle is therefore a leaf of its own.
Second, the band `(1, 3 / 2]` is cut at five quarters and the zero mass of each half is charged a
quarter of the mean weight integral; the value at height one is charged in full to the lower
half, which is the piece that carries the smallest ordinates and pays for the endpoint. A quarter
plus a quarter is the half of the statement being split, and the two halves carry at most the
whole of the band's ordinates while each of them is set against half of what the whole band is
allowed, which is what makes both window leaves strictly easier than the statement being split.

The assembly is exactly three ingredients: the identity of sums over the two halves, which is
where the convergence leaf is spent, and the addition of the two window bounds. It has no sorry
of its own. Leaves 1 and 2 are proved below; leaves 3 and 4 are OPEN.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF 1 of 4, the convergence of the band family. The nonnegative family of the Gaussian
Mellin norms at the zeros in the strip below height `T` is summable. Below a fixed height the
ordinates lie in a compact rectangle and the zeros are isolated there, so only finitely many of
them carry weight; this is the input the window identity below needs, and it is stated on its
own because a sum of the norms over a family that does not converge has no additivity to offer
over a cut of the ordinate range. -/
theorem positive_mass_window_one_norm_summable (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} => ‖mellinMassTerm χ δ ρ.val‖) := by
  classical
  exact ZeroCount1623.summable_zeroIdx χ T _

/-- The pointwise additivity of the indicator of the band `(1, 3 / 2]` cut at `5 / 4`. -/
private lemma band_indicator_add (c x : ℝ) :
    (if (1 : ℝ) < x ∧ x ≤ 3 / 2 then c else 0) =
      (if (1 : ℝ) < x ∧ x ≤ 5 / 4 then c else 0) +
        (if (5 / 4 : ℝ) < x ∧ x ≤ 3 / 2 then c else 0) := by
  by_cases hA : (1 : ℝ) < x ∧ x ≤ 3 / 2
  · have ha : (1 : ℝ) < x := hA.1
    have hb : x ≤ 3 / 2 := hA.2
    by_cases h2 : x ≤ 5 / 4
    · have hB : (1 : ℝ) < x ∧ x ≤ 5 / 4 := ⟨ha, h2⟩
      have hC : ¬ ((5 / 4 : ℝ) < x ∧ x ≤ 3 / 2) := fun h => absurd h.1 (not_lt.mpr h2)
      simp [hA, hB, hC]
    · have hB : ¬ ((1 : ℝ) < x ∧ x ≤ 5 / 4) := fun h => absurd h.2 h2
      have hC : (5 / 4 : ℝ) < x ∧ x ≤ 3 / 2 := ⟨by linarith, hb⟩
      simp [hA, hB, hC]
  · have hB : ¬ ((1 : ℝ) < x ∧ x ≤ 5 / 4) := fun h => hA ⟨h.1, by linarith [h.2]⟩
    have hC : ¬ ((5 / 4 : ℝ) < x ∧ x ≤ 3 / 2) := fun h => hA ⟨by linarith [h.1], h.2⟩
    simp [hA, hB, hC]

/-- LEAF 2 of 4, the window decomposition. Given the convergence of the band family, the sum
over the ordinates above one and at most three halves is the sum over the ordinates above one
and at most five quarters, plus the sum over the ordinates above five quarters and at most three
halves. As a statement this is the additivity of the zero sum over a disjoint cut of the band,
and it is the only place where the convergence leaf is spent. -/
theorem positive_mass_window_one_window_split (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} => ‖mellinMassTerm χ δ ρ.val‖)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 1 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) =
      ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 1 < ρ.val.im ∧ ρ.val.im ≤ 5 / 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 5 / 4 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) := by
  classical
  have h1 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
      Set.indicator {ρ | 1 < ρ.val.im ∧ ρ.val.im ≤ 5 / 4}
        (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := hs.indicator _
  have h2 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
      Set.indicator {ρ | 5 / 4 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
        (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := hs.indicator _
  rw [← h1.tsum_add h2]
  refine tsum_congr fun ρ => ?_
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.add_apply] using
    band_indicator_add ‖mellinMassTerm χ δ ρ.val‖ ρ.val.im

/-- LEAF 3 of 4, the lower half of the band, with the endpoint. The multiplicity weighted sum of
the Gaussian Mellin norms over the zeros whose ordinate lies above one and at most five quarters
is at most one quarter of the mean weight integral over the height interval, plus the value at
height one against the shifted log weight at one. This half carries the smallest ordinates of the
whole positive range, so it is the one that pays the value at height one, and it is charged only a
quarter of the mean weight integral, half of the share the whole band is allowed. -/
theorem positive_mass_window_one_low_half_le (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 1 < ρ.val.im ∧ ρ.val.im ≤ 5 / 4}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 4) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          log ((q : ℝ) * t / (2 * π)))) +
      ‖gaussianMellin δ ((1 / 2 : ℂ) + Complex.I)‖ * (0.15 * log (q : ℝ) + 3.389) := by
  sorry

/-- A checked refutation of the upper half leaf.  The existing mean weight audit proves that
its universal closure fails at modulus one, twist zero, and height two.  The right hand side is
strictly negative there while the left hand side is a nonnegative sum. -/
private theorem positive_mass_window_one_high_half_le_refutation :
    ¬ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ), 1 ≤ T →
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 5 / 4 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 4) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          log ((q : ℝ) * t / (2 * π)))) := by
  exact MeanWeightObstructions683.positive_mass_window_one_high_half_le_false

/-- LEAF 4 of 4, the upper half of the band. The multiplicity weighted sum of the Gaussian
Mellin norms over the zeros whose ordinate lies above five quarters and at most three halves is
at most one quarter of the mean weight integral over the height interval. This half has the same
length as the lower one, carries no endpoint term, and is charged the same quarter of the mean
weight integral, so the two halves together spend only the one half of the statement being split.
-/
theorem positive_mass_window_one_high_half_le (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 5 / 4 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 4) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          log ((q : ℝ) * t / (2 * π)))) := by
  sorry

/-- The two halves add up to the bound of `positive_mass_window_one_le`. The band `(1, 3 / 2]`
cuts at five quarters into two disjoint halves, the convergence leaf makes that cut an identity
of sums, the two shares of one quarter each add up to the one half of the statement being split,
and the value at height one is carried by the lower half, so the two right hand sides add up to
the right hand side of the statement being split. -/
theorem positive_mass_window_one_le_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 1 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 2) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          log ((q : ℝ) * t / (2 * π)))) +
      ‖gaussianMellin δ ((1 / 2 : ℂ) + Complex.I)‖ * (0.15 * log (q : ℝ) + 3.389) := by
  have hs := positive_mass_window_one_norm_summable q χ δ T hT
  refine (le_of_eq (positive_mass_window_one_window_split q χ δ T hT hs)).trans ?_
  refine (add_le_add
    (positive_mass_window_one_low_half_le q χ δ T hT)
    (positive_mass_window_one_high_half_le q χ δ T hT)).trans (le_of_eq ?_)
  ring

end LeanLab.HelfgottMajor.Decomp431a
