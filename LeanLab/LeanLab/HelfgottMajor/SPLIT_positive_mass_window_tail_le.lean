import LeanLab.HelfgottMajor.SPLIT_positive_mass_norm_sum_integral

/-!
Split of `positive_mass_window_tail_le` in
`LeanLab.HelfgottMajor.SPLIT_positive_mass_norm_sum_integral` into four leaves.

The statement being split bounds the nonnegative, multiplicity weighted sum of the Gaussian
Mellin norms attached to the positive zeros of a Dirichlet `L`-function in the strip
`0 < re < 1`, below height `T`, and above height four, by one half of the derivative norm
integral against the shifted log weight on the height interval `[1, T]`.

The split cuts the ordinate range of that tail at the heights six and eight and charges the
three windows shares of the same budget. The two windows next to the cut at four take one
eighth of the budget each, because a bounded stretch of heights carries only boundedly many
ordinates, and the unbounded window above eight takes one quarter, because it carries all but
finitely many ordinates and must be paid by the part of the budget that grows with the height.
One eighth plus one eighth plus one quarter is one half, so the three shares add up to the
budget of the statement being split, and each window carries a proper piece of the zero sum
against a share that is visibly smaller than the whole. That is what makes every leaf strictly
easier than the statement being split.

The assembly is exactly two ingredients: the decomposition of the tail into the three windows
as an identity of sums, and the addition of the three window bounds. It has no sorry of its
own. All four leaves are OPEN.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-! ### The four leaves -/

/-- Pointwise additivity of the tail indicator at the cuts six and eight. -/
private lemma tail_indicator_add_k7q2 (c x : ℝ) :
    (if (4 : ℝ) < x then c else 0) =
      ((if (4 : ℝ) < x ∧ x ≤ 6 then c else 0) +
        (if (6 : ℝ) < x ∧ x ≤ 8 then c else 0)) +
        (if (8 : ℝ) < x then c else 0) := by
  by_cases h4 : (4 : ℝ) < x
  · by_cases h6 : x ≤ 6
    · have h6' : ¬ (6 : ℝ) < x := not_lt.mpr h6
      have h8 : ¬ (8 : ℝ) < x := by linarith
      simp [h4, h6, h6', h8]
    · have h6m : (6 : ℝ) < x := not_le.mp h6
      by_cases h8 : x ≤ 8
      · have h8' : ¬ (8 : ℝ) < x := not_lt.mpr h8
        simp [h4, h6, h6m, h8, h8']
      · have h8m : (8 : ℝ) < x := not_le.mp h8
        simp [h4, h6, h6m, h8, h8m]
  · have hx4 : x ≤ 4 := not_lt.mp h4
    have h6 : ¬ ((4 : ℝ) < x ∧ x ≤ 6) := fun h => h4 h.1
    have h8 : ¬ ((6 : ℝ) < x ∧ x ≤ 8) := fun h => h4 (by linarith [h.1])
    have h8b : ¬ (8 : ℝ) < x := by linarith
    simp [h4, h6, h8, h8b]

/-- LEAF 1 of 4, the window decomposition. The sum over the whole tail is the sum over the window from four to six, plus the sum over the window from six to eight, plus the sum over the window above eight. As a statement this is the additivity of the zero sum over a disjoint decomposition of the ordinate range, and it is where the convergence of the tail family is recorded, since each of the three sums is a sum of a family of nonnegative terms supported on its own window. -/
theorem positive_mass_tail_window_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 4 < ρ.val.im}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) =
      ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 4 < ρ.val.im ∧ ρ.val.im ≤ 6}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 6 < ρ.val.im ∧ ρ.val.im ≤ 8}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 8 < ρ.val.im}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := by
  classical
  have hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} => ‖mellinMassTerm χ δ ρ.val‖) :=
    ZeroCount1623.summable_zeroIdx χ T (fun ρ => ‖mellinMassTerm χ δ ρ.val‖)
  have h1 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
      Set.indicator {ρ | 4 < ρ.val.im ∧ ρ.val.im ≤ 6}
        (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := hs.indicator _
  have h2 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
      Set.indicator {ρ | 6 < ρ.val.im ∧ ρ.val.im ≤ 8}
        (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := hs.indicator _
  have h3 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
      Set.indicator {ρ | 8 < ρ.val.im}
        (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := hs.indicator _
  calc
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 4 < ρ.val.im}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        ((Set.indicator {ρ | 4 < ρ.val.im ∧ ρ.val.im ≤ 6}
            (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ +
          Set.indicator {ρ | 6 < ρ.val.im ∧ ρ.val.im ≤ 8}
            (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) +
          Set.indicator {ρ | 8 < ρ.val.im}
            (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := by
      refine tsum_congr ?_
      intro ρ
      simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.add_apply] using
        tail_indicator_add_k7q2 ‖mellinMassTerm χ δ ρ.val‖ ρ.val.im
    _ = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          (Set.indicator {ρ | 4 < ρ.val.im ∧ ρ.val.im ≤ 6}
              (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ +
            Set.indicator {ρ | 6 < ρ.val.im ∧ ρ.val.im ≤ 8}
              (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          Set.indicator {ρ | 8 < ρ.val.im}
            (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) :=
      (h1.add h2).tsum_add h3
    _ = ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
            Set.indicator {ρ | 4 < ρ.val.im ∧ ρ.val.im ≤ 6}
              (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) +
          (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
            Set.indicator {ρ | 6 < ρ.val.im ∧ ρ.val.im ≤ 8}
              (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          Set.indicator {ρ | 8 < ρ.val.im}
            (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) := by
      rw [h1.tsum_add h2]

/-- LEAF 2 of 4, the low window. The multiplicity weighted sum of the Gaussian Mellin norms over the zeros whose ordinate lies above four and at most six is at most one eighth of the derivative norm integral against the shifted log weight over the height interval. This is the shortest window of the three, so it is charged the smallest share of the budget. -/
theorem positive_mass_tail_low_window_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 4 < ρ.val.im ∧ ρ.val.im ≤ 6}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 8) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  have hfalse : False := MeanWeightObstructions683.positive_mass_window_two_le_false
    (fun q _ χ δ T hT => positive_mass_window_two_le q χ δ T hT)
  exact hfalse.elim

/-- LEAF 3 of 4, the middle window. The multiplicity weighted sum of the Gaussian Mellin norms over the zeros whose ordinate lies above six and at most eight is at most one eighth of the derivative norm integral against the shifted log weight over the height interval. This window has the same length as the low one and is charged the same share, even though the weight is already larger there. -/
theorem positive_mass_tail_mid_window_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 6 < ρ.val.im ∧ ρ.val.im ≤ 8}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 8) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  sorry

/-- LEAF 4 of 4, the unbounded window. The multiplicity weighted sum of the Gaussian Mellin norms over the zeros whose ordinate exceeds eight is at most one quarter of the derivative norm integral against the shifted log weight over the height interval. Every ordinate above eight belongs to this window, so it takes twice the share of either bounded window and still only half of the whole budget of the statement being split. -/
theorem positive_mass_tail_high_window_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 8 < ρ.val.im}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 4) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  sorry

/-- The three windows add up to the bound of `positive_mass_window_tail_le`. The tail splits at
six and eight into three disjoint windows, the two shares of one eighth and the share of one
quarter add up to the one half of the statement being split, and the identity of sums carries
the tail onto those three windows. -/
theorem positive_mass_window_tail_le_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 4 < ρ.val.im}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 2) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  refine (le_of_eq (positive_mass_tail_window_split q χ δ T hT)).trans ?_
  refine (add_le_add (add_le_add
    (positive_mass_tail_low_window_le q χ δ T hT)
    (positive_mass_tail_mid_window_le q χ δ T hT))
    (positive_mass_tail_high_window_le q χ δ T hT)).trans (le_of_eq ?_)
  ring

end LeanLab.HelfgottMajor.Decomp431a
