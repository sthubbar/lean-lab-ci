import LeanLab.HelfgottMajor.SPLIT_positive_mass_window_one_high_half_le

/-!
Split of `high_half_high_part_le` in
`LeanLab.HelfgottMajor.SPLIT_positive_mass_window_one_high_half_le` into three leaves.

The statement being split bounds the multiplicity weighted sum of the Gaussian Mellin norms
attached to the positive zeros of a Dirichlet `L`-function in the strip `0 < re < 1` and below
height `T`, restricted to the ordinate band above seven fifths and at most three halves, by one
eighth of the critical line norm integral against the nonnegative part of the mean log weight on
`[1, T]`.

The split cuts the band `(7 / 5, 3 / 2]` at twenty nine twentieths into two sub-bands of equal
length. The first leaf is the identity of sums over that disjoint cut, which is where the
convergence of the band family is spent. The second and third leaves each bound one sub-band by
one sixteenth of the mean weight integral, half of the eighth the whole band is allowed. The two
shares of one sixteenth add up to the one eighth of the statement being split, so the assembly is
the identity, the addition of the two sub-band bounds, and a ring step, with no sorry of its own.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF 1 of 3, the sub-band identity. Given the convergence of the band family, the sum over
the ordinates above seven fifths and at most three halves is the sum over the ordinates above
seven fifths and at most twenty nine twentieths, plus the sum over the ordinates above twenty nine
twentieths and at most three halves. As a statement this is the additivity of the zero sum over a
disjoint cut of the band, and it is the only place where the convergence of the family is spent. -/
theorem high_half_mid_window_split_F6146 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} => ‖mellinMassTerm χ δ ρ.val‖)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 7 / 5 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) =
      ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 7 / 5 < ρ.val.im ∧ ρ.val.im ≤ 29 / 20}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 29 / 20 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ)) := by
  have hkey : ∀ (x v : ℝ), (if (7 / 5 : ℝ) < x ∧ x ≤ 3 / 2 then v else 0) =
      (if (7 / 5 : ℝ) < x ∧ x ≤ 29 / 20 then v else 0) +
        (if (29 / 20 : ℝ) < x ∧ x ≤ 3 / 2 then v else 0) := by
    intro x v
    by_cases h1 : (7 / 5 : ℝ) < x
    · by_cases h2 : x ≤ 3 / 2
      · by_cases h3 : x ≤ 29 / 20
        · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h3⟩,
            if_neg (by intro h; linarith [h.1, h3])]
          ring
        · rw [if_pos ⟨h1, h2⟩, if_neg (by intro h; linarith [h.2, h3]),
            if_pos ⟨lt_of_not_ge h3, h2⟩]
          ring
      · rw [if_neg (by intro h; linarith [h.2, h2]),
            if_neg (by intro h; linarith [h.2, h2]),
            if_neg (by intro h; linarith [h.2, h2])]
        ring
    · rw [if_neg (by intro h; linarith [h.1, h1]),
          if_neg (by intro h; linarith [h.1, h1]),
          if_neg (by intro h; linarith [h.1, h1])]
      ring
  have hpt : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | 7 / 5 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ =
        Set.indicator {ρ | 7 / 5 < ρ.val.im ∧ ρ.val.im ≤ 29 / 20}
            (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ +
          Set.indicator {ρ | 29 / 20 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
            (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ := by
    intro ρ
    simpa only [Set.indicator, Set.mem_setOf_eq] using
      hkey ρ.val.im ‖mellinMassTerm χ δ ρ.val‖
  refine (tsum_congr hpt).trans ?_
  exact Summable.tsum_add (hs.indicator _) (hs.indicator _)

/-- LEAF: 2 of 3, the lower sub-band against the nonnegative weight. The multiplicity weighted
sum of the Gaussian Mellin norms over the zeros whose ordinate lies above seven fifths and at most
twenty nine twentieths is at most one sixteenth of the mean weight integral, where the weight is
the positive part of the log weight. This sub-band carries the smaller ordinates of the band and
pays the half of the budget that has to absorb them. -/
theorem high_half_low_subband_le_F6146 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 7 / 5 < ρ.val.im ∧ ρ.val.im ≤ 29 / 20}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 16) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          max (log ((q : ℝ) * t / (2 * π))) 0)) := by
  sorry

/-- LEAF: 3 of 3, the upper sub-band against the nonnegative weight. The multiplicity weighted
sum of the Gaussian Mellin norms over the zeros whose ordinate lies above twenty nine twentieths
and at most three halves is at most one sixteenth of the mean weight integral against the positive
part of the log weight. This sub-band has the same length as the lower one, carries no endpoint
term, and is charged the same sixteenth of the budget. -/
theorem high_half_high_subband_le_F6146 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 29 / 20 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 16) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          max (log ((q : ℝ) * t / (2 * π))) 0)) := by
  sorry

/-- The two sub-bands add up to the bound of `high_half_high_part_le`. The band
`(7 / 5, 3 / 2]` cuts at twenty nine twentieths into two disjoint sub-bands, the convergence leaf
makes that cut an identity of sums, the two shares of one sixteenth each add up to one eighth, and
the assembly has no sorry of its own. -/
theorem high_half_high_part_le_F6146 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | 7 / 5 < ρ.val.im ∧ ρ.val.im ≤ 3 / 2}
          (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (1 / 8) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          max (log ((q : ℝ) * t / (2 * π))) 0)) := by
  have hs := high_half_norm_summable q χ δ T hT
  have hsplit := high_half_mid_window_split_F6146 q χ δ T hT hs
  refine (le_of_eq hsplit).trans ?_
  refine (add_le_add (high_half_low_subband_le_F6146 q χ δ T hT)
    (high_half_high_subband_le_F6146 q χ δ T hT)).trans (le_of_eq ?_)
  ring

end LeanLab.HelfgottMajor.Decomp431a