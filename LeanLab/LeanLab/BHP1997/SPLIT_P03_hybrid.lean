/-
P0069 pages 11 and 12, Lemma 1 display 3.4, the residual short scale.
Job P03, 2026-12-25. The short-scale leaf of SPLIT_Decomp513a_829 is split into
one unit-window leaf and the Huxley unit subdivision of Huxley page 166
display 2.9. The window leaf keeps the squared logarithm, the thresholds on
the fourth power of V and the conductor-height range. The subdivision is
proved here with no sorry of its own.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp492b

namespace LeanLab.BHP1997.SplitP03Hybrid

open Finset

/-- LEAF. Class HARD. P0069 page 12 and Huxley page 166. The unit-window count
in the residual short scale. All sample heights lie within one unit, so well
spacing makes the sampled characters pairwise distinct. The count is bounded by
the squared logarithm times the cubic term of display 3.4 taken at unit height.
In this range the first term of display 3.4 is at most 8 K squared times the
squared logarithm times that cubic term, so the single term loses nothing.
Below the Halasz threshold, V to the fourth at most a constant times G squared
times q times the squared logarithm, the Gram row bound of Montgomery page 68
display 8.17 has no decay in the height gap, and the mean square of display 3.3
misses by the factor V to the fourth over G squared F log squared. Above that
threshold the window count follows from the tapered kernel; see
`SplitDecomp513a829.unit_window_leaf_above_halasz_threshold`. The part below
the threshold is the open analytic input. -/
theorem leaf_unit_window_hybrid_count :
    ∀ B c1 c2 K : ℝ, 0 < c1 → c1 < c2 → 0 < K → ∃ C : ℝ, 0 < C ∧
      ∀ x F T V : ℝ, ∀ q : ℕ, ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
      ∀ a : ℕ → ℂ, Thm4.CoeffBound a B →
        2 ≤ x → 2 ≤ F → F ≤ x → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x → 0 < V →
        Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (∀ p ∈ S, ∀ r ∈ S, |p.1 - r.1| < 1) →
        F < (q : ℝ) → F * Real.log x ^ 2 < (q : ℝ) * T →
        (q : ℝ) * T < F ^ (9 / 4 : ℝ) →
        max 1 (8 * K ^ 2) * MeanSquareC165.energy a c1 c2 F ^ 2 * F * Real.log x ^ 2 < V ^ 4 →
        V ^ 4 < 8 * K ^ 2 * MeanSquareC165.energy a c1 c2 F ^ 2 *
          (q : ℝ) * Real.log x ^ 2 →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  sorry

/-- Huxley page 166 display 2.9, unit subdivision of the symmetric height range.
Every unit window obeys the window leaf, and 2T plus 1 windows cover the heights,
which is at most 3T windows since T exceeds 2. The cubic term at unit height
times T is the cubic term of display 3.4, and the first term of display 3.4 is
added with a nonnegative sign. The pair of close distinct characters is not
needed for the count. -/
theorem short_scale_core_of_unit_window
    (hwin : type_of% leaf_unit_window_hybrid_count) :
    ∀ B c1 c2 K : ℝ, 0 < c1 → c1 < c2 → 0 < K → ∃ C : ℝ, 0 < C ∧
      ∀ x F T V : ℝ, ∀ q : ℕ, ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
      ∀ a : ℕ → ℂ, Thm4.CoeffBound a B →
        2 ≤ x → 2 ≤ F → F ≤ x → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x → 0 < V →
        Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (∃ p ∈ S, ∃ r ∈ S, p.2 ≠ r.2 ∧ |p.1 - r.1| < 1) →
        F < (q : ℝ) → F * Real.log x ^ 2 < (q : ℝ) * T →
        (q : ℝ) * T < F ^ (9 / 4 : ℝ) →
        max 1 (8 * K ^ 2) * MeanSquareC165.energy a c1 c2 F ^ 2 * F * Real.log x ^ 2 < V ^ 4 →
        V ^ 4 < 8 * K ^ 2 * MeanSquareC165.energy a c1 c2 F ^ 2 *
          (q : ℝ) * Real.log x ^ 2 →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
            MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  intro B c1 c2 K hc1 hc2 hK
  obtain ⟨C, hC, hw⟩ := hwin B c1 c2 K hc1 hc2 hK
  refine ⟨3 * C, by positivity, ?_⟩
  intro x F T V q S a ha hx hF hFx hT hTx hq hqx hV hs ht hv _hpair hqF hscale hpow hlo hhi
  let G := MeanSquareC165.energy a c1 c2 F
  let L := Real.log x
  let W := G ^ 3 * F * (q : ℝ) / V ^ 6
  have hG : 0 ≤ G :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hF0 : 0 ≤ F := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hW : 0 ≤ C * L ^ 2 * W := by dsimp [W]; positivity
  have hlocal : ∀ u : ℝ,
      ((S.filter fun p => u ≤ p.1 ∧ p.1 < u + 1).card : ℝ) ≤ C * L ^ 2 * W := by
    intro u
    have hsub : (S.filter fun p => u ≤ p.1 ∧ p.1 < u + 1) ⊆ S := Finset.filter_subset _ _
    refine hw x F T V q _ a ha hx hF hFx hT hTx hq hqx hV
      (fun p hp r hr hne he => hs p (hsub hp) r (hsub hr) hne he)
      (fun p hp => ht p (hsub hp)) (fun p hp => hv p (hsub hp)) ?_ hqF hscale hpow hlo hhi
    intro p hp r hr
    have hpu := (Finset.mem_filter.mp hp).2
    have hru := (Finset.mem_filter.mp hr).2
    exact abs_lt.mpr ⟨by linarith [hpu.1, hru.2], by linarith [hpu.2, hru.1]⟩
  have hcount := Decomp492b.card_le_of_local_intervals S Prod.fst hT0 one_pos hW ht hlocal
  have hA : 0 ≤ G * F / V ^ 2 := by positivity
  calc
    (S.card : ℝ) ≤ (2 * T / 1 + 1) * (C * L ^ 2 * W) := hcount
    _ ≤ (3 * T) * (C * L ^ 2 * W) := mul_le_mul_of_nonneg_right (by linarith) hW
    _ = 3 * C * L ^ 2 * (G ^ 3 * F * (q : ℝ) * T / V ^ 6) := by dsimp [W]; ring
    _ ≤ 3 * C * L ^ 2 * (G * F / V ^ 2 + G ^ 3 * F * (q : ℝ) * T / V ^ 6) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by positivity)

end LeanLab.BHP1997.SplitP03Hybrid
