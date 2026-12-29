/-
Split of the leaf bcp39_alg_p2 into four regional estimates on the
exceptional minor arc: positive and nonpositive pieces, each split into
a near part with absolute value at most X to the minus one half and a far
part with larger absolute value.
-/
import LeanLab.LZPowersOfTwo.Burst8MinorBad
import LeanLab.LZPowersOfTwo.Decomp353c
import LeanLab.LZPowersOfTwo.ArcGeometry353
import LeanLab.LZPowersOfTwo.PrimeMoment353
import LeanLab.Linnik.Decomp1536c

open Real Finset MeasureTheory Filter Asymptotics
noncomputable section
namespace LeanLab.LZPowersOfTwo.Burst8P2

open LeanLab.LZPowersOfTwo
open LeanLab.Linnik.Decomp1536a LeanLab.Linnik.Decomp1536b LeanLab.Linnik.Decomp1536c

/-- LEAF: the weighted two-prime moment integrated over the near positive
part of m2, where 0 is less than alpha and absolute alpha is at most X to
the minus one half, is bounded by a constant times eta X to the 8/3 plus
epsilon prime. -/
theorem bcp39_leaf_quadrant_pos_near (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2)) (ha : IsAlg (l1 / l2)) (hμ : ∀ i, μ i ≠ 0)
    (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) (ε' : ℝ) (hε'' : 0 < ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (∫ α in ((m2set s nuAlg μ ε X ∩
          {α : ℝ | |α| ≤ X ^ (-(1 / 2 : ℝ))}) ∩ {α : ℝ | 0 < α}),
        twoPrimeMoment l1 l2 η ε X α) ≤ C * η * X ^ (8 / 3 + ε') := by
  sorry

/-- LEAF: the weighted two-prime moment integrated over the near
nonpositive part of m2, where alpha is at most 0 and absolute alpha is at
most X to the minus one half, is bounded by a constant times eta X to the
8/3 plus epsilon prime. -/
theorem bcp39_leaf_quadrant_neg_near (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2)) (ha : IsAlg (l1 / l2)) (hμ : ∀ i, μ i ≠ 0)
    (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) (ε' : ℝ) (hε'' : 0 < ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (∫ α in ((m2set s nuAlg μ ε X ∩
          {α : ℝ | |α| ≤ X ^ (-(1 / 2 : ℝ))}) \ {α : ℝ | 0 < α}),
        twoPrimeMoment l1 l2 η ε X α) ≤ C * η * X ^ (8 / 3 + ε') := by
  sorry

/-- LEAF: the weighted two-prime moment integrated over the far positive
part of m2, where alpha is greater than 0 and absolute alpha exceeds X to
the minus one half, is bounded by a constant times eta X to the 8/3 plus
epsilon prime. -/
theorem bcp39_leaf_quadrant_pos_far (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2)) (ha : IsAlg (l1 / l2)) (hμ : ∀ i, μ i ≠ 0)
    (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) (ε' : ℝ) (hε'' : 0 < ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (∫ α in ((m2set s nuAlg μ ε X \
          {α : ℝ | |α| ≤ X ^ (-(1 / 2 : ℝ))}) ∩ {α : ℝ | 0 < α}),
        twoPrimeMoment l1 l2 η ε X α) ≤ C * η * X ^ (8 / 3 + ε') := by
  sorry

/-- LEAF: the weighted two-prime moment integrated over the far
nonpositive part of m2, where alpha is at most 0 and absolute alpha
exceeds X to the minus one half, is bounded by a constant times eta X to
the 8/3 plus epsilon prime. -/
theorem bcp39_leaf_quadrant_neg_far (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2)) (ha : IsAlg (l1 / l2)) (hμ : ∀ i, μ i ≠ 0)
    (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) (ε' : ℝ) (hε'' : 0 < ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (∫ α in ((m2set s nuAlg μ ε X \
          {α : ℝ | |α| ≤ X ^ (-(1 / 2 : ℝ))}) \ {α : ℝ | 0 < α}),
        twoPrimeMoment l1 l2 η ε X α) ≤ C * η * X ^ (8 / 3 + ε') := by
  sorry

/-- Splitting theorem with the exact statement of the sealed leaf. -/
theorem bcp39_alg_p2_split (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2)) (ha : IsAlg (l1 / l2)) (hμ : ∀ i, μ i ≠ 0)
    (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) (ε' : ℝ) (hε'' : 0 < ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      (∫ α in m2set s nuAlg μ ε X, twoPrimeMoment l1 l2 η ε X α) ≤
        C * η * X ^ (8 / 3 + ε') := by
  obtain ⟨C1, hC1, H1⟩ := bcp39_leaf_quadrant_pos_near s l1 l2 μ η ε hs h1 h2 hr hi ha hμ hη hε hε' ε' hε''
  obtain ⟨C2, hC2, H2⟩ := bcp39_leaf_quadrant_neg_near s l1 l2 μ η ε hs h1 h2 hr hi ha hμ hη hε hε' ε' hε''
  obtain ⟨C3, hC3, H3⟩ := bcp39_leaf_quadrant_pos_far s l1 l2 μ η ε hs h1 h2 hr hi ha hμ hη hε hε' ε' hε''
  obtain ⟨C4, hC4, H4⟩ := bcp39_leaf_quadrant_neg_far s l1 l2 μ η ε hs h1 h2 hr hi ha hμ hη hε hε' ε' hε''
  let C : ℝ := C1 + C2 + C3 + C4
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    linarith
  · filter_upwards [H1, H2, H3, H4, eventually_ge_atTop (1 : ℝ)] with X h1X h2X h3X h4X hX1
    set E : Set ℝ := m2set s nuAlg μ ε X with hEdef
    set B : Set ℝ := {α : ℝ | |α| ≤ X ^ (-(1 / 2 : ℝ))} with hBdef
    set P : Set ℝ := {α : ℝ | 0 < α} with hPdef
    have hBmeas : MeasurableSet B := by
      dsimp [B]
      exact measurableSet_le (continuous_abs.measurable) measurable_const
    have hPmeas : MeasurableSet P := by
      dsimp [P]
      exact measurableSet_Ioi
    have hT := twoPrimeMoment_integrable_p2 l1 l2 η ε X
    have hIntE : IntegrableOn (fun α => twoPrimeMoment l1 l2 η ε X α) E := hT.integrableOn
    have hIntEB : IntegrableOn (fun α => twoPrimeMoment l1 l2 η ε X α) (E ∩ B) :=
      hT.integrableOn
    have hIntEdB : IntegrableOn (fun α => twoPrimeMoment l1 l2 η ε X α) (E \ B) :=
      hT.integrableOn
    have hsplitB := (integral_inter_add_sdiff (s := E) hBmeas hIntE).symm
    have hsplit1 := (integral_inter_add_sdiff (s := E ∩ B) hPmeas hIntEB).symm
    have hsplit2 := (integral_inter_add_sdiff (s := E \ B) hPmeas hIntEdB).symm
    have heq : (∫ α in E, twoPrimeMoment l1 l2 η ε X α) =
        ((∫ α in (E ∩ B) ∩ P, twoPrimeMoment l1 l2 η ε X α) +
          (∫ α in (E ∩ B) \ P, twoPrimeMoment l1 l2 η ε X α)) +
        ((∫ α in (E \ B) ∩ P, twoPrimeMoment l1 l2 η ε X α) +
          (∫ α in (E \ B) \ P, twoPrimeMoment l1 l2 η ε X α)) := by
      calc (∫ α in E, twoPrimeMoment l1 l2 η ε X α)
          = (∫ α in E ∩ B, twoPrimeMoment l1 l2 η ε X α) +
              (∫ α in E \ B, twoPrimeMoment l1 l2 η ε X α) := hsplitB
        _ = ((∫ α in (E ∩ B) ∩ P, twoPrimeMoment l1 l2 η ε X α) +
              (∫ α in (E ∩ B) \ P, twoPrimeMoment l1 l2 η ε X α)) +
            ((∫ α in (E \ B) ∩ P, twoPrimeMoment l1 l2 η ε X α) +
              (∫ α in (E \ B) \ P, twoPrimeMoment l1 l2 η ε X α)) := by
          rw [hsplit1, hsplit2]
    have hsum : ((∫ α in (E ∩ B) ∩ P, twoPrimeMoment l1 l2 η ε X α) +
          (∫ α in (E ∩ B) \ P, twoPrimeMoment l1 l2 η ε X α)) +
        ((∫ α in (E \ B) ∩ P, twoPrimeMoment l1 l2 η ε X α) +
          (∫ α in (E \ B) \ P, twoPrimeMoment l1 l2 η ε X α)) ≤
        C * η * X ^ (8 / 3 + ε') := by
      have hp : 0 ≤ X ^ (8 / 3 + ε') := Real.rpow_nonneg (by linarith) _
      have hadd : ((∫ α in (E ∩ B) ∩ P, twoPrimeMoment l1 l2 η ε X α) +
            (∫ α in (E ∩ B) \ P, twoPrimeMoment l1 l2 η ε X α)) +
          ((∫ α in (E \ B) ∩ P, twoPrimeMoment l1 l2 η ε X α) +
            (∫ α in (E \ B) \ P, twoPrimeMoment l1 l2 η ε X α)) ≤
          ((C1 * η * X ^ (8 / 3 + ε') + C2 * η * X ^ (8 / 3 + ε')) +
            (C3 * η * X ^ (8 / 3 + ε') + C4 * η * X ^ (8 / 3 + ε'))) := by
        exact add_le_add (add_le_add h1X h2X) (add_le_add h3X h4X)
      calc _ ≤ ((C1 * η * X ^ (8 / 3 + ε') + C2 * η * X ^ (8 / 3 + ε')) +
            (C3 * η * X ^ (8 / 3 + ε') + C4 * η * X ^ (8 / 3 + ε'))) := hadd
        _ = C * η * X ^ (8 / 3 + ε') := by dsimp [C]; ring
    exact heq.trans_le hsum

end LeanLab.LZPowersOfTwo.Burst8P2
