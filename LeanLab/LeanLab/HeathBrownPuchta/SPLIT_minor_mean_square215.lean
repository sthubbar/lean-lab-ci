import LeanLab.HeathBrownPuchta.Decomp130Elementary

namespace LeanLab.HeathBrownPuchta.Decomp130
open Real Filter MeasureTheory LeanLab.Linnik
open LeanLab.HeathBrownPuchta.Decomp1530a
open LeanLab.HeathBrownPuchta.Decomp1530b
open LeanLab.HeathBrownPuchta.Assembly

/-- LEAF: Step one supplies the eventual upper bound for the full mean square
on the unit interval, before the major arc part is subtracted. -/
theorem minor_mean_square215_full_upper :
    ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 → ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      Jint N w (Lpar N 13) ≤
        (C0 * (78342 / 10000) * LeanLab.HeathBrownPuchta.Lemma8Const.C2 /
          Real.log 2 ^ 2 + 1 / Real.log 2 + ε) * N := by
  sorry

/-- LEAF: Step two supplies the eventual lower bound for the major arc mean
square, with the factor two times one minus w. -/
theorem minor_mean_square215_major_lower :
    ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 → ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      (2 * (1 - w) * C0 * LeanLab.HeathBrownPuchta.Lemma8Const.C2 /
        Real.log 2 ^ 2 - ε) * N ≤
      ∫ α in majorArcs N w, ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2 := by
  sorry

/-- The minor arc mean square assembled from the full upper bound and the
major arc lower bound by the exact integral partition. -/
theorem minor_mean_square215_split : ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 → ∀ ε > 0, ∀ᶠ N : ℕ in atTop, (∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N w, ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2) ≤ (C0 * (78342 / 10000 - 2 + 2 * w) * LeanLab.HeathBrownPuchta.Lemma8Const.C2 / Real.log 2 ^ 2 + 1 / Real.log 2 + ε) * N := by
  obtain ⟨a, ha, hfull⟩ := minor_mean_square215_full_upper
  obtain ⟨b, hb, hmajor⟩ := minor_mean_square215_major_lower
  let w0 : ℝ := min a b
  have hw0 : w0 > 0 := lt_min ha hb
  refine ⟨w0, hw0, ?_⟩
  intro w hw hww
  have hwa : w ≤ a := le_trans hww (min_le_left a b)
  have hwb : w ≤ b := le_trans hww (min_le_right a b)
  intro ε hε
  let J : ℕ → ℝ := fun N => Jint N w (Lpar N 13)
  let JM : ℕ → ℝ := fun N =>
    ∫ α in majorArcs N w, ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2
  let Jm : ℕ → ℝ := fun N =>
    ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N w,
      ‖Sp N w α * Tp (Lpar N 13) α‖ ^ 2
  have hsplit : ∀ N, J N = JM N + Jm N := by
    intro N
    exact mean_square_split215 N w
  have h8 : ∀ δ > 0, ∀ᶠ N : ℕ in atTop,
      J N ≤ (C0 * (78342 / 10000) * LeanLab.HeathBrownPuchta.Lemma8Const.C2 /
        Real.log 2 ^ 2 + 1 / Real.log 2 + δ) * N := by
    intro δ hδ
    simpa only [J] using hfull w hw hwa δ hδ
  have hM : ∀ δ > 0, ∀ᶠ N : ℕ in atTop,
      (2 * (1 - w) * C0 * LeanLab.HeathBrownPuchta.Lemma8Const.C2 /
        Real.log 2 ^ 2 - δ) * N ≤ JM N := by
    intro δ hδ
    simpa only [JM] using hmajor w hw hwb δ hδ
  have h := LeanLab.HeathBrownPuchta.Assembly.lemma9_of_lemma8
    (C0 := C0) (C1 := (78342 / 10000 : ℝ))
    (C2 := LeanLab.HeathBrownPuchta.Lemma8Const.C2) (w := w)
    (J := J) (JM := JM) (Jm := Jm) hsplit h8 hM
  simpa only [Jm] using h ε hε

end LeanLab.HeathBrownPuchta.Decomp130
