/-
Split of major_remainder215 in LeanLab.HeathBrownPuchta.Decomp130Elementary.
The major arc estimate on even N is separated into the four residue classes
modulo eight, with a vanishing remainder function for each class. The leaves
state the same major arc lower bound restricted to one class, and the assembly
glues the four remainder functions into one sequence.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.HeathBrownPuchta.Decomp130Elementary

namespace LeanLab.HeathBrownPuchta.Decomp130
open Real Filter MeasureTheory LeanLab.Linnik
open LeanLab.HeathBrownPuchta.Decomp1530a
open LeanLab.HeathBrownPuchta.Decomp1530b
open LeanLab.HeathBrownPuchta.Assembly

/-- LEAF: Step one of the major arc lower bound, the residue class zero modulo
eight. There is a positive major arc cutoff such that for every positive
parameter up to the cutoff, a vanishing remainder sequence makes the stated
main term lower bound hold eventually on the even values of N that are zero
modulo eight. -/
theorem major_remainder215_mod8_0_r8m3c :
    ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 → ∃ r : ℕ → ℝ,
      Tendsto r atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in atTop, Even N → N % 8 = 0 →
          (27895 / 10000 * (1 - 2 * w) + r N) *
            (C0 * N * (Lpar N 13 : ℝ) ^ 13 / Real.log N ^ 2) ≤ maj N w := by
  sorry

/-- LEAF: Step two of the major arc lower bound, the residue class two modulo
eight. There is a positive major arc cutoff such that for every positive
parameter up to the cutoff, a vanishing remainder sequence makes the stated
main term lower bound hold eventually on the even values of N that are two
modulo eight. -/
theorem major_remainder215_mod8_2_r8m3c :
    ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 → ∃ r : ℕ → ℝ,
      Tendsto r atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in atTop, Even N → N % 8 = 2 →
          (27895 / 10000 * (1 - 2 * w) + r N) *
            (C0 * N * (Lpar N 13 : ℝ) ^ 13 / Real.log N ^ 2) ≤ maj N w := by
  sorry

/-- LEAF: Step three of the major arc lower bound, the residue class four
modulo eight. There is a positive major arc cutoff such that for every positive
parameter up to the cutoff, a vanishing remainder sequence makes the stated
main term lower bound hold eventually on the even values of N that are four
modulo eight. -/
theorem major_remainder215_mod8_4_r8m3c :
    ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 → ∃ r : ℕ → ℝ,
      Tendsto r atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in atTop, Even N → N % 8 = 4 →
          (27895 / 10000 * (1 - 2 * w) + r N) *
            (C0 * N * (Lpar N 13 : ℝ) ^ 13 / Real.log N ^ 2) ≤ maj N w := by
  sorry

/-- LEAF: Step four of the major arc lower bound, the residue class six modulo
eight. There is a positive major arc cutoff such that for every positive
parameter up to the cutoff, a vanishing remainder sequence makes the stated
main term lower bound hold eventually on the even values of N that are six
modulo eight. -/
theorem major_remainder215_mod8_6_r8m3c :
    ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 → ∃ r : ℕ → ℝ,
      Tendsto r atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in atTop, Even N → N % 8 = 6 →
          (27895 / 10000 * (1 - 2 * w) + r N) *
            (C0 * N * (Lpar N 13 : ℝ) ^ 13 / Real.log N ^ 2) ≤ maj N w := by
  sorry

/-- The major arc lower bound assembled from the four residue class leaves by
taking the least cutoff and gluing the four vanishing remainders into one. -/
theorem major_remainder215_split : ∃ w0 > (0 : ℝ), ∀ w : ℝ, 0 < w → w ≤ w0 → ∃ r : ℕ → ℝ, Tendsto r atTop (nhds 0) ∧ ∀ᶠ N : ℕ in atTop, Even N → (27895 / 10000 * (1 - 2 * w) + r N) * (C0 * N * (Lpar N 13 : ℝ) ^ 13 / Real.log N ^ 2) ≤ maj N w := by
  obtain ⟨a, ha, hmod0⟩ := major_remainder215_mod8_0_r8m3c
  obtain ⟨b, hb, hmod2⟩ := major_remainder215_mod8_2_r8m3c
  obtain ⟨c, hc, hmod4⟩ := major_remainder215_mod8_4_r8m3c
  obtain ⟨d, hd, hmod6⟩ := major_remainder215_mod8_6_r8m3c
  let w0 : ℝ := min (min (min a b) c) d
  have hw0 : w0 > 0 := lt_min (lt_min (lt_min ha hb) hc) hd
  refine ⟨w0, hw0, ?_⟩
  intro w hw hww
  have hwa : w ≤ a := le_trans hww (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hwb : w ≤ b := le_trans hww (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hwc : w ≤ c := le_trans hww (le_trans (min_le_left _ _) (min_le_right _ _))
  have hwd : w ≤ d := le_trans hww (min_le_right _ _)
  obtain ⟨r0, hr0, h0⟩ := hmod0 w hw hwa
  obtain ⟨r2, hr2, h2⟩ := hmod2 w hw hwb
  obtain ⟨r4, hr4, h4⟩ := hmod4 w hw hwc
  obtain ⟨r6, hr6, h6⟩ := hmod6 w hw hwd
  let r : ℕ → ℝ := fun N =>
    if N % 8 = 0 then r0 N
    else if N % 8 = 2 then r2 N
    else if N % 8 = 4 then r4 N
    else if N % 8 = 6 then r6 N
    else 0
  refine ⟨r, ?_, ?_⟩
  · rw [Metric.tendsto_atTop] at hr0 hr2 hr4 hr6 ⊢
    intro ε hε
    obtain ⟨N0, n0⟩ := hr0 ε hε
    obtain ⟨N2, n2⟩ := hr2 ε hε
    obtain ⟨N4, n4⟩ := hr4 ε hε
    obtain ⟨N6, n6⟩ := hr6 ε hε
    refine ⟨max (max (max N0 N2) N4) N6, ?_⟩
    intro N hN
    have hN0 : N0 ≤ N := by
      have hle : N0 ≤ max (max (max N0 N2) N4) N6 :=
        le_trans (le_max_left N0 N2)
          (le_trans (le_max_left (max N0 N2) N4) (le_max_left _ _))
      exact le_trans hle hN
    have hN2 : N2 ≤ N := by
      have hle : N2 ≤ max (max (max N0 N2) N4) N6 :=
        le_trans (le_max_right N0 N2)
          (le_trans (le_max_left (max N0 N2) N4) (le_max_left _ _))
      exact le_trans hle hN
    have hN4 : N4 ≤ N := by
      have hle : N4 ≤ max (max (max N0 N2) N4) N6 :=
        le_trans (le_max_right (max N0 N2) N4) (le_max_left _ _)
      exact le_trans hle hN
    have hN6 : N6 ≤ N := le_trans (le_max_right _ _) hN
    dsimp [r]
    split_ifs with h0' h2' h4' h6'
    · exact n0 N hN0
    · exact n2 N hN2
    · exact n4 N hN4
    · exact n6 N hN6
    · simpa using hε
  · filter_upwards [h0, h2, h4, h6] with N n0 n2 n4 n6 heN
    have hres : N % 8 = 0 ∨ N % 8 = 2 ∨ N % 8 = 4 ∨ N % 8 = 6 := by
      obtain ⟨k, rfl⟩ := heN
      omega
    rcases hres with h8 | h8 | h8 | h8
    · simpa [r, h8] using n0 heN h8
    · simpa [r, h8] using n2 heN h8
    · simpa [r, h8] using n4 heN h8
    · simpa [r, h8] using n6 heN h8

end LeanLab.HeathBrownPuchta.Decomp130
