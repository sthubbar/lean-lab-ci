/-
Jia 1996, Lemma 27, pages 281 to 282.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
The sealed group4_lower is unchanged.
One import beyond the sealed header, `Decomp564c`, supplies Jia's two source
mean value families; see the note on `remainder_lower_of_families` below.
-/
import LeanLab.Languasco2004.GroupSplit548
import LeanLab.Languasco2004.Decomp564a
import LeanLab.Languasco2004.Decomp564c

namespace LeanLab.Languasco2004.Decomp548d
open Finset Real Decomp279a Decomp316c GroupSplit548
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF. Jia page 281, Lemma 27, supporting display 65 on page 286.
Only region 30 of group 4 is bounded. The coefficient is 0.000303.
The finite caps, strict endpoints and recovery clipping remain explicit. -/
theorem region30_lower :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n => pieceSum 4 30 true N (localization N ε) n <
        0.000303 * scale N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B :=
  Decomp564a.region30_lower_from_transfers

/-- Private assembly for `remainder_lower`: the group 4 complement of region 30 is
the disjoint union of Jia's two source mean value families, `labels11` (regions
33, 36, 38, 40, 42, 46, 49, coefficient 0.014887) and `labels12` (regions 53, 66,
coefficient 0.009392), and 0.014887 + 0.009392 = 0.024279. The two hypotheses are
exactly `Decomp564b.family11_lower_from_transfers` and
`Decomp564c.family12_lower_from_transfers`, which are imported here (module
`Decomp564c` re-exports `Decomp564b`). Their closures still hold the four
source leaves `prime_to_rough11`, `rough11_to_integral`, `prime_to_rough12` and
`rough12_to_integral` of Jia Lemmas 12, 18, 20 and 21, so the theorem below
inherits those four unproved leaves as an axiom: this file assembles the finite
exceptional set and neither proves nor claims the analytic transfers. -/
private theorem remainder_lower_of_families
    (h11 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n =>
          Model564.primeModel Model564.labels11 N (localization N ε) n <
            0.014887 * scale N (localization N ε) n)).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B)
    (h12 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n =>
          Model564.primeModel Model564.labels12 N (localization N ε) n <
            0.009392 * scale N (localization N ε) n)).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n => pieceSum 4 30 false N (localization N ε) n <
        0.024279 * scale N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e1, he1, h1⟩ := h11
  obtain ⟨e2, he2, h2⟩ := h12
  refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
  intro ε B hε he hB
  obtain ⟨C1, N1, hC1⟩ := h1 ε B hε (he.trans_le (min_le_left _ _)) hB
  obtain ⟨C2, N2, hC2⟩ := h2 ε B hε (he.trans_le (min_le_right _ _)) hB
  refine ⟨C1 + C2, max N1 N2, ?_⟩
  intro N hN
  have hb := combine_counts (window N ε)
    (Model564.primeModel Model564.labels11 N (localization N ε))
    (Model564.primeModel Model564.labels12 N (localization N ε))
    (pieceSum 4 30 false N (localization N ε)) (scale N (localization N ε))
    0.014887 0.009392 0.024279
    (C1 * windowLength N ε / Real.log N ^ B)
    (C2 * windowLength N ε / Real.log N ^ B)
    (by norm_num) (Model564.primeModel_remainder N (localization N ε))
    (hC1 N ((le_max_left _ _).trans hN))
    (hC2 N ((le_max_right _ _).trans hN))
  convert hb using 1 <;> ring

/-- LEAF. Jia page 282, Lemma 27, supporting display 65 on page 286.
Only group 4 with region 30 removed is bounded. The coefficient is 0.024279.
This is a proper subfamily of the parent group. Endpoint conventions stay sealed. -/
theorem remainder_lower :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n => pieceSum 4 30 false N (localization N ε) n <
        0.024279 * scale N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B :=
  remainder_lower_of_families
    Decomp564b.family11_lower_from_transfers
    Decomp564c.family12_lower_from_transfers

/-- Jia Lemma 27: the exact sealed group4_lower statement follows
from the two smaller region estimates. CONDITIONAL ON region30_lower
and remainder_lower. There is no admission in this assembly. -/
theorem group4_lower_from_parts :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n => groupSum 4 N (localization N ε) n <
        0.024582 * scale N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e1, he1, h1⟩ := region30_lower
  obtain ⟨e2, he2, h2⟩ := remainder_lower
  refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
  intro ε B hε he hB
  obtain ⟨C1, N1, hC1⟩ := h1 ε B hε (he.trans_le (min_le_left _ _)) hB
  obtain ⟨C2, N2, hC2⟩ := h2 ε B hε (he.trans_le (min_le_right _ _)) hB
  refine ⟨C1 + C2, max N1 N2, ?_⟩
  intro N hN
  have hb := combine_counts (window N ε)
    (pieceSum 4 30 true N (localization N ε))
    (pieceSum 4 30 false N (localization N ε))
    (groupSum 4 N (localization N ε)) (scale N (localization N ε))
    0.000303 0.024279 0.024582
    (C1 * windowLength N ε / Real.log N ^ B)
    (C2 * windowLength N ε / Real.log N ^ B)
    (by norm_num) (pieceSum_add 4 30 N (localization N ε))
    (hC1 N ((le_max_left _ _).trans hN))
    (hC2 N ((le_max_right _ _).trans hN))
  convert hb using 1 <;> ring

#print axioms region30_lower
#print axioms remainder_lower_of_families
#print axioms remainder_lower
#print axioms group4_lower_from_parts
end
end LeanLab.Languasco2004.Decomp548d
