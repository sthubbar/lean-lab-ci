import LeanLab.HelfgottMajor.MainRepairedTail1129
import LeanLab.HelfgottMajor.TailOneSided1129
import LeanLab.HelfgottMajor.TailZeroShift1129

/-!
ROUTE BURST S3, burst fable-20261129, step tailrepoint-p3, 2026-11-29.
P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Theorem 1.1, page 3,
proof on pages 56 and 57, with Lemma 4.5, pages 40 to 42, and Theorem 3.1, pages 9 and 10.

`MainRepairedTail1129` reaches Theorem 1.1 without the blocked Lemma 4.5 step, at the price of
the first constant: 1.83e-21 for every primitive chi and 9.2e-22 for real chi, in place of the
printed 5.281e-22. This file removes the gap between the two: the constant 9.2e-22 holds for
EVERY primitive chi. Two repaired forms of Lemma 4.5 from this burst give it, with no pairing
of rho and 1 minus rho:
- nonzero shift: `TailOneSided1129.tail_mass_bound_one_sided_of_book`. Of the two half lines
  only the one with the sign of Im rho opposite to the sign of delta carries the envelope of
  Corollary 3.2; the other carries the bound of display 3.3 of Theorem 3.1, which is below
  1.3e-11 times the envelope. The one sided zero count of the cited input is then enough.
- zero shift: `TailZeroShift1129.tail_mass_bound_zero_shift`. The Gaussian Mellin transform
  at zero shift commutes with conjugation, so rho pairs with 1 minus conj rho, which is a zero
  of the same L function with the same multiplicity for every chi.
The boundary term of display 4.27 on page 38, dropped in the paper after display 4.28, is kept
in both, and it is what separates 9.2e-22 from the printed 5.281e-22.

Named inputs, both cited: BookZeroCount, P0014 page 38 display 4.26 in the one sided form of
the book, page 431 display 16.21; HelfgottInput, the verified zeros, P0014 page 56.

No open step is written in this file. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.MainRepairedTailAll1129
open Real LeanLab.HelfgottArcs LeanLab.HelfgottMajor.SplitGaussian123

/-- PROVED, CONDITIONAL ON hB and hG ONLY. P0014 Theorem 1.1, page 3, for EVERY primitive chi
and every admissible shift, with first constant 9.2e-22 in place of 5.281e-22 and every other
constant as printed. The zeros above the height 10^8 / q of display 4.86 are bounded by
`TailOneSided1129.tail_mass_bound_one_sided_of_book` at nonzero shift and by
`TailZeroShift1129.tail_mass_bound_zero_shift` at zero shift; the numbers at that height are
those of `MainRepairedTail1129.repaired_tail_numeric`. No form of the blocked Lemma 4.5 step
and no form of the sealed residue step is used. -/
theorem theorem_1_1_repaired_all_of_book
    (hB : MainHyps123.BookZeroCount)
    (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q]
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    MajorShape etaHeart χ δ x (9.2e-22 + 1 / sqrt x * (650400 / sqrt q + 112)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hq' : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hδ' : |δ| ≤ 1200000 / (q : ℝ) := by norm_num at hδ ⊢; exact hδ
  have hx1 : (1 : ℝ) ≤ x := by
    have hx' : (1e8 : ℝ) ≤ x := by norm_num at hx ⊢; exact hx
    linarith
  have hT := (Decomp123.height_conditions hq1 hq' hδ').2
  obtain ⟨hn1, hn2⟩ := MainRepairedTail1129.repaired_tail_numeric q hq' δ hδ'
  have hPV : MainHyps123.PolyaVinogradov420 :=
    fun _ _ χ hχ hq => PVTailWire1122.polya_vinogradov_4_20 χ hχ hq
  by_cases hδ0 : δ = 0
  · subst hδ0
    obtain ⟨hs, hb⟩ := TailZeroShift1129.tail_mass_bound_zero_shift hB q χ hχ
      (1e8 / (q : ℝ)) hT (fun s h0 h1 hτ => Prep1122A33Uncond.corollary_3_2_k0 0 s h0 h1 hτ)
    have hH := high_zero_bound_of_mass χ 0 x (1e8 / (q : ℝ)) _ hx1 hs hb
    exact MainRepairedTail1129.major_shape_of_high_budget hPV hB
      Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier
      hG x hx q hq χ hχ 0 hδ _ _ hH (by linarith)
  · obtain ⟨hs, hb⟩ := TailOneSided1129.tail_mass_bound_one_sided_of_book hB q χ hχ δ
      (1e8 / (q : ℝ)) hδ0 hT
      (fun s h0 h1 hτ => Prep1122A33Uncond.corollary_3_2_k0 δ s h0 h1 hτ)
    have hH := high_zero_bound_of_mass χ δ x (1e8 / (q : ℝ)) _ hx1 hs hb
    exact MainRepairedTail1129.major_shape_of_high_budget hPV hB
      Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier
      hG x hx q hq χ hχ δ hδ _ _ hH (by linarith)

/-- The same statement with the zero count taken from the sealed open LEAF
`ZeroCount1623.book_zero_count`, which is the only open declaration it rests on. -/
theorem theorem_1_1_repaired_all_frontier
    (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q]
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    MajorShape etaHeart χ δ x (9.2e-22 + 1 / sqrt x * (650400 / sqrt q + 112)) :=
  theorem_1_1_repaired_all_of_book MainHyps123.book_zero_count_named_match
    hG x hx q hq χ hχ δ hδ

end LeanLab.HelfgottMajor.MainRepairedTailAll1129

#print axioms LeanLab.HelfgottMajor.MainRepairedTailAll1129.theorem_1_1_repaired_all_of_book
#print axioms LeanLab.HelfgottMajor.MainRepairedTailAll1129.theorem_1_1_repaired_all_frontier
