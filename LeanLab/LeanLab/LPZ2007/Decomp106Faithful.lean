import LeanLab.LPZ2007.IwB3Fix1122
import LeanLab.LPZ2007.IwaniecFaithful

/-!
COORD1 stream S3: the Corollary 4.2 branch of `Decomp106` from the faithful Iwaniec input.

`Decomp106.exceptional_radical` and `Decomp106.nonreal_exceptional_radical` take the sealed
`IwaniecZeroFree` as an explicit hypothesis, and `Decomp106.cor42_decomposed` uses the sealed
`iwaniec` in its body. Those statements stay unchanged. The body of `cor42_decomposed` cannot
be switched in place without an import cycle, since the corrected radical growth lives in
`IwB3Fix1122`, which imports `Decomp106`. So this file adds parallel theorems with the suffix
`_faithful`, reusing `IwB3Fix1122.exceptional_radical1122` rather than duplicating it.

Chain: `iwaniec_faithful : IwaniecFaithful`, the cited Iwaniec 1974 Theorem 2 page 97, gives
`IwaniecFaithful.CorrectedRegion` by `correctedRegion_of_faithful`, which gives
`IwB3Fix1122.IwaniecZeroFree3` by `zeroFree3_of_correctedRegion` below.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.Decomp106Faithful

open Real

/-- The corrected region of the route equals `IwaniecZeroFree3` up to `4 * 10 ^ 4 = 40000`. -/
theorem zeroFree3_of_correctedRegion (h : IwaniecFaithful.CorrectedRegion) :
    IwB3Fix1122.IwaniecZeroFree3 := by
  intro r hr χ hprim hnr s hs
  have heq : IwB3Fix1122.iwB3 r s.im =
      40000 * (Real.log (2 * (oddRad r : ℝ)) +
        (Real.log ((r : ℝ) * (|s.im| + 3)) *
          Real.log (2 * Real.log ((r : ℝ) * (|s.im| + 3)))) ^ (3 / 4 : ℝ)) := by
    unfold IwB3Fix1122.iwB3
    norm_num
  rw [heq] at hs
  exact h r hr χ hprim hnr s hs

/-- The faithful Iwaniec 1974 Theorem 2 implies `IwaniecZeroFree3`. -/
theorem zeroFree3_of_faithful (h : IwaniecFaithful) : IwB3Fix1122.IwaniecZeroFree3 :=
  zeroFree3_of_correctedRegion (IwaniecFaithful.correctedRegion_of_faithful h)

/-- `Decomp106.nonreal_exceptional_radical` with the faithful Iwaniec hypothesis. -/
theorem nonreal_exceptional_radical_faithful (hiw : IwaniecFaithful)
    (H T : ℝ) (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∃ c X0 : ℝ, 0 < c ∧ ∀ X P : ℝ, X0 ≤ X → PRange X P →
      ∀ z ∈ EZero X H T P, (∃ a, (z.2.1 a).im ≠ 0) →
        c * Lg X ^ 2 ≤ (oddRad z.1 : ℝ) :=
  IwB3Fix1122.nonreal_radical_growth1122 (zeroFree3_of_faithful hiw) H T hH hT

/-- `Decomp106.exceptional_radical` with the faithful Iwaniec hypothesis. -/
theorem exceptional_radical_faithful (hclass : RealPrimitiveModulus)
    (hzero : RealZeroBound) (hiw : IwaniecFaithful)
    (H T : ℝ) (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∃ c X0 : ℝ, 0 < c ∧ ∀ X P : ℝ, X0 ≤ X → PRange X P →
      ∀ z ∈ EZero X H T P, c * Lg X ^ 2 ≤ (oddRad z.1 : ℝ) :=
  IwB3Fix1122.exceptional_radical1122 hclass hzero (zeroFree3_of_faithful hiw) H T hH hT

/-- `Decomp106.cor42_decomposed` with the Iwaniec input taken from the faithful
`iwaniec_faithful` in place of the sealed stronger `iwaniec`. CONDITIONAL on the same
unproved leaves and cited inputs as `cor42_decomposed`, except `iwaniec`. -/
theorem cor42_decomposed_faithful : Cor42 := by
  obtain ⟨η0, hη0, hf⟩ := Decomp106.explicit_formula_family lemma41 jutila
  refine ⟨η0, hη0, ?_⟩
  intro η hη hηsmall
  obtain ⟨Cstar, C1, B, H, T, Xf, hC, hH, hT, hf⟩ := hf η hη hηsmall
  obtain ⟨c, Xr, hc, hr⟩ := exceptional_radical_faithful realPrimitiveModulus realZeroBound
    iwaniec_faithful H T hH hT
  refine ⟨Cstar, C1, c, B, max Xf Xr, hC, hc, ?_⟩
  intro X hX
  obtain ⟨P, hP, rs, hcard, hsource, hgood, hall⟩ :=
    hf X (le_trans (le_max_left _ _) hX)
  refine ⟨P, hP, rs, hcard, ?_, hgood, hall⟩
  intro r hmem
  obtain ⟨z, hz, hzr⟩ := hsource r hmem
  simpa only [hzr] using hr X P (le_trans (le_max_right _ _) hX) hP z hz

end LeanLab.LPZ2007.Decomp106Faithful
