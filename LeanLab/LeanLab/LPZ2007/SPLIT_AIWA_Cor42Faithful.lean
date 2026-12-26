import LeanLab.LPZ2007.IwB3Fix1122
import LeanLab.LPZ2007.SPLIT_AIWA_IwaniecFaithful

/-!
Job AIWA, W11000. Consumer 2, the Corollary 4.2 branch of `Decomp106`, on the faithful input of
`SPLIT_AIWA_IwaniecFaithful`. Split from that file because `IwB3Fix1122` imports `Decomp106`, which
`Eq25Split` reaches through `Repaired`, so the Eq25 consumer cannot import this file.
AI wrote this Lean code. Goldbach is open.
-/

open Real

noncomputable section
namespace LeanLab.LPZ2007.IwaniecFaithful

open LeanLab.LPZ2007

/-- The faithful theorem gives `IwB3Fix1122.IwaniecZeroFree3`, the input of `exceptional_radical1122`. -/
theorem zeroFree3_of_theorem2 (h : IwaniecTheorem2) : IwB3Fix1122.IwaniecZeroFree3 := by
  intro r hr χ hprim hnr s hs hz
  have := correctedRegion_of_theorem2 h r hr χ hprim hnr s
  have e : IwB3Fix1122.iwB3 r s.im =
      40000 * (Real.log (2 * (oddRad r : ℝ)) +
        (Real.log ((r : ℝ) * (|s.im| + 3)) * Real.log (2 * Real.log ((r : ℝ) * (|s.im| + 3)))) ^
          (3 / 4 : ℝ)) := by
    unfold IwB3Fix1122.iwB3
    dsimp only
    norm_num
  rw [e] at hs
  exact this hs hz

/-- Consumer 2. `Decomp106.cor42_decomposed` on the faithful input. The conclusion is `Cor42`.
CONDITIONAL on `Decomp106.explicit_formula_family`, `lemma41`, `jutila`, and `realZeroBound`. -/
theorem cor42_decomposed_faithful (h : IwaniecTheorem2) : Cor42 := by
  obtain ⟨η0, hη0, hf⟩ := Decomp106.explicit_formula_family lemma41 jutila
  refine ⟨η0, hη0, ?_⟩
  intro η hη hηsmall
  obtain ⟨Cstar, C1, B, H, T, Xf, hC, hH, hT, hf⟩ := hf η hη hηsmall
  obtain ⟨c, Xr, hc, hr⟩ := IwB3Fix1122.exceptional_radical1122 realPrimitiveModulus
    realZeroBound (zeroFree3_of_theorem2 h) H T hH hT
  refine ⟨Cstar, C1, c, B, max Xf Xr, hC, hc, ?_⟩
  intro X hX
  obtain ⟨P, hP, rs, hcard, hsource, hgood, hall⟩ :=
    hf X (le_trans (le_max_left _ _) hX)
  refine ⟨P, hP, rs, hcard, ?_, hgood, hall⟩
  intro r hmem
  obtain ⟨z, hz, hzr⟩ := hsource r hmem
  simpa only [hzr] using hr X P (le_trans (le_max_right _ _) hX) hP z hz

/-- Consumer 2 with the cited faithful input.
CONDITIONAL on `iwaniecTheorem2`, `Decomp106.explicit_formula_family`, `lemma41`, `jutila`, and `realZeroBound`. -/
theorem cor42_decomposed_viaTheorem2 : Cor42 := cor42_decomposed_faithful iwaniecTheorem2

end LeanLab.LPZ2007.IwaniecFaithful

#print axioms LeanLab.LPZ2007.IwaniecFaithful.zeroFree3_of_theorem2
#print axioms LeanLab.LPZ2007.IwaniecFaithful.cor42_decomposed_faithful
#print axioms LeanLab.LPZ2007.IwaniecFaithful.cor42_decomposed_viaTheorem2
