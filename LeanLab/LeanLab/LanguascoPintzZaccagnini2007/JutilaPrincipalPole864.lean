import LeanLab.LanguascoPintzZaccagnini2007.JutilaLeftLine864
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles

namespace LeanLab.LPZ2007

open Complex Filter
open scoped Topology

noncomputable section

/-- The principal residue in Jutila page 53.
The Euler factor is the residue of the principal L function at one.
At zero the Gamma factor and the cutoff difference give the logarithmic value.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_principal_pole_residue864 (q : ℕ) [NeZero q] (s : ℂ) (hs : s.re < 1)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    residue (fun w => DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
      ((B : ℂ) ^ w - (A : ℂ) ^ w) * Gamma w) (-s) =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) *
        (if s = 0 then (↑(Real.log B - Real.log A) : ℂ)
         else Gamma (-s) * ((B : ℂ) ^ (-s) - (A : ℂ) ^ (-s))) := by
  let _ : NeZero (A : ℂ) := ⟨ofReal_ne_zero.mpr hA.ne'⟩
  let _ : NeZero (B : ℂ) := ⟨ofReal_ne_zero.mpr hB.ne'⟩
  let f (w : ℂ) := (B : ℂ) ^ w - (A : ℂ) ^ w
  have hf : Differentiable ℂ f :=
    (differentiable_const_cpow_of_neZero _).sub (differentiable_const_cpow_of_neZero _)
  obtain ⟨g, hg, he, hg₀⟩ := jutila_gamma_zero_regular864 f hf.differentiableOn (by simp [f])
  have hgP : ContinuousAt g (-s) := by
    have hU : IsOpen { w : ℂ | -1 < w.re } := isOpen_lt continuous_const continuous_re
    have hp : (-s) ∈ { w : ℂ | -1 < w.re } := by
      change -1 < (-s).re
      rw [neg_re]
      linarith
    exact (hg.differentiableAt (hU.mem_nhds hp)).continuousAt
  have hgValue : g (-s) =
      (if s = 0 then (↑(Real.log B - Real.log A) : ℂ)
       else Gamma (-s) * ((B : ℂ) ^ (-s) - (A : ℂ) ^ (-s))) := by
    by_cases hz : s = 0
    · rw [hz, neg_zero, ite_eq_left rfl, hg₀]
      have derivCpow (X : ℝ) (hX : 0 < X) :
          HasDerivAt (fun w : ℂ => (X : ℂ) ^ w) (↑(Real.log X) : ℂ) 0 := by
        have h := (hasStrictDerivAt_const_cpow (x := (X : ℂ)) (y := 0)
          (Or.inl (ofReal_ne_zero.mpr hX.ne'))).hasDerivAt
        simpa only [cpow_zero, one_mul, ← Complex.ofReal_log hX.le] using h
      have h := (derivCpow B hB).sub (derivCpow A hA)
      change HasDerivAt f ((↑(Real.log B) : ℂ) - ↑(Real.log A)) 0 at h
      rw [h.deriv, Complex.ofReal_sub]
    · rw [ite_eq_right hz, he (-s) (neg_ne_zero.mpr hz)]
  have hshift : Tendsto (fun w : ℂ => 1 + s + w) (𝓝[≠] (-s)) (𝓝[≠] (1 : ℂ)) := by
    have h := ((Homeomorph.addLeft (1 + s)).map_punctured_nhds_eq (-s)).le
    simpa only [Tendsto, Homeomorph.coe_addLeft, add_neg_cancel_right] using h
  have hpole := (DirichletCharacter.LFunctionTrivChar_residue_one (N := q)).comp hshift
  have hgP' : Tendsto g (𝓝[≠] (-s)) (𝓝 (g (-s))) := hgP.continuousWithinAt
  have hw : ∀ᶠ w in 𝓝[≠] (-s), w ≠ 0 := by
    by_cases h : -s = 0
    · rw [h]
      exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
  rw [← hgValue]
  apply residue_eq_of_tendsto
  refine (hpole.mul hgP').congr' ?_
  filter_upwards [hw] with w h
  rw [he w h]
  dsimp [f, Function.comp_def]
  ring

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_principal_pole_residue864
