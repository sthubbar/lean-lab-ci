import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.Analytic.Order

/-!
Kumchev and Liu, P0088 page 15, the finite zero set for A2.2.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task923

open Set Complex

/-- Page 15, the explicit formula input to A2.2. A primitive character has
finitely many zeros in the open critical strip up to any fixed height. -/
theorem finite_critical_strip_zeros (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprimitive : χ.IsPrimitive) (T : ℝ) :
    {ρ : ℂ | χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}.Finite := by
  let K := Icc (0 : ℝ) 1 ×ℂ Icc (-T) T
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hmem {ρ : ℂ} (hr : 0 < ρ.re) (hr' : ρ.re < 1) (hi : |ρ.im| ≤ T) :
      ρ ∈ K := ⟨⟨hr.le, hr'.le⟩, abs_le.mp hi⟩
  by_cases hχ : χ = 1
  · have hq : q = 1 := by
      rw [DirichletCharacter.isPrimitive_def, hχ, DirichletCharacter.conductor_one]
        at hprimitive
      exact hprimitive.symm
    subst q
    refine hK.inter_riemannZetaZeros_finite.subset ?_
    rintro ρ ⟨hzero, hr, hr', hi⟩
    refine ⟨hmem hr hr' hi, ?_⟩
    change riemannZeta ρ = 0
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero
  · have ha : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
      fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
    have htwo : χ.LFunction 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)
    have hd := ha.preimage_zero_mem_codiscrete htwo
    have hf : (K ∩ {s : ℂ | χ.LFunction s = 0}).Finite := by
      have h := hK.finite_sdiff_of_mem_codiscreteWithin
        (Filter.codiscreteWithin_mono (Set.subset_univ _) hd)
      simpa only [Set.sdiff_eq, Set.preimage_compl, compl_compl, Set.preimage_singleton,
        Set.inter_ofPred_eq_sep] using h
    refine hf.subset ?_
    rintro ρ ⟨hzero, hr, hr', hi⟩
    exact ⟨hmem hr hr' hi, hzero⟩

#print axioms finite_critical_strip_zeros

end LeanLab.KumchevLiu2007.Task923
