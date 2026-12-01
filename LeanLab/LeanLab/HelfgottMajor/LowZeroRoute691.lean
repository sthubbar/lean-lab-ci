import LeanLab.HelfgottMajor.RealAxisBand

/-!
A qualitative route toward the low zero box, task691.
The real axis result gives a zero free neighborhood of each compact positive real segment.
It gives no explicit height and does not prove any empty box leaf.
Source context: Helfgott arXiv 1305.2897v4, Section 4.6 page 56 and display 4.26 page 38.
This is a derived support result, not a numerical assertion from the paper.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.LowZeroRoute691

/-- Every compact positive real segment has some positive zero free height for a
nonprincipal character of modulus at most seventeen. The height is not explicit. -/
theorem exists_zero_free_height {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (hq : q ≤ 17)
    (a b : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| < ε →
      DirichletCharacter.LFunction χ z ≠ 0 := by
  let K : Set ℂ := Complex.ofReal '' Set.Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hopen : IsOpen {z : ℂ | DirichletCharacter.LFunction χ z ≠ 0} :=
    isOpen_ne.preimage (DirichletCharacter.differentiable_LFunction hne).continuous
  have hsub : K ⊆ {z : ℂ | DirichletCharacter.LFunction χ z ≠ 0} := by
    rintro z ⟨σ, hσ, rfl⟩
    exact RealAxisKernel.LFunction_ofReal_ne_zero_of_le_seventeen χ hne hq
      (lt_of_lt_of_le ha hσ.1)
  obtain ⟨ε, hε, hthick⟩ := hK.exists_thickening_subset_open hopen hsub
  refine ⟨ε, hε, ?_⟩
  intro z hza hzb hzim
  apply hthick
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(z.re : ℂ), ⟨z.re, ⟨hza, hzb⟩, rfl⟩, ?_⟩
  have hd : dist z (z.re : ℂ) = |z.im| := by
    rw [dist_eq_norm]
    have hz : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rwa [hd]

end LeanLab.HelfgottMajor.LowZeroRoute691
