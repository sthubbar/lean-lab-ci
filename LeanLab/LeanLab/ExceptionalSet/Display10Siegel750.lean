import LeanLab.PNTPort.DirichletZF.Siegel

/-!
Brüdern and Perelli 1998, page 358 display 10.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Display10Effective

/-- The lower bound at one used for P0082 page 358 display 10.
The existential constant here comes from Siegel's theorem. -/
theorem quadratic_L1_lower_siegel_task750 :
    ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → c / Real.sqrt r ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨c, hc, h⟩ := LeanLab.PNTPort.DirichletZF.siegel (1 / 2 : ℝ) (by norm_num)
  refine ⟨c, hc, fun r hr χ _ hsq hne => ?_⟩
  let _ : NeZero r := hr
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg r)]
  exact h r χ hne hsq

end LeanLab.ExceptionalSet.UpJ200.Display10Effective
