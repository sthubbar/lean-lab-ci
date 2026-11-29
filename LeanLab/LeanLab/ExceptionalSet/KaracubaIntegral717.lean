import LeanLab.ExceptionalSet.BG2026MinorCont
import LeanLab.ExceptionalSet.KaracubaSplit

/-!
Orthogonality for the finite moment count on Karacuba page 246.
The one dimensional identity is already proved in BG2026MinorCont.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open MeasureTheory LeanLab.ExceptionalSet.U1539

/-- A character integrates to one on the unit cube at frequency zero and to zero otherwise.
This is the orthogonality step in the counting interpretation of J on Karacuba page 246. -/
theorem unit_cube_character717 (n : ℕ) (l : Fin n → ℤ) :
    (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
      eC (∑ j : Fin n, α j * (l j : ℝ))) = if l = 0 then 1 else 0 := by
  rw [volume_pi, Measure.restrict_pi_pi]
  have hp : ∀ α : Fin n → ℝ, eC (∑ j : Fin n, α j * (l j : ℝ)) =
      ∏ j : Fin n, eC (α j * (l j : ℝ)) := by
    intro α
    simp only [eC, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  simp only [hp]
  rw [integral_fintype_prod_eq_prod (f := fun j x => eC (x * (l j : ℝ)))]
  have hc (m : ℤ) : (∫ x in Set.Icc (0 : ℝ) 1, eC (x * (m : ℝ))) =
      if m = 0 then 1 else 0 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa only [eC, LeanLab.ExceptionalSet.BG2026.eC, mul_comm] using
      LeanLab.ExceptionalSet.BG2026.integral_eC_int m
  simp only [hc]
  have h := Finset.prod_boole (M₀ := ℂ) (s := Finset.univ) (p := fun j : Fin n => l j = 0)
  simpa only [Finset.mem_univ, forall_const, funext_iff, Pi.zero_apply] using h

#print axioms unit_cube_character717

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
