/-
P0069 page 33 and page 41. The density budgets force the retained family to be nonzero.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312c

namespace LeanLab.BHP1997.Task863LowerDensity
open Decomp312c

/-- The zero family has no nonzero reference density. -/
private theorem zero_reference_density_eq_zero {v : ℝ}
    (h : ReferenceDensity v (fun _ _ => 0)) : v = 0 := by
  by_contra hv
  have hvp : 0 < |v| := abs_pos.mpr hv
  obtain ⟨C, X, hCX⟩ := h 2 (by norm_num)
  let L : ℝ := max 1 (max X ((|C| + 1) / |v|))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := by linarith
  have hx : X ≤ Real.exp L :=
    ((le_max_left X _).trans (le_max_right 1 _)).trans (by have := Real.add_one_le_exp L; linarith)
  have hq : ((1 : ℕ) : ℝ) ≤ Real.log (Real.exp L) ^ (2 : ℝ) := by
    rw [Real.log_exp, Real.rpow_two]
    push_cast
    nlinarith
  have hbound := hCX (Real.exp L) hx 1 le_rfl hq (1 : DirichletCharacter ℂ 1)
  have hd : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 := by simp [Thm2.delta]
  simp only [referenceAverage, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_div, hd,
    one_mul, zero_sub, norm_neg, Real.log_exp, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL, Real.rpow_neg hL.le, Real.rpow_two] at hbound
  have hdiv := (div_le_iff₀ hL).mp hbound
  have he : C * (L ^ 2)⁻¹ * L = C / L := by
    field_simp
  rw [he] at hdiv
  have hupper := (le_div_iff₀ hL).mp hdiv
  have hlower : (|C| + 1) / |v| ≤ L := (le_max_right X _).trans (le_max_right 1 _)
  have hlower := (div_le_iff₀ hvp).mp hlower
  linarith only [hupper, hlower, le_abs_self C]

/-- P0069 pages 33 and 41. An empty retained family cannot have the density
required by the five discarded mass budgets. -/
theorem empty_retained_family_impossible {d₂ d₃ d₄ dΓ d₆ : ℝ}
    (hd₂ : d₂ < 0.0003) (hd₃ : d₃ < 0.002) (hd₄ : d₄ < 0.002)
    (hdΓ : dΓ < 0.0003) (hd₆ : d₆ < 0.0001) :
    ¬ReferenceDensity (1 - (d₂ + d₃ + d₄ + dΓ + d₆)) (fun _ _ => 0) := by
  intro h
  have hzero := zero_reference_density_eq_zero h
  linarith

end LeanLab.BHP1997.Task863LowerDensity
