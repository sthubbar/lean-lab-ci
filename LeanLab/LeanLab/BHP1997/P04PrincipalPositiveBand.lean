/-
P0069 page 43 display 5.2 and page 52 display 5.18.
The positive-height raw upper estimate supplies both sides by reflection.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrincipalNormalization
import LeanLab.BHP1997.SPLIT_p04_principal_518_k922
import LeanLab.BHP1997.PrimeSample905

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex Decomp132 DecompC165b MeasureTheory

/-- For display 5.18 it suffices to control the raw upper prefix moment on the
positive band at modulus one. The negative band has the same energy by conjugation.
CONDITIONAL on the positive-height version of display 5.2 for the raw prefixes. -/
theorem p04_principal_518_of_positive_raw_prefix
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hPos : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      1 ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T₀ := Real.exp (Real.log x ^ (1 / 3 : ℝ))
      let T₂ := Y / (sieveQ ε x : ℝ)
      ∀ i ∈ Finset.Icc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        let P := fun t : ℝ => ∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i),
          (upperRawWeight ε Y m : ℂ) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        (∫ t in T₀..Y, ‖P t‖ ^ 2 / (T₂ ^ 2 + t ^ 2)) ≤
          C * (Y / T₂ ^ 2) * Real.log x ^ (-A)) :
    type_of% (p04_principal_518_k922 hε hε8 v hc hDc hDLip) := by
  apply p04_principal_518_of_modulus_one_task976 hε hε8 v hc hDc hDLip
  apply p04_principal_display52_of_raw_prefix_task976 hε v hc hDc hDLip
  intro A hA
  obtain ⟨C, hC⟩ := hPos A hA
  let B := max (max C 1) (2 * max C 0)
  refine ⟨B, ?_⟩
  intro x hx hxQ Y T₀ T₂ i hi P
  have hxC : C ≤ x := (le_max_left C _).trans ((le_max_left _ _).trans hx)
  have hx1 : 1 ≤ x := (le_max_right C _).trans ((le_max_left _ _).trans hx)
  let f (t : ℝ) : ℝ := ‖P t‖ ^ 2 / (T₂ ^ 2 + t ^ 2)
  have he : (∫ t in (-Y)..(-T₀), f t) = ∫ t in T₀..Y, f t := by
    rw [← intervalIntegral.integral_comp_neg f (a := T₀) (b := Y)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hchar (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
      rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
    have hnorm := LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
      (upperRawWeight ε Y) ((rightInterval ε x).filter (fun m => m ≤ i))
      (1 : DirichletCharacter ℂ 1) t
    simp only [star_one, hchar, mul_one, Thm4.half] at hnorm
    simp only [f, P, hnorm, neg_sq]
  have hscale : 0 ≤ (Y / T₂ ^ 2) * Real.log x ^ (-A) := by
    have hy : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
    exact mul_nonneg (div_nonneg hy (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hb : (∫ t in T₀..Y, f t) ≤ C * (Y / T₂ ^ 2) * Real.log x ^ (-A) :=
    hC x hxC hxQ i hi
  change (∫ t in (-Y)..(-T₀), f t) + (∫ t in T₀..Y, f t) ≤ _
  rw [he]
  calc
    _ ≤ C * (Y / T₂ ^ 2) * Real.log x ^ (-A) + C * (Y / T₂ ^ 2) * Real.log x ^ (-A) :=
      add_le_add hb hb
    _ = (2 * C) * ((Y / T₂ ^ 2) * Real.log x ^ (-A)) := by ring
    _ ≤ B * ((Y / T₂ ^ 2) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_max_left C 0) (by norm_num)).trans (le_max_right _ _)) hscale
    _ = _ := by ring

end LeanLab.BHP1997.DecompC165d
