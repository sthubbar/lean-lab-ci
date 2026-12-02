import LeanLab.HelfgottMajor.DecreasingWeightEndpoint748
import LeanLab.HelfgottMajor.ZetaFirstBracket748

/-! A positive zero sum for the decreasing weight question. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Real Set Filter MeasureTheory ZeroCount1623 Complex

/-- A convergent positive zeta zero sum violates the printed decreasing weight error. -/
theorem decreasing_fourth_power_positive_counterexample :
    let χ : DirichletCharacter ℂ 1 := 1
    let Z := {z : ℂ // χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 1 < z.im}
    let w := fun z : Z => (mult χ z.val : ℝ) * (1/z.val.im^4)
    Summable w ∧ 0 < ∑' z, w z ∧ 0.15 * (∫ t in Ioi (1:ℝ), (1/t^4)/t) <
      |(∑' z, w z) - (∫ t in Ioi (1:ℝ), (1/t^4)*Real.log (t/(2*Real.pi))) / (2*Real.pi)| := by
  dsimp only
  obtain ⟨t,ht,_,hz,hm,_⟩ := zeta_first_critical_line_zero_bracket
  let z : ℂ := 1/2+(t:ℂ)*Complex.I
  have him : z.im = t := by norm_num [z]
  have harg : (1 : DirichletCharacter ℂ 1).LFunction z = 0 := by
    simpa only [z, DirichletCharacter.LFunction_modOne_eq] using hz
  let witness : {z : ℂ // (1 : DirichletCharacter ℂ 1).LFunction z = 0 ∧
    0 < z.re ∧ z.re < 1 ∧ 1 < z.im} :=
    ⟨z,harg,by norm_num [z],by norm_num [z],by rw [him]; linarith⟩
  have horder : mult (1 : DirichletCharacter ℂ 1) z = 1 := by
    simpa only [z,mult,DirichletCharacter.LFunction_modOne_eq] using hm
  refine ⟨decreasing_fourth_power_zero_series_summable,?_,decreasing_fourth_power_zeta_zero_sum.2⟩
  apply Summable.tsum_pos decreasing_fourth_power_zero_series_summable
    (fun i => mul_nonneg (Nat.cast_nonneg _) (by positivity)) witness
  change 0 < (mult (1 : DirichletCharacter ℂ 1) z:ℝ) * (1/z.im^4)
  rw [horder,him]
  have ht0 : 0 < t := by linarith
  positivity

end LeanLab.HelfgottMajor
