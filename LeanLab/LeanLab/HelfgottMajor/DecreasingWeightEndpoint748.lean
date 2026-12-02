import LeanLab.HelfgottMajor.DecreasingWeightQuestion748
import LeanLab.PNTPort.ExplicitPsi1.ZeroSum

/-! Convergence and the lower endpoint in the decreasing weight formula.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Real Set Filter MeasureTheory ZeroCount1623
open scoped Topology


/-- The actual zero series in the fourth power counterexample converges. -/
theorem decreasing_fourth_power_zero_series_summable :
    let χ : DirichletCharacter ℂ 1 := 1
    let Z := {z : ℂ // χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 1 < z.im}
    Summable (fun z : Z => (mult χ z.val : ℝ) * (1/z.val.im^4)) := by
  dsimp only
  simp only [mult, DirichletCharacter.LFunction_modOne_eq]
  let Z := {z : ℂ // (1 : DirichletCharacter ℂ 1).LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 1 < z.im}
  let embed (z : Z) : LeanLab.PNTPort.ExplicitPsi1.Zall :=
    ⟨z.val, by simpa only [DirichletCharacter.LFunction_modOne_eq] using z.property.1, by linarith [z.property.2.1]⟩
  have hinj : Function.Injective embed := fun x y h => Subtype.ext (congrArg (fun u : LeanLab.PNTPort.ExplicitPsi1.Zall => (u : ℂ)) h)
  have hs := LeanLab.PNTPort.ExplicitPsi1.summable_hw.comp_injective hinj
  change Summable (fun z : Z => (analyticOrderNatAt riemannZeta z.val : ℝ) * (1/z.val.im^4))
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (Nat.cast_nonneg _) (by positivity)) ?_ (hs.mul_left 6)
  intro z
  let t := z.val.im
  have ht : 1 < t := z.property.2.2.2
  have hr := z.property.2.1
  have hr' := z.property.2.2.1
  have hz0 : z.val ≠ 0 := fun h => by norm_num [t,h] at ht
  have hz1 : z.val+1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im,Complex.one_im,add_zero,Complex.zero_im] at him
    linarith [z.property.2.2.2]
  have hp : 0 < ‖z.val*(z.val+1)‖ := norm_pos_iff.mpr (mul_ne_zero hz0 hz1)
  have h0 := Complex.norm_le_abs_re_add_abs_im z.val
  have h1 := Complex.norm_le_abs_re_add_abs_im (z.val+1)
  simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero] at h1
  rw [abs_of_pos hr,abs_of_pos (by linarith [z.property.2.2.2])] at h0
  rw [abs_of_pos (by linarith),abs_of_pos (by linarith [z.property.2.2.2])] at h1
  have hd : ‖z.val*(z.val+1)‖ ≤ 6*t^4 := calc
    _ = ‖z.val‖ * ‖z.val+1‖ := norm_mul _ _
    _ ≤ (2*t)*(3*t) := mul_le_mul (by dsimp [t]; linarith) (by dsimp [t]; linarith)
      (norm_nonneg _) (by linarith)
    _ ≤ 6*t^4 := by nlinarith [pow_le_pow_right₀ ht.le (by decide : 2 ≤ 4)]
  change (analyticOrderNatAt riemannZeta z.val:ℝ) * (1/t^4) ≤
    6*((analyticOrderNatAt riemannZeta z.val:ℝ)/‖z.val*(z.val+1)‖)
  rw [mul_one_div,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta z.val))]

/-- Integration by parts retains twice the lower endpoint in the decreasing
weight error of Part IV page 432. -/
theorem decreasing_book_error_endpoint {q : ℕ} [NeZero q] {y : ℝ} (hy : 1 ≤ y)
    (f : ℝ → ℝ) (hc : ContinuousOn f (Ici y)) (hf : AntitoneOn f (Ici y))
    (hdy : 0 ≤ f y) (hd : ∀ t ∈ Ioi y, DifferentiableAt ℝ f t)
    (hder : IntegrableOn (fun t => deriv f t * bookError q t) (Ioi y))
    (hint : IntegrableOn (fun t => f t / t) (Ioi y))
    (hlim : Tendsto (fun t => f t * bookError q t) atTop (𝓝 0)) :
    |f y| * bookError q y + (∫ t in Ioi y, |deriv f t| * bookError q t) =
      2 * f y * bookError q y + 0.15 * ∫ t in Ioi y, f t / t := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have dg (x : ℝ) (hx : y ≤ x) : HasDerivAt (bookError q) (0.15/x) x := by
    have hx0 : 0 < x := by linarith
    unfold bookError
    have hl := (((hasDerivAt_id x).const_mul (q:ℝ)).log (by positivity : (q:ℝ)*x≠0)).const_mul (0.15:ℝ)
    convert hl.add_const 3.389 using 1 <;> dsimp <;> field_simp <;> ring
  have negd (t : ℝ) (ht : t ∈ Ioi y) : deriv f t ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hf.derivWithin_nonpos
  have ig : IntegrableOn (f * fun t => 0.15/t) (Ioi y) := by
    apply IntegrableOn.congr_fun (f := fun t => 0.15*(f t/t)) (hint.const_mul 0.15) _ measurableSet_Ioi
    intro t _
    change 0.15*(f t/t) = f t*(0.15/t)
    ring
  have hleft : Tendsto (f * bookError q) (𝓝[>] y) (𝓝 (f y * bookError q y)) :=
    ((hc y (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).mul (dg y le_rfl).continuousAt.continuousWithinAt
  have ih := integral_Ioi_mul_deriv_eq_deriv_mul (fun t ht => (hd t ht).hasDerivAt)
    (fun t ht => dg t ht.le) ig hder hleft hlim
  have lhs : (∫ t in Ioi y, f t*(0.15/t)) = 0.15*∫ t in Ioi y, f t/t := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    ring
  have rhs : (∫ t in Ioi y, |deriv f t| * bookError q t) =
      -(∫ t in Ioi y, deriv f t * bookError q t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_nonpos (negd t ht), neg_mul]
  rw [abs_of_nonneg hdy,rhs]
  rw [lhs] at ih
  linarith

end LeanLab.HelfgottMajor
