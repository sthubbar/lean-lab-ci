import LeanLab.BHP1997.SPLIT_leaf_strip_convexity_interpolation

/-!
Refutation of `leaf_strip_continuation`: for `x = 2` and the unique character mod 1,
`χ.LFunction` is the Riemann zeta function, which has a pole at `s = 1`, and the point
`s = 1` lies in the claimed closed strip.
-/

namespace LeanLab.BHP1997.DecompC165a.Contour230

open Classical Complex MeanValue132 MeasureTheory Set Filter
open scoped Topology

/-- The leaf `leaf_strip_continuation` is false: at `x = 2` and the unique character
mod 1, `LFunction` is `riemannZeta`, which is not analytic at `s = 1`, a point of the
claimed strip. -/
theorem not_leaf_strip_continuation :
    ¬ (type_of% @leaf_strip_continuation) := by
  intro h
  have hana := h 2 (by norm_num) 1 (by norm_num) (by norm_num)
    (1 : DirichletCharacter ℂ 1)
  have hmem : (1 : ℂ) ∈ {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 1 + 1 / Real.log 2} := by
    refine ⟨?_, ?_⟩
    · simp only [one_re]
      norm_num
    · simp only [one_re]
      have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      linarith [one_div_pos.mpr hlog]
  have hcz : ContinuousAt riemannZeta (1 : ℂ) := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using (hana 1 hmem).continuousAt
  have ht : ContinuousAt (fun s : ℂ => (s - 1) * riemannZeta s) (1 : ℂ) :=
    (continuousAt_id.sub continuousAt_const).mul hcz
  have hz : Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 0) := by
    have := ht.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    simpa using this
  have he : (0 : ℂ) = 1 := tendsto_nhds_unique hz riemannZeta_residue_one
  exact zero_ne_one he

end LeanLab.BHP1997.DecompC165a.Contour230
