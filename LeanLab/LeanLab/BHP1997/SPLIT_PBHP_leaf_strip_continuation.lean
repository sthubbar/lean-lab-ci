/-
The leaf `leaf_strip_continuation` in SPLIT_leaf_strip_convexity_interpolation claims
analyticity of `chi.LFunction` on the closed strip `1 / 2 <= Re s <= 1 + 1 / log x` for every
character, including the trivial one. For the trivial character the L-function is the Riemann
zeta function, which has a pole at `s = 1`, inside the strip. So the leaf is false.
This file proves its negation, and the corrected statement for nontrivial characters.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.PBHP

open Classical Complex Set Filter
open scoped Topology

/-- The statement of `leaf_strip_continuation` is false: take `x = 2`, `q = 1`, trivial character. -/
theorem pbhp_U10_strip_continuation_false :
    ¬ (∀ (x : ℝ) (hx : 2 ≤ x) (q : ℕ) [NeZero q] (hq : 1 ≤ q)
      (hqx : (q : ℝ) ≤ x) (χ : DirichletCharacter ℂ q),
      AnalyticOnNhd ℂ (fun s : ℂ => χ.LFunction s)
        {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 1 + 1 / Real.log x}) := by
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

/-- Corrected statement: for a nontrivial character the L-function is analytic on the strip. -/
theorem pbhp_U10_strip_continuation_nonprincipal (x : ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    AnalyticOnNhd ℂ (fun s : ℂ => χ.LFunction s)
      {s : ℂ | 1 / 2 ≤ s.re ∧ s.re ≤ 1 + 1 / Real.log x} := by
  have hd : Differentiable ℂ (fun s : ℂ => χ.LFunction s) :=
    fun s => DirichletCharacter.differentiableAt_LFunction χ s (Or.inr hχ)
  exact fun s _ => hd.analyticAt s

end LeanLab.BHP1997.PBHP
