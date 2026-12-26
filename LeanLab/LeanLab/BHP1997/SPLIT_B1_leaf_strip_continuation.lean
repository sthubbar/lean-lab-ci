/- Job B1 unit 15: proof of leaf_strip_continuation. AI wrote the Lean code. -/
/-
The target `leaf_strip_continuation` claims that every Dirichlet L-function is analytic on
the closed strip `1 / 2 <= Re s <= 1 + 1 / log x`. That strip contains `s = 1`, and for the
trivial character of modulus one the L-function is the Riemann zeta function, which has a
simple pole of residue one at `s = 1`. So the statement is false. This file proves its
negation, with the counterexample `x = 2`, `q = 1`, `chi = 1`: analyticity at `1` would make
`(s - 1) * zeta s` tend to `0` at `1`, contradicting the residue one limit
`riemannZeta_residue_one` of Mathlib. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_horizontal_convexity_input

namespace LeanLab.BHP1997.DecompC165a.Contour230

open Classical Complex MeanValue132 MeasureTheory Set Filter
open scoped Topology

/-- The statement of `leaf_strip_continuation` is false: the trivial character of modulus
one gives the Riemann zeta function, which has a pole at `s = 1` inside the strip. -/
theorem leaf_strip_continuation_b1_false :
    ¬ (∀ (x : ℝ) (_hx : 2 ≤ x) (q : ℕ) [NeZero q] (_hq : 1 ≤ q)
        (_hqx : (q : ℝ) ≤ x) (χ : DirichletCharacter ℂ q),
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

end LeanLab.BHP1997.DecompC165a.Contour230
