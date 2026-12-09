import LeanLab.HelfgottMajor.SPLIT_Gaussian123Base_residue_log_derivative_bound

/-!
Task 128 repair, Open Math OS. The two inputs that the AGY branch task128 added
to HelfgottMajor/SPLIT_Gaussian123Base_residue_log_derivative_bound.lean live
here instead, so that existing file keeps the single sorry it had on main. The
two leaves are the Platt verification of low zeros and the residual case of
P0014 Lemma 4.2 on page 35 that Platt does not cover; the last theorem is the
original step, residue_finite_period_supply, proved from those two leaves.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real Finset

/-- LEAF: CITED. Platt, Numerical computations concerning the GRH, Math. Comp. 85
2016, 3009 to 3027, arXiv 1305.3087, main theorem. For every primitive character
of conductor q at most 400000, every nontrivial zero of L with imaginary part
of absolute value at most 10^8 / q lies on the critical line. Since 10^8 / q is at
least 250 here, this covers the height five eighths of P0014 Lemma 4.2, page 35. -/
theorem low_zeros_on_line_of_le_platt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hQ : q ≤ 400000) :
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ 5/8 → s.re = 1/2 := by
  sorry

/-- LEAF: ROUTE STEP. P0014 pages 35 to 37, Lemma 4.2 and display 4.23, in the case
the paper does not treat. For a primitive character of conductor above
400000 with a nontrivial zero off the critical line at height at most five
eighths, the residue budget 3 log q + 15.289 still holds. This is the exact
residual case of residue_finite_period_supply. No proof is known to the lab;
a real such zero near one is a Siegel type zero. -/
theorem residue_log_derivative_bound_above_platt_off_line {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hQ : 400000 < q)
    (hz : ∃ s : ℂ, DirichletCharacter.LFunction χ s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧
      |s.im| ≤ 5/8 ∧ s.re ≠ 1/2) :
    ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 := by
  sorry

/-- The original step of P0014 page 36, display 4.18 and page 37 before display
4.23, proved from the two leaves above: at every positive relaxation of the
stated budget, exhibit a complete period cutoff satisfying the finite residue
test. Same statement as residue_finite_period_supply in the existing file,
which keeps the single sorry it had on main. -/
theorem residue_finite_period_supply_from_leaves {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by
  let B := 3 * log (q : ℝ) + 15.289
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hB : 0 ≤ B := by dsimp [B]; linarith [log_nonneg hq1]
  have hnp := Residue123.ne_one_of_isPrimitive χ hχ hq
  have hcheck := (residue_bound_iff_finite_periods χ hnp B hB).mp
  by_cases hsmall : q ≤ 12
  · exact hcheck (residue_log_derivative_bound_le_twelve χ hχ hq hsmall)
  by_cases hz : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ 5/8 → s.re = 1/2
  · have h3 : 3 ≤ q := by omega
    exact hcheck (Decomp510a.residue_bound_of_log_derivative q h3 _
      (Residue123.log_derivative_norm_le_of_zeros χ hχ hq hz))
  -- P0014 Lemma 4.2 assumes the low zero check in the preceding case.
  by_cases hP : q ≤ 400000
  · exact absurd (low_zeros_on_line_of_le_platt χ hχ hq hP) hz
  · push_neg at hz
    obtain ⟨s, h1, h2, h3, h4, h5⟩ := hz
    exact hcheck (residue_log_derivative_bound_above_platt_off_line χ hχ (by omega)
      ⟨s, h1, h2, h3, h4, h5⟩)

end LeanLab.HelfgottMajor
