import LeanLab.HelfgottMajor.BacklundCount746
import LeanLab.HelfgottMajor.BookArgument756

/-!
The monotonicity between zeros used in the finite argument bound of Bellotti and Wong.
Source is arXiv 2412.15470v2 page 29 and Helfgott Part I pages 72 and 73.
The alternative conditional bounds use Ismail Theorem 1.1 and Table 1 page 2.
https://doi.org/10.5281/zenodo.23301655
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroArgument756
open Complex
open ZeroCount1623 BookZeroS1127 BookZeroS1127b

/-- The Riemann Siegel theta function increases from height fourteen. -/
theorem theta_monotone : MonotoneOn rsTheta (Set.Ici 14) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 14)
  · intro t ht
    exact (theta_hasDerivAt t).continuousAt.continuousWithinAt
  · intro t ht
    exact (theta_hasDerivAt t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(theta_hasDerivAt t).deriv]
    have hpi := Real.pi_pos
    have ht2 : Real.pi * (3 / 2) ≤ t / 2 := by linarith [Real.pi_lt_four]
    have hlogscale := Real.log_le_log (by positivity : 0 < Real.pi * (3 / 2)) ht2
    rw [Real.log_mul hpi.ne' (by norm_num)] at hlogscale
    have hlog : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := by
      have h := Real.le_log_one_add_of_nonneg (x := 1 / 2) (by norm_num)
      norm_num at h ⊢
      exact h
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have hp2 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht1
    have hp4 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ ht1
    have he2 : 1 / (24 * t ^ 2) ≤ 1 / 24 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have he4 : 0.01 / t ^ 4 ≤ (0.01 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hd := (abs_le.mp (BookZeroS1127d.digamma_line_of ht.le)).1
    linarith

/-- The multiplicity count is constant on an interval with no strip zero ordinate.
Source is Bellotti and Wong Appendix A.2. -/
theorem count_constant_between (χ : DirichletCharacter ℂ 1) {x y : ℝ} (hxy : x ≤ y)
    (hgap : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ¬ (x ≤ ρ.im ∧ ρ.im ≤ y)) :
    bookCount χ x = bookCount χ y := by
  rw [bookCount_rep χ hxy, bookCount_rep χ (le_refl y)]
  refine Finset.sum_congr rfl ?_
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ
  obtain ⟨hz, h0, h1, hI⟩ := hρ
  rw [DirichletCharacter.LFunction_modOne_eq] at hz
  have hnone := hgap ρ hz h0 h1
  have hy : ρ.im ≤ y := (le_abs_self _).trans hI
  have hlt : ρ.im < x := lt_of_not_ge (fun h => hnone ⟨h, hy⟩)
  have heqx : ρ.im ≠ x := hlt.ne
  have heqy : ρ.im ≠ y := (hlt.trans_le hxy).ne
  simp [hlt.le, hy, halfWeight, heqx, heqy]

/-- Off ordinates the argument decreases between successive zero heights. -/
theorem zetaS_antitone_between {x y : ℝ} (hx : 14 ≤ x) (hxy : x ≤ y)
    (hgap : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ¬ (x ≤ ρ.im ∧ ρ.im ≤ y)) :
    zetaS y ≤ zetaS x := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hX : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ x := by
    intro ρ hz h0 h1 he
    exact hgap ρ hz h0 h1 (by rw [he]; exact ⟨le_rfl, hxy⟩)
  have hY : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ y := by
    intro ρ hz h0 h1 he
    exact hgap ρ hz h0 h1 (by rw [he]; exact ⟨hxy, le_rfl⟩)
  have hl := Backlund746.backlund_362_wired χ hx hX
  have hr := Backlund746.backlund_362_wired χ (hx.trans hxy) hY
  have hc := count_constant_between χ hxy hgap
  have hθ := theta_monotone hx (hx.trans hxy) hxy
  have hθ' := div_le_div_of_nonneg_right hθ Real.pi_pos.le
  linarith

/-! The scalar comparisons for Ismail Table 1 remove the older envelopes
from the conditional route. The theorem statements retain the cited inputs. -/

open BookArgument756

/-- The first line of Helfgott display 3.63.
CONDITIONAL ON Ismail Theorem 1.1 and Table 1 row two. -/
theorem tru12_S_of_ismail
    (hrow : ∀ {T : ℝ}, Real.exp 1 ≤ T →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) →
      |zetaS T| ≤ 0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817) :
    type_of% @tru12_S := by
  intro T hT hord
  have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
  exact (hrow he hord).trans (ismail_row_two_le_trudgian (Real.log_pos (by linarith)))

/-- The high envelope of Bellotti and Wong Table 2 row three.
CONDITIONAL ON Ismail Theorem 1.1 and Table 1 row seven. -/
theorem bw_S_high_of_ismail
    (hrow : ∀ {T : ℝ}, Real.exp 1 ≤ T →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) →
      |zetaS T| ≤ 0.111259 * Real.log T + 0.154570 * Real.log (Real.log T) + 2.730936) :
    type_of% @bw_S_high := by
  intro T hT hord
  have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
  exact (hrow he hord).trans (ismail_row_seven_le_bw (Real.log_pos (by linarith)))

/-- The second envelope of Hasanalizade, Shen and Wong Corollary 1.4.
CONDITIONAL ON Ismail Theorem 1.1 and Table 1 row eight. -/
theorem hsw_S_of_ismail
    (hrow : ∀ {T : ℝ}, Real.exp 1 ≤ T →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) →
      |zetaS T| ≤ 0.108109 * Real.log T + 0.207558 * Real.log (Real.log T) + 2.795522) :
    type_of% @hsw_S := by
  intro T hT hord
  have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
  exact (hrow he hord).trans (ismail_row_eight_le_hsw (Real.log_pos (by linarith)))

end LeanLab.HelfgottMajor.BookZeroArgument756
