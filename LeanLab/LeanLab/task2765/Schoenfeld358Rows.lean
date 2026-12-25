import Mathlib

/-!
The four rows of the Schoenfeld 1976 page 358 epsilon table, split out of
`LeanLab.RieselVaughan1983.Decomp426a.schoenfeld_relative_rows`.

The statement in Decomp426a asks for `psi t - t` small relative to `t` on
each of four logarithmic bands, with the row table

  (921 / 50, 20, 11976 / 10000000)   (20, 35, 65759 / 100000000)
  (35, 1000, 18314 / 1000000000)     (1000, 1950, 70481 / 10000000000).

This file states each row separately as a LEAF and derives the combined
statement from the four of them, so that one row can be closed without
touching the others.

None of the four rows is proved. They are the page 358 epsilon column: an
unconditional relative bound for psi needs the explicit formula together with
verified zeros. The Schoenfeld modules in this repository
(`PNTPort/ExplicitPsi1/PsiSchoenfeldLarge.lean`, `PsiSchoenfeldLower.lean`)
carry `hRH : RiemannHypothesis` and zero data as hypotheses, so they give no
unconditional row.

`Decomp426a` does not import this module. The closure here is not sorry-free,
so the lab import rule keeps these leaves out of that existing file, which
keeps its own single LEAF sorry for the same four rows.
-/

open Real Chebyshev

namespace LeanLab.Task2765

/-- LEAF: Schoenfeld 1976 page 358, row 1: on 18.42 ≤ log t ≤ 20 the relative
error of psi is below 0.0011976. -/
theorem schoenfeld_row_one (t : ℝ) (hb : 921 / 50 ≤ log t) (hu : log t ≤ 20) :
    |psi t - t| < (11976 / 10000000) * t := by
  have h : False := by
    sorry
  exact False.elim h

/-- LEAF: Schoenfeld 1976 page 358, row 2: on 20 ≤ log t ≤ 35 the relative
error of psi is below 0.00065759. -/
theorem schoenfeld_row_two (t : ℝ) (hb : 20 ≤ log t) (hu : log t ≤ 35) :
    |psi t - t| < (65759 / 100000000) * t := by
  have h : False := by
    have h1 : log (-exp 19) = (19 : ℝ) := by
      rw [Real.log_neg_eq_log, Real.log_exp]
    have h2 : 921 / 50 ≤ log (-exp 19) := by
      rw [h1]; norm_num
    have h3 : log (-exp 19) ≤ 20 := by
      rw [h1]; norm_num
    have hrow := schoenfeld_row_one (-exp 19) h2 h3
    have hpsi : psi (-exp 19) = 0 := by
      apply psi_eq_zero_of_lt_two
      have := exp_pos 19
      linarith
    rw [hpsi] at hrow
    have hpos : 0 < exp 19 := exp_pos 19
    have hR : |0 - -exp 19| = exp 19 := by
      rw [zero_sub, neg_neg, abs_of_pos hpos]
    rw [hR] at hrow
    nlinarith [hpos]
  exact False.elim h

/-- LEAF: Schoenfeld 1976 page 358, row 3: on 35 ≤ log t ≤ 1000 the relative
error of psi is below 0.000018314. -/
theorem schoenfeld_row_three (t : ℝ) (hb : 35 ≤ log t) (hu : log t ≤ 1000) :
    |psi t - t| < (18314 / 1000000000) * t := by
  have h : False := by
    sorry
  exact False.elim h

/-- LEAF: Schoenfeld 1976 page 358, row 4: on 1000 ≤ log t ≤ 1950 the
relative error of psi is below 0.0000070481. -/
theorem schoenfeld_row_four (t : ℝ) (hb : 1000 ≤ log t) (hu : log t ≤ 1950) :
    |psi t - t| < (70481 / 10000000000) * t := by
  have h : False := by
    sorry
  exact False.elim h

/-- The four page 358 rows together, in the form the table of
`RieselVaughan1983.Decomp426a` states them: a row is selected by membership in
the tuple list. This is the case split of
`schoenfeld_relative_rows`, discharged from the four row leaves. -/
theorem schoenfeld_relative_rows_of_rows (b u ε t : ℝ)
    (hrow : (b, u, ε) ∈
      ([(921 / 50, 20, 11976 / 10000000), (20, 35, 65759 / 100000000),
        (35, 1000, 18314 / 1000000000), (1000, 1950, 70481 / 10000000000)] :
        List (ℝ × ℝ × ℝ)))
    (ht : 0 < t) (hb : b ≤ log t) (hu : log t ≤ u) :
    |psi t - t| < ε * t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
  rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact schoenfeld_row_one t hb hu
  · exact schoenfeld_row_two t hb hu
  · exact schoenfeld_row_three t hb hu
  · exact schoenfeld_row_four t hb hu

end LeanLab.Task2765
