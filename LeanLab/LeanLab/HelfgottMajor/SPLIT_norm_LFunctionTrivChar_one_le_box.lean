import Mathlib

/-!
# Split of `norm_LFunctionTrivChar₁_one_le_box`

Parent file `HelfgottMajor/SPLIT_norm_deriv_LFunctionTrivChar_one_le_near_one`.

The parent leaf bounds `‖g(w)‖` by `5/2` for `g(s) = (s - 1) ζ(s)`, Mathlib's
`DirichletCharacter.LFunctionTrivChar₁ 1`, on the two boxes `1/2 ≤ Re w ≤ 17/10`,
`1 ≤ |Im w| ≤ 2`, the input of Cauchy's estimate in the numerator step of
`border_principal_logDeriv_le_near_one`, Helfgott arXiv 1305.2897v4, major arcs.

The cut has two standard reductions.

* Conjugation symmetry, proved here from Mathlib `riemannZeta_conj`: `‖g(conj w)‖ = ‖g(w)‖`,
  so the lower box follows from the upper box.
* The maximum modulus principle on the open rectangle `(1/2, 17/10) ×ℂ (1, 2)`, Mathlib
  `Complex.norm_le_of_forall_mem_frontier_norm_le`, with `g` entire by Mathlib
  `DirichletCharacter.differentiable_LFunctionTrivChar₁`: the bound on the closed upper box
  follows from the bound on its four boundary segments.

The four leaves are the four boundary segments of the upper box, each a one variable
numerical bound for grid plus Lipschitz.  mpmath at 30 digits gives the maxima recorded on each.

The twin `norm_LFunctionTrivChar₁_one_le_box_of_leaves` proves the parent statement verbatim.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.B1129S3_box

open Real Complex Metric

/-- Conjugation symmetry of `g(s) = (s - 1) ζ(s)` in norm, from Mathlib `riemannZeta_conj`.
Proved. -/
theorem norm_LFunctionTrivChar₁_one_conj (w : ℂ) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((starRingEnd ℂ) w)‖ =
      ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ := by
  by_cases hw : w = 1
  · subst hw; simp
  have hc : (starRingEnd ℂ) w ≠ 1 := by
    intro h; apply hw
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hc,
    Function.update_of_ne hw, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq]
  rw [riemannZeta_conj, norm_mul, norm_mul, Complex.norm_conj]
  congr 1
  rw [← Complex.norm_conj (w - 1), map_sub, map_one]

/-- LEAF: bottom side `Im w = 1`, `1/2 ≤ Re w ≤ 17/10`, of the upper box, a boundary piece of
the maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box, the input of Cauchy's
estimate for `border_principal_logDeriv_le_near_one`; MEDIUM: standard numerical reduction,
grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory of the
Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.5336`,
at `17/10 + i`. -/
theorem norm_box_bottom (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10) (h3 : w.im = 1) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  sorry

/-- LEAF: top side `Im w = 2`, `1/2 ≤ Re w ≤ 17/10`, of the upper box, a boundary piece of the
maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box; MEDIUM: standard numerical
reduction, grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory
of the Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.8286`,
at `17/10 + 2i`. -/
theorem norm_box_top (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10) (h3 : w.im = 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  sorry

/-- LEAF: left side `Re w = 1/2`, `1 ≤ Im w ≤ 2`, of the upper box, a boundary piece of the
maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box; MEDIUM: standard numerical
reduction, grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory
of the Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.1125`,
at `1/2 + 2i`. -/
theorem norm_box_left (w : ℂ) (h1 : w.re = 1 / 2) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  sorry

/-- LEAF: right side `Re w = 17/10`, `1 ≤ Im w ≤ 2`, of the upper box, a boundary piece of the
maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box; MEDIUM: standard numerical
reduction, grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory
of the Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.8286`,
at `17/10 + 2i`. -/
theorem norm_box_right (w : ℂ) (h1 : w.re = 17 / 10) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  sorry

/-- The upper box from its four sides by the maximum modulus principle on the rectangle
`(1/2, 17/10) ×ℂ (1, 2)`, Mathlib `Complex.norm_le_of_forall_mem_frontier_norm_le`. -/
theorem norm_box_upper_of_leaves (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10)
    (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  have hU : Bornology.IsBounded (Set.Ioo (1 / 2 : ℝ) (17 / 10) ×ℂ Set.Ioo (1 : ℝ) 2) := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 4)).subset ?_
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    obtain ⟨⟨a, b⟩, c, d⟩ := hz
    rw [mem_closedBall, dist_zero_right]
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 4 := by
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  have hz : w ∈ closure (Set.Ioo (1 / 2 : ℝ) (17 / 10) ×ℂ Set.Ioo (1 : ℝ) 2) := by
    rw [Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
    exact Complex.mem_reProdIm.mpr ⟨⟨h1, h2⟩, h3, h4⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).diffContOnCl ?_ hz
  intro z hz
  rw [Complex.frontier_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
    frontier_Ioo (by norm_num), frontier_Ioo (by norm_num)] at hz
  rcases hz with hz | hz
  · rw [Complex.mem_reProdIm] at hz
    obtain ⟨⟨a, b⟩, c⟩ := hz
    rcases c with c | c
    · exact norm_box_bottom z a b c
    · exact norm_box_top z a b (Set.mem_singleton_iff.mp c)
  · rw [Complex.mem_reProdIm] at hz
    obtain ⟨a, ⟨c, d⟩⟩ := hz
    rcases a with a | a
    · exact norm_box_left z a c d
    · exact norm_box_right z (Set.mem_singleton_iff.mp a) c d

/-- The parent `SplitPrincipalDerivCauchy.norm_LFunctionTrivChar₁_one_le_box`, verbatim, from
the four side leaves by maximum modulus and conjugation symmetry. -/
theorem norm_LFunctionTrivChar₁_one_le_box_of_leaves (w : ℂ) (h1 : 1 / 2 ≤ w.re)
    (h2 : w.re ≤ 17 / 10) (h3 : 1 ≤ |w.im|) (h4 : |w.im| ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  rcases le_or_gt 0 w.im with h0 | h0
  · rw [abs_of_nonneg h0] at h3 h4
    exact norm_box_upper_of_leaves w h1 h2 h3 h4
  · rw [abs_of_neg h0] at h3 h4
    rw [← norm_LFunctionTrivChar₁_one_conj w]
    refine norm_box_upper_of_leaves _ ?_ ?_ ?_ ?_
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4

end LeanLab.HelfgottMajor.B1129S3_box
