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

/-- Grid plus Lipschitz along a segment `p + t v`, for an entire `g`: the mean value inequality from
the nearest midpoint grid point; Mathlib `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.
Proved. -/
theorem norm_le_of_grid_of_deriv (g : ℂ → ℂ) (hg : Differentiable ℂ g) (p v : ℂ)
    (hv : ‖v‖ = 1) (L h : ℝ) (hL : 0 < L) (N : ℕ) (hN : 0 < N) (hNh : (N : ℝ) * h = L)
    (B D : ℝ)
    (hgrid : ∀ k : ℕ, k < N → ‖g (p + ((((k : ℝ) + 1 / 2) * h : ℝ) : ℂ) * v)‖ ≤ B)
    (hderiv : ∀ t : ℝ, 0 ≤ t → t ≤ L → ‖deriv g (p + (t : ℂ) * v)‖ ≤ D)
    (t : ℝ) (ht0 : 0 ≤ t) (htL : t ≤ L) :
    ‖g (p + (t : ℂ) * v)‖ ≤ B + D * h / 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := by
    by_contra hc
    have hc' : h ≤ 0 := le_of_not_gt hc
    nlinarith
  obtain ⟨k, hk, hkt⟩ : ∃ k : ℕ, k < N ∧ |t - ((k : ℝ) + 1 / 2) * h| ≤ h / 2 := by
    set m := ⌊t / h⌋₊ with hm
    have hm1 : (m : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht0 hh.le)
    have hm2 : t / h < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1' : (m : ℝ) * h ≤ t := (le_div_iff₀ hh).mp hm1
    have hm2' : t < ((m : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hm2
    by_cases hmN : m < N
    · refine ⟨m, hmN, ?_⟩
      rw [abs_le]
      constructor <;> nlinarith
    · have hmN : N ≤ m := Nat.le_of_not_lt hmN
      have hNm : (N : ℝ) ≤ m := by exact_mod_cast hmN
      have htL' : L ≤ t := by nlinarith
      have hteq : t = L := le_antisymm htL htL'
      refine ⟨N - 1, by omega, ?_⟩
      have hc : (((N - 1 : ℕ) : ℝ)) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hc, abs_le]
      constructor <;> nlinarith
  set c : ℝ := ((k : ℝ) + 1 / 2) * h with hcdef
  have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have hc0 : 0 ≤ c := by positivity
  have hcL : c ≤ L := by rw [hcdef, ← hNh]; nlinarith
  let f : ℝ → ℂ := fun s => g (p + (s : ℂ) * v)
  have hf : ∀ s : ℝ, HasDerivAt f (deriv g (p + (s : ℂ) * v) * v) s := by
    intro s
    have h1 : HasDerivAt (fun z : ℂ => p + z * v) v (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const v).const_add p
    have h2 := (hg (p + (s : ℂ) * v)).hasDerivAt.comp (s : ℂ) h1
    exact h2.comp_ofReal
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (s := Set.Icc (0 : ℝ) L) (C := D) (x := c) (y := t)
    (fun s _ => (hf s).hasDerivWithinAt)
    (fun s hs => by
      rw [norm_mul, hv, mul_one]
      exact hderiv s hs.1 hs.2)
    (convex_Icc 0 L) ⟨hc0, hcL⟩ ⟨ht0, htL⟩
  have hgc : ‖f c‖ ≤ B := hgrid k hk
  have hdist : ‖t - c‖ ≤ h / 2 := by
    rw [Real.norm_eq_abs]; exact hkt
  have hD : 0 ≤ D := le_trans (norm_nonneg _) (hderiv 0 le_rfl hL.le)
  calc ‖g (p + (t : ℂ) * v)‖ = ‖f t‖ := rfl
    _ = ‖(f t - f c) + f c‖ := by rw [sub_add_cancel]
    _ ≤ ‖f t - f c‖ + ‖f c‖ := norm_add_le _ _
    _ ≤ D * ‖t - c‖ + B := add_le_add hmvt hgc
    _ ≤ D * (h / 2) + B := by gcongr
    _ = B + D * h / 2 := by ring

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
  have hw : w = (1 / 2 + I) + ((w.re - 1 / 2 : ℝ) : ℂ) * 1 := by
    apply Complex.ext <;> simp [h3]
  let g := DirichletCharacter.LFunctionTrivChar₁ 1
  have hg := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hgrid : (∀ k : ℕ, k < 4 →
      ‖g (1 / 2 + I + ((((k : ℝ) + 1 / 2) * (3 / 10) : ℝ) : ℂ) * 1)‖ ≤ 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 6 / 5 → ‖deriv g (1 / 2 + I + (t : ℂ) * 1)‖ ≤ 1) := by
    sorry
  rcases hgrid with ⟨hgrid, hderiv⟩
  have key := norm_le_of_grid_of_deriv g hg (1 / 2 + I) 1 (by simp)
    (6 / 5) (3 / 10) (by norm_num) 4 (by norm_num) (by norm_num) 2 1 hgrid hderiv
    (w.re - 1 / 2) (by linarith) (by linarith)
  rw [hw]; linarith

/-- LEAF: top side `Im w = 2`, `1/2 ≤ Re w ≤ 17/10`, of the upper box, a boundary piece of the
maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box; MEDIUM: standard numerical
reduction, grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory
of the Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.8286`,
at `17/10 + 2i`. -/
theorem norm_box_top (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10) (h3 : w.im = 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  have hw : w = (1 / 2 + 2 * I) + ((w.re - 1 / 2 : ℝ) : ℂ) * 1 := by
    apply Complex.ext <;> simp [h3]
  let g := DirichletCharacter.LFunctionTrivChar₁ 1
  have hg := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hgrid : (∀ k : ℕ, k < 4 →
      ‖g (1 / 2 + 2 * I + ((((k : ℝ) + 1 / 2) * (3 / 10) : ℝ) : ℂ) * 1)‖ ≤ 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 6 / 5 → ‖deriv g (1 / 2 + 2 * I + (t : ℂ) * 1)‖ ≤ 1) := by
    sorry
  rcases hgrid with ⟨hgrid, hderiv⟩
  have key := norm_le_of_grid_of_deriv g hg (1 / 2 + 2 * I) 1 (by simp)
    (6 / 5) (3 / 10) (by norm_num) 4 (by norm_num) (by norm_num) 2 1 hgrid hderiv
    (w.re - 1 / 2) (by linarith) (by linarith)
  rw [hw]; linarith

/-- LEAF: left side `Re w = 1/2`, `1 ≤ Im w ≤ 2`, of the upper box, a boundary piece of the
maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box; MEDIUM: standard numerical
reduction, grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory
of the Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.1125`,
at `1/2 + 2i`. -/
theorem norm_box_left (w : ℂ) (h1 : w.re = 1 / 2) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  have hw : w = (1 / 2 + I) + ((w.im - 1 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [h1]
  let g := DirichletCharacter.LFunctionTrivChar₁ 1
  have hg := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hgrid : (∀ k : ℕ, k < 4 →
      ‖g (1 / 2 + I + ((((k : ℝ) + 1 / 2) * (1 / 4) : ℝ) : ℂ) * I)‖ ≤ 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖deriv g (1 / 2 + I + (t : ℂ) * I)‖ ≤ 1) := by
    sorry
  rcases hgrid with ⟨hgrid, hderiv⟩
  have key := norm_le_of_grid_of_deriv g hg (1 / 2 + I) I (by simp)
    1 (1 / 4) (by norm_num) 4 (by norm_num) (by norm_num) 2 1 hgrid hderiv
    (w.im - 1) (by linarith) (by linarith)
  rw [hw]; linarith

/-- LEAF: right side `Re w = 17/10`, `1 ≤ Im w ≤ 2`, of the upper box, a boundary piece of the
maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box; MEDIUM: standard numerical
reduction, grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory
of the Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.8286`,
at `17/10 + 2i`. -/
theorem norm_box_right (w : ℂ) (h1 : w.re = 17 / 10) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  have hw : w = (17 / 10 + I) + ((w.im - 1 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [h1]
  let g := DirichletCharacter.LFunctionTrivChar₁ 1
  have hg := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hgrid : (∀ k : ℕ, k < 4 →
      ‖g (17 / 10 + I + ((((k : ℝ) + 1 / 2) * (1 / 4) : ℝ) : ℂ) * I)‖ ≤ 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖deriv g (17 / 10 + I + (t : ℂ) * I)‖ ≤ 1) := by
    sorry
  rcases hgrid with ⟨hgrid, hderiv⟩
  have key := norm_le_of_grid_of_deriv g hg (17 / 10 + I) I (by simp)
    1 (1 / 4) (by norm_num) 4 (by norm_num) (by norm_num) 2 1 hgrid hderiv
    (w.im - 1) (by linarith) (by linarith)
  rw [hw]; linarith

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
