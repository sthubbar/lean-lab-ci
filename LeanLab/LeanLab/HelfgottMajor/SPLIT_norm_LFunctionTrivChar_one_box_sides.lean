import Mathlib
import LeanLab.HelfgottMajor.SPLIT_norm_LFunctionTrivChar_one_le_box

/-!
# Split of the four box side leaves of `SPLIT_norm_LFunctionTrivChar_one_le_box`

The parent module `LeanLab.HelfgottMajor.SPLIT_norm_LFunctionTrivChar_one_le_box` has four
leaves, `norm_box_bottom`, `norm_box_top`, `norm_box_left`, `norm_box_right`, each bounding
`‖g w‖ ≤ 5/2` for `g = DirichletCharacter.LFunctionTrivChar₁ 1`, `g(s) = (s - 1) ζ(s)`, on one
side of the box `1/2 ≤ Re w ≤ 17/10`, `1 ≤ Im w ≤ 2`.

Each side is split by grid plus Lipschitz.  The proved generic lemma
`norm_le_of_grid_of_deriv` is the mean value inequality, Mathlib
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, along the segment `p + t v`, with `g`
entire by Mathlib `DirichletCharacter.differentiable_LFunctionTrivChar₁`, from the nearest of
`N` midpoint grid points.  Per side there are two leaves: grid values `‖g‖ ≤ 2` at four
explicit points and `‖g'‖ ≤ 1` along the side.  Then `2 + 1 * h / 2 ≤ 5/2` with `h = 3/10` on
the horizontal sides and `h = 1/4` on the vertical sides.  mpmath at 30 digits gives grid
values at most `1.7801` and `‖g'‖` at most `0.7820` on the sides, so every leaf has margin.

The twins `norm_box_*_of_leaves` prove the parent leaf statements verbatim, checked by `rfl`
on `type_of%`.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.B1129S3_boxsides

open Real Complex

/-- Grid plus Lipschitz along a segment `p + t v`, `0 ≤ t ≤ L`, `‖v‖ = 1`, for an entire `g`:
the mean value inequality from the nearest midpoint grid point `p + (k + 1/2) h v`, `N h = L`.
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

/-- LEAF: S3-16-p2, grid values on the bottom side `Im w = 1`, at the four midpoints
`Re w = 1/2 + (k + 1/2) 3/10`; MEDIUM: four evaluations of `(s - 1) ζ(s)` by Euler Maclaurin.
mpmath at 30 digits gives `0.9006, 1.0657, 1.2438, 1.4341`, all below `2`. -/
theorem norm_box_bottom_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1
      (1 / 2 + ((k : ℂ) + 1 / 2) * (3 / 10) + I)‖ ≤ 2 := by
  sorry

/-- LEAF: S3-16-p2, derivative bound on the bottom side `Im w = 1`, `1/2 ≤ Re w ≤ 17/10`;
MEDIUM: Euler Maclaurin for `ζ` and `ζ'`.  mpmath at 30 digits gives the maximum `0.6993` of
`‖g'‖`, below `1`. -/
theorem norm_deriv_box_bottom (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10)
    (h3 : w.im = 1) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  sorry

/-- LEAF: S3-16-p2, grid values on the top side `Im w = 2`, at the four midpoints
`Re w = 1/2 + (k + 1/2) 3/10`; MEDIUM: four evaluations of `(s - 1) ζ(s)` by Euler Maclaurin.
mpmath at 30 digits gives `1.1914, 1.3588, 1.5384, 1.7292`, all below `2`. -/
theorem norm_box_top_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1
      (1 / 2 + ((k : ℂ) + 1 / 2) * (3 / 10) + 2 * I)‖ ≤ 2 := by
  sorry

/-- LEAF: S3-16-p2, derivative bound on the top side `Im w = 2`, `1/2 ≤ Re w ≤ 17/10`;
MEDIUM: Euler Maclaurin for `ζ` and `ζ'`.  mpmath at 30 digits gives the maximum `0.7820` of
`‖g'‖`, below `1`. -/
theorem norm_deriv_box_top (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10)
    (h3 : w.im = 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  sorry

/-- LEAF: S3-16-p2, grid values on the left side `Re w = 1/2`, at the four midpoints
`Im w = 1 + (k + 1/2) / 4`; MEDIUM: four evaluations of `(s - 1) ζ(s)` by Euler Maclaurin.
mpmath at 30 digits gives `0.8482, 0.9073, 0.9793, 1.0646`, all below `2`. -/
theorem norm_box_left_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1
      (1 / 2 + (1 + ((k : ℂ) + 1 / 2) * (1 / 4)) * I)‖ ≤ 2 := by
  sorry

/-- LEAF: S3-16-p2, derivative bound on the left side `Re w = 1/2`, `1 ≤ Im w ≤ 2`;
MEDIUM: Euler Maclaurin for `ζ` and `ζ'`.  mpmath at 30 digits gives the maximum `0.6509` of
`‖g'‖`, below `1`. -/
theorem norm_deriv_box_left (w : ℂ) (h1 : w.re = 1 / 2) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  sorry

/-- LEAF: S3-16-p2, grid values on the right side `Re w = 17/10`, at the four midpoints
`Im w = 1 + (k + 1/2) / 4`; MEDIUM: four evaluations of `(s - 1) ζ(s)` by Euler Maclaurin.
mpmath at 30 digits gives `1.5592, 1.6199, 1.6934, 1.7801`, all below `2`. -/
theorem norm_box_right_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1
      (17 / 10 + (1 + ((k : ℂ) + 1 / 2) * (1 / 4)) * I)‖ ≤ 2 := by
  sorry

/-- LEAF: S3-16-p2, derivative bound on the right side `Re w = 17/10`, `1 ≤ Im w ≤ 2`;
MEDIUM: Euler Maclaurin for `ζ` and `ζ'`.  mpmath at 30 digits gives the maximum `0.7820` of
`‖g'‖`, below `1`. -/
theorem norm_deriv_box_right (w : ℂ) (h1 : w.re = 17 / 10) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  sorry

/-- The parent leaf `B1129S3_box.norm_box_bottom`, verbatim, from its grid and derivative
leaves, `h = 3/10`, `2 + 1 * (3/10) / 2 ≤ 5/2`. -/
theorem norm_box_bottom_of_leaves (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10)
    (h3 : w.im = 1) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  have hw : w = (1 / 2 + I) + ((w.re - 1 / 2 : ℝ) : ℂ) * 1 := by
    apply Complex.ext <;> simp [h3]
  have key := norm_le_of_grid_of_deriv (DirichletCharacter.LFunctionTrivChar₁ 1)
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) (1 / 2 + I) 1 (by simp)
    (6 / 5) (3 / 10) (by norm_num) 4 (by norm_num) (by norm_num) 2 1
    (fun k hk => by
      have := norm_box_bottom_grid k hk
      convert this using 3
      push_cast; ring)
    (fun t ht0 htL => norm_deriv_box_bottom _ (by simp; linarith) (by simp; linarith)
      (by simp))
    (w.re - 1 / 2) (by linarith) (by linarith)
  rw [hw]; linarith

/-- The parent leaf `B1129S3_box.norm_box_top`, verbatim, from its grid and derivative
leaves. -/
theorem norm_box_top_of_leaves (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10)
    (h3 : w.im = 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  have hw : w = (1 / 2 + 2 * I) + ((w.re - 1 / 2 : ℝ) : ℂ) * 1 := by
    apply Complex.ext <;> simp [h3]
  have key := norm_le_of_grid_of_deriv (DirichletCharacter.LFunctionTrivChar₁ 1)
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) (1 / 2 + 2 * I) 1 (by simp)
    (6 / 5) (3 / 10) (by norm_num) 4 (by norm_num) (by norm_num) 2 1
    (fun k hk => by
      have := norm_box_top_grid k hk
      convert this using 3
      push_cast; ring)
    (fun t ht0 htL => norm_deriv_box_top _ (by simp; linarith) (by simp; linarith)
      (by simp))
    (w.re - 1 / 2) (by linarith) (by linarith)
  rw [hw]; linarith

/-- The parent leaf `B1129S3_box.norm_box_left`, verbatim, from its grid and derivative
leaves, `h = 1/4`. -/
theorem norm_box_left_of_leaves (w : ℂ) (h1 : w.re = 1 / 2) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  have hw : w = (1 / 2 + I) + ((w.im - 1 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [h1]
  have key := norm_le_of_grid_of_deriv (DirichletCharacter.LFunctionTrivChar₁ 1)
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) (1 / 2 + I) I (by simp)
    1 (1 / 4) (by norm_num) 4 (by norm_num) (by norm_num) 2 1
    (fun k hk => by
      have := norm_box_left_grid k hk
      convert this using 3
      push_cast; ring)
    (fun t ht0 htL => norm_deriv_box_left _ (by simp) (by simp; linarith)
      (by simp; linarith))
    (w.im - 1) (by linarith) (by linarith)
  rw [hw]; linarith

/-- The parent leaf `B1129S3_box.norm_box_right`, verbatim, from its grid and derivative
leaves, `h = 1/4`. -/
theorem norm_box_right_of_leaves (w : ℂ) (h1 : w.re = 17 / 10) (h3 : 1 ≤ w.im)
    (h4 : w.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  have hw : w = (17 / 10 + I) + ((w.im - 1 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [h1]
  have key := norm_le_of_grid_of_deriv (DirichletCharacter.LFunctionTrivChar₁ 1)
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) (17 / 10 + I) I (by simp)
    1 (1 / 4) (by norm_num) 4 (by norm_num) (by norm_num) 2 1
    (fun k hk => by
      have := norm_box_right_grid k hk
      convert this using 3
      push_cast; ring)
    (fun t ht0 htL => norm_deriv_box_right _ (by simp) (by simp; linarith)
      (by simp; linarith))
    (w.im - 1) (by linarith) (by linarith)
  rw [hw]; linarith

example : type_of% @norm_box_bottom_of_leaves =
    type_of% @LeanLab.HelfgottMajor.B1129S3_box.norm_box_bottom := rfl
example : type_of% @norm_box_top_of_leaves =
    type_of% @LeanLab.HelfgottMajor.B1129S3_box.norm_box_top := rfl
example : type_of% @norm_box_left_of_leaves =
    type_of% @LeanLab.HelfgottMajor.B1129S3_box.norm_box_left := rfl
example : type_of% @norm_box_right_of_leaves =
    type_of% @LeanLab.HelfgottMajor.B1129S3_box.norm_box_right := rfl

end LeanLab.HelfgottMajor.B1129S3_boxsides
