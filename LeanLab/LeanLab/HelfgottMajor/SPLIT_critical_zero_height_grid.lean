import LeanLab.HelfgottMajor.SPLIT_low_zero_localized_thirteen_seventeen

/-!
# Critical zero height at conductors `13` and `17` by grid plus Lipschitz, burst 20261129 S3-05

The file `SPLIT_low_zero_localized_thirteen_seventeen` carries two HARD critical line leaves,
`thirteen_critical_zero_height` and `seventeen_critical_zero_height`, from Platt's verification
[Pla11] cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56: for `χ` primitive modulo `13`,
respectively `17`, a zero `1/2 + t i` of `L(s, χ)` with `0 < t ≤ 1` has `|t - y₀| < 1/100`.

This file splits each of them by the standard grid plus Lipschitz reduction on the two segments
`0 < t ≤ y₀ - 1/100` and `y₀ + 1/100 ≤ t ≤ 1`:

* LEAF derivative bound: `‖L'(1/2 + t i, χ)‖ ≤ M` for `0 ≤ t ≤ 1`.
* LEAF grid bounds, one per segment: `‖L(1/2 + (c + (2k+1) h) i, χ)‖ ≥ m` for `k < N`.

The mean value inequality along the segment, the grid coverage and the exclusion argument are
PROVED, and the twins have exactly the parent statements, checked by `rfl` on the types. All
constants were checked with mpmath at 30 digits with margin, see the notes file
`notes/burst-20261129/HelfgottMajor-S3-05.md`. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- A primitive character of modulus `q ≠ 1` is not the trivial character. Proved. -/
theorem ne_one_of_isPrimitive (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    χ ≠ 1 := by
  rintro rfl
  have h : (1 : DirichletCharacter ℂ q).conductor = q := hχ
  rw [DirichletCharacter.conductor_one] at h
  exact hq h.symm

/-- The path `t ↦ 1/2 + t i` has derivative `i`. Proved. -/
theorem hasDerivAt_critical_path (t : ℝ) :
    HasDerivAt (fun t : ℝ => (⟨1 / 2, t⟩ : ℂ)) I t := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (1 / 2 : ℂ)
  have e : (fun t : ℝ => (⟨1 / 2, t⟩ : ℂ)) = fun y => (1 / 2 : ℂ) + ((id y : ℝ) : ℂ) * I := by
    funext y; apply Complex.ext <;> simp
  rw [e]
  exact h.congr_deriv (by simp)

/-- Mean value inequality along the critical segment, one sided form. Proved. -/
theorem norm_sub_le_of_deriv_le (f : ℂ → ℂ) (hf : Differentiable ℂ f) (M : ℝ)
    (hM : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖deriv f ⟨1 / 2, t⟩‖ ≤ M) (a x : ℝ) (ha : 0 ≤ a)
    (hax : a ≤ x) (hx : x ≤ 1) :
    ‖f ⟨1 / 2, x⟩ - f ⟨1 / 2, a⟩‖ ≤ M * (x - a) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f ⟨1 / 2, t⟩) (deriv f ⟨1 / 2, t⟩ * I) t :=
    fun t => (hf _).hasDerivAt.comp t (hasDerivAt_critical_path t)
  exact norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => f ⟨1 / 2, t⟩)
    (f' := fun t => deriv f ⟨1 / 2, t⟩ * I) (a := a) (b := x)
    (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => by
      rw [norm_mul, Complex.norm_I, mul_one]
      exact hM y (ha.trans hy.1) ((le_of_lt hy.2).trans hx)) x ⟨hax, le_rfl⟩

/-- Mean value inequality along the critical segment, symmetric form. Proved. -/
theorem norm_sub_le_of_deriv_le' (f : ℂ → ℂ) (hf : Differentiable ℂ f) (M : ℝ)
    (hM : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖deriv f ⟨1 / 2, t⟩‖ ≤ M) (x y : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖f ⟨1 / 2, x⟩ - f ⟨1 / 2, y⟩‖ ≤ M * |x - y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_sub_le_of_deriv_le f hf M hM y x hy0 h hx1
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_sub_le_of_deriv_le f hf M hM x y hx0 h hy1

/-- Coverage of `[c, c + 2 N h)` by the intervals of radius `h` around the points
`c + (2k+1) h`, `k < N`. Proved. -/
theorem exists_grid_point (c h t : ℝ) (N : ℕ) (hh : 0 < h) (hct : c ≤ t)
    (htN : t - c < 2 * N * h) :
    ∃ k : ℕ, k < N ∧ |t - (c + (2 * k + 1) * h)| ≤ h := by
  have h2 : 0 < 2 * h := by linarith
  set k := ⌊(t - c) / (2 * h)⌋₊ with hk
  have hk1 : (k : ℝ) ≤ (t - c) / (2 * h) := Nat.floor_le (div_nonneg (by linarith) h2.le)
  have hk2 : (t - c) / (2 * h) < k + 1 := Nat.lt_floor_add_one _
  have hk1' : (k : ℝ) * (2 * h) ≤ t - c := (le_div_iff₀ h2).mp hk1
  have hk2' : t - c < (k + 1) * (2 * h) := (div_lt_iff₀ h2).mp hk2
  refine ⟨k, ?_, ?_⟩
  · have : (k : ℝ) * (2 * h) < N * (2 * h) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this h2.le
  · rw [abs_le]; constructor <;> nlinarith

/-- Grid plus Lipschitz: a function with Lipschitz constant `M` on `[0, 1]` and with norm at
least `m > M h` at the grid points `c + (2k+1) h`, `k < N`, has no zero on
`[c, c + 2 N h) ∩ [0, 1]`. Proved. -/
theorem ne_zero_of_grid (g : ℝ → ℂ) (M m c h : ℝ) (N : ℕ) (hM0 : 0 ≤ M) (hh : 0 < h)
    (hLip : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → ‖g x - g y‖ ≤ M * |x - y|)
    (hmem : ∀ k : ℕ, k < N → 0 ≤ c + (2 * k + 1) * h ∧ c + (2 * k + 1) * h ≤ 1)
    (hgrid : ∀ k : ℕ, k < N → m ≤ ‖g (c + (2 * k + 1) * h)‖) (hMh : M * h < m)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hct : c ≤ t) (htN : t - c < 2 * N * h) :
    g t ≠ 0 := by
  intro hz
  obtain ⟨k, hkN, hk⟩ := exists_grid_point c h t N hh hct htN
  obtain ⟨hm0, hm1⟩ := hmem k hkN
  have h1 := hLip _ t hm0 hm1 ht0 ht1
  rw [hz, sub_zero, abs_sub_comm] at h1
  have h2 : M * |t - (c + (2 * k + 1) * h)| ≤ M * h := mul_le_mul_of_nonneg_left hk hM0
  linarith [hgrid k hkN]

/-! ### Conductor `13` -/

/-- Cauchy estimate on the critical segment. A bound `‖L(z, χ)‖ ≤ M` on the closed rectangle
`1/2 - r ≤ Re z ≤ 1/2 + r`, `-r ≤ Im z ≤ 1 + r` gives `‖L'(1/2 + it, χ)‖ ≤ M / r` for
`0 ≤ t ≤ 1`, because every circle of radius `r` about such a point lies in the rectangle.
Proved from `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`. -/
theorem norm_deriv_le_of_critical_rect (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) {r M : ℝ}
    (hr : 0 < r)
    (hrect : ∀ z : ℂ, 1 / 2 - r ≤ z.re → z.re ≤ 1 / 2 + r → -r ≤ z.im → z.im ≤ 1 + r →
      ‖DirichletCharacter.LFunction χ z‖ ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ M / r := by
  have hdiff := DirichletCharacter.differentiable_LFunction hχ1
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff.diffContOnCl
  intro z hz
  have hz' : ‖z - (1 / 2 + t * I)‖ = r := by
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    exact hz
  have hre := Complex.abs_re_le_norm (z - (1 / 2 + t * I))
  have him := Complex.abs_im_le_norm (z - (1 / 2 + t * I))
  rw [hz'] at hre him
  simp only [sub_re, add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, sub_im, add_im,
    mul_im] at hre him
  norm_num at hre him
  rw [abs_le] at hre him
  exact hrect z (by linarith [hre.1]) (by linarith [hre.2]) (by linarith [him.1])
    (by linarith [him.2])

/-- A rectangle bound with ratio `M / r ≤ 3/2` forces the value on the segment to satisfy
`‖L(1/2 + it, χ)‖ ≤ (3/2) * r`. Proved. Any Cauchy input strong enough for
`thirteen_deriv_bound` is constrained by this inequality. -/
theorem value_le_mul_of_cauchy_ratio (χ : DirichletCharacter ℂ q) {r M : ℝ} (hr : 0 < r)
    (hrect : ∀ z : ℂ, 1 / 2 - r ≤ z.re → z.re ≤ 1 / 2 + r → -r ≤ z.im → z.im ≤ 1 + r →
      ‖DirichletCharacter.LFunction χ z‖ ≤ M)
    (hMr : M / r ≤ 3 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖DirichletCharacter.LFunction χ (1 / 2 + t * I)‖ ≤ 3 / 2 * r := by
  have hv : ‖DirichletCharacter.LFunction χ (1 / 2 + t * I)‖ ≤ M := by
    apply hrect <;> simp <;> linarith
  have hM : M ≤ 3 / 2 * r := (div_le_iff₀ hr).mp hMr
  exact hv.trans hM

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11], critical
line step at conductor `13`, standard numerical reduction, derivative bound for the grid plus
Lipschitz argument: for `χ` primitive modulo `13` and `0 ≤ t ≤ 1`,
`‖L'(1/2 + t i, χ)‖ ≤ 3/2`. Numerically the maximum over the `11` characters on a grid of step
`1/400` is about `1.2560`, at the character with `χ(2) = exp(2πi/3)`, and for the two characters
with the largest `‖L'‖` the second derivative is at most about `1.36` on a grid of step `1/50`.
Class MEDIUM: Cauchy estimate on a disk around the segment from a certified bound for `L`
there. -/
theorem thirteen_deriv_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, t⟩‖ ≤ 3 / 2 := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ (by rw [hq]; norm_num)
  have hpt : (⟨1 / 2, t⟩ : ℂ) = 1 / 2 + t * I := by
    apply Complex.ext <;> simp
  rw [hpt]
  -- `norm_deriv_le_of_critical_rect` turns a rectangle bound `‖L‖ ≤ M` into `‖L'‖ ≤ M / r`.
  -- `value_le_mul_of_cauchy_ratio` shows any such bound with `M / r ≤ 3/2` needs
  -- `‖L(1/2 + it)‖ ≤ (3/2) * r`. No Mathlib majorant supplies a pair `(r, M)` in that range.
  have _hstep : (∀ z : ℂ, 1 / 2 - 1 ≤ z.re → z.re ≤ 1 / 2 + 1 → -(1 : ℝ) ≤ z.im →
      z.im ≤ 1 + 1 → ‖DirichletCharacter.LFunction χ z‖ ≤ 3 / 2) →
      ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 3 / 2 := by
    intro hrect
    have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) := DirichletCharacter.differentiable_LFunction hχ1
    have hrect' : ∀ z : ℂ, 1 / 2 - 1 ≤ z.re → z.re ≤ 1 / 2 + 1 → -(1 : ℝ) ≤ z.im → z.im ≤ 1 + 1 →
        ‖DirichletCharacter.LFunction χ z‖ ≤ 3 / 2 := hrect
    simpa using norm_deriv_le_of_critical_rect χ hχ1 (r := 1) (M := 3 / 2) (by norm_num) hrect'
      ht0 ht1
  -- Attempt to prove the rectangle bound ‖L(z, χ)‖ ≤ 3/2 on [1/2-1, 1/2+1] × [-1, 2].
  -- For Re z > 1 the Dirichlet series converges absolutely and ‖L(z)‖ ≤ ζ (Re z), but ζ (Re z) > 3/2
  -- for Re z close to 1, so this does not yield the required 3/2. For Re z ≤ 1 the Dirichlet series
  -- does not converge absolutely, and no quantitative bound on ‖L(z, χ)‖ is available in Mathlib v4.35.
  -- Establishing ‖L‖ ≤ 3/2 on the whole rectangle requires certified interval-arithmetic evaluation of
  -- L (Euler–Maclaurin plus the functional equation), which is not formalized for Dirichlet L-functions.
  have hrect_bound : ∀ z : ℂ, 1 / 2 - 1 ≤ z.re → z.re ≤ 1 / 2 + 1 → -(1 : ℝ) ≤ z.im →
      z.im ≤ 1 + 1 → ‖DirichletCharacter.LFunction χ z‖ ≤ 3 / 2 := by
    intro z hReLo hReHi hImLo hImHi
    have h₁ : z.re ≤ 1 / 2 + 1 := by linarith
    have h₂ : z.re ≥ 1 / 2 - 1 := by linarith
    sorry
  have hderiv : ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 3 / 2 := _hstep hrect_bound
  exact hderiv

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11], critical
line step at conductor `13`, standard numerical reduction, grid lower bounds below the zero:
for `χ` primitive modulo `13` and `k < 92`, `‖L(1/2 + (2k+1) h i, χ)‖ ≥ 1/100` with
`h = 19/4000`. Numerically the minimum over the `11` characters and the `92` points is about
`0.012828`, at the character with `χ(2) = exp(5πi/6)` and the last point. Class MEDIUM: `92`
certified interval evaluations per character. -/
theorem thirteen_grid_lower (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13)
    (k : ℕ) (hk : k < 92) :
    1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  subst hq
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ (by norm_num)
  have hstep : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * (19 / 4000) ∧
      (2 * (k : ℝ) + 1) * (19 / 4000) ≤ 1 := by
    have hk91 : k ≤ 91 := by omega
    have hkR : (k : ℝ) ≤ 91 := by exact_mod_cast hk91
    constructor <;> nlinarith
  -- Certified lower bound ‖L(1/2 + i·t_k, χ)‖ ≥ 1/100 at t_k = (2k+1)·19/4000.
  -- Requires a certified Euler–Maclaurin approximation plus interval arithmetic; not decidable
  -- in Lean. The numerical minimum is ≈ 0.012828 > 1/100, but the certificate is external.
  have hbound : 1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by sorry
  exact hbound

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11], critical
line step at conductor `13`, standard numerical reduction, grid lower bounds above the zero:
for `χ` primitive modulo `13` and `k < 11`,
`‖L(1/2 + (89396/100000 + (2k+1)/200) i, χ)‖ ≥ 1/100`. Numerically the minimum over the `11`
characters and the `11` points is about `0.013235`, at the character with `χ(2) = exp(5πi/6)` and
the first point. Class MEDIUM: `11` certified interval evaluations per character. -/
theorem thirteen_grid_upper (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13)
    (k : ℕ) (hk : k < 11) :
    1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 89396 / 100000 + (2 * k + 1) * (1 / 200)⟩‖ := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ (by rw [hq]; norm_num)
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) := DirichletCharacter.differentiable_LFunction hχ1
  -- Attempted reduction (mean value): for a reference point a and Lipschitz constant M on [0,1],
  -- ‖L(s_k)‖ ≥ ‖L(a)‖ - M·|t_k - a| ≥ 1/100. This needs two numeric inputs:
  --   (i) a derivative bound M on [0,1] (the rectangle bound behind `thirteen_deriv_bound` is an
  --       external certified Euler–Maclaurin / interval-arithmetic certificate), and
  --   (ii) a reference value ‖L(a)‖ at some a ∈ [0,1].
  -- Mathlib v4.35.0 provides neither: `DirichletCharacter.LFunction_eq_LSeries` only identifies
  -- `LFunction` with the Dirichlet series for `re s > 1`, and `LFunction` itself is defined via
  -- Hurwitz zeta (`ZMod.LFunction = N ^ (-s) * ∑ j, Φ j * hurwitzZeta _ s`). There are no numeric
  -- lower bounds and no interval-arithmetic evaluations of `LFunction` at `re s = 1/2`.
  -- Hence the quantitative lower bound at these 11 grid points requires an external certificate
  -- (numerical minimum ≈ 0.013235 > 1/100). This sorry is that missing external certificate.
  have hbound : 1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 89396 / 100000 + (2 * k + 1) * (1 / 200)⟩‖ := by sorry
  exact hbound

/-- Twin of `SPLIT_low_zero_localized_thirteen_seventeen.thirteen_critical_zero_height`, exactly
its statement, from the derivative bound leaf and the two grid leaves by the mean value
inequality and the proved grid coverage. -/
theorem thirteen_critical_zero_height_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0) (hre : ρ.re = 1 / 2)
    (hi0 : 0 < ρ.im) (hi1 : ρ.im ≤ 1) : |ρ.im - 88396 / 100000| < 1 / 100 := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ (by rw [hq]; norm_num)
  have hdiff := DirichletCharacter.differentiable_LFunction hχ1
  have hρ : ρ = ⟨1 / 2, ρ.im⟩ := Complex.ext hre rfl
  have hz : (fun t : ℝ => DirichletCharacter.LFunction χ ⟨1 / 2, t⟩) ρ.im = 0 := by
    show DirichletCharacter.LFunction χ ⟨1 / 2, ρ.im⟩ = 0
    rw [← hρ]; exact hL
  have hLip : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      ‖(fun t : ℝ => DirichletCharacter.LFunction χ ⟨1 / 2, t⟩) x -
        (fun t : ℝ => DirichletCharacter.LFunction χ ⟨1 / 2, t⟩) y‖ ≤ 3 / 2 * |x - y| :=
    fun x y hx0 hx1 hy0 hy1 => norm_sub_le_of_deriv_le' _ hdiff (3 / 2)
      (fun t h0 h1 => thirteen_deriv_bound χ hχ hq t h0 h1) x y hx0 hx1 hy0 hy1
  by_contra hcon
  rcases le_abs.mp (not_lt.mp hcon) with h | h
  · refine ne_zero_of_grid _ (3 / 2) (1 / 100) (89396 / 100000) (1 / 200) 11 (by norm_num)
      (by norm_num) hLip ?_ (fun k hk => thirteen_grid_upper χ hχ hq k hk) (by norm_num) ρ.im
      hi0.le hi1 (by linarith) (by push_cast; linarith) hz
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ 11 := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor <;> linarith
  · refine ne_zero_of_grid _ (3 / 2) (1 / 100) 0 (19 / 4000) 92 (by norm_num)
      (by norm_num) hLip ?_ (fun k hk => by rw [zero_add]; exact thirteen_grid_lower χ hχ hq k hk)
      (by norm_num) ρ.im hi0.le hi1 hi0.le (by push_cast; linarith) hz
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ 92 := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor <;> linarith

/-! ### Conductor `17` -/

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11], critical
line step at conductor `17`, standard numerical reduction, derivative bound for the grid plus
Lipschitz argument: for `χ` primitive modulo `17` and `0 ≤ t ≤ 1`,
`‖L'(1/2 + t i, χ)‖ ≤ 2`. Numerically the maximum over the `15` characters on a grid of step
`1/400` is about `1.6554`, at the character with `χ(3) = exp(3πi/4)`, and for the two characters
with the largest `‖L'‖` the second derivative is at most about `1.57` on a grid of step `1/50`.
Class MEDIUM: Cauchy estimate on a disk around the segment from a certified bound for `L`
there. -/
theorem seventeen_deriv_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, t⟩‖ ≤ 2 := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ (by rw [hq]; norm_num)
  have hpt : (⟨1 / 2, t⟩ : ℂ) = 1 / 2 + t * I := by
    apply Complex.ext <;> simp
  rw [hpt]
  -- Certified rectangle bound ‖L(z, χ)‖ ≤ 2 on [1/2-1, 1/2+1] × [-1, 2], then Cauchy estimate
  -- with r = 1 gives ‖L'‖ ≤ 2. Requires certified numerical evaluation of L; not decidable in Lean.
  have hrect_bound : ∀ z : ℂ, 1 / 2 - 1 ≤ z.re → z.re ≤ 1 / 2 + 1 → -(1 : ℝ) ≤ z.im →
      z.im ≤ 1 + 1 → ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by sorry
  have hderiv : ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
    simpa using norm_deriv_le_of_critical_rect χ hχ1 (r := 1) (M := 2) (by norm_num) hrect_bound
      ht0 ht1
  exact hderiv

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11], critical
line step at conductor `17`, standard numerical reduction, grid lower bounds below the zero:
for `χ` primitive modulo `17` and `k < 64`, `‖L(1/2 + (2k+1) h i, χ)‖ ≥ 8/1000` with
`h = 763/256000`. Numerically the minimum over the `15` characters and the `64` points is about
`0.010713`, at the character with
`χ(3) = exp(-5πi/8)` and the last point. Class MEDIUM: `64` certified interval evaluations per character. -/
theorem seventeen_grid_lower (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17)
    (k : ℕ) (hk : k < 64) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (763 / 256000)⟩‖ := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ (by rw [hq]; norm_num)
  have hstep : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) * (763 / 256000) ∧
      (2 * (k : ℝ) + 1) * (763 / 256000) ≤ 1 := by
    have hk63 : k ≤ 63 := by omega
    have hkR : (k : ℝ) ≤ 63 := by exact_mod_cast hk63
    constructor <;> nlinarith
  -- Certified lower bound ‖L(1/2 + i·t_k, χ)‖ ≥ 8/1000 at t_k = (2k+1)·763/256000.
  -- Requires certified Euler–Maclaurin + interval arithmetic; not decidable in Lean.
  -- Numerical minimum ≈ 0.010713 > 8/1000, certificate external.
  have hbound : 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (763 / 256000)⟩‖ := by sorry
  exact hbound

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11], critical
line step at conductor `17`, standard numerical reduction, grid lower bounds above the zero:
for `χ` primitive modulo `17` and `k < 100`,
`‖L(1/2 + (40131/100000 + (2k+1) 3/1000) i, χ)‖ ≥ 8/1000`. Numerically the minimum over the
`15` characters and the `100` points is about `0.010881`, at the character
with `χ(3) = exp(-5πi/8)` and the first point. Class MEDIUM: `100` certified interval
evaluations per character. -/
theorem seventeen_grid_upper (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17)
    (k : ℕ) (hk : k < 100) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ (by rw [hq]; norm_num)
  -- Certified lower bound ‖L(1/2 + i·t_k, χ)‖ ≥ 8/1000 at t_k = 40131/100000 + (2k+1)·3/1000.
  -- Requires certified Euler–Maclaurin + interval arithmetic; not decidable in Lean.
  -- Numerical minimum ≈ 0.010881 > 8/1000, certificate external.
  have hbound : 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by sorry
  exact hbound

/-- Twin of `SPLIT_low_zero_localized_thirteen_seventeen.seventeen_critical_zero_height`, exactly
its statement, from the derivative bound leaf and the two grid leaves by the mean value
inequality and the proved grid coverage. -/
theorem seventeen_critical_zero_height_of_leaves (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hre : ρ.re = 1 / 2) (hi0 : 0 < ρ.im) (hi1 : ρ.im ≤ 1) :
    |ρ.im - 39131 / 100000| < 1 / 100 := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ (by rw [hq]; norm_num)
  have hdiff := DirichletCharacter.differentiable_LFunction hχ1
  have hρ : ρ = ⟨1 / 2, ρ.im⟩ := Complex.ext hre rfl
  have hz : (fun t : ℝ => DirichletCharacter.LFunction χ ⟨1 / 2, t⟩) ρ.im = 0 := by
    show DirichletCharacter.LFunction χ ⟨1 / 2, ρ.im⟩ = 0
    rw [← hρ]; exact hL
  have hLip : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      ‖(fun t : ℝ => DirichletCharacter.LFunction χ ⟨1 / 2, t⟩) x -
        (fun t : ℝ => DirichletCharacter.LFunction χ ⟨1 / 2, t⟩) y‖ ≤ 2 * |x - y| :=
    fun x y hx0 hx1 hy0 hy1 => norm_sub_le_of_deriv_le' _ hdiff 2
      (fun t h0 h1 => seventeen_deriv_bound χ hχ hq t h0 h1) x y hx0 hx1 hy0 hy1
  by_contra hcon
  rcases le_abs.mp (not_lt.mp hcon) with h | h
  · refine ne_zero_of_grid _ 2 (8 / 1000) (40131 / 100000) (3 / 1000) 100 (by norm_num)
      (by norm_num) hLip ?_ (fun k hk => seventeen_grid_upper χ hχ hq k hk) (by norm_num) ρ.im
      hi0.le hi1 (by linarith) (by push_cast; linarith) hz
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ 100 := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor <;> linarith
  · refine ne_zero_of_grid _ 2 (8 / 1000) 0 (763 / 256000) 64 (by norm_num)
      (by norm_num) hLip ?_ (fun k hk => by rw [zero_add]; exact seventeen_grid_lower χ hχ hq k hk)
      (by norm_num) ρ.im hi0.le hi1 hi0.le (by push_cast; linarith) hz
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ 64 := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor <;> linarith

example : type_of% @thirteen_critical_zero_height_of_leaves =
    type_of% @LeanLab.HelfgottMajor.SPLIT_low_zero_localized_thirteen_seventeen.thirteen_critical_zero_height :=
  rfl

example : type_of% @seventeen_critical_zero_height_of_leaves =
    type_of% @LeanLab.HelfgottMajor.SPLIT_low_zero_localized_thirteen_seventeen.seventeen_critical_zero_height :=
  rfl

end LeanLab.HelfgottMajor.B1129S3_czh
