import LeanLab.HelfgottMajor.SPLIT_low_zero_unique_thirteen_seventeen

/-!
# Split of the derivative enclosure leaves at conductors `13` and `17`, burst 20261129 S3

The file `SPLIT_low_zero_unique_thirteen_seventeen` reduces Platt's isolation of one low zero
of `L(s, χ)` for `χ` primitive modulo `13`, respectively `17`, cited in Helfgott arXiv
1305.2897v4 Section 4.6 page 56, to four LEAF lemmas: the centre bound `|L'(c)| ≥ 1/2` and the
oscillation bound `|L'(s) - L'(c)| ≤ 1/10` on the disk `|s - c| < 1/100`, at
`c = 1/2 + 0.88396 i`, respectively `c = 1/2 + 0.39131 i`.

Here each of the four is split by standard numerical reductions, all PROVED:
* `L` is entire, since a primitive character of modulus `13` or `17` is nontrivial;
* the Cauchy estimate for the second derivative, Mathlib
  `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` with `n = 2`, turns
  `|L| ≤ 5` on the disk `|w - c| ≤ 101/100` into `|L''| ≤ 2 · 5 / 1^2 = 10` on `|z - c| ≤ 1/100`;
* the mean value inequality on the closed disk then gives the oscillation bound
  `|L'(s) - L'(c)| ≤ 10 |s - c| ≤ 1/10`;
* the mean value inequality for `L(z) - L'(c) z` gives
  `|L(c + 1/100) - L(c)| ≤ |L'(c)| / 100 + 10 / 100^2`, so
  `|L(c + 1/100) - L(c)| ≥ 6/1000` gives `|L'(c)| ≥ 6/10 - 1/10 = 1/2`.

What remains is two LEAF lemmas per conductor, each keeping the parent hypotheses: the size
bound `|L(w)| ≤ 5` for `|w - c| ≤ 101/100`, and the point value bound
`|L(c + 1/100) - L(c)| ≥ 6/1000`. Numerically, mpmath at 30 digits, for the one character with
a zero in the disk, the maximum of `|L|` on the circle `|w - c| = 101/100` is `≈ 1.8895` at
conductor `13` and `≈ 1.4116` at conductor `17`, and the differences are `≈ 0.0087392` and
`≈ 0.0083435`.

The twins `thirteen_deriv_centre_ge_of_leaves`, `thirteen_deriv_osc_le_of_leaves`,
`seventeen_deriv_centre_ge_of_leaves` and `seventeen_deriv_osc_le_of_leaves` have exactly the
statements of the four parent leaves, checked by `type_of%` and `rfl`. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_derivBounds
open Complex Metric

variable {q : ℕ} [NeZero q]

/-- A primitive character of modulus `q ≠ 1` is not the trivial character, since the trivial
character has conductor `1`. Proved. -/
theorem ne_one_of_isPrimitive {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hχ
  exact hq hχ.symm

/-- The derivative of an entire function is entire. Proved. -/
theorem differentiable_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) := fun x => ((hf.analyticAt x).deriv).differentiableAt

/-- Cauchy estimate for the second derivative: if `f` is entire and `‖f w‖ ≤ M` whenever
`‖w - c‖ ≤ r + R`, then `‖f''(z)‖ ≤ 2 M / R^2` for `‖z - c‖ ≤ r`. Proved, from Mathlib
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` with `n = 2`. -/
theorem norm_deriv_deriv_le (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {r R M : ℝ}
    (hR : 0 < R) (hM : ∀ w, ‖w - c‖ ≤ r + R → ‖f w‖ ≤ M) (z : ℂ) (hz : ‖z - c‖ ≤ r) :
    ‖deriv (deriv f) z‖ ≤ 2 * M / R ^ 2 := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := z) (C := M) 2 hR
    (hf.diffContOnCl (s := ball z R)) (fun w hw => hM w (by
      rw [mem_sphere_iff_norm] at hw
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ r + R := by linarith))
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
  simpa [Nat.factorial] using h

/-- Mean value inequality for `f'`: if `f` is entire and `‖f''(z)‖ ≤ B` for `‖z - c‖ ≤ r`,
then `‖f'(s) - f'(c)‖ ≤ B ‖s - c‖` for `‖s - c‖ ≤ r`. Proved. -/
theorem norm_deriv_sub_le (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {r B : ℝ}
    (hB : ∀ z, ‖z - c‖ ≤ r → ‖deriv (deriv f) z‖ ≤ B) (s : ℂ) (hs : ‖s - c‖ ≤ r) :
    ‖deriv f s - deriv f c‖ ≤ B * ‖s - c‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hs
  have hmem : ∀ z, z ∈ closedBall c r ↔ ‖z - c‖ ≤ r := fun z => by
    simp [Metric.mem_closedBall, dist_eq_norm]
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (differentiable_deriv_of_differentiable hf) x)
    (fun x hx => hB x ((hmem x).mp hx)) ((hmem c).mpr (by simpa using hr)) ((hmem s).mpr hs)

/-- Difference quotient bound: if `f` is entire and `‖f''(z)‖ ≤ B` for `‖z - c‖ ≤ h`, with
`h ≥ 0` real, then `‖f(c + h) - f(c)‖ ≤ ‖f'(c)‖ h + B h^2`. Proved, by the mean value inequality
for `z ↦ f(z) - f'(c) z`. -/
theorem norm_sub_le_deriv (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {h B : ℝ} (hh : 0 ≤ h)
    (hB : ∀ z, ‖z - c‖ ≤ h → ‖deriv (deriv f) z‖ ≤ B) :
    ‖f (c + (h : ℂ)) - f c‖ ≤ ‖deriv f c‖ * h + B * h ^ 2 := by
  set a := deriv f c
  have hmem : ∀ z, z ∈ closedBall c h ↔ ‖z - c‖ ≤ h := fun z => by
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB c (by simpa using hh))
  have hg : ∀ z ∈ closedBall c h, DifferentiableAt ℂ (fun w => f w - a * w) z := fun z _ =>
    (hf z).sub ((differentiableAt_id).const_mul a)
  have hbd : ∀ z ∈ closedBall c h, ‖deriv (fun w => f w - a * w) z‖ ≤ B * h := by
    intro z hz
    have h1 : HasDerivAt (fun w => f w - a * w) (deriv f z - a * 1) z :=
      (hf z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul a)
    rw [h1.deriv, mul_one]
    calc ‖deriv f z - a‖ ≤ B * ‖z - c‖ := norm_deriv_sub_le f hf c hB z ((hmem z).mp hz)
      _ ≤ B * h := mul_le_mul_of_nonneg_left ((hmem z).mp hz) hB0
  have hch : ‖(c + (h : ℂ)) - c‖ = h := by
    simp [Complex.norm_real, abs_of_nonneg hh]
  have key := (convex_closedBall c h).norm_image_sub_le_of_norm_deriv_le hg hbd
    ((hmem c).mpr (by simpa using hh)) ((hmem _).mpr hch.le)
  rw [hch] at key
  have hsplit : f (c + (h : ℂ)) - f c =
      ((f (c + (h : ℂ)) - a * (c + (h : ℂ))) - (f c - a * c)) + a * (h : ℂ) := by ring
  rw [hsplit]
  calc ‖((f (c + (h : ℂ)) - a * (c + (h : ℂ))) - (f c - a * c)) + a * (h : ℂ)‖
      ≤ ‖(f (c + (h : ℂ)) - a * (c + (h : ℂ))) - (f c - a * c)‖ + ‖a * (h : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ B * h * h + ‖a‖ * h := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add key le_rfl
    _ = ‖a‖ * h + B * h ^ 2 := by ring

/-- Second derivative bound used by both conductors: if `f` is entire, `‖f w‖ ≤ M` whenever
`‖w - c‖ ≤ 1/100 + R`, and `2 M / R^2 ≤ 10`, then `‖f''(z)‖ ≤ 10` for `‖z - c‖ ≤ 1/100`. Proved,
from the Cauchy estimate `norm_deriv_deriv_le`. -/
theorem deriv_deriv_le_ten (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {R M : ℝ}
    (hR : 0 < R) (hM : ∀ w, ‖w - c‖ ≤ 1 / 100 + R → ‖f w‖ ≤ M) (hMR : 2 * M / R ^ 2 ≤ 10)
    (z : ℂ) (hz : ‖z - c‖ ≤ 1 / 100) : ‖deriv (deriv f) z‖ ≤ 10 :=
  (norm_deriv_deriv_le f hf c hR hM z hz).trans hMR

/-- Oscillation step: under the hypotheses of `deriv_deriv_le_ten`, `‖f'(s) - f'(c)‖ ≤ 1/10` for
`‖s - c‖ < 1/100`. Proved, by the mean value inequality on the closed disk. -/
theorem osc_le_of_size (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {R M : ℝ}
    (hR : 0 < R) (hM : ∀ w, ‖w - c‖ ≤ 1 / 100 + R → ‖f w‖ ≤ M) (hMR : 2 * M / R ^ 2 ≤ 10)
    (s : ℂ) (hs : ‖s - c‖ < 1 / 100) : ‖deriv f s - deriv f c‖ ≤ 1 / 10 := by
  have h := norm_deriv_sub_le f hf c (deriv_deriv_le_ten f hf c hR hM hMR) s hs.le
  have : 10 * ‖s - c‖ ≤ 10 * (1 / 100) := by linarith
  linarith

/-- Centre step: under the hypotheses of `deriv_deriv_le_ten`, if
`‖f(c + 1/100) - f(c)‖ ≥ 6/1000` then `‖f'(c)‖ ≥ 1/2`. Proved, by the difference quotient and
the mean value inequality, `norm_sub_le_deriv`. -/
theorem centre_ge_of_size (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {R M : ℝ}
    (hR : 0 < R) (hM : ∀ w, ‖w - c‖ ≤ 1 / 100 + R → ‖f w‖ ≤ M) (hMR : 2 * M / R ^ 2 ≤ 10)
    (hdiff : 6 / 1000 ≤ ‖f (c + ((1 / 100 : ℝ) : ℂ)) - f c‖) : 1 / 2 ≤ ‖deriv f c‖ := by
  have h := norm_sub_le_deriv f hf c (h := 1 / 100) (by norm_num)
    (deriv_deriv_le_ten f hf c hR hM hMR)
  norm_num at h hdiff
  linarith


/-! ## Conductor `13`, centre `c = 1/2 + 0.88396 i` -/

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `13`, size of `L` on a disk, the standard input of a Cauchy
estimate: for `χ` primitive modulo `13` such that `L(s, χ)` has a zero within `1/100` of
`c = 1/2 + 0.88396 i`, `|L(w, χ)| ≤ 5` for every `w` with `|w - c| ≤ 101/100`. Numerically,
mpmath at 30 digits, only the character with `χ(2) = exp(5πi/6)` satisfies the hypothesis, the
others having no zero inside the circle `|s - c| = 1/100` by the argument principle, and for it the
maximum of `|L|` on the circle `|w - c| = 101/100` is `≈ 1.8895` on a 240 point grid; by the
maximum modulus principle that circle bounds the disk. Class MEDIUM: a certified bound for `L` on
a circle, grid plus Lipschitz. -/
theorem thirteen_L_norm_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 88396 / 100000⟩‖ ≤ 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by
  sorry

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `13`, two point values of `L` for the difference quotient: for `χ`
primitive modulo `13` such that `L(s, χ)` has a zero within `1/100` of `c = 1/2 + 0.88396 i`,
`|L(c + 1/100, χ) - L(c, χ)| ≥ 6/1000`. Numerically only the character with
`χ(2) = exp(5πi/6)` has such a zero, and the difference is `≈ 0.0087392`. Class EASY: a certified
evaluation of `L` at the two points `1/2 + 0.88396 i` and `51/100 + 0.88396 i`. -/
theorem thirteen_L_diff_ge (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    6 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
      DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
  sorry

/-- The point `c + 1/100` at conductor `13`. Proved. -/
theorem thirteen_shift :
    (⟨1 / 2, 88396 / 100000⟩ : ℂ) + ((1 / 100 : ℝ) : ℂ) = ⟨51 / 100, 88396 / 100000⟩ := by
  apply Complex.ext <;> norm_num

/-- Twin of `SPLIT_low_zero_unique_thirteen_seventeen.thirteen_deriv_osc_le`, exactly its
statement, from the LEAF `thirteen_L_norm_le`, the Cauchy estimate and the mean value
inequality. -/
theorem thirteen_deriv_osc_le_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (s : ℂ)
    (hs : ‖s - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) s -
      deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, 88396 / 100000⟩‖ ≤ 1 / 10 :=
  osc_le_of_size _ (DirichletCharacter.differentiable_LFunction
      (ne_one_of_isPrimitive hχ (by rw [hq]; norm_num))) _ (R := 1) (M := 5)
    (by norm_num) (fun w hw => thirteen_L_norm_le χ hχ hq ρ₀ hL hd w (by linarith))
    (by norm_num) s hs

/-- Twin of `SPLIT_low_zero_unique_thirteen_seventeen.thirteen_deriv_centre_ge`, exactly its
statement, from the LEAFs `thirteen_L_norm_le` and `thirteen_L_diff_ge`. -/
theorem thirteen_deriv_centre_ge_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    1 / 2 ≤ ‖deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, 88396 / 100000⟩‖ :=
  centre_ge_of_size _ (DirichletCharacter.differentiable_LFunction
      (ne_one_of_isPrimitive hχ (by rw [hq]; norm_num))) _ (R := 1) (M := 5)
    (by norm_num) (fun w hw => thirteen_L_norm_le χ hχ hq ρ₀ hL hd w (by linarith))
    (by norm_num)
    (by rw [thirteen_shift]; exact thirteen_L_diff_ge χ hχ hq ρ₀ hL hd)

example : type_of% @thirteen_deriv_osc_le_of_leaves =
    type_of% @SPLIT_low_zero_unique_thirteen_seventeen.thirteen_deriv_osc_le := rfl

example : type_of% @thirteen_deriv_centre_ge_of_leaves =
    type_of% @SPLIT_low_zero_unique_thirteen_seventeen.thirteen_deriv_centre_ge := rfl

/-! ## Conductor `17`, centre `c = 1/2 + 0.39131 i` -/

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `17`, size of `L` on a disk, the standard input of a Cauchy
estimate: for `χ` primitive modulo `17` such that `L(s, χ)` has a zero within `1/100` of
`c = 1/2 + 0.39131 i`, `|L(w, χ)| ≤ 5` for every `w` with `|w - c| ≤ 101/100`. Numerically,
mpmath at 30 digits, only the character with `χ(3) = exp(-5πi/8)` satisfies the hypothesis, the
others having no zero inside the circle `|s - c| = 1/100` by the argument principle, and for it the
maximum of `|L|` on the circle `|w - c| = 101/100` is `≈ 1.4116` on a 240 point grid; by the
maximum modulus principle that circle bounds the disk. Class MEDIUM: a certified bound for `L` on
a circle, grid plus Lipschitz. -/
theorem seventeen_L_norm_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 39131 / 100000⟩‖ ≤ 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by
  sorry

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `17`, two point values of `L` for the difference quotient: for `χ`
primitive modulo `17` such that `L(s, χ)` has a zero within `1/100` of `c = 1/2 + 0.39131 i`,
`|L(c + 1/100, χ) - L(c, χ)| ≥ 6/1000`. Numerically only the character with
`χ(3) = exp(-5πi/8)` has such a zero, and the difference is `≈ 0.0083435`. Class EASY: a certified
evaluation of `L` at the two points `1/2 + 0.39131 i` and `51/100 + 0.39131 i`. -/
theorem seventeen_L_diff_ge (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) :
    6 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 39131 / 100000⟩ -
      DirichletCharacter.LFunction χ ⟨1 / 2, 39131 / 100000⟩‖ := by
  sorry

/-- The point `c + 1/100` at conductor `17`. Proved. -/
theorem seventeen_shift :
    (⟨1 / 2, 39131 / 100000⟩ : ℂ) + ((1 / 100 : ℝ) : ℂ) = ⟨51 / 100, 39131 / 100000⟩ := by
  apply Complex.ext <;> norm_num

/-- Twin of `SPLIT_low_zero_unique_thirteen_seventeen.seventeen_deriv_osc_le`, exactly its
statement, from the LEAF `seventeen_L_norm_le`, the Cauchy estimate and the mean value
inequality. -/
theorem seventeen_deriv_osc_le_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (s : ℂ)
    (hs : ‖s - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) s -
      deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, 39131 / 100000⟩‖ ≤ 1 / 10 :=
  osc_le_of_size _ (DirichletCharacter.differentiable_LFunction
      (ne_one_of_isPrimitive hχ (by rw [hq]; norm_num))) _ (R := 1) (M := 5)
    (by norm_num) (fun w hw => seventeen_L_norm_le χ hχ hq ρ₀ hL hd w (by linarith))
    (by norm_num) s hs

/-- Twin of `SPLIT_low_zero_unique_thirteen_seventeen.seventeen_deriv_centre_ge`, exactly its
statement, from the LEAFs `seventeen_L_norm_le` and `seventeen_L_diff_ge`. -/
theorem seventeen_deriv_centre_ge_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) :
    1 / 2 ≤ ‖deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, 39131 / 100000⟩‖ :=
  centre_ge_of_size _ (DirichletCharacter.differentiable_LFunction
      (ne_one_of_isPrimitive hχ (by rw [hq]; norm_num))) _ (R := 1) (M := 5)
    (by norm_num) (fun w hw => seventeen_L_norm_le χ hχ hq ρ₀ hL hd w (by linarith))
    (by norm_num)
    (by rw [seventeen_shift]; exact seventeen_L_diff_ge χ hχ hq ρ₀ hL hd)

example : type_of% @seventeen_deriv_osc_le_of_leaves =
    type_of% @SPLIT_low_zero_unique_thirteen_seventeen.seventeen_deriv_osc_le := rfl

example : type_of% @seventeen_deriv_centre_ge_of_leaves =
    type_of% @SPLIT_low_zero_unique_thirteen_seventeen.seventeen_deriv_centre_ge := rfl

end LeanLab.HelfgottMajor.B1129S3_derivBounds
