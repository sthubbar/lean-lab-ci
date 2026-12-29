import LeanLab.HelfgottMajor.SPLIT_low_zero_localized_thirteen_seventeen
import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq
import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid_u13_q3m8v
import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid_u17grid_e9w4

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

open MeasureTheory Filter Topology HurwitzZeta
section TailF5996

open MeasureTheory Filter Topology HurwitzZeta

/-- The fractional part has right derivative `1` everywhere. -/
private lemma hasDerivWithinAt_fract_x7v2q (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
  have hlt : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hev : Int.fract =ᶠ[𝓝[>] x] fun y => y - ⌊x⌋ := by
    filter_upwards [Ico_mem_nhdsGT hlt] with y hy
    have : ⌊y⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    rw [Int.fract, this]
  have h1 : HasDerivWithinAt (fun y : ℝ => y - ⌊x⌋) 1 (Ioi x) x :=
    ((hasDerivAt_id x).sub_const _).hasDerivWithinAt
  exact h1.congr_of_eventuallyEq hev (by rw [Int.fract])

/-- `B₂({x})` is continuous, since `B₂(0) = B₂(1)`. -/
private lemma continuous_B2fract_x7v2q :
    Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
  ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)

/-- A bounded measurable real weight times `x^a`, `Re a < -1`, is integrable on `(c, ∞)`. -/
private lemma integrableOn_weight_cpow_x7v2q {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {c : ℝ} (hc : 0 < c) {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi c) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt ha hc).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hg).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)

/-- Integration by parts on `(c, ∞)`: for `P` continuous with right derivative `p`, both bounded,
and `Re a < -1`, `∫ p x x^a + a ∫ P x x^(a-1) = -P(c) c^a`. -/
private lemma ibp_gen_x7v2q {P p : ℝ → ℝ} (hPc : Continuous P)
    (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x) (hPm : Measurable P) (hpm : Measurable p)
    {C C' : ℝ} (hPb : ∀ x, |P x| ≤ C) (hpb : ∀ x, |p x| ≤ C')
    {c : ℝ} (hc : 0 < c) {a : ℂ} (ha : a.re < -1) :
    (∫ x in Ioi c, ((p x : ℝ) : ℂ) * (x : ℂ) ^ a) +
      a * ∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) =
      -((P c : ℝ) : ℂ) * (c : ℂ) ^ a := by
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * (x : ℂ) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi c) := integrableOn_weight_cpow_x7v2q hpm hpb hc ha
  have i2 : IntegrableOn f2 (Ioi c) :=
    integrableOn_weight_cpow_x7v2q hPm hPb hc (by simp only [sub_re, one_re]; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi c) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi c, HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ a) (a * (x : ℂ) ^ (a - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc c b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hc hx.1
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, ∫ x in c..(c + n), (f1 x + a * f2 x) = G (c + n) - G c := by
    intro n
    have hn' : c ≤ c + (n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont (c + n))
    · intro x hx
      exact hderiv x (by rw [mem_Ioi]; exact hx.1)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have his : Tendsto (fun n : ℕ => c + (n : ℝ)) atTop atTop := by
    simpa only [add_comm] using
      (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop)
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in c..(c + n), (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi c, (f1 x + a * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi c i12 his
  have hbase : Tendsto (fun n : ℕ => (c + (n : ℝ)) ^ a.re) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp his
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, neg_neg]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in c..(c + n), (f1 x + a * f2 x)) atTop
      (𝓝 (0 - ((P c : ℝ) : ℂ) * (c : ℂ) ^ a)) := by
    have h0 : Tendsto (fun n : ℕ => G (c + n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb : Tendsto (fun n : ℕ => C * (c + (n : ℝ)) ^ a.re) atTop (𝓝 0) := by
        simpa using hbase.const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun n => norm_nonneg _) (fun n => ?_)
      rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (hPb _) (Real.rpow_nonneg (by positivity) _)
    have hGt : Tendsto (fun n : ℕ => G (c + n) - G c) atTop
        (𝓝 (0 - ((P c : ℝ) : ℂ) * (c : ℂ) ^ a)) := by
      simpa only [hG] using h0.sub_const (G c)
    refine hGt.congr' (Eventually.of_forall fun n => ?_)
    exact (hfin n).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  simpa only [zero_sub, neg_mul] using hval

/-- `|B₂({y})| ≤ 1/6`. -/
private lemma abs_B2_le_x7v2q (y : ℝ) : |(Int.fract y) ^ 2 - Int.fract y + 1 / 6| ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rw [abs_le]; constructor <;> nlinarith

/-- `Φ(v) = v³/3 - v²/2 + v/6`, the periodic antiderivative of `B₂` that vanishes at integers. -/
private lemma continuous_Phi_x7v2q (α : ℝ) :
    Continuous fun u : ℝ => ((Int.fract (u - α)) ^ 3 / 3 - (Int.fract (u - α)) ^ 2 / 2 +
      (Int.fract (u - α)) / 6) := by
  have hbase : Continuous fun x : ℝ => (Int.fract x) ^ 3 / 3 - (Int.fract x) ^ 2 / 2 +
      (Int.fract x) / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6)
      (by fun_prop) (by norm_num)
  exact hbase.comp (continuous_id.sub continuous_const)

/-- `Φ({· - α})` has right derivative `B₂({x - α})` everywhere. -/
private lemma hasDerivWithinAt_Phi_x7v2q (α x : ℝ) :
    HasDerivWithinAt (fun u : ℝ => ((Int.fract (u - α)) ^ 3 / 3 - (Int.fract (u - α)) ^ 2 / 2 +
      (Int.fract (u - α)) / 6))
      ((Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) (Ioi x) x := by
  have hsub : HasDerivWithinAt (fun u : ℝ => u - α) (1 : ℝ) (Ioi x) x :=
    ((hasDerivAt_id x).sub_const α).hasDerivWithinAt
  have hψ : HasDerivWithinAt (fun u : ℝ => Int.fract (u - α)) (1 : ℝ) (Ioi x) x := by
    have h2 : HasDerivWithinAt Int.fract (1 : ℝ) (Ioi (x - α)) (x - α) :=
      hasDerivWithinAt_fract_x7v2q (x - α)
    have hc := h2.comp x hsub (by
      intro y hy
      simp only [Set.mem_Ioi] at hy ⊢
      linarith)
    simpa only [Function.comp_def, mul_one] using hc
  have hg : HasDerivAt (fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6)
      ((Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) (Int.fract (x - α)) := by
    have a1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) ((Int.fract (x - α)) ^ 2)
        (Int.fract (x - α)) := by
      have h := (hasDerivAt_pow 3 (Int.fract (x - α))).div_const 3
      convert h using 1
      ring
    have a2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (Int.fract (x - α))
        (Int.fract (x - α)) := by
      have h := (hasDerivAt_pow 2 (Int.fract (x - α))).div_const 2
      convert h using 1
      ring
    have a3 : HasDerivAt (fun y : ℝ => y / 6) (1 / 6) (Int.fract (x - α)) := by
      simpa using (hasDerivAt_id (Int.fract (x - α))).div_const 6
    have h := (a1.sub a2).add a3
    have hfun : ((fun y : ℝ => y ^ 3 / 3) - (fun y : ℝ => y ^ 2 / 2) + (fun y : ℝ => y / 6))
        = fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6 := by
      funext y
      simp only [Pi.sub_apply, Pi.add_apply]
    rw [hfun] at h
    convert h using 1
  have hc := hg.comp_hasDerivWithinAt x hψ
  simpa only [Function.comp_def, mul_one] using hc

/-- `|Φ(v)| ≤ 1/6` on `[0,1]`, through `Φ(v) = v (2v - 1) (v - 1) / 6`. -/
private lemma abs_Phi_le_x7v2q (y : ℝ) :
    |((Int.fract y) ^ 3 / 3 - (Int.fract y) ^ 2 / 2 + (Int.fract y) / 6)| ≤ 1 / 6 := by
  have hfac : ∀ v : ℝ, v ^ 3 / 3 - v ^ 2 / 2 + v / 6 = v * (2 * v - 1) * (v - 1) / 6 := by
    intro v; ring
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rw [hfac, abs_div, abs_mul, abs_mul]
  have e1 : |(Int.fract y : ℝ)| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  have e2 : |2 * (Int.fract y : ℝ) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e3 : |(Int.fract y : ℝ) - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith)]; linarith
  have hb1 : |(Int.fract y : ℝ)| * |2 * (Int.fract y : ℝ) - 1| ≤ 1 := by
    simpa using mul_le_mul e1 e2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hb2 : |(Int.fract y : ℝ)| * |2 * (Int.fract y : ℝ) - 1| * |(Int.fract y : ℝ) - 1| ≤ 1 := by
    simpa using mul_le_mul hb1 e3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 6)]
  linarith

end TailF5996
/-- The `B₂` remainder integral against the periodic cubic antiderivative: one integration by
parts buys a factor `x⁻¹`, so the remainder is `O(c^(-5/2))` rather than `O(c^(-3/2))`. -/
private lemma shift_int_le_x7v2q {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-s - 2)‖ ≤
      (1 / 6) * (2 / 5) * ‖s + 2‖ * c ^ (-(5 / 2) : ℝ) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := by
  have hre : ((-s - 2 : ℂ)).re = -(5 / 2 : ℝ) := by
    have e : (-s - 2 : ℂ) = -(s + 2) := by ring
    rw [e, Complex.neg_re, Complex.add_re, hs]
    norm_num
  have hre2 : ((-s - 2 : ℂ)).re - 1 < -1 := by rw [hre]; norm_num
  have ha : (-s - 2 : ℂ).re < -1 := by rw [hre]; norm_num
  set P : ℝ → ℝ := fun u => (Int.fract (u - α)) ^ 3 / 3 - (Int.fract (u - α)) ^ 2 / 2 +
    (Int.fract (u - α)) / 6 with hP
  set p : ℝ → ℝ := fun u => (Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 with hp
  have hPc : Continuous P := continuous_Phi_x7v2q α
  have hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x := fun x => hasDerivWithinAt_Phi_x7v2q α x
  have hpm : Measurable p :=
    (continuous_B2fract_x7v2q.comp (continuous_id.sub continuous_const)).measurable
  have hPm : Measurable P := hPc.measurable
  have hpb : ∀ x, |p x| ≤ 1 / 6 := fun x => abs_B2_le_x7v2q (x - α)
  have hPb : ∀ x, |P x| ≤ 1 / 6 := fun x => abs_Phi_le_x7v2q (x - α)
  have hkey := ibp_gen_x7v2q hPc hPd hPm hpm hPb hpb hc ha
  have hI2 : ‖∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖ ≤
      (1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ) := by
    have hintP : IntegrableOn (fun x : ℝ => ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1))
        (Ioi c) := integrableOn_weight_cpow_x7v2q hPm hPb hc hre2
    have hdom : IntegrableOn (fun x : ℝ => (1 / 6 : ℝ) * x ^ (((-s - 2 : ℂ)).re - 1))
        (Ioi c) := (integrableOn_Ioi_rpow_of_lt hre2 hc).const_mul _
    have hmono : (∫ x in Ioi c, ‖((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖) ≤
        ∫ x in Ioi c, (1 / 6 : ℝ) * x ^ (((-s - 2 : ℂ)).re - 1) := by
      refine integral_mono_ae hintP.norm hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_right (hPb x) (Real.rpow_nonneg (by linarith) _)
    have hval : (∫ x in Ioi c, (1 / 6 : ℝ) * x ^ (((-s - 2 : ℂ)).re - 1)) =
        (1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ) := by
      rw [integral_const_mul, hre]
      rw [show (-(5 / 2 : ℝ) - 1) = -(7 / 2 : ℝ) by norm_num]
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-(7 / 2) : ℝ) < -1) hc]
      rw [show (-(7 / 2 : ℝ) + 1) = -(5 / 2 : ℝ) by norm_num]
      field_simp
    calc ‖∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖
        ≤ ∫ x in Ioi c, ‖((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ _ := hmono
      _ = _ := hval
  have hnormc : ‖(c : ℂ) ^ (-s - 2)‖ = c ^ (-(5 / 2) : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hc, hre]
  have hPcb : ‖((P c : ℝ) : ℂ)‖ ≤ 1 / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hPb c
  have hPceq : ‖((P c : ℝ) : ℂ)‖ = |P c| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hae : ‖(-s - 2 : ℂ)‖ = ‖s + 2‖ := by
    rw [show (-s - 2 : ℂ) = -(s + 2) by ring, norm_neg]
  have e1 : (∫ x in Ioi c, ((p x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) =
      -((-s - 2) * ∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)) -
        ((P c : ℝ) : ℂ) * (c : ℂ) ^ (-s - 2) := by
    linear_combination hkey
  have hstep : ‖∫ x in Ioi c, ((p x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)‖ ≤
      ‖s + 2‖ * ((1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ)) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := by
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, hae, hnormc, hPceq]
    have hn : (0:ℝ) ≤ ‖s + 2‖ := norm_nonneg _
    have hc5 : (0:ℝ) ≤ c ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hc.le _
    have hp6 : |P c| ≤ 1 / 6 := hPb c
    nlinarith [mul_le_mul hn hI2 (norm_nonneg _) hn,
      mul_le_mul_of_nonneg_right hp6 hc5]
  calc ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-s - 2)‖
      = ‖∫ u in Ioi c, ((p u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ := by rw [hp]
    _ ≤ ‖s + 2‖ * ((1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ)) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := hstep
    _ = (1 / 6) * (2 / 5) * ‖s + 2‖ * c ^ (-(5 / 2) : ℝ) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := by ring
/-! ## Scaling the Euler-Maclaurin formula to base `13 (N + α)`

The block `(fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2)` is the progression sum based at `13 (N + α)`; the identity
of the previous section is based at `N + α`.  The four lemmas below pull the factor `13^(-s)`
through, using `(13 x)^r = 13^r x^r` at real bases. -/

section ScaleF5996

/-- Pull a factor `13^(-s)` into the exponent. -/
private lemma cpow_scale13_x7v2q {x : ℝ} (hx : 0 ≤ x) (s r : ℂ) :
    (13 : ℂ) ^ (-s) * ((x : ℝ) : ℂ) ^ r =
      (13 : ℂ) ^ (-s - r) * ((((13 : ℝ) * x : ℝ)) : ℂ) ^ r := by
  have h13 : (0 : ℝ) ≤ 13 := by norm_num
  have h13C : (13 : ℂ) ≠ 0 := by norm_num
  have hcast : ((((13 : ℝ) * x : ℝ)) : ℂ) = (13 : ℂ) * ((x : ℝ) : ℂ) := by
    push_cast; ring
  have hpat : ((13 : ℂ) * ((x : ℝ) : ℂ)) ^ r = (13 : ℂ) ^ r * ((x : ℝ) : ℂ) ^ r := by
    simpa using Complex.mul_cpow_ofReal_nonneg h13 hx r
  rw [hcast, hpat, ← mul_assoc, ← cpow_add _ _ h13C, show -s - r + r = -s by ring]

/-- The residue class sum, scaled. -/
private lemma scaled_sum_gen_x7v2q (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} :
    (13 : ℂ) ^ (-s) * (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) =
      ∑ n ∈ Finset.range N, ((((13 : ℝ) * ((n : ℝ) + α) : ℝ)) : ℂ) ^ (-s) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hx : (0 : ℝ) ≤ (n : ℝ) + α := by positivity
  have hcast : ((n : ℂ) + (α : ℂ)) = ((((n : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, cpow_scale13_x7v2q hx s (-s), show -s - (-s) = 0 by ring, cpow_zero, one_mul]

/-- The `y^(1-s)/(s-1)` term, scaled. -/
private lemma scaled_A_gen_x7v2q (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} (h1 : s ≠ 1) :
    (13 : ℂ) ^ (-s) * (((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1)) =
      ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) ^ (1 - s) / (13 * (s - 1)) := by
  have hx : (0 : ℝ) ≤ (N : ℝ) + α := by positivity
  have hcast : ((N : ℂ) + (α : ℂ)) = ((((N : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, ← mul_div_assoc, cpow_scale13_x7v2q hx s (1 - s),
    show -s - (1 - s) = -1 by ring, Complex.cpow_neg_one]
  have h13 : (13 : ℂ) ≠ 0 := by norm_num
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp

/-- The `y^(-s)/2` term, scaled. -/
private lemma scaled_B_gen_x7v2q (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} :
    (13 : ℂ) ^ (-s) * (((N : ℂ) + (α : ℂ)) ^ (-s) / 2) =
      ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) ^ (-s) / 2 := by
  have hx : (0 : ℝ) ≤ (N : ℝ) + α := by positivity
  have hcast : ((N : ℂ) + (α : ℂ)) = ((((N : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, ← mul_div_assoc, cpow_scale13_x7v2q hx s (-s), show -s - (-s) = 0 by ring,
    cpow_zero, one_mul]

/-- The `s y^(-s-1)/12` term, scaled. -/
private lemma scaled_C_gen_x7v2q (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} :
    (13 : ℂ) ^ (-s) * (s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) =
      13 * s * ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) ^ (-s - 1) / 12 := by
  have hx : (0 : ℝ) ≤ (N : ℝ) + α := by positivity
  have hcast : ((N : ℂ) + (α : ℂ)) = ((((N : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  have hstep : (13 : ℂ) ^ (-s) * (s * (((((N : ℝ) + α : ℝ)) : ℂ) ^ (-s - 1)) / 12)
      = ((13 : ℂ) ^ (-s) * (((((N : ℝ) + α : ℝ)) : ℂ) ^ (-s - 1))) * s / 12 := by ring
  rw [hcast, hstep, cpow_scale13_x7v2q hx s (-s - 1), show -s - (-s - 1) = 1 by ring,
    cpow_one]
  ring

/-- The block's first three terms. -/
private lemma block_eq_x7v2q (a : ℕ) (s : ℂ) :
    (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a s =
      (∑ n ∈ Finset.range 100, (((13 * n + a : ℕ) : ℂ)) ^ (-s)) +
        (((1300 + a : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) +
        (((1300 + a : ℕ) : ℂ)) ^ (-s) / 2 := by
  rfl

end ScaleF5996
private lemma int_div_round_x7v2q (A : ℤ) {S : ℤ} (hS : 0 < S) : |((A / S : ℤ) : ℝ) - (A : ℝ) / (S : ℝ)| ≤ 1 := by
  have hdec : A = S * (A / S) + A % S := (Int.mul_ediv_add_emod A S).symm <;> have hrem0 : 0 ≤ A % S := Int.emod_nonneg A (ne_of_gt hS)
  have hrem1 : A % S < S := Int.emod_lt_of_pos A hS
  have hrem_abs : |((A % S : ℤ) : ℝ)| ≤ (S : ℝ) := by
    rw [abs_of_nonneg (by exact_mod_cast hrem0)] <;> exact le_of_lt (by exact_mod_cast hrem1)
  have hSne : (S : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hS)
  have hcast : (A : ℝ) = (S : ℝ) * ((A / S : ℤ) : ℝ) + ((A % S : ℤ) : ℝ) := by
    conv_lhs => rw [hdec]
    push_cast; ring
  have heq : ((A / S : ℤ) : ℝ) - (A : ℝ) / (S : ℝ) = -((A % S : ℤ) : ℝ) / (S : ℝ) := by
    field_simp <;> rw [hcast]; ring
  have hSpos : (0:ℝ) < (S : ℝ) := by exact_mod_cast hS
  rw [heq, abs_div, abs_neg, abs_of_pos hSpos] <;> exact (div_le_one hSpos).mpr hrem_abs
private lemma cos_poly_x7v2q {r : ℝ} (hr : |r| ≤ 1/20) : |Real.cos r - (1 - r^2/2 + r^4/24 - r^6/720)| ≤ 1/10^12 ∧ |Real.sin r - (r - r^3/6 + r^5/120)| ≤ 1/10^12 := by
  let z : ℂ := (r:ℂ) * Complex.I
  have hz : ‖z‖ ≤ 1 := by
    simp only [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] <;> linarith
  have h := Complex.exp_bound hz (by decide : 0 < 7)
  have hbound : ‖Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial‖ ≤ 1/10^12 := by
    have hzn : ‖z‖ = |r| := by simp [z]
    have hpow : ‖z‖ ^ 7 ≤ (1/20) ^ 7 := by
      rw [hzn]; exact pow_le_pow_left₀ (abs_nonneg r) hr 7
    have hcoef : (↑(Nat.succ 7) : ℝ) * ((↑(Nat.factorial 7) : ℝ) * (↑(7:ℕ) : ℝ))⁻¹ ≤ 1/4410 := by
      norm_num [Nat.factorial]
    have hh : ‖Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial‖ ≤ ‖z‖^7 * (1/4410) := by
      refine h.trans ?_ <;> exact mul_le_mul_of_nonneg_left hcoef (pow_nonneg (norm_nonneg z) 7)
    calc ‖Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial‖
        ≤ ‖z‖ ^ 7 * (1/4410) := hh
      _ ≤ (1/20)^7 * (1/4410) := by
          exact mul_le_mul_of_nonneg_right hpow (by norm_num)
      _ ≤ 1/10^12 := by norm_num
  have hr0 := (Complex.abs_re_le_norm _).trans hbound <;> have hi0 := (Complex.abs_im_le_norm _).trans hbound
  have hcos : (Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial).re = Real.cos r - (1 - r^2/2 + r^4/24 - r^6/720) := by
    dsimp only [z] <;> rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ, div_re, mul_re, mul_im, add_re, sub_re] <;> simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsin : (Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial).im = Real.sin r - (r - r^3/6 + r^5/120) := by
    dsimp only [z] <;> rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ, div_im, mul_re, mul_im, add_im, sub_im] <;> simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcos] at hr0 <;> rw [hsin] at hi0
  exact ⟨hr0, hi0⟩
private lemma rpow_neg_five_halves_le_x7v2q {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (h : 1 ≤ q^2 * x^5) : x ^ (-(5/2) : ℝ) ≤ q := by
  have hx5 : x ^ (5/2 : ℝ) = x^2 * Real.sqrt x := by
    rw [show (5/2:ℝ)=2+1/2 by norm_num, Real.rpow_add hx, Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hsq : 1 ≤ (q * x^2 * Real.sqrt x)^2 := by
    have hsx : (Real.sqrt x)^2 = x := Real.sq_sqrt hx.le
    calc (1:ℝ) ≤ q^2 * x^5 := h
      _ = (q * x^2 * Real.sqrt x)^2 := by
          rw [mul_pow, mul_pow, hsx]; ring
  have hnonneg : 0 ≤ q * x^2 * Real.sqrt x := by positivity
  have h1 : 1 ≤ q * x^2 * Real.sqrt x := by
    have := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) hnonneg).mp (by simpa using hsq) <;> simpa using this
  rw [Real.rpow_neg hx.le, hx5, inv_eq_one_div] <;> exact (div_le_iff₀ (by positivity : (0:ℝ) < x^2 * Real.sqrt x)).mpr (by simpa [mul_assoc] using h1)
private lemma sqrt3_near_x7v2q : |(17320508075689 / 10000000000000 : ℝ) - Real.sqrt 3| ≤ 1 / 10000000000000 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo : (17320508075688 / 10000000000000 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)] <;> norm_num
  have hhi : Real.sqrt 3 ≤ (17320508075689 / 10000000000000 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (3:ℝ) ≤ (17320508075689 / 10000000000000 : ℝ)^2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  rw [abs_le] <;> constructor <;> linarith
private lemma pcos_diff_x7v2q {R c0 S : ℤ} (hS : 0 < S)
    (h : |720*S^6 - 360*R^2*S^4 + 30*R^4*S^2 - R^6 - 720*c0*S^5| * 10^11 ≤ 720*S^6) :
    |(1 - ((R:ℝ)/(S:ℝ))^2/2 + ((R:ℝ)/(S:ℝ))^4/24 - ((R:ℝ)/(S:ℝ))^6/720) - (c0:ℝ)/(S:ℝ)| ≤ 1/10^11 := by
  let Sr : ℝ := (S:ℝ); let Rr : ℝ := (R:ℝ)
  have hSpos : (0:ℝ) < Sr := by dsimp only [Sr]; exact_mod_cast hS
  have hRnum : |720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5| * 10^11 ≤ 720*Sr^6 := by
    have hc : ((720*S^6 - 360*R^2*S^4 + 30*R^4*S^2 - R^6 - 720*c0*S^5 : ℤ) : ℝ) = 720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5 := by
      dsimp only [Sr, Rr]; push_cast; ring
    have h2 : ((|720*S^6 - 360*R^2*S^4 + 30*R^4*S^2 - R^6 - 720*c0*S^5| : ℤ) : ℝ) * 10^11 ≤ (720*S^6 : ℤ) := by exact_mod_cast h
    rw [Int.cast_abs, hc] at h2
    have h3 : ((720*S^6 : ℤ) : ℝ) = 720*Sr^6 := by dsimp only [Sr]; push_cast; ring
    rw [h3] at h2 <;> simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_pow] using h2
  have hEq : (1 - (Rr/Sr)^2/2 + (Rr/Sr)^4/24 - (Rr/Sr)^6/720) - (c0:ℝ)/Sr = (720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5) / (720*Sr^6) := by
    have hSne : Sr ≠ 0 := ne_of_gt hSpos <;> field_simp
    ring
  rw [show (R:ℝ)/(S:ℝ) = Rr/Sr by rfl, show (c0:ℝ)/(S:ℝ) = (c0:ℝ)/Sr by rfl, hEq]
  have hden : (0:ℝ) < 720*Sr^6 := by positivity
  rw [abs_div, abs_of_pos hden]
  have hnum_bound : |720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5| ≤ (720*Sr^6) / 10^11 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^11)] <;> nlinarith [hRnum]
  rw [div_le_iff₀ hden]
  calc |720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5|
      ≤ (720*Sr^6) / 10^11 := hnum_bound
    _ = (1/10^11) * (720*Sr^6) := by ring
private lemma psin_diff_x7v2q {R s0 S : ℤ} (hS : 0 < S)
    (h : |120*R*S^4 - 20*R^3*S^2 + R^5 - 120*s0*S^4| * 10^11 ≤ 120*S^5) :
    |((R:ℝ)/(S:ℝ) - ((R:ℝ)/(S:ℝ))^3/6 + ((R:ℝ)/(S:ℝ))^5/120) - (s0:ℝ)/(S:ℝ)| ≤ 1/10^11 := by
  let Sr : ℝ := (S:ℝ); let Rr : ℝ := (R:ℝ)
  have hSpos : (0:ℝ) < Sr := by dsimp only [Sr]; exact_mod_cast hS
  have hRnum : |120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4| * 10^11 ≤ 120*Sr^5 := by
    have hc : ((120*R*S^4 - 20*R^3*S^2 + R^5 - 120*s0*S^4 : ℤ) : ℝ) = 120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4 := by
      dsimp only [Sr, Rr]; push_cast; ring
    have h2 : ((|120*R*S^4 - 20*R^3*S^2 + R^5 - 120*s0*S^4| : ℤ) : ℝ) * 10^11 ≤ (120*S^5 : ℤ) := by exact_mod_cast h
    rw [Int.cast_abs, hc] at h2
    have h3 : ((120*S^5 : ℤ) : ℝ) = 120*Sr^5 := by dsimp only [Sr]; push_cast; ring
    rw [h3] at h2 <;> simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_pow] using h2
  have hEq : (Rr/Sr - (Rr/Sr)^3/6 + (Rr/Sr)^5/120) - (s0:ℝ)/Sr = (120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4) / (120*Sr^5) := by
    have hSne : Sr ≠ 0 := ne_of_gt hSpos <;> field_simp
    ring
  rw [show (R:ℝ)/(S:ℝ) = Rr/Sr by rfl, show (s0:ℝ)/(S:ℝ) = (s0:ℝ)/Sr by rfl, hEq]
  have hden : (0:ℝ) < 120*Sr^5 := by positivity
  rw [abs_div, abs_of_pos hden]
  have hnum_bound : |120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4| ≤ (120*Sr^5) / 10^11 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^11)] <;> nlinarith [hRnum]
  rw [div_le_iff₀ hden]
  calc |120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4|
      ≤ (120*Sr^5) / 10^11 := hnum_bound
    _ = (1/10^11) * (120*Sr^5) := by ring
private lemma base_cos_bound_x7v2q {R c0 S : ℤ} (hS : 0 < S) (hR20 : |R| * 20 ≤ S)
    (hpoly : |720*S^6 - 360*R^2*S^4 + 30*R^4*S^2 - R^6 - 720*c0*S^5| * 10^11 ≤ 720*S^6) :
    |Real.cos ((R:ℝ)/(S:ℝ)) - (c0:ℝ)/(S:ℝ)| ≤ 1/10^11 + 1/10^12 := by
  have hSpos : (0:ℝ) < (S:ℝ) := by exact_mod_cast hS
  have hr : |(R:ℝ)/(S:ℝ)| ≤ 1/20 := by
    rw [abs_div, abs_of_pos hSpos]
    have hcast : (|R|:ℝ) * 20 ≤ (S:ℝ) := by exact_mod_cast hR20
    rw [div_le_iff₀ hSpos] <;> linarith
  have hp := (cos_poly_x7v2q hr).1 <;> have hpd := pcos_diff_x7v2q hS hpoly
  have htri := abs_sub_le (Real.cos ((R:ℝ)/(S:ℝ)))
    (1 - ((R:ℝ)/(S:ℝ))^2/2 + ((R:ℝ)/(S:ℝ))^4/24 - ((R:ℝ)/(S:ℝ))^6/720)
    ((c0:ℝ)/(S:ℝ))
  linarith [hp, hpd, htri]
private lemma base_sin_bound_x7v2q {R s0 S : ℤ} (hS : 0 < S) (hR20 : |R| * 20 ≤ S)
    (hpoly : |120*R*S^4 - 20*R^3*S^2 + R^5 - 120*s0*S^4| * 10^11 ≤ 120*S^5) :
    |Real.sin ((R:ℝ)/(S:ℝ)) - (s0:ℝ)/(S:ℝ)| ≤ 1/10^11 + 1/10^12 := by
  have hSpos : (0:ℝ) < (S:ℝ) := by exact_mod_cast hS
  have hr : |(R:ℝ)/(S:ℝ)| ≤ 1/20 := by
    rw [abs_div, abs_of_pos hSpos]
    have hcast : (|R|:ℝ) * 20 ≤ (S:ℝ) := by exact_mod_cast hR20
    rw [div_le_iff₀ hSpos] <;> linarith
  have hp := (cos_poly_x7v2q hr).2 <;> have hpd := psin_diff_x7v2q hS hpoly
  have htri := abs_sub_le (Real.sin ((R:ℝ)/(S:ℝ)))
    ((R:ℝ)/(S:ℝ) - ((R:ℝ)/(S:ℝ))^3/6 + ((R:ℝ)/(S:ℝ))^5/120)
    ((s0:ℝ)/(S:ℝ))
  linarith [hp, hpd, htri]
private lemma W_bound_x7v2q {Y t : ℝ} (hY0 : 27 ≤ Y) (hY1 : Y ≤ 402) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : |(-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y))| + |(-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y))| ≤ 6 * Real.sqrt Y := by
  have hden : (1/4 : ℝ) ≤ 1/4 + t^2 := by nlinarith [sq_nonneg t]
  have hdenpos : (0:ℝ) < 1/4 + t^2 := by positivity
  have hYpos : (0:ℝ) < Y := by linarith
  have hr1 : |-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y)| ≤ 2/13 * Y + 1 := by
    have h1 : |(-Y/(26*(1/4+t^2)))| ≤ (2/13)*Y := by
      rw [show -Y/(26*(1/4+t^2)) = -(Y/(26*(1/4+t^2))) by ring, abs_neg, abs_of_pos (by positivity : (0:ℝ) < Y/(26*(1/4+t^2)))]
      have hle : 1/4 + t^2 ≥ 1/4 := hden
      have : Y/(26*(1/4+t^2)) ≤ Y/(26*(1/4)) := by
        apply div_le_div_of_nonneg_left hYpos.le (by positivity) (by nlinarith)
      have e : Y/(26*(1/4)) = (2/13)*Y := by field_simp; ring
      linarith
    have h2 : 1/2 + 13/(24*Y) ≤ 1 := by
      have : 13/(24*Y) ≤ 13/(24*27) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      norm_num at this ⊢ <;> linarith
    calc |-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y)|
        = |(-Y/(26*(1/4+t^2))) + (1/2 + 13/(24*Y))| := by ring_nf
      _ ≤ |(-Y/(26*(1/4+t^2)))| + |1/2 + 13/(24*Y)| := abs_add_le _ _
      _ = |(-Y/(26*(1/4+t^2)))| + (1/2 + 13/(24*Y)) := by
          rw [abs_of_pos (by positivity : (0:ℝ) < 1/2 + 13/(24*Y))]
      _ ≤ (2/13)*Y + 1 := by linarith
  have hr2 : |-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y)| ≤ Y/13 + 1 := by
    have htden : t/(1/4+t^2) ≤ 1 := by
      rw [div_le_one hdenpos] <;> nlinarith [sq_nonneg (t - 1/2)]
    have h1 : |-Y*t/(13*(1/4+t^2))| ≤ Y/13 := by
      have hpos : (0:ℝ) ≤ Y*t/(13*(1/4+t^2)) := by positivity
      rw [show -Y*t/(13*(1/4+t^2)) = -(Y*t/(13*(1/4+t^2))) by ring, abs_neg, abs_of_nonneg hpos]
      have e : Y*t/(13*(1/4+t^2)) = (Y/13)*(t/(1/4+t^2)) := by field_simp
      rw [e] <;> nlinarith [mul_le_mul_of_nonneg_left htden (by positivity : (0:ℝ) ≤ Y/13)]
    have h2 : 13*t/(12*Y) ≤ 1 := by
      have hle1 : 13*t/(12*Y) ≤ 13/(12*Y) := by
        apply div_le_div_of_nonneg_right ?_ (by positivity) <;> nlinarith [ht0, ht1]
      have hle2 : 13/(12*Y) ≤ 13/(12*27) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_ <;> nlinarith
      have hle3 : (13:ℝ)/(12*27) ≤ 1 := by norm_num
      exact hle1.trans (hle2.trans hle3)
    calc |-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y)|
        = |(-Y*t/(13*(1/4+t^2))) + 13*t/(12*Y)| := by ring_nf
      _ ≤ |(-Y*t/(13*(1/4+t^2)))| + |13*t/(12*Y)| := abs_add_le _ _
      _ = |(-Y*t/(13*(1/4+t^2)))| + (13*t/(12*Y)) := by
          rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 13*t/(12*Y))]
      _ ≤ Y/13 + 1 := by linarith
  have hsum : |(-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y))| + |(-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y))| ≤ (3/13)*Y + 2 := by linarith
  have hsq := Real.sq_sqrt hYpos.le
  have hsy0 : (5:ℝ) ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le; linarith
  have hsy1 : Real.sqrt Y ≤ 21 := by
    have h := Real.sqrt_le_sqrt hY1
    have h2 : Real.sqrt 402 ≤ 21 := by
      have h3 := Real.sqrt_le_sqrt (show (402:ℝ) ≤ 21^2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h3
    linarith
  have hprod : (Real.sqrt Y - 5) * (Real.sqrt Y - 21) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hquad : (Real.sqrt Y)^2 - 26*Real.sqrt Y + 105 ≤ 0 := by
    nlinarith [hprod]
  have hfin : (3/13)*Y + 2 ≤ 6 * Real.sqrt Y := by
    nlinarith [hquad, hsq]
  linarith
private lemma complex_cos_sin_pow_x7v2q (θ : ℝ) (m : ℕ) : ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) ^ m).re = Real.cos ((m:ℝ)*θ) ∧ ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) ^ m).im = Real.sin ((m:ℝ)*θ) := by
  have hbase : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) = Complex.exp ((θ:ℂ)*Complex.I) := by
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  rw [hbase, ← Complex.exp_nat_mul]
  have harg : (m : ℂ) * ((θ:ℂ)*Complex.I) = ((((m:ℝ)*θ : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg] <;> constructor
  · rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.exp_ofReal_mul_I_im]
private lemma interior_diff_bound_x7v2q {z1 z2 ca sa C Sp : ℝ}
    (hz1nn : 0 ≤ z1) (hz1le : z1 ≤ 1)
    (hca1 : |ca| ≤ 1) (hsa1 : |sa| ≤ 1)
    (hca : |ca - C| ≤ 23/500000000) (hsa : |sa - Sp| ≤ 23/500000000)
    (hinv : |z1 - z2| ≤ 4 / 1099511627776) :
    ‖((z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))‖ ≤ 1/10000000 := by
  have hSz : (0:ℝ) < 1099511627776 := by norm_num
  have hz2 : |z2| ≤ 1 + 4/1099511627776 := by
    have h : |z2| = |z1 - (z1 - z2)| := by ring_nf
    rw [h] <;> have h2 : |z1 - (z1 - z2)| ≤ |z1| + |z1 - z2| := abs_sub _ _
    have h3 : |z1| = z1 := abs_of_nonneg hz1nn <;> linarith [h2, h3, hz1le, hinv]
  have hcomp : ∀ a A : ℝ, |a| ≤ 1 → |a - A| ≤ 23/500000000 → |z1 * a - z2 * A| ≤ 24/500000000 := by
    intro a A ha hA
    have htri : |z1 * a - z2 * A| = |(z1 - z2) * a + z2 * (a - A)| := by ring_nf
    rw [htri]
    have h1 : |(z1 - z2) * a| ≤ (4/1099511627776) * 1 := by
      rw [abs_mul]; exact mul_le_mul hinv ha (abs_nonneg _) (by norm_num)
    have h2 : |z2 * (a - A)| ≤ (1+4/1099511627776) * (23/500000000) := by
      rw [abs_mul]; exact mul_le_mul hz2 hA (abs_nonneg _) (by positivity)
    have habs := abs_add_le ((z1 - z2) * a) (z2 * (a - A)) <;> nlinarith [habs, h1, h2]
  have hre : (( (z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))).re = z1*ca - z2*C := by
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
  have him : (( (z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))).im = -(z1*sa) + z2*Sp := by
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
  have hr := hcomp ca C hca1 hca <;> have hi := hcomp sa Sp hsa1 hsa
  have hi' : |-(z1*sa) + z2*Sp| ≤ 24/500000000 := by
    have e : -(z1*sa) + z2*Sp = -(z1*sa - z2*Sp) := by ring
    rw [e, abs_neg]; exact hi
  calc ‖((z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))‖
      ≤ |(( (z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))).re| + |(( (z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 24/500000000 + 24/500000000 := by rw [hre, him]; linarith [hr, hi']
    _ ≤ 1/10000000 := by norm_num
set_option maxHeartbeats 2000000 in
private lemma boundary_diff_bound_x7v2q {Y z1 z2 ca sa C Sp Wre Wim WrI WiI : ℝ}
    (hY0 : 27 ≤ Y) (hY1 : Y ≤ 402)
    (hz1def : z1 = (Y:ℝ)^(-(1/2):ℝ))
    (hca1 : |ca| ≤ 1) (hsa1 : |sa| ≤ 1) (hcs : ca^2 + sa^2 = 1)
    (hca : |ca - C| ≤ 23/500000000) (hsa : |sa - Sp| ≤ 23/500000000)
    (hC2 : |C| ≤ 2) (hSp2 : |Sp| ≤ 2)
    (hinv : |z1 - z2| ≤ 4 / 1099511627776)
    (hWb : |Wre| + |Wim| ≤ 6 * Real.sqrt Y)
    (hWre : |WrI / 1099511627776 - Wre| ≤ 1/1099511627776)
    (hWim : |WiI / 1099511627776 - Wim| ≤ 1/1099511627776) :
    ‖(z1:ℂ) * (((ca:ℝ):ℂ) + (((-sa:ℝ):ℂ))*I) * (((Wre:ℝ):ℂ) + ((Wim:ℝ):ℂ)*I) - (z2:ℂ) * (((C:ℝ):ℂ) + (((-Sp:ℝ):ℂ))*I) * ((((WrI / 1099511627776 : ℝ)):ℂ) + (((WiI / 1099511627776 : ℝ)):ℂ)*I)‖ ≤ 1/1000000 := by
  let S : ℝ := 1099511627776
  have hSpos : (0:ℝ) < S := by dsimp only [S]; norm_num
  have hYpos : (0:ℝ) < Y := by linarith
  have hz1eq : z1 = 1 / Real.sqrt Y := by
    rw [hz1def, Real.rpow_neg hYpos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
  have hz1up : z1 ≤ 1/5 := by
    rw [hz1eq] <;> have h5 : (5:ℝ) ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    exact one_div_le_one_div_of_le (by norm_num) h5
  have hz1nn : 0 ≤ z1 := by rw [hz1def]; exact Real.rpow_nonneg hYpos.le _
  have hYsqrt21 : Real.sqrt Y ≤ 21 := by
    have h := Real.sqrt_le_sqrt hY1
    have h2 : Real.sqrt 402 ≤ 21 := by
      have h3 := Real.sqrt_le_sqrt (show (402:ℝ) ≤ 21^2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h3
    linarith
  have hz2le : |z2| ≤ z1 + 4/S := by
    have h : |z2| = |z1 - (z1 - z2)| := by ring_nf
    rw [h]
    have h2 : |z1 - (z1 - z2)| ≤ z1 + |z1 - z2| := by
      have h3 := abs_sub z1 (z1 - z2) <;> rw [abs_of_nonneg hz1nn] at h3
      simpa [abs_sub_comm] using h3
    linarith [h2, hinv]
  have hz2le4 : |z2| ≤ 1/4 := by
    have hSge : (4:ℝ)/S ≤ 1/20 := by
      dsimp only [S]; norm_num
    linarith [hz2le, hz1up, hSge]
  let p1 : ℂ := ((ca:ℝ):ℂ) + (((-sa:ℝ):ℂ))*I; let p2 : ℂ := ((C:ℝ):ℂ) + (((-Sp:ℝ):ℂ))*I
  let Wc : ℂ := ((Wre:ℝ):ℂ) + ((Wim:ℝ):ℂ)*I; let wc : ℂ := (((WrI/S:ℝ)):ℂ) + (((WiI/S:ℝ)):ℂ)*I
  have hp1norm : ‖p1‖ = 1 := by
    have hsq : ‖p1‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [p1, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_neg]
      nlinarith [hcs]
    nlinarith [norm_nonneg p1]
  have hp2norm : ‖p2‖ ≤ 4 := by
    calc ‖p2‖ ≤ |p2.re| + |p2.im| := Complex.norm_le_abs_re_add_abs_im p2
      _ = |C| + |-Sp| := by simp [p2]
      _ = |C| + |Sp| := by rw [abs_neg]
      _ ≤ 4 := by linarith [hC2, hSp2]
  have hWnorm : ‖Wc‖ ≤ 6 * Real.sqrt Y := by
    calc ‖Wc‖ ≤ |Wc.re| + |Wc.im| := Complex.norm_le_abs_re_add_abs_im Wc
      _ = |Wre| + |Wim| := by simp [Wc]
      _ ≤ 6 * Real.sqrt Y := hWb
  have hdiffW : ‖Wc - wc‖ ≤ 2/S := by
    have hre : (Wc - wc).re = Wre - WrI/S := by simp [Wc, wc]
    have him : (Wc - wc).im = Wim - WiI/S := by simp [Wc, wc]
    have hr : |Wre - WrI/S| ≤ 1/S := by
      rw [show Wre - WrI/S = -(WrI/S - Wre) by ring, abs_neg] <;> simpa only [S] using hWre
    have hi : |Wim - WiI/S| ≤ 1/S := by
      rw [show Wim - WiI/S = -(WiI/S - Wim) by ring, abs_neg] <;> simpa only [S] using hWim
    calc ‖Wc - wc‖ ≤ |(Wc - wc).re| + |(Wc - wc).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |Wre - WrI/S| + |Wim - WiI/S| := by rw [hre, him]
      _ ≤ 1/S + 1/S := by linarith
      _ = 2/S := by ring
  have hpdiff : ‖p1 - p2‖ ≤ 1/10000000 := by
    have hre : (p1 - p2).re = ca - C := by simp [p1, p2]
    have him : (p1 - p2).im = -sa - -Sp := by simp [p1, p2]
    have hr : |ca - C| ≤ 23/500000000 := hca
    have hi : |-sa - -Sp| ≤ 23/500000000 := by
      rw [show -sa - -Sp = -(sa - Sp) by ring, abs_neg]; exact hsa
    calc ‖p1 - p2‖ ≤ |(p1 - p2).re| + |(p1 - p2).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |ca - C| + |-sa - -Sp| := by rw [hre, him]
      _ ≤ 23/500000000 + 23/500000000 := by linarith
      _ ≤ 1/10000000 := by norm_num
  have hz2W : |z2| * ‖Wc‖ ≤ 7 := by
    have hWle : ‖Wc‖ ≤ 6 * Real.sqrt Y := hWnorm
    have hz2' : |z2| ≤ 1 / Real.sqrt Y + 4/S := by simpa only [hz1eq] using hz2le
    have hsqrtpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
    have h1 : |z2| * ‖Wc‖ ≤ (1 / Real.sqrt Y + 4/S) * (6 * Real.sqrt Y) := by
      exact mul_le_mul hz2' hWle (norm_nonneg _) (by positivity)
    have h2 : (1 / Real.sqrt Y + 4/S) * (6 * Real.sqrt Y) = 6 + 24 * Real.sqrt Y / S := by
      field_simp <;> ring
    have h3 : 24 * Real.sqrt Y / S ≤ 1 := by
      rw [div_le_one hSpos]
      have : 24 * Real.sqrt Y ≤ 24 * 21 := by nlinarith [hYsqrt21]
      dsimp only [S]; norm_num at this ⊢; linarith
    linarith
  have hdecomp : (z1:ℂ) * p1 * Wc - (z2:ℂ) * p2 * wc = (z1:ℂ) * p1 * (Wc - wc) + (((z1:ℂ) - (z2:ℂ)) * p1 * wc) + (z2:ℂ) * (p1 - p2) * wc := by ring
  have hwnorm : ‖wc‖ ≤ 127 := by
    have h1 := norm_add_le (Wc) (wc - Wc)
    have h2 : wc = Wc + (wc - Wc) := by abel
    rw [h2]
    have h3 : ‖wc - Wc‖ ≤ 2/S := by
      rw [norm_sub_rev]; exact hdiffW
    have hWle : ‖Wc‖ ≤ 126 := by linarith [hWnorm, hYsqrt21]
    linarith
  have hmain : ‖(z1:ℂ) * p1 * Wc - (z2:ℂ) * p2 * wc‖ ≤ 2/S + 4/S * 127 + 8*(1/10000000) + 0/S := by
    rw [hdecomp]
    have hsplit1 := norm_add_le ((z1:ℂ) * p1 * (Wc - wc) + ((z1:ℂ)-(z2:ℂ))*p1*wc)
      ((z2:ℂ) * (p1 - p2) * wc)
    have hsplit2 := norm_add_le ((z1:ℂ) * p1 * (Wc - wc)) (((z1:ℂ)-(z2:ℂ))*p1*wc)
    have t1 : ‖(z1:ℂ) * p1 * (Wc - wc)‖ ≤ 2/S := by
      rw [norm_mul, norm_mul, hp1norm, mul_one]
      have hz1c : ‖(z1:ℂ)‖ = z1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz1nn]
      rw [hz1c]
      have hz1le1 : z1 ≤ 1 := by linarith [hz1up]
      have := mul_le_mul hz1le1 hdiffW (norm_nonneg _) (by norm_num) <;> nlinarith
    have t2 : ‖((z1:ℂ)-(z2:ℂ))*p1*wc‖ ≤ 4/S * 127 := by
      rw [norm_mul, norm_mul, hp1norm, mul_one]
      have hzc : ‖(z1:ℂ)-(z2:ℂ)‖ = |z1 - z2| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hzc] <;> exact mul_le_mul hinv hwnorm (norm_nonneg _) (by positivity)
    have t3 : ‖(z2:ℂ) * (p1 - p2) * wc‖ ≤ 8*(1/10000000) := by
      rw [norm_mul, norm_mul]
      have hzc : ‖(z2:ℂ)‖ = |z2| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hzc]
      have hwc : ‖wc‖ ≤ ‖Wc‖ + 2/S := by
        have hd : ‖wc - Wc‖ ≤ 2/S := by rw [norm_sub_rev]; exact hdiffW
        calc ‖wc‖ = ‖Wc + (wc - Wc)‖ := by conv_lhs => rw [show wc = Wc + (wc - Wc) by abel]
          _ ≤ ‖Wc‖ + ‖wc - Wc‖ := norm_add_le _ _
          _ ≤ ‖Wc‖ + 2/S := by linarith
      have hzw : |z2| * ‖wc‖ ≤ 8 := by
        have h1 : |z2| * ‖wc‖ ≤ |z2| * (‖Wc‖ + 2/S) :=
          mul_le_mul_of_nonneg_left hwc (abs_nonneg z2)
        have h2 : |z2| * (‖Wc‖ + 2/S) = |z2| * ‖Wc‖ + |z2| * (2/S) := by ring
        have h3 : |z2| * (2/S) ≤ 1/4*(2/S) :=
          mul_le_mul hz2le4 (by norm_num) (by positivity) (by norm_num)
        have h4 : (1/4:ℝ)*(2/S) ≤ 1 := by dsimp only [S]; norm_num
        have hW : |z2| * ‖Wc‖ ≤ 7 := hz2W <;> nlinarith [h1, h2, h3, h4, hW]
      calc |z2| * ‖p1 - p2‖ * ‖wc‖ = (|z2| * ‖wc‖) * ‖p1 - p2‖ := by ring
        _ ≤ 8 * (1/10000000) :=
          mul_le_mul hzw hpdiff (norm_nonneg _) (by norm_num)
    calc ‖(z1:ℂ) * p1 * (Wc - wc) + ((z1:ℂ)-(z2:ℂ))*p1*wc + (z2:ℂ)*(p1-p2)*wc‖
        ≤ ‖(z1:ℂ) * p1 * (Wc - wc) + ((z1:ℂ)-(z2:ℂ))*p1*wc‖ + ‖(z2:ℂ)*(p1-p2)*wc‖ := norm_add_le _ _
      _ ≤ (‖(z1:ℂ) * p1 * (Wc - wc)‖ + ‖((z1:ℂ)-(z2:ℂ))*p1*wc‖) + ‖(z2:ℂ)*(p1-p2)*wc‖ := by linarith [hsplit2]
      _ ≤ 2/S + 4/S * 127 + 8*(1/10000000) := by linarith [t1, t2, t3]
      _ ≤ 2/S + 4/S * 127 + 8*(1/10000000) + 0/S := by linarith
  have hfin : 2/S + 4/S * 127 + 8*(1/10000000) + 0/S ≤ 1/1000000 := by
    dsimp only [S]; norm_num
  have hconvert : (z1:ℂ) * (((ca:ℝ):ℂ) + (((-sa:ℝ):ℂ))*I) * (((Wre:ℝ):ℂ) + ((Wim:ℝ):ℂ)*I) - (z2:ℂ) * (((C:ℝ):ℂ) + (((-Sp:ℝ):ℂ))*I) * ((((WrI / 1099511627776 : ℝ)):ℂ) + (((WiI / 1099511627776 : ℝ)):ℂ)*I) =
      (z1:ℂ) * p1 * Wc - (z2:ℂ) * p2 * wc := by
    dsimp only [p1, p2, Wc, wc, S]
  rw [hconvert] <;> exact hmain.trans hfin
private lemma pow_fixed_sound_x7v2q (f : ℕ → ℤ × ℤ) (a b : ℤ) (x y : ℝ)
    (f0 : f 0 = (1099511627776, 0))
    (fstep : ∀ n : ℕ, f (n+1) = (((f n).1 * a - (f n).2 * b) / 1099511627776, ((f n).1 * b + (f n).2 * a) / 1099511627776))
    (hxy : x^2 + y^2 = 1)
    (hxc : |x - (a:ℝ)/1099511627776| ≤ 1/10^10)
    (hyc : |y - (b:ℝ)/1099511627776| ≤ 1/10^10)
    (m : ℕ) (hm : m ≤ 200) :
    |(((⟨x, y⟩ : ℂ) ^ m).re) - ((f m).1 : ℝ)/1099511627776| ≤ (m:ℝ) * (1/4000000000) ∧ |(((⟨x, y⟩ : ℂ) ^ m).im) - ((f m).2 : ℝ)/1099511627776| ≤ (m:ℝ) * (1/4000000000) := by
  have hround : ∀ A : ℤ, |((A / 1099511627776 : ℤ) : ℝ) - (A : ℝ) / (1099511627776 : ℝ)| ≤ 1 := by
    intro A
    have hS : (0:ℤ) < 1099511627776 := by norm_num
    have hdec : A = (1099511627776 : ℤ) * (A / 1099511627776) + A % 1099511627776 :=
      (Int.mul_ediv_add_emod A 1099511627776).symm
    have hrem0 : 0 ≤ A % 1099511627776 := Int.emod_nonneg A (ne_of_gt hS) <;> have hrem1 : A % 1099511627776 < 1099511627776 := Int.emod_lt_of_pos A hS
    have hrem_abs : |((A % 1099511627776 : ℤ) : ℝ)| ≤ (1099511627776 : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast hrem0)] <;> exact le_of_lt (by exact_mod_cast hrem1)
    have hSpos : (0:ℝ) < (1099511627776 : ℝ) := by norm_num
    have hcast : (A : ℝ) = (1099511627776 : ℝ) * ((A / 1099511627776 : ℤ) : ℝ) + ((A % 1099511627776 : ℤ) : ℝ) := by
      conv_lhs => rw [hdec]
      push_cast; ring
    have heq : ((A / 1099511627776 : ℤ) : ℝ) - (A : ℝ) / (1099511627776 : ℝ) = -((A % 1099511627776 : ℤ) : ℝ) / (1099511627776 : ℝ) := by
      field_simp <;> rw [hcast]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hSpos] <;> exact (div_le_one hSpos).mpr hrem_abs
  let Sr : ℝ := 1099511627776; let z : ℂ := ⟨x, y⟩
  let q : ℂ := ⟨(a:ℝ)/Sr, (b:ℝ)/Sr⟩
  let st : ℕ → ℂ := fun n => ⟨((f n).1 : ℝ)/Sr, ((f n).2 : ℝ)/Sr⟩
  have hzsq : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply] <;> simp only [z]
    nlinarith [hxy]
  have hz1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hzpow : ∀ n : ℕ, ‖z ^ n‖ = 1 := by
    intro n; rw [norm_pow, hz1, one_pow]
  have hqz : ‖q - z‖ ≤ 2/10^10 := by
    have hre : (q - z).re = (a:ℝ)/Sr - x := by simp [q, z]
    have him : (q - z).im = (b:ℝ)/Sr - y := by simp [q, z]
    calc ‖q - z‖ ≤ |(q - z).re| + |(q - z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |x - (a:ℝ)/Sr| + |y - (b:ℝ)/Sr| := by
          rw [hre, him, abs_sub_comm ((a:ℝ)/Sr) x, abs_sub_comm ((b:ℝ)/Sr) y]
      _ ≤ 2/10^10 := by linarith [hxc, hyc]
  have hqnorm : ‖q‖ ≤ 1 + 2/10^10 := by
    calc ‖q‖ = ‖z + (q - z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z‖ + ‖q - z‖ := norm_add_le _ _
      _ ≤ 1 + 2/10^10 := by linarith [hz1, hqz]
  have hstep0 : ∀ n : ℕ, ‖st (n+1) - st n * q‖ ≤ 2 / Sr := by
    intro n
    have hre : (st (n+1) - st n * q).re = (((((f n).1 * a - (f n).2 * b) / 1099511627776 : ℤ) : ℝ) / Sr) - (((f n).1 * a - (f n).2 * b : ℤ) : ℝ) / (Sr * Sr) := by
      simp only [st, q, Complex.sub_re, Complex.mul_re] <;> rw [fstep n]
      simp only
      have h1 : Sr ≠ 0 := by norm_num [Sr]
      field_simp <;> push_cast
      ring
    have him : (st (n+1) - st n * q).im = (((((f n).1 * b + (f n).2 * a) / 1099511627776 : ℤ) : ℝ) / Sr) - (((f n).1 * b + (f n).2 * a : ℤ) : ℝ) / (Sr * Sr) := by
      simp only [st, q, Complex.sub_im, Complex.mul_im] <;> rw [fstep n]
      simp only
      have h1 : Sr ≠ 0 := by norm_num [Sr]
      field_simp <;> push_cast
      ring
    have hSb : (Sr : ℝ) = 1099511627776 := rfl
    have hb1 : |(st (n+1) - st n * q).re| ≤ 1 / Sr := by
      rw [hre] <;> have h := hround ((f n).1 * a - (f n).2 * b)
      rw [show (((((f n).1 * a - (f n).2 * b) / 1099511627776 : ℤ) : ℝ) / Sr) - (((f n).1 * a - (f n).2 * b : ℤ) : ℝ) / (Sr * Sr) =
        (((((f n).1 * a - (f n).2 * b) / 1099511627776 : ℤ) : ℝ) - ((f n).1 * a - (f n).2 * b : ℝ)/(1099511627776:ℝ)) / Sr by
            rw [hSb]; field_simp; push_cast; ring]
      have hSrpos : (0:ℝ) < Sr := by norm_num [Sr]
      rw [abs_div, abs_of_pos hSrpos] <;> simpa [hSb] using div_le_div_of_nonneg_right h hSrpos.le
    have hb2 : |(st (n+1) - st n * q).im| ≤ 1 / Sr := by
      rw [him] <;> have h := hround ((f n).1 * b + (f n).2 * a)
      rw [show (((((f n).1 * b + (f n).2 * a) / 1099511627776 : ℤ) : ℝ) / Sr) - (((f n).1 * b + (f n).2 * a : ℤ) : ℝ) / (Sr * Sr) =
        (((((f n).1 * b + (f n).2 * a) / 1099511627776 : ℤ) : ℝ) - ((f n).1 * b + (f n).2 * a : ℝ)/(1099511627776:ℝ)) / Sr by
            rw [hSb]; field_simp; push_cast; ring]
      have hSrpos : (0:ℝ) < Sr := by norm_num [Sr]
      rw [abs_div, abs_of_pos hSrpos] <;> simpa [hSb] using div_le_div_of_nonneg_right h hSrpos.le
    calc ‖st (n+1) - st n * q‖
        ≤ |(st (n+1) - st n * q).re| + |(st (n+1) - st n * q).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1/Sr + 1/Sr := by linarith [hb1, hb2]
      _ = 2/Sr := by ring
  have hbase0 : ‖st 0 - z^0‖ ≤ (0:ℝ) * (1/4000000000) := by
    have hst0 : st 0 = 1 := by
      apply Complex.ext <;> simp [st, f0, Sr]
    rw [hst0, pow_zero] <;> simp
  have hmain : ∀ n ≤ 200, ‖st n - z^n‖ ≤ (n:ℝ) * (1/4000000000) := by
    intro n hn <;> induction n with
    | zero => simpa using hbase0
    | succ n ih =>
      have hn' : n ≤ 200 := Nat.le_of_succ_le hn <;> have ihn := ih hn'
      have hdecomp : st (n+1) - z^(n+1) = (st (n+1) - st n * q) + ((st n - z^n) * q + z^n * (q - z)) := by
        rw [pow_succ]; ring
      have h1 := norm_add_le ((st (n+1) - st n * q)) ((st n - z^n)*q + z^n*(q-z)) <;> have h2 := norm_add_le ((st n - z^n)*q) (z^n*(q-z))
      have h3 : ‖(st n - z^n)*q‖ ≤ ‖st n - z^n‖ * (1 + 2/10^10) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hqnorm (norm_nonneg _)
      have h4 : ‖z^n*(q-z)‖ ≤ 1 * (2/10^10) := by
        rw [norm_mul, hzpow n] <;> exact mul_le_mul_of_nonneg_left hqz (by norm_num)
      have h3'' : ‖(st n - z^n)*q‖ ≤ (n:ℝ)*(1/4000000000)*(1+2/10^10) := by
        calc ‖(st n - z^n)*q‖ ≤ ‖st n - z^n‖ * (1+2/10^10) := h3
          _ ≤ ((n:ℝ)*(1/4000000000))*(1+2/10^10) :=
            mul_le_mul_of_nonneg_right ihn (by norm_num)
      have h5d : ‖(st (n+1) - st n * q) + ((st n - z^n) * q + z^n * (q - z))‖ ≤ 2/Sr + (n:ℝ)*(1/4000000000)*(1+2/10^10) + 2/10^10 := by
        calc ‖(st (n+1) - st n * q) + ((st n - z^n) * q + z^n * (q - z))‖
            ≤ ‖st (n+1) - st n * q‖ + ‖(st n - z^n)*q + z^n*(q-z)‖ := h1
          _ ≤ ‖st (n+1) - st n * q‖ + (‖(st n - z^n)*q‖ + ‖z^n*(q-z)‖) := by
              linarith [h2]
          _ ≤ 2/Sr + ((n:ℝ)*(1/4000000000)*(1+2/10^10) + 2/10^10) := by
              linarith [hstep0 n, h3'', h4]
          _ = _ := by ring
      have hfin : 2/Sr + (n:ℝ)*(1/4000000000)*(1+2/10^10) + 2/10^10 ≤ ((n:ℝ)+1)*(1/4000000000) := by
        have hnR : (n:ℝ) ≤ 200 := by exact_mod_cast hn'
        have hSrval : Sr = 1099511627776 := rfl <;> rw [hSrval]
        have e1 : (n:ℝ)*(1/4000000000)*(1+2/10^10) = (n:ℝ)*(1/4000000000) + (n:ℝ)*(1/4000000000)*(2/10^10) := by ring
        rw [e1]
        have e2 : (n:ℝ)*(1/4000000000)*(2/10^10) ≤ 200*(1/4000000000)*(2/10^10) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnR (by norm_num)) (by norm_num)
        have e3 : (2:ℝ)/1099511627776 ≤ 2/10^10 := by norm_num
        nlinarith [e2, e3]
      have hcast : ((n:ℝ)+1)*(1/4000000000) = ((n+1:ℕ):ℝ)*(1/4000000000) := by push_cast; ring
      have hgoal : ‖st (n+1) - z^(n+1)‖ ≤ ((n+1:ℕ):ℝ)*(1/4000000000) := by
        rw [hdecomp] <;> exact h5d.trans (hfin.trans (le_of_eq hcast))
      exact hgoal
  have hb := hmain m hm <;> have hre := Complex.abs_re_le_norm (st m - z^m)
  have him := Complex.abs_im_le_norm (st m - z^m)
  have hrex : (st m - z^m).re = ((f m).1 : ℝ)/Sr - (z^m).re := by simp [st]
  have himx : (st m - z^m).im = ((f m).2 : ℝ)/Sr - (z^m).im := by simp [st]
  rw [hrex, abs_sub_comm] at hre <;> rw [himx, abs_sub_comm] at him
  constructor
  · exact hre.trans hb
  · exact him.trans hb
private lemma tay_eq_sum_x7v2q (x : ℝ) : x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6 + x^7/7 + x^8/8 + x^9/9 + x^10/10 + x^11/11 + x^12/12 =
      ∑ i ∈ Finset.range 12, x ^ (i + 1) / ((i : ℝ) + 1) := by
  norm_num [Finset.sum_range_succ]
private lemma sqrt3_r_sq_x7v2q : (Real.sqrt 3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt3_r_pow3_x7v2q : (Real.sqrt 3 : ℝ)^3 = 3 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^3 = (Real.sqrt 3)^2 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_x7v2q]
private lemma sqrt3_r_pow5_x7v2q : (Real.sqrt 3 : ℝ)^5 = 9 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^5 = ((Real.sqrt 3)^2)^2 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_x7v2q]; norm_num
private lemma sqrt3_r_pow7_x7v2q : (Real.sqrt 3 : ℝ)^7 = 27 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^7 = ((Real.sqrt 3)^2)^3 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_x7v2q]; norm_num
private lemma sqrt3_r_pow9_x7v2q : (Real.sqrt 3 : ℝ)^9 = 81 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^9 = ((Real.sqrt 3)^2)^4 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_x7v2q]; norm_num
private lemma sqrt3_r_pow11_x7v2q : (Real.sqrt 3 : ℝ)^11 = 243 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^11 = ((Real.sqrt 3)^2)^5 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_x7v2q]; norm_num
private lemma sqrt3_r_pow4_x7v2q : (Real.sqrt 3 : ℝ)^4 = 9 := by
  have h : (Real.sqrt 3 : ℝ)^4 = ((Real.sqrt 3)^2)^2 := by ring
  rw [h, sqrt3_r_sq_x7v2q]; norm_num
private lemma sqrt3_r_pow6_x7v2q : (Real.sqrt 3 : ℝ)^6 = 27 := by
  have h : (Real.sqrt 3 : ℝ)^6 = ((Real.sqrt 3)^2)^3 := by ring
  rw [h, sqrt3_r_sq_x7v2q]; norm_num
private lemma sqrt3_r_pow8_x7v2q : (Real.sqrt 3 : ℝ)^8 = 81 := by
  have h : (Real.sqrt 3 : ℝ)^8 = ((Real.sqrt 3)^2)^4 := by ring
  rw [h, sqrt3_r_sq_x7v2q]; norm_num
private lemma sqrt3_r_pow10_x7v2q : (Real.sqrt 3 : ℝ)^10 = 243 := by
  have h : (Real.sqrt 3 : ℝ)^10 = ((Real.sqrt 3)^2)^5 := by ring
  rw [h, sqrt3_r_sq_x7v2q]; norm_num
private lemma sqrt3_r_pow12_x7v2q : (Real.sqrt 3 : ℝ)^12 = 729 := by
  have h : (Real.sqrt 3 : ℝ)^12 = ((Real.sqrt 3)^2)^6 := by ring
  rw [h, sqrt3_r_sq_x7v2q]; norm_num
private lemma tay_frac_eq_x7v2q (Q m : ℤ) (hQ : (Q:ℝ) ≠ 0) : ((m:ℝ)/(Q:ℝ)) + ((m:ℝ)/(Q:ℝ))^2/2 + ((m:ℝ)/(Q:ℝ))^3/3 + ((m:ℝ)/(Q:ℝ))^4/4 + ((m:ℝ)/(Q:ℝ))^5/5 + ((m:ℝ)/(Q:ℝ))^6/6 + ((m:ℝ)/(Q:ℝ))^7/7 + ((m:ℝ)/(Q:ℝ))^8/8 + ((m:ℝ)/(Q:ℝ))^9/9 + ((m:ℝ)/(Q:ℝ))^10/10 + ((m:ℝ)/(Q:ℝ))^11/11 + ((m:ℝ)/(Q:ℝ))^12/12 =
    ((m*27720*Q^11 + m^2*13860*Q^10 + m^3*9240*Q^9 + m^4*6930*Q^8 + m^5*5544*Q^7 + m^6*4620*Q^6 + m^7*3960*Q^5 + m^8*3465*Q^4 + m^9*3080*Q^3 + m^10*2772*Q^2 + m^11*2520*Q + m^12*2310 : ℤ) : ℝ) / (27720 * (Q:ℝ)^12) := by
  push_cast <;> field_simp [hQ]
  ring
private lemma log_smooth_sound_x7v2q {n e2 e3 e5 : ℕ} {R : ℤ} {T : ℝ} {x : ℝ}
    (hn : 0 < n)
    (hxdef : x = (((2:ℝ)^e2 * (3:ℝ)^e3 * (5:ℝ)^e5) - (n:ℝ)) / ((2:ℝ)^e2 * (3:ℝ)^e3 * (5:ℝ)^e5))
    (hxsmall : |x| ≤ 1/8)
    (hT : T = x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6 + x^7/7 + x^8/8 + x^9/9 + x^10/10 + x^11/11 + x^12/12)
    (hlow : (R:ℝ)/1099511627776 - 2/10^11 ≤ (19/4000 : ℝ) * ((e2:ℝ)*(6931471803/10^10) + (e3:ℝ)*(10986122885/10^10) + (e5:ℝ)*(16094379123/10^10) - T - 1/10^11))
    (hhigh : (19/4000 : ℝ) * ((e2:ℝ)*(6931471808/10^10) + (e3:ℝ)*(10986122888/10^10) + (e5:ℝ)*(16094379126/10^10) - T + 1/10^11) ≤ (R:ℝ)/1099511627776 + 2/10^11) :
    |(19/4000 : ℝ) * Real.log n - (R:ℝ)/1099511627776| ≤ 2/10^11 := by
  let q : ℝ := (2:ℝ)^e2 * (3:ℝ)^e3 * (5:ℝ)^e5
  have hqpos : 0 < q := by positivity
  have hq0 : q ≠ 0 := ne_of_gt hqpos
  have hx : x = (q - (n:ℝ)) / q := by rw [hxdef]
  have hxabs : |x| ≤ 1/8 := hxsmall
  have hnq : (n:ℝ) = q * (1 - x) := by
    rw [hx]; field_simp; ring
  have h1x : 0 < 1 - x := by
    have := (abs_le.mp hxabs).2; linarith
  have hlogmul : Real.log n = Real.log q + Real.log (1 - x) := by
    rw [hnq, Real.log_mul hq0 (ne_of_gt h1x)]
  have hlogq : Real.log q = (e2:ℝ) * Real.log 2 + (e3:ℝ) * Real.log 3 + (e5:ℝ) * Real.log 5 := by
    dsimp only [q]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow, Real.log_pow]
  have hxlt : |x| < 1 := lt_of_le_of_lt hxabs (by norm_num) <;> have hTay := Real.abs_log_sub_add_sum_range_le hxlt 12
  have hTay' : |T + Real.log (1 - x)| ≤ |x| ^ 13 / (1 - |x|) := by
    have e : (∑ i ∈ Finset.range 12, x ^ (i + 1) / ((i:ℝ) + 1)) = T := by
      rw [hT] <;> exact (tay_eq_sum_x7v2q x).symm
    rw [e] at hTay <;> simpa using hTay
  have herr : |x| ^ 13 / (1 - |x|) ≤ 1/10^11 := by
    have h1 : 0 < 1 - |x| := by linarith [abs_nonneg x, hxabs]
    have hden : (7/8 : ℝ) ≤ 1 - |x| := by linarith [abs_nonneg x, hxabs]
    have hp : |x| ^ 13 ≤ (1/8 : ℝ)^13 :=
      pow_le_pow_left₀ (abs_nonneg x) hxabs 13
    have hnum : (1/8 : ℝ)^13 * (8/7) ≤ 1/10^11 := by norm_num
    calc |x| ^ 13 / (1 - |x|) ≤ |x| ^ 13 / (7/8) := by
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = |x| ^ 13 * (8/7) := by rw [div_eq_mul_inv]; norm_num
      _ ≤ (1/8 : ℝ)^13 * (8/7) := by
          exact mul_le_mul_of_nonneg_right hp (by norm_num)
      _ ≤ 1/10^11 := hnum
  have hTay'' : -T - 1/10^11 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -T + 1/10^11 := by
    have h := abs_le.mp (le_trans hTay' herr) <;> constructor <;> linarith [h.1, h.2]
  have h2lo : (6931471803:ℝ)/10^10 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have h2hi : Real.log 2 ≤ (6931471808:ℝ)/10^10 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h3lo : (10986122885:ℝ)/10^10 ≤ Real.log 3 := by
    have := Real.log_three_gt_d9; norm_num at this ⊢; linarith
  have h3hi : Real.log 3 ≤ (10986122888:ℝ)/10^10 := by
    have := Real.log_three_lt_d9; norm_num at this ⊢; linarith
  have h5lo : (16094379123:ℝ)/10^10 ≤ Real.log 5 := by
    have := Real.log_five_gt_d9; norm_num at this ⊢; linarith
  have h5hi : Real.log 5 ≤ (16094379126:ℝ)/10^10 := by
    have := Real.log_five_lt_d9; norm_num at this ⊢; linarith
  have hloglo : (e2:ℝ)*(6931471803/10^10:ℝ) + (e3:ℝ)*(10986122885/10^10:ℝ) + (e5:ℝ)*(16094379123/10^10:ℝ) - T - 1/10^11 ≤ Real.log n := by
    rw [hlogmul, hlogq] <;> have h1 : (0:ℝ) ≤ e2 := Nat.cast_nonneg e2
    have h2 : (0:ℝ) ≤ e3 := Nat.cast_nonneg e3 <;> have h3 : (0:ℝ) ≤ e5 := Nat.cast_nonneg e5
    have e1 := mul_le_mul_of_nonneg_left h2lo h1 <;> have e2' := mul_le_mul_of_nonneg_left h3lo h2
    have e3' := mul_le_mul_of_nonneg_left h5lo h3 <;> linarith [e1, e2', e3', hTay''.1]
  have hloghi : Real.log n ≤ (e2:ℝ)*(6931471808/10^10:ℝ) + (e3:ℝ)*(10986122888/10^10:ℝ) + (e5:ℝ)*(16094379126/10^10:ℝ) - T + 1/10^11 := by
    rw [hlogmul, hlogq] <;> have h1 : (0:ℝ) ≤ e2 := Nat.cast_nonneg e2
    have h2 : (0:ℝ) ≤ e3 := Nat.cast_nonneg e3 <;> have h3 : (0:ℝ) ≤ e5 := Nat.cast_nonneg e5
    have e1 := mul_le_mul_of_nonneg_left h2hi h1 <;> have e2' := mul_le_mul_of_nonneg_left h3hi h2
    have e3' := mul_le_mul_of_nonneg_left h5hi h3 <;> linarith [e1, e2', e3', hTay''.2]
  have hmulpos : (0:ℝ) < 19/4000 := by norm_num
  have hlowR' := hlow <;> have hhighR' := hhigh
  have hmainlo : (R:ℝ)/1099511627776 - 2/10^11 ≤ (19/4000 : ℝ) * Real.log n := by
    have := mul_le_mul_of_nonneg_left hloglo (le_of_lt hmulpos) <;> linarith
  have hmainhi : (19/4000 : ℝ) * Real.log n ≤ (R:ℝ)/1099511627776 + 2/10^11 := by
    have := mul_le_mul_of_nonneg_left hloghi (le_of_lt hmulpos) <;> linarith
  rw [abs_le] <;> constructor <;> linarith
private lemma invsqrt_bound_x7v2q {n : ℕ} {iv : ℤ}
    (hn : 0 < n) (hiv0 : 0 ≤ iv)
    (hl : (iv - 4)^2 * (n:ℤ) ≤ (1099511627776:ℤ)^2)
    (hh : (1099511627776:ℤ)^2 ≤ (iv + 4)^2 * (n:ℤ)) :
    |(n:ℝ)^(-(1/2):ℝ) - (iv:ℝ)/1099511627776| ≤ 4/1099511627776 := by
  let Sr : ℝ := 1099511627776; let y : ℝ := (n:ℝ)^(-(1/2):ℝ)
  let a : ℝ := ((iv:ℝ) - 4) / Sr; let b : ℝ := ((iv:ℝ) + 4) / Sr
  have hSrpos : 0 < Sr := by norm_num [Sr]
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hy_nonneg : 0 ≤ y := Real.rpow_nonneg hnpos.le _
  have hy2 : y^2 = 1/(n:ℝ) := by
    dsimp only [y] <;> rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hnpos.le] <;> norm_num
    rw [Real.rpow_neg_one]
  have hl' : ((iv:ℝ) - 4)^2 * (n:ℝ) ≤ Sr^2 := by
    have h := hl
    have hcast : (((iv - 4)^2 * (n:ℤ) : ℤ) : ℝ) ≤ (((1099511627776:ℤ)^2 : ℤ) : ℝ) := by exact_mod_cast h
    have hSr2 : (Sr:ℝ)^2 = ((1099511627776:ℤ)^2 : ℝ) := by
      simp [Sr]
    rw [hSr2]
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
      using hcast
  have hh' : Sr^2 ≤ ((iv:ℝ) + 4)^2 * (n:ℝ) := by
    have h := hh
    have hcast : (((1099511627776:ℤ)^2 : ℤ) : ℝ) ≤ (((iv + 4)^2 * (n:ℤ) : ℤ) : ℝ) := by exact_mod_cast h
    have hSr2 : (Sr:ℝ)^2 = ((1099511627776:ℤ)^2 : ℝ) := by
      simp [Sr]
    rw [hSr2]
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      using hcast
  have ha2n : a^2 * (n:ℝ) ≤ 1 := by
    have he : a^2 * (n:ℝ) = ((iv:ℝ)-4)^2 * (n:ℝ) / Sr^2 := by
      dsimp only [a]; field_simp
    rw [he] <;> exact (div_le_one (by positivity : (0:ℝ) < Sr^2)).mpr hl'
  have hb2n : 1 ≤ b^2 * (n:ℝ) := by
    have he : b^2 * (n:ℝ) = ((iv:ℝ)+4)^2 * (n:ℝ) / Sr^2 := by
      dsimp only [b]; field_simp
    rw [he] <;> exact (one_le_div (by positivity : (0:ℝ) < Sr^2)).mpr hh'
  have ha2 : a^2 ≤ y^2 := by
    rw [hy2] <;> exact (le_div_iff₀ hnpos).mpr ha2n
  have hb2 : y^2 ≤ b^2 := by
    rw [hy2] <;> exact (div_le_iff₀ hnpos).mpr (by simpa [mul_comm] using hb2n)
  have hale : a ≤ y := by
    by_cases ha : a ≤ 0
    · linarith
    · have hle : 0 ≤ a := le_of_lt (lt_of_not_ge ha)
      exact (sq_le_sq₀ hle hy_nonneg).mp ha2
  have hbnonneg : 0 ≤ b := by
    dsimp only [b]
    have hiv : (0:ℝ) ≤ iv := by exact_mod_cast hiv0
    positivity
  have hbge : y ≤ b := (sq_le_sq₀ hy_nonneg hbnonneg).mp hb2
  have hlow : (iv:ℝ)/Sr - 4/Sr ≤ y := by
    have e : a = (iv:ℝ)/Sr - 4/Sr := by dsimp only [a]; field_simp
    rw [← e]; exact hale
  have hhigh : y ≤ (iv:ℝ)/Sr + 4/Sr := by
    have e : b = (iv:ℝ)/Sr + 4/Sr := by dsimp only [b]; field_simp
    rw [← e]; exact hbge
  change |y - (iv:ℝ)/Sr| ≤ 4/Sr <;> rw [abs_le]
  constructor <;> linarith
set_option maxHeartbeats 2000000 in
private lemma short4_boundary_decomp_x7v2q {Y t : ℝ} (hY : 0 < Y) : let s : ℂ := (1/2 : ℂ) + (t:ℂ)*I
    (Y:ℂ)^(1-s)/(13*(s-1)) + (Y:ℂ)^(-s)/2 + 13*s*(Y:ℂ)^(-s-1)/12 = (Y:ℂ)^(-s) * ((((-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y)) : ℝ) : ℂ) + ((((-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y)) : ℝ) : ℂ) * I)) := by
  intro s; let den : ℝ := 1/4 + t^2
  have hden : 0 < den := by dsimp only [den]; positivity
  have hdenC : (den:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hden)
  have hYne : (Y:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hY)
  have hs1 : s - 1 = ((-1/2 : ℂ) + (t:ℂ)*I) := by dsimp only [s]; ring
  have hprod : ((-1/2 : ℂ) + (t:ℂ)*I) * (((-1/2 : ℂ) - (t:ℂ)*I)/(den:ℂ)) = 1 := by
    rw [← mul_div_assoc]
    have hmul : ((-1/2 : ℂ) + (t:ℂ)*I) * ((-1/2 : ℂ) - (t:ℂ)*I) = (den:ℂ) := by
      dsimp only [den] <;> push_cast
      ring_nf <;> simp [Complex.I_sq]
    rw [hmul, div_self hdenC]
  have hinv : (s - 1)⁻¹ = ((-1/2 : ℂ) - (t:ℂ)*I) / (den:ℂ) := by
    rw [hs1] <;> exact (eq_inv_of_mul_eq_one_right hprod).symm
  have h1 : (Y:ℂ)^(1-s) = (Y:ℂ)^(-s) * (Y:ℂ) := by
    have h := Complex.cpow_add (x := (Y:ℂ)) (-s) 1 hYne <;> rw [show -s + 1 = 1 - s by ring, Complex.cpow_one] at h
    exact h
  have h2 : (Y:ℂ)^(-s-1) = (Y:ℂ)^(-s) * (Y:ℂ)⁻¹ := by
    have h := Complex.cpow_add (x := (Y:ℂ)) (-s) (-1) hYne <;> rw [show -s + (-1) = -s - 1 by ring, Complex.cpow_neg_one] at h
    exact h
  have hbracket : (Y:ℂ)/(13*(s-1)) + (1/2:ℂ) + 13*s/(12*(Y:ℂ)) = (((-Y/(26*den) + 1/2 + 13/(24*Y)) : ℝ) : ℂ) + ((((-Y*t/(13*den) + 13*t/(12*Y)) : ℝ) : ℂ) * I) := by
    have hsval : s = (1/2 : ℂ) + (t:ℂ)*I := rfl
    have hane : ((-1/2 : ℂ) + (t:ℂ)*I) ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hprod; exact zero_ne_one hprod
    have hsne : (13 * ((1/2:ℂ) + (t:ℂ)*I - 1)) ≠ 0 := by
      intro h
      have h2m : 13 * ((1/2:ℂ) + (t:ℂ)*I - 1) = 13 * ((-1/2:ℂ) + (t:ℂ)*I) := by ring
      rw [h2m] at h <;> exact hane ((mul_eq_zero.mp h).resolve_left (by norm_num))
    have hs1' : (1/2 : ℂ) + (t:ℂ)*I - 1 = (-1/2 : ℂ) + (t:ℂ)*I := by ring
    have hne2 : (-1 : ℂ) + (t:ℂ)*I*2 ≠ 0 := by
      intro h
      have e2 : ((-1 : ℂ) + (t:ℂ)*I*2) = 2 * ((-1/2 : ℂ) + (t:ℂ)*I) := by ring
      rw [e2] at h <;> exact hane ((mul_eq_zero.mp h).resolve_left (by norm_num))
    rw [hsval, hs1'] <;> dsimp only [den]
    push_cast
    have hden4 : (1 : ℂ) + (t:ℂ)^2 * 4 ≠ 0 := by
      have h : (0:ℝ) < 1 + t^2 * 4 := by positivity
      exact_mod_cast (ne_of_gt h)
    have hinvA : ((-1/2 : ℂ) + (t:ℂ)*I)⁻¹ = ((-1/2 : ℂ) - (t:ℂ)*I)/(den:ℂ) := (eq_inv_of_mul_eq_one_right hprod).symm
    have hinv2 : ((-1 : ℂ) + (t:ℂ)*I*2)⁻¹ = (((-1/2 : ℂ) - (t:ℂ)*I)/(den:ℂ)) * (1/2) := by
      have e2 : (-1 : ℂ) + (t:ℂ)*I*2 = 2 * ((-1/2 : ℂ) + (t:ℂ)*I) := by ring
      rw [e2, mul_inv, hinvA]; ring
    field_simp [hane, hdenC, hden4, hYne, hne2] <;> ring_nf
    rw [hinv2] <;> dsimp only [den]
    have hden' : (((1/4 + t^2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (ne_of_gt (by positivity : (0:ℝ) < 1/4 + t^2))
    push_cast at hden' ⊢ <;> field_simp [hden'] <;> ring_nf
  calc
    (Y:ℂ)^(1-s)/(13*(s-1)) + (Y:ℂ)^(-s)/2 + 13*s*(Y:ℂ)^(-s-1)/12
        = (Y:ℂ) * (Y:ℂ)^(-s) / (13*(s-1)) + (Y:ℂ)^(-s)/2 + 13*s*((Y:ℂ)^(-s)*(Y:ℂ)⁻¹)/12 := by rw [h1, h2]; ring
    _ = (Y:ℂ)^(-s) * ((Y:ℂ)/(13*(s-1)) + (1/2:ℂ) + 13*s/(12*(Y:ℂ))) := by
          field_simp [hYne]
    _ = (Y:ℂ)^(-s) * ((((-Y/(26*den) + 1/2 + 13/(24*Y)) : ℝ) : ℂ) + ((((-Y*t/(13*den) + 13*t/(12*Y)) : ℝ) : ℂ) * I)) := by
          rw [hbracket]
private lemma int_div_round_den_x7v2q (A D : ℤ) (hD : 0 < D) : |((A / D : ℤ) : ℝ) - (A : ℝ) / (D : ℝ)| ≤ 1 := by
  have hdec : A = D * (A / D) + A % D := (Int.mul_ediv_add_emod A D).symm <;> have hrem0 : 0 ≤ A % D := Int.emod_nonneg A (ne_of_gt hD)
  have hrem1 : A % D < D := Int.emod_lt_of_pos A hD
  have hrem_abs : |((A % D : ℤ) : ℝ)| ≤ (D : ℝ) := by
    rw [abs_of_nonneg (by exact_mod_cast hrem0)] <;> exact le_of_lt (by exact_mod_cast hrem1)
  have hDpos : (0:ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hcast : (A : ℝ) = (D : ℝ) * ((A / D : ℤ) : ℝ) + ((A % D : ℤ) : ℝ) := by
    conv_lhs => rw [hdec]
    push_cast; ring
  have heq : ((A / D : ℤ) : ℝ) - (A : ℝ) / (D : ℝ) = -((A % D : ℤ) : ℝ) / (D : ℝ) := by
    field_simp <;> rw [hcast]; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hDpos] <;> exact (div_le_one hDpos).mpr hrem_abs
private lemma cpow_neg_line_x7v2q {x : ℝ} (hx : 0 < x) (t : ℝ) : (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) = ((x ^ (-(1 / 2 : ℝ)) : ℝ)) * ((Real.cos (t * Real.log x) : ℝ) - (Real.sin (t * Real.log x) : ℝ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  have e : (Real.log x : ℂ) * -(1 / 2 + (t : ℂ) * I) = ((Real.log x * -(1 / 2) : ℝ) : ℂ) + ((-(t * Real.log x) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp]
  push_cast <;> ring
private lemma short4_scaled_em2_x7v2q (a : ZMod 13) (ha : a.val ≠ 0)
    (N : ℕ) (α : ℝ) (hαdef : α = (a.val : ℝ) / 13) {s : ℂ}
    (hpos : 0 < s.re) (hs1 : s ≠ 1) :
    (13 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s = (∑ m ∈ Finset.range N, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) + ((((13 * N + a.val : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) + (((13 * N + a.val : ℕ) : ℂ)) ^ (-s) / 2 + 13 * s * ((((13 * N + a.val : ℕ) : ℂ)) ^ (-s - 1)) / 12) - (13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α), (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) := by
  have hapos : 0 < a.val := Nat.pos_of_ne_zero ha
  have hα0 : 0 < α := by rw [hαdef]; positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef]
    have hlt : (a.val : ℝ) < 13 := by exact_mod_cast ZMod.val_lt a
    linarith
  have hpt : ((α : ℝ) : UnitAddCircle) = ZMod.toAddCircle a := by
    rw [hαdef] <;> simpa [div_eq_mul_inv] using (ZMod.toAddCircle_apply a).symm
  have hYcast : ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) = (((13 * N + a.val : ℕ) : ℂ)) := by
    rw [hαdef]; push_cast; field_simp
  have hsumval : (∑ m ∈ Finset.range N, ((((13 : ℝ) * ((m : ℝ) + α) : ℝ)) : ℂ) ^ (-s)) = ∑ m ∈ Finset.range N, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s) := by
    apply Finset.sum_congr rfl <;> intro m hm
    congr 1 <;> rw [hαdef]; push_cast; field_simp
  have hE := LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.LEAF_hurwitzZeta_EM2_eq_of hα0 hα1 hpos hs1 N <;> have h2s := scaled_A_gen_x7v2q N hα0.le (s := s) hs1
  have h3s := scaled_B_gen_x7v2q N hα0.le (s := s) <;> have h4s := scaled_C_gen_x7v2q N hα0.le (s := s)
  have hS := scaled_sum_gen_x7v2q N (α := α) hα0.le (s := s) <;> rw [← hpt, hE, mul_sub, mul_add, mul_add, mul_add, hS, h2s, h3s, h4s, hYcast, hsumval]; try ring
set_option maxHeartbeats 2000000 in
private lemma block_short4_error_x7v2q (a : ZMod 13) (ha : a.val ≠ 0)
    (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hsre : s.re = 1 / 2)
    (ht0 : 0 ≤ s.im) (ht1 : s.im ≤ 1) (α : ℝ) (hαdef : α = (a.val : ℝ) / 13)
    {q : ℝ} (hq0 : 0 ≤ q)
    (hqbound : (N + 1 / 13 : ℝ) ^ (-(5 / 2) : ℝ) ≤ q) :
    ‖(fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s - ((∑ m ∈ Finset.range N, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) + ((((13 * N + a.val : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) + (((13 * N + a.val : ℕ) : ℂ)) ^ (-s) / 2 + 13 * s * ((((13 * N + a.val : ℕ) : ℂ)) ^ (-s - 1)) / 12))‖ ≤ (487 / 5000 : ℝ) * (q + 1 / 10 ^ 5) + 13 / 500000 := by
  have hapos : 0 < a.val := Nat.pos_of_ne_zero ha
  have hα0 : 0 < α := by rw [hαdef]; positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef]
    have hlt : (a.val : ℝ) < 13 := by exact_mod_cast ZMod.val_lt a
    linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hsre; norm_num at hsre
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; rw [hsre] at this; norm_num at this
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  let J : ℝ → ℂ := fun c => ∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
  let B100 : ℂ := (∑ m ∈ Finset.range 100, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) + ((((13 * 100 + a.val : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) + (((13 * 100 + a.val : ℕ) : ℂ)) ^ (-s) / 2)
  let Short4 : ℂ := (∑ m ∈ Finset.range N, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) + ((((13 * N + a.val : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) + (((13 * N + a.val : ℕ) : ℂ)) ^ (-s) / 2 + 13 * s * ((((13 * N + a.val : ℕ) : ℂ)) ^ (-s - 1)) / 12)
  let C100 : ℂ := 13 * s * ((((13 * 100 + a.val : ℕ) : ℂ)) ^ (-s - 1)) / 12; let R100 : ℂ := (13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * J (((100:ℕ):ℝ) + α))
  let RN : ℂ := (13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * J (N + α))
  have h100 : (13 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s = B100 + C100 - R100 := by
    have h := short4_scaled_em2_x7v2q a ha 100 α hαdef hpos (by simpa using hs1) <;> simpa only [B100, C100, R100, J, add_assoc, sub_eq_add_neg, neg_add] using h
  have hN' : (13 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s = Short4 - RN := by
    have h := short4_scaled_em2_x7v2q a ha N α hαdef hpos (by simpa using hs1) <;> simpa only [Short4, RN, J] using h
  have hbl : (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s = B100 := by
    simpa only [B100, add_assoc] using block_eq_x7v2q a.val s
  have hsub : B100 + C100 - R100 = Short4 - RN := h100.symm.trans hN'
  have hShort : Short4 = B100 + C100 - R100 + RN := by linear_combination -hsub
  have hdiff : (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s - Short4 = -C100 + (R100 - RN) := by
    rw [hbl, hShort]; ring
  -- norm bounds on s
  have hs_eq : s = ⟨1/2, s.im⟩ := by apply Complex.ext <;> simp [hsre]
  have hsq1 : ‖s + 1‖ ^ 2 = (3 / 2) ^ 2 + s.im ^ 2 := by
    have hsp : s + 1 = ⟨3 / 2, s.im⟩ := by apply Complex.ext <;> simp [hsre] <;> norm_num
    rw [hsp, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq2 : ‖s + 2‖ ^ 2 = (5 / 2) ^ 2 + s.im ^ 2 := by
    have hsp : s + 2 = ⟨5 / 2, s.im⟩ := by apply Complex.ext <;> simp [hsre] <;> norm_num
    rw [hsp, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsqq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + s.im ^ 2 := by
    rw [hs_eq, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hAge : (1 / 2 : ℝ) ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg s.im, hsqq]
  have hAle : ‖s‖ ≤ 1.119 := by nlinarith [norm_nonneg s, sq_nonneg s.im, hsqq, ht0, ht1]
  have hA2le : ‖s + 1‖ ≤ 1.803 := by nlinarith [norm_nonneg (s + 1), sq_nonneg s.im, hsq1, ht0, ht1]
  have hA3le : ‖s + 2‖ ≤ 2.7 := by nlinarith [norm_nonneg (s + 2), sq_nonneg s.im, hsq2, ht0, ht1]
  have h13n : ‖(13 : ℂ) ^ (-s)‖ = 13 ^ (-(1 / 2) : ℝ) := by
    have hc : ((13 : ℝ) : ℂ) = (13 : ℂ) := by norm_num
    rw [← hc, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 13), show ((-s : ℂ)).re = -(1 / 2) from by rw [Complex.neg_re, hsre]]
  have h13half_sq : ((13 : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / 13 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 13)] <;> norm_num
  have h13le : (13 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 0.2774 := by
    have hnn : 0 ≤ (13 : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by norm_num) _ <;> rw [← sq_le_sq₀ hnn (by norm_num)]
    rw [h13half_sq]; norm_num
  have hss : ‖s * (s + 1) / 2‖ = ‖s‖ * ‖s + 1‖ / 2 := by rw [norm_div, norm_mul]; norm_num
  have hcoef : 13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖)) ≤ 487 / 5000 := by
    have hA2nn : (0:ℝ) ≤ ‖s + 1‖ := norm_nonneg _ <;> have hAnn : (0:ℝ) ≤ ‖s‖ := norm_nonneg _
    have hssle : ‖s‖ * ‖s + 1‖ / 2 ≤ 1.119 * 1.803 / 2 := by
      have h := mul_le_mul hAle hA2le hA2nn (by norm_num : (0:ℝ) ≤ 1.119) <;> linarith
    have hBle : (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) ≤ (1 / 6) * (1 + (2 / 5) * 2.7) := by
      nlinarith [hA3le]
    have h13nn : (0:ℝ) ≤ 13 ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hssnn : (0:ℝ) ≤ ‖s‖ * ‖s + 1‖ / 2 := by positivity
    have hBnn : (0:ℝ) ≤ (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) := by positivity
    have h1 := mul_le_mul h13le hssle hssnn (by norm_num : (0:ℝ) ≤ 0.2774) <;> have h2 := mul_le_mul h1 hBle hBnn (by norm_num : (0:ℝ) ≤ 0.2774 * (1.119 * 1.803 / 2))
    norm_num at h2 ⊢ <;> linarith
  have hJgen : ∀ c : ℝ, 0 < c → ‖J c‖ ≤ (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) * c ^ (-(5 / 2) : ℝ) := by
    intro c hc <;> have hJ := shift_int_le_x7v2q (α := α) (c := c) hc (s := s) hsre
    calc ‖J c‖ ≤ (1 / 6) * (2 / 5) * ‖s + 2‖ * c ^ (-(5 / 2) : ℝ) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := hJ
      _ = (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) * c ^ (-(5 / 2) : ℝ) := by ring
  have hRgen : ∀ c : ℝ, 0 < c → ‖(13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * J c)‖ ≤ (487 / 5000 : ℝ) * c ^ (-(5 / 2) : ℝ) := by
    intro c hc <;> have hJ := hJgen c hc
    have hcnn : (0:ℝ) ≤ c ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hc.le _ <;> have hAnn : (0:ℝ) ≤ ‖s‖ := norm_nonneg s
    have hA2nn : (0:ℝ) ≤ ‖s + 1‖ := norm_nonneg (s + 1)
    have hcoefnn : (0:ℝ) ≤ 13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖)) := by positivity
    calc ‖(13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * J c)‖
        = ‖(13 : ℂ) ^ (-s)‖ * ‖s * (s + 1) / 2‖ * ‖J c‖ := by simp only [norm_mul]; ring
      _ = (13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2)) * ‖J c‖ := by rw [h13n, hss]
      _ ≤ (13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2)) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖) * c ^ (-(5 / 2) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = (13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖))) * c ^ (-(5 / 2) : ℝ) := by ring
      _ ≤ (487 / 5000) * c ^ (-(5 / 2) : ℝ) := by
          exact mul_le_mul_of_nonneg_right hcoef hcnn
  have hc100pos : 0 < 100 + α := by linarith [hα0]
  have hcNpos : 0 < (N : ℝ) + α := by positivity
  have hc100pow : (100 + α) ^ (-(5 / 2) : ℝ) ≤ 1 / 10 ^ 5 := by
    exact rpow_neg_five_halves_le_x7v2q hc100pos (by norm_num) (by
      have h100le : (100 : ℝ) ≤ 100 + α := by linarith [hα0]
      have hpow : (100 : ℝ)^5 ≤ (100 + α)^5 := pow_le_pow_left₀ (by norm_num) h100le 5
      calc (1:ℝ) = (1 / 10 ^ 5 : ℝ)^2 * (100:ℝ)^5 := by norm_num
        _ ≤ (1 / 10 ^ 5 : ℝ)^2 * (100 + α)^5 := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity))
  have hcNpow : ((N : ℝ) + α) ^ (-(5 / 2) : ℝ) ≤ q := by
    have hαge : (1 / 13 : ℝ) ≤ α := by
      rw [hαdef]
      have h1a : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hapos
      linarith
    have hle : (N + 1 / 13 : ℝ) ≤ (N : ℝ) + α := by linarith
    have hxpos : (0:ℝ) < N + 1 / 13 := by positivity
    have hmono : ((N : ℝ) + α) ^ (-(5 / 2) : ℝ) ≤ (N + 1 / 13 : ℝ) ^ (-(5 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hxpos hle (by norm_num)
    exact hmono.trans hqbound
  have hR100b : ‖R100‖ ≤ (487 / 5000 : ℝ) * (1 / 10 ^ 5) := by
    calc ‖R100‖ ≤ (487 / 5000 : ℝ) * (100 + α) ^ (-(5 / 2) : ℝ) := hRgen (100 + α) hc100pos
      _ ≤ (487 / 5000 : ℝ) * (1 / 10 ^ 5) := by
          exact mul_le_mul_of_nonneg_left hc100pow (by norm_num)
  have hRNb : ‖RN‖ ≤ (487 / 5000 : ℝ) * q := by
    calc ‖RN‖ ≤ (487 / 5000 : ℝ) * ((N : ℝ) + α) ^ (-(5 / 2) : ℝ) := hRgen ((N : ℝ) + α) hcNpos
      _ ≤ (487 / 5000 : ℝ) * q := by
          exact mul_le_mul_of_nonneg_left hcNpow (by norm_num)
  have hC100b : ‖C100‖ ≤ 13 / 500000 := by
    let X : ℝ := ((1300 + a.val : ℕ) : ℝ)
    have hXpos : 0 < X := by dsimp only [X]; positivity
    have hXge : (1300 : ℝ) ≤ X := by
      dsimp only [X]; push_cast <;> have h0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg a.val
      linarith
    have hXn : ‖(((1300 + a.val : ℕ) : ℂ)) ^ (-s - 1)‖ = X ^ (-(3 / 2) : ℝ) := by
      have hcX : ((X : ℝ) : ℂ) = (((1300 + a.val : ℕ) : ℂ)) := by dsimp only [X]; push_cast; ring
      rw [← hcX, Complex.norm_cpow_eq_rpow_re_of_pos hXpos] <;> congr 1
      have e : (-s - 1 : ℂ) = -(s + 1) := by ring
      rw [e, Complex.neg_re, Complex.add_re, hsre]; norm_num
    have hCeq : ‖C100‖ = 13 * ‖s‖ * X ^ (-(3 / 2) : ℝ) / 12 := by
      dsimp only [C100] <;> rw [norm_div, norm_mul, norm_mul, hXn]
      have h13 : ‖(13 : ℂ)‖ = 13 := by norm_num
      have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
      rw [h13, h12]
    have hsT : X ^ (-(3 / 2) : ℝ) = 1 / (X * Real.sqrt X) := by
      have h1 : X ^ (3 / 2 : ℝ) = X * Real.sqrt X := by
        rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hXpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [Real.rpow_neg (le_of_lt hXpos) (3 / 2), h1, inv_eq_one_div]
    have hsqrtX : (36 : ℝ) ≤ Real.sqrt X := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hXprod : (1300 : ℝ) * 36 ≤ X * Real.sqrt X := by
      have h36nn : (0:ℝ) ≤ 36 := by norm_num
      exact mul_le_mul hXge hsqrtX h36nn (by positivity)
    have hXinv : 1 / (X * Real.sqrt X) ≤ 1 / 46800 := by
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 46800) <;> linarith
    rw [hCeq, hsT] <;> have hAle' := hAle
    have hpos' : (0:ℝ) ≤ 1 / (X * Real.sqrt X) := by positivity
    calc 13 * ‖s‖ * (1 / (X * Real.sqrt X)) / 12
        ≤ 13 * 1.119 * (1 / 46800) / 12 := by
          have h1 := mul_le_mul hAle' hXinv hpos' (by norm_num : (0:ℝ) ≤ 1.119) <;> have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 13)
          nlinarith
      _ ≤ 13 / 500000 := by norm_num
  calc ‖(fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s - Short4‖
      = ‖-C100 + (R100 - RN)‖ := by rw [hdiff]
    _ ≤ ‖C100‖ + ‖R100 - RN‖ := by simpa using norm_add_le (-C100) (R100 - RN)
    _ ≤ ‖C100‖ + (‖R100‖ + ‖RN‖) := by linarith [norm_sub_le R100 RN]
    _ ≤ 13 / 500000 + ((487 / 5000 : ℝ) * (1 / 10 ^ 5) + (487 / 5000 : ℝ) * q) := by
        linarith [hC100b, hR100b, hRNb]
    _ = (487 / 5000 : ℝ) * (q + 1 / 10 ^ 5) + 13 / 500000 := by ring
lemma thirteen_units_powers_x7v2q (a : ZMod 13) (ha : a ≠ 0) :
    ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 13, a ≠ 0 → ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by decide
  exact h a ha

lemma thirteen_character_root_x7v2q (χ : DirichletCharacter ℂ 13) :
    χ 2 ^ 12 = 1 := by
  have h := map_pow χ (2 : ZMod 13) 12
  rw [show (2 : ZMod 13) ^ 12 = 1 by decide, map_one] at h
  exact h.symm

lemma thirteen_primitive_ne_one_x7v2q (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 13 := hχ
  omega

lemma thirteen_primitive_generator_ne_one_x7v2q (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ 2 ≠ 1 := by
  have : Nontrivial (ZMod 13) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply thirteen_primitive_ne_one_x7v2q χ hχ
  ext a
  obtain ⟨j, hj⟩ := thirteen_units_powers_x7v2q (a : ZMod 13) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h, MulChar.one_apply (show IsUnit (2 : ZMod 13) from
      ⟨⟨2, 7, by decide, by decide⟩, rfl⟩)]

lemma thirteen_primitive_generator_exp_x7v2q (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ∃ j : Fin 12, 0 < (j : ℕ) ∧ χ 2 = Complex.exp (2 * Real.pi * Complex.I / 12) ^ (j : ℕ) := by
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 12 (by decide)).eq_pow_of_pow_eq_one
    (thirteen_character_root_x7v2q χ)
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact thirteen_primitive_generator_ne_one_x7v2q χ hχ he.symm
  exact ⟨⟨j, hj⟩, Nat.pos_of_ne_zero hj0, he.symm⟩

lemma thirteen_generator_radical_x7v2q :
    Complex.exp (2 * Real.pi * Complex.I / 12) =
      (Real.sqrt 3 : ℂ) / 2 + Complex.I / 2 := by
  have he : (2 * Real.pi * Complex.I / 12 : ℂ) =
      ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

lemma thirteenApprox_reindex_x7v2q (χ : DirichletCharacter ℂ 13) (s : ℂ) :
    (fun (χ : DirichletCharacter ℂ 13) (s : ℂ) => ∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s) χ s =
      ∑ j : Fin 12, χ 2 ^ (j : ℕ) * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) ((2 : ZMod 13) ^ (j : ℕ)).val s := by
  classical
  dsimp only
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod 13))]
  rw [χ.map_zero' (by decide), zero_mul, add_zero]
  symm
  refine Finset.sum_bij (fun j _ => (2 : ZMod 13) ^ (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j _
    have hn : ∀ j : Fin 12, (2 : ZMod 13) ^ (j : ℕ) ≠ 0 := by decide
    exact Finset.mem_erase.mpr ⟨hn j, Finset.mem_univ _⟩
  · intro i _ j _ hij
    have hinj : ∀ i j : Fin 12, (2 : ZMod 13) ^ (i : ℕ) = (2 : ZMod 13) ^ (j : ℕ) → i = j := by decide
    exact hinj i j hij
  · intro a ha
    obtain ⟨j, hj⟩ := thirteen_units_powers_x7v2q a (Finset.mem_erase.mp ha).1
    exact ⟨j, Finset.mem_univ _, hj.symm⟩
  · intro j _
    rw [map_pow]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 18000 in
/-- LEAF Finite evaluation step. The explicitly corrected finite sum has norm
at least three two-hundred-fiftieths at all ninety-two grid points for every
primitive character modulo thirteen. This involves only finite sums,
character values, and complex powers with positive bases after discarding
the zero residue. -/
theorem thirteen_finite_lower_x7v2q (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : k < 92) :
    3 / 250 ≤ ‖(fun (χ : DirichletCharacter ℂ 13) (s : ℂ) => ∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s) χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  classical
  obtain ⟨e, hepos, hgen⟩ := thirteen_primitive_generator_exp_x7v2q χ hχ <;> rw [thirteenApprox_reindex_x7v2q, hgen, thirteen_generator_radical_x7v2q]
  simp_rw [← pow_mul]; let SZ : ℤ := 1099511627776
  let Sr : ℝ := 1099511627776
  let tab : Fin 403 → ℕ × ℕ × ℕ × ℤ × ℤ × ℤ × ℤ := fun i => (if i.val < 201 then (if i.val < 100 then (if i.val < 50 then (if i.val < 25 then (if i.val < 12 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then (0,0,0,0,0,0,0) else (if i.val < 2 then (0,0,0,0,1099511627776,0,1099511627776) else (1,0,0,3620086078,1099505668307,3620079538,777472127994))) else (if i.val < 4 then (0,1,0,5737700683,1099496656977,5737674642,634803334274) else (if i.val < 5 then (2,0,0,7240172155,1099487789964,7240119832,549755813888) else (0,0,1,8405579570,1099479498319,8405497695,491716548352)))) else (if i.val < 9 then (if i.val < 7 then (1,1,0,9357786760,1099471806622,9357673789,448873742385) else (if i.val < 8 then (3,0,0,10162866469,1099464660051,10162721760,415576332960) else (3,0,0,10860258233,1099457992941,10860081642,388736063997))) else (if i.val < 10 then (0,2,0,11475401365,1099451744989,11475193036,366503875925) else (if i.val < 11 then (1,0,1,12025665648,1099445864400,12025425890,347696105761) else (2,1,0,12523440239,1099440307539,12523169459,331515229270))))) else (if i.val < 18 then (if i.val < 15 then (if i.val < 13 then (2,1,0,12977872838,1099435037759,12977571498,317401667137) else (if i.val < 14 then (0,0,0,0,0,0,0) else (0,1,1,13782952546,1099425240653,13782591575,293856843137))) else (if i.val < 16 then (0,1,1,14143280252,1099420664837,14142890224,283892681556) else (if i.val < 17 then (4,0,0,14480344311,1099416277561,14479925728,274877906944) else (1,2,0,14796967325,1099412062236,14796520679,266670739877)))) else (if i.val < 21 then (if i.val < 19 then (1,2,0,15095487443,1099408004424,15095013216,259157375998) else (if i.val < 20 then (2,0,1,15377863251,1099404091477,15377361910,252245266985) else (2,0,1,15645751725,1099400312256,15645223725,245858274176))) else (if i.val < 23 then (if i.val < 22 then (2,0,1,15900567151,1099396656900,15900012931,239933107703) else (3,1,0,16143526317,1099393116633,16142946301,234416666683)) else (if i.val < 24 then (3,1,0,16375683659,1099389683609,16375078259,229264022815) else (3,1,0,16597958916,1099386350789,16597328528,224436871192)))))) else (if i.val < 37 then (if i.val < 31 then (if i.val < 28 then (if i.val < 26 then (0,0,2,16811159140,1099383111825,16810504146,219902325555) else (if i.val < 27 then (0,0,0,0,0,0,0) else (0,3,0,17213102048,1099376893034,17212398941,211601111425))) else (if i.val < 29 then (0,3,0,17403038624,1099373903252,17402311985,207788166480) else (if i.val < 30 then (1,1,1,17586309366,1099370987297,17585559528,204174183549) else (1,1,1,17763366330,1099368141199,17762593615,200742440257)))) else (if i.val < 34 then (if i.val < 32 then (5,0,0,17934617090,1099365361311,17933821811,197478117989) else (if i.val < 33 then (5,0,0,18100430389,1099362644276,18099612847,194368031998) else (5,0,0,18261140922,1099359986996,18260301410,191400406859))) else (if i.val < 35 then (2,2,0,18417053403,1099357386603,18416192204,188564688511) else (if i.val < 36 then (2,2,0,18568446038,1099354840442,18567563426,185851386068) else (2,2,0,18715573521,1099352346043,18714669763,183251937963))))) else (if i.val < 43 then (if i.val < 40 then (if i.val < 38 then (2,2,0,18858669602,1099349901110,18857744955,180758598137) else (if i.val < 39 then (3,0,1,18997949328,1099347503500,18997004043,178364338808) else (0,0,0,0,0,0,0))) else (if i.val < 41 then (3,0,1,19265837803,1099342842381,19264851964,173848052881) else (if i.val < 42 then (3,0,1,19394799423,1099340575246,19393793654,171714867150) else (3,0,1,19520653229,1099338348165,19519627753,169658327488)))) else (if i.val < 46 then (if i.val < 44 then (0,2,1,19643545493,1099336159593,19642500528,167673951300) else (if i.val < 45 then (0,2,1,19763612395,1099334008073,19762548151,165757614635) else (0,2,1,19880980935,1099331892235,19879897618,163905516117))) else (if i.val < 48 then (if i.val < 47 then (0,2,1,19995769737,1099329810787,19994667547,162114145214) else (4,1,0,20108089769,1099327762506,20106968901,160380254237)) else (if i.val < 49 then (4,1,0,20218044994,1099325746238,20216905639,158700833568) else (1,0,2,20325732937,1099323760889,20324575279,157073089682))))))) else (if i.val < 75 then (if i.val < 62 then (if i.val < 56 then (if i.val < 53 then (if i.val < 51 then (1,0,2,20431245217,1099321805423,20430069437,155494425599) else (if i.val < 52 then (1,0,2,20534668007,1099319878856,20533474281,153962423453) else (0,0,0,0,0,0,0))) else (if i.val < 54 then (1,3,0,20735565092,1099316108736,20734335987,151029537259) else (if i.val < 55 then (1,3,0,20833188125,1099314263450,20831941578,149624580795) else (1,3,0,20929019809,1099312443596,20927755981,148258117645)))) else (if i.val < 59 then (if i.val < 57 then (1,3,0,21023124702,1099310648407,21021843750,146928421568) else (if i.val < 58 then (2,1,1,21115563933,1099308877152,21114266009,145633872796) else (2,1,1,21206395444,1099307129135,21205080699,144372949731))) else (if i.val < 60 then (2,1,1,21295674203,1099305403689,21294342783,143144221431) else (if i.val < 61 then (2,1,1,21383452408,1099303700177,21382104456,141946340778) else (2,1,1,21469779666,1099302017991,21468415323,140778038270))))) else (if i.val < 68 then (if i.val < 65 then (if i.val < 63 then (6,0,0,21554703167,1099300356545,21553322570,139638116366) else (if i.val < 64 then (6,0,0,21638267834,1099298715283,21636871118,138525444320) else (6,0,0,21720516466,1099297093668,21719103762,137438953472))) else (if i.val < 66 then (0,0,0,0,0,0,0) else (if i.val < 67 then (6,0,0,21881227000,1099293907344,21879782706,135340525612) else (6,0,0,21959765025,1099292341668,21958305124,134326724629)))) else (if i.val < 71 then (if i.val < 69 then (3,2,0,22037139480,1099290793704,22035664093,133335369939) else (if i.val < 70 then (3,2,0,22113384341,1099289263013,22111893587,132365645288) else (3,2,0,22188532116,1099287749175,22187026113,131416775381))) else (if i.val < 73 then (if i.val < 72 then (3,2,0,22262613929,1099286251784,22261092791,130488023282) else (3,2,0,22335659598,1099284770451,22334123438,129578687999)) else (if i.val < 74 then (3,2,0,22407697709,1099283304798,22406146638,128688102270) else (0,1,2,22478755679,1099281854464,22477189805,127815630500)))))) else (if i.val < 87 then (if i.val < 81 then (if i.val < 78 then (if i.val < 76 then (0,1,2,22548859822,1099280419098,22547279252,126960666855) else (if i.val < 77 then (0,1,2,22618035406,1099278998365,22616440245,126122633493) else (0,1,2,22686306708,1099277591937,22684697059,125300978925))) else (if i.val < 79 then (0,0,0,0,0,0,0) else (if i.val < 80 then (4,0,1,22820228924,1099274820751,22818590600,123704722934) else (4,0,1,22885923881,1099273455396,22884271367,122929137088)))) else (if i.val < 84 then (if i.val < 82 then (0,4,0,22950802730,1099272103151,22949136123,122167958642) else (if i.val < 83 then (0,4,0,23014885500,1099270763741,23013204894,121420746992) else (0,4,0,23078191490,1099269436900,23076496977,120687080173))) else (if i.val < 85 then (0,4,0,23140739307,1099268122371,23139030979,119966553852) else (if i.val < 86 then (0,4,0,23202546895,1099266819904,23200824842,119258780395) else (1,2,1,23263631570,1099265529258,23261895881,118563387993))))) else (if i.val < 93 then (if i.val < 90 then (if i.val < 88 then (1,2,1,23324010049,1099264250199,23322260811,117880019834) else (if i.val < 89 then (1,2,1,23383698473,1099262982500,23381935771,117208333342) else (1,2,1,23442712437,1099261725940,23440936356,116547999448))) else (if i.val < 91 then (1,2,1,23501067013,1099260480307,23499277636,115898701920) else (if i.val < 92 then (0,0,0,0,0,0,0) else (1,2,1,23615855814,1099258020997,23614040089,114632011407)))) else (if i.val < 96 then (if i.val < 94 then (5,1,0,23672317772,1099256806923,23670488992,114014044580) else (if i.val < 95 then (5,1,0,23728175847,1099255602981,23726334091,113405965340) else (5,1,0,23783442820,1099254408988,23781588165,112807512796))) else (if i.val < 98 then (if i.val < 97 then (5,1,0,23838131071,1099253224763,23836263593,112218435596) else (5,1,0,23892252594,1099252050134,23890372368,111638491478)) else (if i.val < 99 then (2,0,2,23945819015,1099250884929,23943926114,111067446856) else (2,0,2,23998841605,1099249728984,23996936102,110505076423)))))))) else (if i.val < 150 then (if i.val < 125 then (if i.val < 112 then (if i.val < 106 then (if i.val < 103 then (if i.val < 101 then (2,0,2,24051331295,1099248582140,24049413262,109951162778) else (if i.val < 102 then (2,0,2,24103298691,1099247444239,24101368199,109405496071) else (2,0,2,24154754085,1099246315129,24152811203,108867873672))) else (if i.val < 104 then (2,0,2,24205707467,1099245194664,24203752264,108338099853) else (if i.val < 105 then (0,0,0,0,0,0,0) else (2,3,0,24306146721,1099242979089,24304167078,107301347775)))) else (if i.val < 109 then (if i.val < 107 then (2,3,0,24355651170,1099241883704,24353659407,106794009956) else (if i.val < 108 then (2,3,0,24404690781,1099240796406,24402686963,106293801070) else (2,3,0,24453274203,1099239717067,24451258394,105800555712))) else (if i.val < 110 then (2,3,0,24501409846,1099238645559,24499382109,105314113799) else (if i.val < 111 then (2,3,0,24549105887,1099237581759,24547066286,104834320352) else (2,3,0,24596370284,1099236525546,24594318880,104361025293))))) else (if i.val < 118 then (if i.val < 115 then (if i.val < 113 then (2,3,0,24643210780,1099235476801,24641147634,103894083240) else (if i.val < 114 then (2,3,0,24689634909,1099234435410,24687560081,103433353328) else (3,1,1,24735650011,1099233401261,24733563560,102978699024))) else (if i.val < 116 then (3,1,1,24781263229,1099232374244,24779165215,102529987962) else (if i.val < 117 then (3,1,1,24826481522,1099231354251,24824372002,102087091775) else (0,0,0,0,0,0,0)))) else (if i.val < 121 then (if i.val < 119 then (3,1,1,24915760281,1099229334924,24913627922,101218249661) else (if i.val < 120 then (3,1,1,24959833793,1099228335388,24957690098,100792065665) else (3,1,1,25003538486,1099227342472,25001383511,100371220129))) else (if i.val < 123 then (if i.val < 122 then (3,1,1,25046880479,1099226356080,25044714278,99955602525) else (3,1,1,25089865744,1099225376120,25087688371,99545105503)) else (if i.val < 124 then (0,0,3,25132500105,1099224402501,25130311614,99139624773) else (0,0,3,25174789245,1099223435132,25172589688,98739058994)))))) else (if i.val < 137 then (if i.val < 131 then (if i.val < 128 then (if i.val < 126 then (0,0,3,25216738709,1099222473927,25214528138,98343309670) else (if i.val < 127 then (0,0,3,25258353912,1099221518800,25256132379,97952281046) else (7,0,0,25299640136,1099220569667,25297407692,97565880009))) else (if i.val < 129 then (7,0,0,25340602544,1099219626447,25338359239,97184015999) else (if i.val < 130 then (7,0,0,25381246175,1099218689059,25378992059,96806600919) else (0,0,0,0,0,0,0)))) else (if i.val < 134 then (if i.val < 132 then (7,0,0,25461596687,1099216831469,25459321095,96064776953) else (if i.val < 133 then (0,3,1,25501313078,1099215911114,25499026821,95700203430) else (0,3,1,25540729719,1099214996287,25538432844,95339749405))) else (if i.val < 135 then (0,3,1,25579851102,1099214086916,25577543657,94983337880) else (if i.val < 136 then (0,3,1,25618681618,1099213182930,25616363649,94630893852) else (0,3,1,25657225558,1099212284260,25654897111,94282344256))))) else (if i.val < 143 then (if i.val < 140 then (if i.val < 138 then (0,3,1,25695487123,1099211390838,25693148244,93937617894) else (if i.val < 139 then (0,3,1,25733470419,1099210502597,25731121153,93596645379) else (0,3,1,25771179466,1099209619471,25768819857,93259359073))) else (if i.val < 141 then (4,2,0,25808618194,1099208741397,25806248287,92925693034) else (if i.val < 142 then (4,2,0,25845790452,1099207868312,25843410290,92595582957) else (4,2,0,25882700007,1099207000154,25880309633,92268966126)))) else (if i.val < 146 then (if i.val < 144 then (0,0,0,0,0,0,0) else (if i.val < 145 then (4,2,0,25955745676,1099205278379,25953335007,91625968981) else (4,2,0,25991888936,1099204424645,25989468183,91309470733))) else (if i.val < 148 then (if i.val < 147 then (4,2,0,26027783787,1099203575602,26025352991,90996229773) else (1,1,2,26063433620,1099202731196,26060992822,90686190611)) else (if i.val < 149 then (1,1,2,26098841757,1099201891370,26096390998,90379299068) else (1,1,2,26134011454,1099201056072,26131550774,90075502246))))))) else (if i.val < 175 then (if i.val < 162 then (if i.val < 156 then (if i.val < 153 then (if i.val < 151 then (1,1,2,26168945900,1099200225247,26166475340,89774748477) else (if i.val < 152 then (1,1,2,26203648222,1099199398844,26201167820,89476987297) else (1,1,2,26238121484,1099198576812,26235631280,89182169404))) else (if i.val < 154 then (1,1,2,26272368690,1099197759101,26269868722,88890246626) else (if i.val < 155 then (1,1,2,26306392786,1099196945660,26303883093,88601171887) else (5,0,1,26340196659,1099196136443,26337677279,88314899178)))) else (if i.val < 159 then (if i.val < 157 then (0,0,0,0,0,0,0) else (if i.val < 158 then (5,0,1,26407155015,1099194530485,26404616373,87750580945) else (5,0,1,26440315001,1099193733653,26437766784,87472448451))) else (if i.val < 160 then (5,0,1,26473265775,1099192940858,26470708019,87196943992) else (if i.val < 161 then (5,0,1,26506009958,1099192152055,26503442700,86924026440) else (1,4,0,26538550127,1099191367201,26535973402,86653655563))))) else (if i.val < 168 then (if i.val < 165 then (if i.val < 163 then (1,4,0,26570888808,1099190586254,26568302652,86385791999) else (if i.val < 164 then (1,4,0,26603028480,1099189809170,26600432929,86120397234) else (1,4,0,26634971578,1099189035908,26632366666,85857433575))) else (if i.val < 166 then (1,4,0,26666720492,1099188266428,26664106254,85596864132) else (if i.val < 167 then (1,4,0,26698277568,1099187500689,26695654038,85338652792) else (1,4,0,26729645111,1099186738651,26727012323,85082764201)))) else (if i.val < 171 then (if i.val < 169 then (1,4,0,26760825384,1099185980277,26758183372,84829163744) else (if i.val < 170 then (0,0,0,0,0,0,0) else (1,4,0,26822632972,1099184474364,26819972612,84328692333))) else (if i.val < 173 then (if i.val < 172 then (2,2,1,26853264616,1099183726752,26850595131,84081755662) else (2,2,1,26883717648,1099182982653,26881039071,83836975650)) else (if i.val < 174 then (2,2,1,26913994140,1099182242031,26911306503,83594321087) else (2,2,1,26944096127,1099181504852,26941399463,83353761391)))))) else (if i.val < 188 then (if i.val < 181 then (if i.val < 178 then (if i.val < 176 then (2,2,1,26974025608,1099180771081,26971319947,83115266592) else (if i.val < 177 then (2,2,1,27003784550,1099180040684,27001069925,82878807317) else (2,2,1,27033374886,1099179313626,27030651327,82644354776))) else (if i.val < 179 then (2,2,1,27062798514,1099178589875,27060066052,82411880744) else (if i.val < 180 then (2,2,1,27092057304,1099177869398,27089315971,82181357549) else (2,2,1,27121153090,1099177152163,27118402915,81952758059)))) else (if i.val < 184 then (if i.val < 182 then (2,2,1,27150087681,1099176438139,27147328695,81726055666) else (if i.val < 183 then (0,0,0,0,0,0,0) else (2,2,1,27207480349,1099175019596,27204703829,81278238291))) else (if i.val < 186 then (if i.val < 185 then (2,2,1,27235941892,1099174315017,27233156650,81057072607) else (2,2,1,27264249171,1099173613527,27261455236,80837702590)) else (if i.val < 187 then (6,1,0,27292403850,1099172915095,27289601250,80620104073) else (6,1,0,27320407564,1099172219693,27317596329,80404253340))))) else (if i.val < 194 then (if i.val < 191 then (if i.val < 189 then (6,1,0,27348261925,1099171527293,27345442082,80190127119) else (if i.val < 190 then (6,1,0,27375968516,1099170837866,27373140095,79977702568) else (6,1,0,27403528898,1099170151385,27400691926,79766957267))) else (if i.val < 192 then (6,1,0,27430944605,1099169467823,27428099110,79557869208) else (if i.val < 193 then (6,1,0,27458217149,1099168787152,27455363158,79350416784) else (6,1,0,27485348016,1099168109346,27482485557,79144578780)))) else (if i.val < 197 then (if i.val < 195 then (6,1,0,27512338672,1099167434378,27509467772,78940334366) else (if i.val < 196 then (0,0,0,0,0,0,0) else (3,0,2,27565905093,1099166092857,27563017392,78536544841))) else (if i.val < 199 then (if i.val < 198 then (3,0,2,27592483675,1099165426253,27589587613,78336959906) else (3,0,2,27618927682,1099164762387,27616023286,78138888894)) else (if i.val < 200 then (3,0,2,27645238470,1099164101234,27642325766,77942312762) else (3,0,2,27671417373,1099163442770,27668496386,77747212799))))))))) else (if i.val < 302 then (if i.val < 251 then (if i.val < 226 then (if i.val < 213 then (if i.val < 207 then (if i.val < 204 then (if i.val < 202 then (3,0,2,27697465707,1099162786972,27694536464,77553570624) else (if i.val < 203 then (3,0,2,27723384769,1099162133817,27720447295,77361368171) else (3,0,2,27749175835,1099161483280,27746230155,77170587687))) else (if i.val < 205 then (3,0,2,27774840163,1099160835340,27771886303,76981211727) else (if i.val < 206 then (3,0,2,27800378992,1099160189974,27797416976,76793223139) else (3,0,2,27825793545,1099159547160,27822823399,76606605067)))) else (if i.val < 210 then (if i.val < 208 then (3,0,2,27851085024,1099158906876,27848106771,76421340938) else (if i.val < 209 then (0,0,0,0,0,0,0) else (3,3,0,27901303490,1099157633811,27898309098,76054809612))) else (if i.val < 211 then (3,3,0,27926232799,1099157000988,27923230374,75873510642) else (if i.val < 212 then (3,3,0,27951043678,1099156370610,27948033244,75693502060) else (3,3,0,27975737247,1099155742657,27972718827,75514768630))))) else (if i.val < 219 then (if i.val < 216 then (if i.val < 214 then (3,3,0,28000314611,1099155117109,27997288229,75337295368) else (if i.val < 215 then (3,3,0,28024776859,1099154493945,28021742538,75161067535) else (3,3,0,28049125062,1099153873146,28046082826,74986070633))) else (if i.val < 217 then (3,3,0,28073360281,1099153254693,28070310152,74812290397) else (if i.val < 218 then (3,3,0,28097483558,1099152638566,28094425560,74639712796) else (3,3,0,28121495923,1099152024747,28118430078,74468324022)))) else (if i.val < 222 then (if i.val < 220 then (3,3,0,28145398392,1099151413216,28142324723,74298110487) else (if i.val < 221 then (3,3,0,28169191965,1099150803955,28166110495,74129058822) else (0,0,0,0,0,0,0))) else (if i.val < 224 then (if i.val < 223 then (0,2,2,28216456362,1099149592170,28213359355,73794388676) else (0,2,2,28239929121,1099148989611,28236824379,73628744497)) else (if i.val < 225 then (0,2,2,28263296857,1099148389251,28260184401,73464210784) else (0,2,2,28286560505,1099147791071,28283440357,73300775185)))))) else (if i.val < 238 then (if i.val < 232 then (if i.val < 229 then (if i.val < 227 then (0,2,2,28309720987,1099147195055,28306593169,73138425539) else (if i.val < 228 then (0,2,2,28332779216,1099146601186,28329643749,72977149873) else (0,2,2,28355736089,1099146009448,28352592995,72816936398))) else (if i.val < 230 then (0,2,2,28378592494,1099145419823,28375441793,72657773505) else (if i.val < 231 then (0,2,2,28401349306,1099144832295,28398191019,72499649763) else (0,2,2,28424007391,1099144246849,28420841540,72342553912)))) else (if i.val < 235 then (if i.val < 233 then (0,2,2,28446567600,1099143663467,28443394205,72186474866) else (if i.val < 234 then (4,1,1,28469030775,1099143082136,28465849856,72031401701) else (0,0,0,0,0,0,0))) else (if i.val < 236 then (4,1,1,28513669339,1099141925558,28510473434,71724230145) else (if i.val < 237 then (4,1,1,28535846359,1099141350281,28532642992,71572110715) else (4,1,1,28557929606,1099140776993,28554718796,71420955086))))) else (if i.val < 244 then (if i.val < 241 then (if i.val < 239 then (4,1,1,28579919871,1099140205678,28576701638,71270753121) else (if i.val < 240 then (4,1,1,28601817934,1099139636322,28598592298,71121494836) else (4,1,1,28623624563,1099139068909,28620391544,70973170389))) else (if i.val < 242 then (4,1,1,28645340521,1099138503426,28642100138,70825770084) else (if i.val < 243 then (0,5,0,28666966557,1099137939859,28663718830,70679284363) else (0,5,0,28688503413,1099137378193,28685248361,70533703808)))) else (if i.val < 247 then (if i.val < 245 then (0,5,0,28709951822,1099136818415,28706689464,70389019135) else (if i.val < 246 then (0,5,0,28731312507,1099136260510,28728042862,70245221193) else (0,5,0,28752586183,1099135704466,28749309269,70102300961))) else (if i.val < 249 then (if i.val < 248 then (0,0,0,0,0,0,0) else (1,0,3,28794875323,1099134597904,28791583929,69819058183)) else (if i.val < 250 then (1,0,3,28815892173,1099134047360,28812593567,69678718226) else (1,0,3,28836824787,1099133498624,28833518988,69539221152))))))) else (if i.val < 276 then (if i.val < 263 then (if i.val < 257 then (if i.val < 254 then (if i.val < 252 then (1,0,3,28857673838,1099132951682,28854360863,69400558559) else (if i.val < 253 then (1,0,3,28878439989,1099132406522,28875119857,69262722160) else (8,0,0,28899123898,1099131863132,28895796627,69125703782))) else (if i.val < 255 then (8,0,0,28919726214,1099131321498,28916391822,68989495366) else (if i.val < 256 then (8,0,0,28940247577,1099130781609,28936906082,68854088964) else (8,0,0,28960688622,1099130243453,28957340042,68719476736)))) else (if i.val < 260 then (if i.val < 258 then (8,0,0,28981049974,1099129707016,28977694326,68585650948) else (if i.val < 259 then (8,0,0,29001332253,1099129172289,28997969555,68452603974) else (8,0,0,29021536070,1099128639258,29018166340,68320328287))) else (if i.val < 261 then (0,0,0,0,0,0,0) else (if i.val < 262 then (8,0,0,29061710732,1099127578240,29058326988,68058061183) else (8,0,0,29081682764,1099127050230,29078292040,67928055217))))) else (if i.val < 269 then (if i.val < 266 then (if i.val < 264 then (1,3,1,29101578713,1099126523871,29098181025,67798791436) else (if i.val < 265 then (1,3,1,29121399155,1099125999151,29117994520,67670262806) else (1,3,1,29141144662,1099125476060,29137733097,67542462384))) else (if i.val < 267 then (1,3,1,29160815797,1099124954587,29157397319,67415383321) else (if i.val < 268 then (1,3,1,29180413119,1099124434721,29176987744,67289018855) else (1,3,1,29199937180,1099123916451,29196504925,67163362314)))) else (if i.val < 272 then (if i.val < 270 then (1,3,1,29219388526,1099123399767,29215949408,67038407113) else (if i.val < 271 then (1,3,1,29238767695,1099122884658,29235321729,66914146752) else (1,3,1,29258075223,1099122371113,29254622427,66790574816))) else (if i.val < 274 then (if i.val < 273 then (1,3,1,29277311636,1099121859123,29273852025,66667684969) else (0,0,0,0,0,0,0)) else (if i.val < 275 then (1,3,1,29315573201,1099120839766,29312100009,66423926621) else (1,3,1,29334599379,1099120332379,29331119420,66303045854)))))) else (if i.val < 289 then (if i.val < 282 then (if i.val < 279 then (if i.val < 277 then (1,3,1,29353556497,1099119826506,29350069787,66182822644) else (if i.val < 278 then (1,3,1,29372445054,1099119322138,29368951609,66063251051) else (1,3,1,29391265543,1099118819264,29387765379,65944325210))) else (if i.val < 280 then (5,2,0,29410018455,1099118317876,29406511587,65826039330) else (if i.val < 281 then (5,2,0,29428704272,1099117817964,29425190715,65708387691) else (5,2,0,29447323472,1099117319518,29443803242,65591364646)))) else (if i.val < 285 then (if i.val < 283 then (5,2,0,29465876530,1099116822530,29462349643,65474964617) else (if i.val < 284 then (5,2,0,29484363913,1099116326989,29480830383,65359182095) else (5,2,0,29502786084,1099115832888,29499245927,65244011641))) else (if i.val < 287 then (if i.val < 286 then (5,2,0,29521143503,1099115340216,29517596733,65129447880) else (0,0,0,0,0,0,0)) else (if i.val < 288 then (5,2,0,29557665891,1099114359126,29554105942,64902119270) else (5,2,0,29575831754,1099113870690,29572265237,64789343999))))) else (if i.val < 295 then (if i.val < 292 then (if i.val < 290 then (5,2,0,29593934650,1099113383649,29590361580,64677154575) else (if i.val < 291 then (5,2,0,29611975014,1099112897994,29608395406,64565545942) else (5,2,0,29629953277,1099112413716,29626367145,64454513107))) else (if i.val < 293 then (5,2,0,29647869865,1099111930807,29644277224,64344051135) else (if i.val < 294 then (5,2,0,29665725199,1099111449259,29662126064,64234155152) else (2,1,2,29683519698,1099110969063,29679914082,64124820341)))) else (if i.val < 298 then (if i.val < 296 then (2,1,2,29701253773,1099110490211,29697641691,64016041941) else (if i.val < 297 then (2,1,2,29718927835,1099110012696,29715309301,63907815250) else (2,1,2,29736542287,1099109536508,29732917315,63800135620))) else (if i.val < 300 then (if i.val < 299 then (2,1,2,29754097531,1099109061640,29750466136,63692998457) else (0,0,0,0,0,0,0)) else (if i.val < 301 then (2,1,2,29789031978,1099108115833,29785387777,63480333427) else (2,1,2,29806411961,1099107644878,29802761378,63374796640)))))))) else (if i.val < 352 then (if i.val < 327 then (if i.val < 314 then (if i.val < 308 then (if i.val < 305 then (if i.val < 303 then (2,1,2,29823734300,1099107175212,29820077349,63269784478) else (if i.val < 304 then (2,1,2,29840999374,1099106706826,29837336068,63165292607) else (2,1,2,29858207562,1099106239715,29854537915,63061316746))) else (if i.val < 306 then (2,1,2,29875359236,1099105773870,29871683262,62957852662) else (if i.val < 307 then (2,1,2,29892454768,1099105309283,29888772480,62854896170) else (2,1,2,29909494523,1099104845948,29905805934,62752443134)))) else (if i.val < 311 then (if i.val < 309 then (2,1,2,29926478864,1099104383857,29922783988,62650489463) else (if i.val < 310 then (2,1,2,29943408150,1099103923002,29939707000,62549031114) else (6,0,1,29960282737,1099103463378,29956575326,62448064089))) else (if i.val < 312 then (6,0,1,29977102978,1099103004976,29973389320,62347584435) else (if i.val < 313 then (0,0,0,0,0,0,0) else (6,0,1,30010581812,1099102091812,30006855698,62148071654))))) else (if i.val < 320 then (if i.val < 317 then (if i.val < 315 then (6,0,1,30027241093,1099101637036,30023508770,62049030839) else (if i.val < 316 then (6,0,1,30043847404,1099101183455,30040108886,61950462023) else (6,0,1,30060401079,1099100731062,30056656378,61852361467))) else (if i.val < 318 then (6,0,1,30076902452,1099100279851,30073151581,61754725476) else (if i.val < 319 then (6,0,1,30093351852,1099099829814,30089594823,61657550396) else (6,0,1,30109749606,1099099380946,30105986432,61560832610)))) else (if i.val < 323 then (if i.val < 321 then (6,0,1,30126096036,1099098933239,30122326730,61464568544) else (if i.val < 322 then (6,0,1,30142391464,1099098486687,30138616039,61368754661) else (2,4,0,30158636205,1099098041284,30154854672,61273387463))) else (if i.val < 325 then (if i.val < 324 then (2,4,0,30174830575,1099097597023,30171042947,61178463491) else (2,4,0,30190974886,1099097153898,30187181176,61083979321)) else (if i.val < 326 then (0,0,0,0,0,0,0) else (2,4,0,30223114558,1099096271031,30219308720,60896316883)))))) else (if i.val < 339 then (if i.val < 333 then (if i.val < 330 then (if i.val < 328 then (2,4,0,30239110528,1099095831277,30235298644,60803131951) else (if i.val < 329 then (2,4,0,30255057656,1099095392634,30251239738,60710373496) else (2,4,0,30270956238,1099094955096,30267132298,60618038274))) else (if i.val < 331 then (2,4,0,30286806570,1099094518657,30282976620,60526123076) else (if i.val < 332 then (2,4,0,30302608942,1099094083311,30298772994,60434624727) else (2,4,0,30318363646,1099093649053,30314521712,60343540086)))) else (if i.val < 336 then (if i.val < 334 then (2,4,0,30334070967,1099093215876,30330223059,60252866046) else (if i.val < 335 then (2,4,0,30349731189,1099092783774,30345877319,60162599529) else (2,4,0,30365344594,1099092352742,30361484773,60072737493))) else (if i.val < 337 then (2,4,0,30380911462,1099091922775,30377045702,59983276926) else (if i.val < 338 then (2,4,0,30396432069,1099091493866,30392560381,59894214847) else (0,0,0,0,0,0,0))))) else (if i.val < 345 then (if i.val < 342 then (if i.val < 340 then (2,4,0,30427335592,1099090639200,30423452084,59717274387) else (if i.val < 341 then (2,4,0,30442719050,1099090213433,30438829649,59629390198) else (2,4,0,30458057329,1099089788702,30454162046,59541892879))) else (if i.val < 343 then (3,2,1,30473350694,1099089365001,30469449540,59454779603) else (if i.val < 344 then (3,2,1,30488599406,1099088942326,30484692393,59368047566) else (3,2,1,30503803726,1099088520671,30499890865,59281693996)))) else (if i.val < 348 then (if i.val < 346 then (3,2,1,30518963911,1099088100031,30515045214,59195716150) else (if i.val < 347 then (3,2,1,30534080218,1099087680400,30530155695,59110111309) else (3,2,1,30549152898,1099087261774,30545222560,59024876786))) else (if i.val < 350 then (if i.val < 349 then (3,2,1,30564182204,1099086844146,30560246063,58940009917) else (3,2,1,30579168385,1099086427512,30575226451,58855508067)) else (if i.val < 351 then (3,2,1,30594111686,1099086011868,30590163971,58771368627) else (0,0,0,0,0,0,0))))))) else (if i.val < 377 then (if i.val < 364 then (if i.val < 358 then (if i.val < 355 then (if i.val < 353 then (3,2,1,30623870628,1099085183524,30619911382,58604166671) else (if i.val < 354 then (3,2,1,30638686752,1099084770815,30634721757,58521099065) else (3,2,1,30653460964,1099084359075,30649490230,58438383689))) else (if i.val < 356 then (3,2,1,30668193499,1099083948299,30664217037,58356018061) else (if i.val < 357 then (3,2,1,30682884592,1099083538482,30678902413,58273999724) else (3,2,1,30697534476,1099083129619,30693546591,58192326244)))) else (if i.val < 361 then (if i.val < 359 then (3,2,1,30712143381,1099082721705,30708149800,58110995210) else (if i.val < 360 then (3,2,1,30726711536,1099082314736,30722712269,58030004236) else (3,2,1,30741239168,1099081908707,30737234226,57949350960))) else (if i.val < 362 then (3,2,1,30755726501,1099081503613,30751715894,57869033041) else (if i.val < 363 then (3,2,1,30770173759,1099081099450,30766157498,57789048161) else (3,2,1,30784581162,1099080696212,30780559257,57709394025))))) else (if i.val < 370 then (if i.val < 367 then (if i.val < 365 then (0,0,0,0,0,0,0) else (if i.val < 366 then (3,2,1,30813277279,1099079892497,30809244117,57551068914) else (3,2,1,30827566427,1099079492010,30823527651,57472393459))) else (if i.val < 368 then (3,2,1,30841816586,1099079092431,30837772207,57394039784) else (if i.val < 369 then (0,1,3,30856027970,1099078693756,30851977998,57316005704) else (0,1,3,30870200788,1099078295979,30866145233,57238289050)))) else (if i.val < 373 then (if i.val < 371 then (0,1,3,30884335249,1099077899098,30880274120,57160887677) else (if i.val < 372 then (0,1,3,30898431561,1099077503106,30894364869,57083799459) else (0,1,3,30912489928,1099077108001,30908417683,57007022290))) else (if i.val < 375 then (if i.val < 374 then (0,1,3,30926510554,1099076713777,30922432766,56930554083) else (0,1,3,30940493642,1099076320431,30936410320,56854392773)) else (if i.val < 376 then (0,1,3,30954439392,1099075927958,30950350546,56778536311) else (0,1,3,30968348003,1099075536354,30964253643,56702982670)))))) else (if i.val < 390 then (if i.val < 383 then (if i.val < 380 then (if i.val < 378 then (0,0,0,0,0,0,0) else (if i.val < 379 then (0,1,3,30996054594,1099074755736,30991949235,56552775829) else (0,1,3,31009852965,1099074366715,31005742121,56478118667))) else (if i.val < 381 then (7,1,0,31023614976,1099073978546,31019498657,56403756398) else (if i.val < 382 then (7,1,0,31037340819,1099073591226,31033219034,56329687087) else (7,1,0,31051030683,1099073204751,31046903442,56255908814)))) else (if i.val < 386 then (if i.val < 384 then (7,1,0,31064684757,1099072819116,31060552069,56182419679) else (if i.val < 385 then (7,1,0,31078303227,1099072434318,31074165102,56109217798) else (7,1,0,31091886278,1099072050353,31087742725,56036301305))) else (if i.val < 388 then (if i.val < 387 then (7,1,0,31105434094,1099071667217,31101285122,55963668350) else (7,1,0,31118946858,1099071284905,31114792477,55891317100)) else (if i.val < 389 then (7,1,0,31132424750,1099070903416,31128264968,55819245739) else (7,1,0,31145867949,1099070522743,31141702777,55747452467))))) else (if i.val < 396 then (if i.val < 393 then (if i.val < 391 then (0,0,0,0,0,0,0) else (if i.val < 392 then (7,1,0,31172650984,1099069763835,31168475057,55604693072) else (4,0,2,31185991170,1099069385593,31181809880,55533723428))) else (if i.val < 394 then (4,0,2,31199297369,1099069008153,31195110725,55463024834) else (if i.val < 395 then (4,0,2,31212569753,1099068631511,31208377764,55392595567) else (4,0,2,31225808493,1099068255665,31221611167,55322433924)))) else (if i.val < 399 then (if i.val < 397 then (4,0,2,31239013760,1099067880611,31234811107,55252538212) else (if i.val < 398 then (4,0,2,31252185722,1099067506344,31247977751,55182906756) else (4,0,2,31265324547,1099067132862,31261111267,55113537895))) else (if i.val < 401 then (if i.val < 400 then (4,0,2,31278430402,1099066760160,31274211821,55044429984) else (4,0,2,31291503451,1099066388236,31287279579,54975581389)) else (if i.val < 402 then (4,0,2,31304543857,1099066017086,31300314702,54906990493) else (4,0,2,31317551785,1099065646707,31313317356,54838655693))))))))))
  let storedBlocks : Fin 92 → Fin 12 → ℤ × ℤ := fun kk j => (if kk.val < 46 then (if kk.val < 23 then (if kk.val < 11 then (if kk.val < 5 then (if kk.val < 2 then (if kk.val < 1 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (754945181489854766871323701134763687,53449049847687530822754909967400) else (if j.val < 2 then (331498115863563289917077187770683200,-2680446733069671497104914742920096) else (-7335804105697662587978988503334761,-3249477949697159945842747668261599))) else (if j.val < 4 then (-314767473308604918389663841427324694,-2126723059372965035087712353834014) else (if j.val < 5 then (126533220164258696586395078849525638,-3232720040957951181190316002096510) else (-187726017059700473204086620383514630,-2791110540818615616259396459408430)))) else (if j.val < 9 then (if j.val < 7 then (-500131667373129014526952450578561696,-674775154133918159285261169413672) else (if j.val < 8 then (-459318907716955627874157158756089782,-1040912715260571651757716899492656) else (-367515487553658504507402288034742040,-1769875128766070858001560668564536))) else (if j.val < 10 then (-107283319009821062041413411347126861,-3065739706190735000297478611134921) else (if j.val < 11 then (-415357163636891148864292714757909440,-1406698467016198695331550861002372) else (-255610488690467821527871724328778842,-2470906515476193811029316699492224))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (755142065765708991267635274402739633,164254652567040697517393613099365) else (if j.val < 2 then (331669144930139186474149401527210880,-8037447939652831494317861976136128) else (-7207824303825455709766714047739130,-9744257294625858925620286658428182))) else (if j.val < 4 then (-314639842021879464101498873287672579,-6375759496086427415464724066192163) else (if j.val < 5 then (126676893781402175308515058236614913,-9694129556382778231342583787842399) else (-187606773193040629551292319815479408,-8368964937467358432004381453381594)))) else (if j.val < 9 then (if j.val < 7 then (-499962439015043197484874200631621968,-2020167221746539317182135665356960) else (if j.val < 8 then (-459162128147703699219455332280107382,-3118482489505217383035939801746542) else (-367379824677739091848476465759888840,-5305241267455867672849495208995652))) else (if j.val < 10 then (-107162612696677965424778047960096833,-9192928158754905339888414265377289) else (if j.val < 11 then (-415211662737049202266220201034950035,-4215763608776636226091436625622636) else (-255488573913951733693302954703511873,-7408314443894468203912292026316042)))))) else (if kk.val < 3 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (755535190847001592717122900395890402,286752490406017221342250024744048) else (if j.val < 2 then (332010555590704425556452219414841440,-13382802598842298349337487780827696) else (-6952508340674952591896230880648790,-16226537184559806546698256407181762))) else (if j.val < 4 then (-314385210699061256991087130226773363,-10611597203737615489089345798551895) else (if j.val < 5 then (126963594149038463647685177002577544,-16143477576213051651599180346653072) else (-187368921492214311277848570866586018,-13933749539784390745367834054183514)))) else (if j.val < 9 then (if j.val < 7 then (-499624617276772441637564308194534832,-3353114907318415313879608673937408) else (if j.val < 8 then (-458849201359645377027160919648809358,-5183315645654580273169386366765480) else (-367109129398021707925129760601077120,-8827485392786161852230235007176608))) else (if j.val < 10 then (-106921839770587441269892921302041592,-15307273958394077399552845181241577) else (if j.val < 11 then (-414921291777551167954931361239189027,-7011863722907820659192991606457375) else (-255245377499986691356329418084193273,-12332537354552138966751206360907843))))) else (if kk.val < 4 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (756123276664865011996840849316518085,428636926461466977543858302625705) else (if j.val < 2 then (332521059777928217832595630666923888,-18708846648558749695040554182826128) else (-6571136617293933316806458209493249,-22688084882289938534332132424282472))) else (if j.val < 4 then (-314004834966527061916122773282297703,-14825537638707902716295986159881112) else (if j.val < 5 then (127392034411777696617931048579357436,-22572823324937076025472024816023432) else (-187013727147699858459195612269802708,-19476851556535535515068697083058564)))) else (if j.val < 9 then (if j.val < 7 then (-499119465244024272528057188612387272,-4665422632919010468348056980554136) else (if j.val < 8 then (-458381385180500279231045596946052970,-7227021820645696269798192463533194) else (-366704655788502795364246048258772604,-12327960171140301441778033005922036))) else (if j.val < 10 then (-106562272746909921018141785595628959,-21400315641102193319539050552775669) else (if j.val < 11 then (-414487305565179096830297100456669721,-9786456174171163471509082453160729) else (-254882158850132439769172111660777280,-17234885748425517375231182494500612))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (756904420160325333904713118264579036,597453219789863678267273160363582) else (if j.val < 2 then (333198742442810577149557181820739200,-24008064895763348103229431857439456) else (-6065612683809952846549258176965975,-29120816409756843133678870215423657))) else (if j.val < 4 then (-313500581215615135427292578315332095,-19009031575998658932566124267549694) else (if j.val < 5 then (127960301339926433792580234317959334,-28974374768761256986037152286218222) else (-186543070890038456809264155375702752,-24989807220828259142984041859240918)))) else (if j.val < 9 then (if j.val < 7 then (-498448860500435338227088859734155744,-5949044241111293615290961050207616) else (if j.val < 8 then (-457760549308045926668424340031253825,-9241360136624141161749207609708447) else (-366168267908256348439872645465012584,-15798167696145051625385674337898712))) else (if j.val < 10 then (-106085803346920798843870799497032097,-27463740614170084056555807472842233) else (if j.val < 11 then (-413911569269249591882620271347354052,-12531147811113265110011902086919076) else (-254400790016366414382163828313193440,-22106819307882566737308960574220176)))))))) else (if kk.val < 8 then (if kk.val < 6 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (757876115361315423581909357723848254,800541020248941998859332901420371) else (if j.val < 2 then (334041081628524444557449719188499792,-29273147429772151443139908576481392) else (-5438443145222402994161180498459798,-35516852918134133257630095567063594))) else (if j.val < 4 then (-312874906525190651958571811820965977,-23153735709543271947960657206325525) else (if j.val < 5 then (128665875411390209485953471437456970,-35340544981454362801550846540179060) else (-185959428906416715098325379912016434,-30464358259516997834358362549740812)))) else (if j.val < 9 then (if j.val < 7 then (-497615275064188906193368199508407760,-7196139634874767935442120722790192) else (if j.val < 8 then (-456989155242607043010118976355071803,-11218295859678308416757015405086403) else (-365502419738460057149594400691842828,-19229816125863747935248694308372960))) else (if j.val < 10 then (-105494922407146828718559594496332069,-33489441564323417648722843272582789) else (if j.val < 11 then (-413196538345900553226232423027634891,-15237751623298430483172109243571882) else (-253803735616361297031887840428007877,-26940003434881146444635724577769152))))) else (if kk.val < 7 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (759035279519277861314783123368623404,1044980900699354034430399506276188) else (if j.val < 2 then (335044974621102589803100015097926704,-34497042994514286200603326984548096) else (-4692711513161657303213764873141338,-41868574019578881109061112488138122))) else (if j.val < 4 then (-312130832516109223641276786903423716,-27251566205827841514957232920348322) else (if j.val < 5 then (129505656966917255440352705834939398,-41664005465645511138421467111367494) else (-185265846687318733148962179311324598,-35892505332568064034929406876585694)))) else (if j.val < 9 then (if j.val < 7 then (-496621749249165700583514725659418664,-8399128373104485848339575981028240) else (if j.val < 8 then (-456070230154325138471634894841665496,-13150054018959849102060293299752546) else (-364710129034085549156654515526591872,-22614873279554837463126182624841840))) else (if j.val < 10 then (-104792693727600504603007951784990181,-39469569835979208104722436472559095) else (if j.val < 11 then (-412345232404835906182876859958466409,-17898340365055259576254263124033691) else (-253094026692091706702544618075814256,-31726362748271975434997393757347847))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (760378284809771377059809787313352636,1337544661523881272273043026930289) else (if j.val < 2 then (336206769657452178421167272113740000,-39673008590709662843359872615795936) else (-3832046479645022077455622835944512,-48168667345542263775514035637148541))) else (if j.val < 4 then (-311271913646338595609409750499022484,-31294748486965366419138889178865260) else (if j.val < 5 then (130475997928588967548336124870578608,-47937735708163611954353119468203044) else (-184465907308141378057847606613816756,-41266557693650089805557658252147876)))) else (if j.val < 9 then (if j.val < 7 then (-495471859974960911299129526825959400,-9550739490707522931944112318724168) else (if j.val < 8 then (-455007335185212217248576224706771865,-15029169258570612413137180369650984) else (-363794945624310779106838169545929936,-25945616464041114890082707645330584))) else (if j.val < 10 then (-103982722344372394653653926558737611,-45396585033961609385819554733801088) else (if j.val < 11 then (-411361203513473253995612481045803853,-20505296403616607264112904906377893) else (-252275228989007936565491064863558960,-36458130815834957112186908029952718))))))) else (if kk.val < 9 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (761900994987933653910933319917695124,1684650050498147433282343801750040) else (if j.val < 2 then (337522302587334521808907152051757872,-44794654663229189499700486343690832) else (-2860585242897671309853454565982971,-54410173691548934749936552736999224))) else (if j.val < 4 then (-310302200551636794995830771209060435,-35275862599156439409046538125269180) else (if j.val < 5 then (131572738466615472514203853620545089,-54155068314190707787030740249265751) else (-183563694758073878513820663648240534,-46579178442831862892829412266851668)))) else (if j.val < 9 then (if j.val < 7 then (-494169684122488885961974089604118656,-10644056911367318741080811789181104) else (if j.val < 8 then (-453804528810844075068309282018600167,-16848531267833758135482911502374443) else (-362760914763431584333027495206449284,-29214677881916826474317778872921420))) else (if j.val < 10 then (-103069117860505064153580868302594338,-51263300212443198289991258645492728) else (if j.val < 11 then (-410248499547123087539936934183542183,-23051357148024459141783360750332329) else (-251351406291977520695826591471191313,-41127895463768900599410737887898342))))) else (if kk.val < 10 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (763598806306932427250720998462298094,2092320433412025416639280578439916) else (if j.val < 2 then (338986937808013880499958858470657600,-49855985336093438832496631460228768) else (-1782932553693117125269769321541480,-60586527209375052748945124018406276))) else (if j.val < 4 then (-309226199110294199332164202522947564,-39187883634223622876259309683689166) else (if j.val < 5 then (132791247950158704652731787994124702,-60309729195499980044439234335114758) else (-182563752990440312591892506401019890,-51823424825948775110502975682359084)))) else (if j.val < 9 then (if j.val < 7 then (-492719757623109528840837137216639784,-11672559900996076358352190422506856) else (if j.val < 8 then (-452466325924138419834258808502961107,-18601425263857697671067015558866507) else (-361612536205032822912168867082885216,-32415085092154696579226820909783488))) else (if j.val < 10 then (-102056453487352570057109137833443920,-57062922111496252439918762884921128) else (if j.val < 11 then (-409011623275312930266385930290443266,-25529655536182477326108865961076462) else (-250327079487443557551012201980560784,-45728639138970907577297306854027814))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (765466691970838289529992902346402383,2566149835471867192893120715054423) else (if j.val < 2 then (340595612729650734698277467146669152,-54851433280367230020860011001547936) else (-604116232103943362470937407435198,-66691590236318564970432344364326872))) else (if j.val < 4 then (-308048825987566916234246241380985864,-43024216775950686214048347954678441) else (if j.val < 5 then (134126469423361241595476221637131064,-66395872385709511170393166454110134) else (-181471041447117011403605431562448980,-56992783161039451262040037737211130)))) else (if j.val < 9 then (if j.val < 7 then (-491127031018794819561323051841503792,-12630158157136794283606882702545136) else (if j.val < 8 then (-450997653396224632242058713188915126,-20281567102922959705746545986300282) else (-360354719750483229681096903719197520,-35540296103774313154107917860561168))) else (if j.val < 10 then (-100949721566101755998689096555798710,-62789086025450385231272231092370498) else (if j.val < 11 then (-407655487916808246997260515705559860,-27933755144583832605029597964436816) else (-249207182092824109635302483762175336,-50253773906966476263814177196384984))))))))) else (if kk.val < 17 then (if kk.val < 14 then (if kk.val < 12 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (767499249333051062221807308618232368,3111273649837417981131836818594056) else (if j.val < 2 then (342342884985611389212308639050479744,-59775888909756419555264078252345088) else (670460064614337748090491298992136,-72719682448057540392538759042583928))) else (if j.val < 4 then (-306775361427367585160486340039616414,-46778726683480099132893214965546120) else (if j.val < 5 then (135572966829981389773396940030764910,-72408109192799612476305888490122684) else (-180290887828972553725714417685575758,-62081198102938081965242871156800504)))) else (if j.val < 9 then (if j.val < 7 then (-489396822278862413532759735487092744,-13511221229929275440608669018999112) else (if j.val < 8 then (-449403802894220932083853234190861200,-21883132725632779971998565273416096) else (-358992738052547094974504465498633084,-38584228794657362160208525723981732))) else (if j.val < 10 then (-99754286331710854732288576233042799,-68435885006772704421864840976386839) else (if j.val < 11 then (-406185369947487090678476441541857518,-30257679633299403226601055544885783) else (-247997013037994208649297839099290750,-54697170771445426376739797888510518))))) else (if kk.val < 13 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (769690749044902191589196691574438156,3732345196045424285218461479833836) else (if j.val < 2 then (344222981601969313063397352585537408,-64624723730222126154615330022701408) else (2035066036084874141674159479415055,-78665604167921505766994159944251977))) else (if j.val < 4 then (-305411400085461530113846191241870922,-50445761021034197561173021324456171) else (if j.val < 5 then (137124974200341327697450179759177817,-78341531495565295927972815434491016) else (-179028938912184399779463577788040180,-67083096057980884564676392880795612)))) else (if j.val < 9 then (if j.val < 7 then (-487534767665764387131750540918357552,-14310602085919106825602998957807008) else (if j.val < 8 then (-447690381741981546647731242026565787,-23400781751389608859013440185445027) else (-357532177462858794909417753897320760,-41541284486270721460039366688318752))) else (if j.val < 10 then (-98475834719956691091387846739544694,-73997893215620034034210599370198330) else (if j.val < 11 then (-404606859963836463290523910589610038,-32495936341827229102910524809851236) else (-246702187489056824584138906927706491,-59053183156200741907396625740984855))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (772035185365891710362118879621281367,4433518179559292571139377871128397) else (if j.val < 2 then (346229849327170431736556031259273392,-69393807790609959711630980238795600) else (3483695094078968191828108344343464,-84524653776005718856447337674761720))) else (if j.val < 4 then (-303962800711595002676084989055275938,-54020168097836145565533140149591240) else (if j.val < 5 then (138776445993609934725051445711335318,-84191729150922648371899964306898796) else (-177691110197828148051440047613011980,-71993402697849293571339340399439010)))) else (if j.val < 9 then (if j.val < 7 then (-485546771442107650887237115955035344,-15023654784669913545833453944669328) else (if j.val < 8 then (-445863262627471228659002023234070828,-24829675172874138854922834411020507) else (-355978887723049987896788588629346088,-44406365620567781205884729621398796))) else (if j.val < 10 then (-97120326016287548562830923974703999,-79470183377138738362820310280294419) else (if j.val < 11 then (-402925812377960775562346298599708295,-34643533982781981257228643775296933) else (-245328586513953183023290180904772160,-63316664482043826854888749172858128))))))) else (if kk.val < 15 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (774526326867621954501617783671671295,5218434993691256420612919503249114) else (if j.val < 2 then (348357205351671023519332644783529152,-74079521287541824540051894715432928) else (5010115109876985599531648507610755,-90292639276652395679623202045924495))) else (if j.val < 4 then (-302435635432769704400850512273211140,-57497308648798397566933016896453232) else (if j.val < 5 then (140521107843503778235152859799022027,-89954801543941209890942469981226847) else (-176283535174898246465986030803194124,-76807554631788167112612047404952660)))) else (if j.val < 9 then (if j.val < 7 then (-483438955184364150711382894107200512,-15646246296191353087746297907437680) else (if j.val < 8 then (-443928532921276679634033669507210309,-26165487204146530302710691970692404) else (-354338931262181261568708125425694844,-47174887584293904591012685929377572))) else (if j.val < 10 then (-95693941103959603585099536401213121,-84848338390287826265963791630774754) else (if j.val < 11 then (-401148294728820152997541424939052298,-36695994494701955969684852436015659) else (-243882306352854444626320869034900324,-67482979900060840288713757743989666))))) else (if kk.val < 16 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (777157766791797223950393044350166454,6090220712093980158797155326164784) else (if j.val < 2 then (350598587692012016809714277622557952,-78678760479564310828713817679158512) else (6607918833905058352759018547088896,-95965884179029883913265537758380208))) else (if j.val < 4 then (-300836139372541569135335588269192197,-60873061947555267453496382405610669) else (if j.val < 5 then (142352506958567841359061905788009641,-95627363462746632827811103788506456) else (-174812514908929930097405183189179656,-81521505392436325485071662753588668)))) else (if j.val < 9 then (if j.val < 7 then (-481217607445779574120265559155861040,-16174762643301852396780546080309584) else (if j.val < 8 then (-441892444326180738850113543820085298,-27404411448112482697307080552492683) else (-352618532834814159537411969053267688,-49842784859515497163714784136799464))) else (if j.val < 10 then (-94203032049221059700857157953070632,-90128457252880300475482704546061072) else (if j.val < 11 then (-399280537331807013376020298149454760,-38649359207204461711042858019438758) else (-242369608025398218458295619568002074,-71548012344045715752136489512116510))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (779922972401848997348826505885483224,7051482496769302536403090736956852) else (if j.val < 2 then (352947404564521844436218406379699632,-83188938188430466483581083755954176) else (8270573297644368520365524450773180,-101541227953173005314789894892720019))) else (if j.val < 4 then (-299170661291617189830235096690566425,-64143826482545679543737847874758254) else (if j.val < 5 then (144264061519280616554105970957470122,-101206545547046808939875458779481259) else (-173284468650009958996763870112707960,-86131726001943168639816237636834460)))) else (if j.val < 9 then (if j.val < 7 then (-478889134422992455586755600789956896,-16606109617478713570496280760358176) else (if j.val < 8 then (-439761363556143028803484155293464224,-28543161633736128070848110162625778) else (-350824030170279128720845911647467216,-52406511741686725654811687435097344))) else (if j.val < 10 then (-92654072693447813987066855479336980,-95307155567578241543792028646703406) else (if j.val < 11 then (-397328883940135686514828559061540280,-40500189583340198452408462208003662) else (-240796867948606963700680453636737680,-75508163157836259382359773546399288)))))))) else (if kk.val < 20 then (if kk.val < 18 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (782815332709175116539483401849593313,8104314105118222865088575443806338) else (if j.val < 2 then (355396982135858310982688816223427536,-87607979204252056421948636007204960) else (9991467604685730131377634158773029,-107016021401893436067876908977577485))) else (if j.val < 4 then (-297445615840881157249880458391881571,-67306515554260704426805911649146025) else (if j.val < 5 then (146249108451329506205986667470449874,-106689989648852552295288671417175017) else (-171705886052524780987734638342935952,-90635200448337825913448540798223592)))) else (if j.val < 9 then (if j.val < 7 then (-476460012258399859997583660127778480,-16937708401708698702594555241001304) else (if j.val < 8 then (-437541724626722378899347966917253772,-29578967268816152481901866124602482) else (-348961826250042536407194441516483688,-54863037972223874815538145880882872))) else (if j.val < 10 then (-91053610871674563122553216921972389,-100381560954811349046891814932527163) else (if j.val < 11 then (-395299744036991076923327274288901464,-42245562871914110106962079833887656) else (-239170530176483730497548474449957404,-79360347629275672758144289963728840))))) else (if kk.val < 19 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (785828204039392160174639322639541620,9250305075648903257111931253774936) else (if j.val < 2 then (357940610120397303462142221926406864,-91934311003568835975757317003720816) else (11763958558871617116990877341512077,-112388117345559873083212895872499873))) else (if j.val < 4 then (-295667437977246077678168687085795054,-70358548181402238181741343392247572) else (if j.val < 5 then (148300949047589246644938306543801121,-112075839506422264941932153782971287) else (-170083281556313488638693532562076282,-95029416478067882673153500916342274)))) else (if j.val < 9 then (if j.val < 7 then (-473936741497058506623980550871752208,-17167486509457956462758752692118912) else (if j.val < 8 then (-435239983316295671611854974688456744,-30509564604406586872068237578045288) else (-347038343736186820389031307578379328,-57209839688558496608524119871341536))) else (if j.val < 10 then (-89408222777511516278890377444296950,-105349303786816842438754326965308998) else (if j.val < 11 then (-393199547277221786408456147266846516,-43883063073938276197033506555103724) else (-237497060796565660787242778266686219,-83101985852732770274032551515895067))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (788954952986106092431680432406011362,10490554147028930802587864837238198) else (if j.val < 2 then (360571584757808856268707267650436144,-96166850245032943963732208425999344) else (13581413690448078727539079507342982,-117655857080357426069313982884922860))) else (if j.val < 4 then (-293842539992545234880374251125399266,-73297835784172578186704137249279556) else (if j.val < 5 then (150412891978392370035103432561406274,-117362727193816001384255786595025574) else (-168423151376193130299528245883930474,-99312352160257609960715414632694204)))) else (if j.val < 9 then (if j.val < 7 then (-471325804152485173681413196034142104,-17293864495560119814458446605938816) else (if j.val < 8 then (-432862574230740193276910895794366394,-31333183370894072903440184587596227) else (-345059982019193890003122711530226004,-59444886142069738157349332535677236))) else (if j.val < 10 then (-87724469937829879972877956399581700,-110208503687147132724277329073652601) else (if j.val < 11 then (-391034700551665141075639753810191759,-45410767684058520355252283059798401) else (-235782904934885166651695152639117582,-86730989352409843187512810027989779))))))) else (if kk.val < 21 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (792188996386237953128927986122973448,11825686413707012715371037338922745) else (if j.val < 2 then (363283248821515745452685065070797056,-100304985521417339572215294923109696) else (15437251300808220814948824189572284,-122818053102260052259325341831955117))) else (if j.val < 4 then (-291977271516617780087525736173302240,-76122765125805633072366285942852270) else (if j.val < 5 then (152578293319982916461167599430174451,-122549755827616614919066662259642894) else (-166731933467722161088308054617869572,-103482458715825476916232205562648116)))) else (if j.val < 9 then (if j.val < 7 then (-468633623769944897448105719669048288,-17315738927987275512440908069396168) else (if j.val < 8 then (-430415870859530750713975551801286468,-32048529777598604259278506151570038) else (-343033077247384365885106939923483412,-61566622680694792738353614266316576))) else (if j.val < 10 then (-86008859175870904649951083909587078,-114957752300601691732516836697965022) else (if j.val < 11 then (-388811548031987392425311351520659624,-46827230687771453312922724329891610) else (-234034446743374596098657931522450165,-90245743971605675085915090131208877))))) else (if kk.val < 22 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (795523838018040978265820949121720026,13255873706268989764682335280713494) else (if j.val < 2 then (366069028349035514379774886584131664,-104348556890528353743447312800812080) else (17324977239319855410753302119225940,-127873968595987312728355564259452697))) else (if j.val < 4 then (-290077882800253222115261685767083772,-78832178031760731115129328332098278) else (if j.val < 5 then (154790593318042450482093076140610582,-127636479053985639845875496237379758) else (-165015970762474978494911227201468956,-107538640120782881014987507664528576)))) else (if j.val < 9 then (if j.val < 7 then (-465866528750289673737866461023090080,-17232462132213118104370541604384672) else (if j.val < 8 then (-427906148905164552217754692197400032,-32654766282843693419083709887012700) else (-340963865624789335367802408491641968,-63573950505717533401301465070098032))) else (if j.val < 10 then (-84267805827645119914833713393488281,-119596092837977357715675734956367743) else (if j.val < 11 then (-386536334484366729429955137145947520,-48131462341644857291557225677900108) else (-232257972654998679815444600026640399,-93645089540110876436516744999943399))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (798953101828876955161223634160519400,14780857674220746818242719960338994) else (if j.val < 2 then (368922465899616064215477481417824144,-108297832703275069550839829182990176) else (19238218212191502982140210436167327,-132823294240011071635084441494128255))) else (if j.val < 4 then (-288150491464343186135048798020776928,-81425348412870523096879103415530002) else (if j.val < 5 then (157043349680904001945401291303524970,-132622877833770052229707662107918268) else (-163281477881698270322552675350530880,-111480230013209959809555075733323888)))) else (if j.val < 9 then (if j.val < 7 then (-463030719153863062523509225462366872,-17043819237595975995721246040191384) else (if j.val < 8 then (-425339553082729057733330034230218686,-33151488666871751371668680463972828) else (-338858450185292711570646262234267992,-65466203728154648799913855111052904))) else (if j.val < 10 then (-82507600441230514971638593852205748,-124122996917304825464875033649265046) else (if j.val < 11 then (-384215172065573020810094601931655834,-49322906244736827866891730775076584) else (-230459638113155106063112303931028032,-96928296843936153856074193175028228)))))))))) else (if kk.val < 34 then (if kk.val < 28 then (if kk.val < 25 then (if kk.val < 24 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (802470561556187627803390006408778940,16399975054297983389397495424642634) else (if j.val < 2 then (371837250217754536581112995672133104,-112153484251000351643548592756020752) else (21170751487343455139093993846783033,-137666122821762957824011374050936502))) else (if j.val < 4 then (-286201052857633727429287660373286675,-83901957100813019818857688547901027) else (if j.val < 5 then (159330267268046663016504754878075076,-137509335045089123186688251022237332) else (-161534511436211540337897923676052262,-115306966419953767652512290156998602)))) else (if j.val < 9 then (if j.val < 7 then (-460132237115167903833223383906041944,-16750003035926602545585966359272224) else (if j.val < 8 then (-422722067531702172838474698459034555,-33538700919541234114812762573235983) else (-336722771175804986222119897269111000,-67243124247167481569766251723440168))) else (if j.val < 10 then (-80734379065191369686089936109703664,-128538339230599424330849805070973092) else (if j.val < 11 then (-381854010719417480300042527020570974,-50401414235735748957287245598593262) else (-228645437904311969306863448096305503,-100095042408576376374386176230536846))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (806070166693983956987582189135910011,18112184609962170305335112202952005) else (if j.val < 2 then (374807242228954474947391667254860192,-115916558731410184233804222314689536) else (23116530945299181200296364216735041,-142402922177958837760744793636510754))) else (if j.val < 4 then (-284235334070388289167213972419821098,-86262065012295501889859565546652080) else (if j.val < 5 then (161645224126120522688577705365401377,-142296608413768171301405526500558035) else (-159780943998811207340519272009528562,-119018964802242017748631024016058320)))) else (if j.val < 9 then (if j.val < 7 then (-457176940909734069087537903080042976,-16351587167435160967819244188875664) else (if j.val < 8 then (-420059489883429119500121427223856130,-33816788454316122388606263699353334) else (-334562580088715079509255704658837012,-68904834946041442775750575484013356))) else (if j.val < 10 then (-78954097205365328594885161738462644,-132842370532504123633132747228326584) else (if j.val < 11 then (-379458612231311366018451453872596491,-51367219602368678753569672407393090) else (-226821180142664767511318466212618384,-103145381613994454919707408082809496)))))) else (if kk.val < 26 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (809746064805764727689450236840457255,19916095272593205570571314103939353) else (if j.val < 2 then (377826497395062860394192242487182400,-119588451024952359374301944082741408) else (25069709490294602167622444275003944,-147034506939095394837084898569984017))) else (if j.val < 4 then (-282258891591647561200427761580581832,-88506085113889826183581571564197766) else (if j.val < 5 then (163982293878575397312755191906944214,-146985802241228858655869873793930102) else (-158026441708283951555063108642350220,-122616689914192942596734485943114744)))) else (if j.val < 9 then (if j.val < 7 then (-454170482675830749037706229142352608,-15849498107449708989905103462989632) else (if j.val < 8 then (-417357408979569282018319695696569465,-33986490117593255124993636888144376) else (-332383417350097739831113991650214120,-70451811692822995457882011561650440))) else (if j.val < 10 then (-77172507411690642964779660422941351,-137035689427931518101186110566911317) else (if j.val < 11 then (-377034527937995901892312530314078636,-52220909106741807449190993509498680) else (-224992463904846457118674940639047358,-106079720605759855047145342730673968))))) else (if kk.val < 27 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (813492620264293849100636108941096070,21809995030213502970960475805438402) else (if j.val < 2 then (380889284494995823972914525503668320,-123170874720350822740403722107115200) else (27024657881094178199658372841218612,-151562009531658106684942351836683990))) else (if j.val < 4 then (-280277052552482570487532220194615945,-90634753646692162574597684198055271) else (if j.val < 5 then (166335764542548398177102826966240969,-151578338393256292880648054274311734) else (-156276445459391372861038528976593792,-126100926909307189671971224922381392)))) else (if j.val < 9 then (if j.val < 7 then (-451118289711268163538799987272382264,-15244986404094449247620042675170712) else (if j.val < 8 then (-414621186170326219042870244888122614,-34048869460994452870335767721077706) else (-330190593587517676400465500117591156,-71884854603882051311634559506796820))) else (if j.val < 10 then (-75395140453977370792752801142950759,-141119213428880586280223015766364551) else (if j.val < 11 then (-374587080013067791066042380600602434,-52963394254721567157693952969686606) else (-223164660439969349610997921064568998,-108898787466130467626301271247911970))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (817304429521667022324162891843282008,23791880140919287754022667198052680) else (if j.val < 2 then (383990100937065775386206838451094976,-126665832810841950890026827705828480) else (28975980101186490530118139649243694,-155986850852956052027557505794485352))) else (if j.val < 4 then (-278294899425598615162619471741109824,-92649101018490547492469771398763848) else (if j.val < 5 then (168700153876735085178888410021080577,-156075926956647589316391295464298149) else (-154536155545584631525985745324910776,-129472752128951818412230615304138378)))) else (if j.val < 9 then (if j.val < 7 then (-448025549245708665978591928039901272,-14539597590651744797442777985780272) else (if j.val < 8 then (-411855940082328313913519261104873541,-34005285678401336899254514532863677) else (-327989174357142884690110611472477176,-73205058965007903266289436993857616))) else (if j.val < 10 then (-73627289943822935517382040427653520,-145094149670404490173551671873693558) else (if j.val < 11 then (-372121346220104842590379645452394404,-53595882242692087568160903204517825) else (-221342897842901894568560713411933044,-111603603061559864210068737604536326)))))))) else (if kk.val < 31 then (if kk.val < 29 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (821176333081779956814618541853265298,25859484309189751545805092771572832) else (if j.val < 2 then (387123684769317362433627170096577072,-130075588436747219148885472524462240) else (30918525436346188065108055589642885,-160310710984880614953067955115224356))) else (if j.val < 4 then (-276317258031928171500808561684221395,-94550422742074588908720106678053741) else (if j.val < 5 then (171070221439984389862948882561711439,-160480536942936871300776203211853637) else (-152810519609690933958673109779022778,-132733503925754382656301112709605874)))) else (if j.val < 9 then (if j.val < 7 then (-444897196505490034978338444583603328,-13735143133848249881444166969567072) else (if j.val < 8 then (-409066534683640062588485028526224698,-33857364583996950465631806594502576) else (-325783968178203677357600219186249772,-74413786211624203744248177036960640))) else (if j.val < 10 then (-71874000271745777027033951365036490,-148961965681056751970328498810494940) else (if j.val < 11 then (-369642147968823412493881402749138898,-54119846940588771742970023776114474) else (-219532049030435310991076167688816716,-114195451928053733121141201075418620))))) else (if kk.val < 30 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (825103424357155413456615972787285260,28010307486302714748876639934230191) else (if j.val < 2 then (390285023589333273857709518368115904,-133402635999475101112502181587966592) else (32847397433489740055221919407514513,-164535500293968219270373512130513923))) else (if j.val < 4 then (-274348688656136495571903445548803144,-96340250747747439651943544150724928) else (if j.val < 5 then (173440977533895661673367393759852596,-164794367362581268036021753386644946) else (-151104223698620825603319002320442856,-135884753871644617193224442766618912)))) else (if j.val < 9 then (if j.val < 7 then (-441737905902510979089743773340887216,-12833671762679471414878614658430736) else (if j.val < 8 then (-406257570471573116945059034991176272,-33606969968773254034805491263086864) else (-323579517678947752451281727102612496,-75512635268675442998853749603317876))) else (if j.val < 10 then (-70140057639554615516702748353235414,-152724360523176299111541471120550891) else (if j.val < 11 then (-367154041479482802949724019384708468,-54537000258508919346372259898972646) else (-217736722825641228045747242353048455,-116675853536044671460629243924935763))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (829081055633531627072001531119181783,30241644003968448411354350468814559) else (if j.val < 2 then (393469360549146419919843000592212288,-136649672942648025006013368193254768) else (34757959980106256430927093662173402,-168663331188300852512050744601394902))) else (if j.val < 4 then (-272393480056831366592507639037431534,-98020325369717610503220909931149482) else (if j.val < 5 then (175807689256964746202531623849578199,-169019818970618535228690520450041021) else (-149421686210305739051282262880482112,-138928278626383153230455594312795164)))) else (if j.val < 9 then (if j.val < 7 then (-438552085112639812142726043260316352,-11837441454718132136278501198313776) else (if j.val < 8 then (-403433378547500676291241707932731355,-33256175620379654065142815912664801) else (-321380093637809659356497794502925632,-76503414568747081485050981242141352))) else (if j.val < 10 then (-68429983991046522659297519631135122,-156383236609844823075157898540767206) else (if j.val < 11 then (-364661311854348184659044067768989237,-54849264169475483905260910721600562) else (-215961257931643839841165853614905279,-119046534222944009575237068180785613))))))) else (if kk.val < 32 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (833104841371943530751721011850213643,32550609807004664734610044622886827) else (if j.val < 2 then (396672197710038644517145876694560800,-139819572437547246237781746229363104) else (36645840717828829024739816135744069,-172696490788556645521726275152652287))) else (if j.val < 4 then (-270455646137183965544554095074348549,-99592568225712309125250855864422839) else (if j.val < 5 then (178165883898857502615298584124590382,-173159466919804971892555159801119512) else (-147767054502896720422471829051244026,-141866032723203696921415756336711862)))) else (if j.val < 9 then (if j.val < 7 then (-435343871817362136808867958532526464,-10748892334030565525805193749773696) else (if j.val < 8 then (-400598017362504227979435928792060236,-32807238247601516705766203026510909) else (-319189691687306869741801239037265268,-77388114968542194853471918289502996))) else (if j.val < 10 then (-66748033597220546991936657401683480,-159940672417095535374732540345228084) else (if j.val < 11 then (-362167969800970010205373755771090096,-55058743644120818917555341931352640) else (-214209719573299646150150333390848979,-121309400032616018987711156621837719))))) else (if kk.val < 33 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (837170659100180019052385424765550835,34934168572493828472267124981023097) else (if j.val < 2 then (399889296980700933159436675606494624,-142915357182327516261290913995284512) else (38506932047934640349814994504084595,-176637414709841108716515900537922613))) else (if j.val < 4 then (-268538925029871393887884513836960048,-101059056222839427205553726996229312) else (if j.val < 5 then (180511349927048140064103543065064913,-177216034517888295155807705805810617) else (-146144203911838981883251908844033578,-144700122456217010755470794877098824)))) else (if j.val < 9 then (if j.val < 7 then (-432117132861642054588315678805672256,-9570620677508459347245733788670880) else (if j.val < 8 then (-397755271869045005036217298167991860,-32262571512360298684157200719169885) else (-317012031425728437133865962916999532,-78168883783877514531848282468072848))) else (if j.val < 10 then (-65098192053306985776743937420032946,-163398896318405024106637318762421076) else (if j.val < 11 then (-359677750775802326380832930871508742,-55167700692777021804564382075549239) else (-212485898544720136767982779160762574,-123466510666197830026124865046952598))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (841274648135053943052286067923579230,37389156557832773975392924819378306) else (if j.val < 2 then (403116678891783151272994934951179008,-145940174468716608945115617693884880) else (40337389979564458633064050133964641,-180488662117779134316790123541699724))) else (if j.val < 4 then (-266646780346427777201519207232874670,-102421996828808014790115343948840998) else (if j.val < 5 then (182840135806074849474277899680904800,-181192368266212661808672023409606000) else (-144556738926734382133597893366383910,-147432781054577938452245388358756506)))) else (if j.val < 9 then (if j.val < 7 then (-428875465581405770447629397707985568,-8305354186319888921051129332479024) else (if j.val < 8 then (-394908654849525108467560399975729346,-31624721341901335503253577965419036) else (-314850557705036120907686494705189112,-78848000089835814833494571691453380))) else (if j.val < 10 then (-63484177438146267871674235374536031,-166760261694372825187303005080405635) else (if j.val < 11 then (-357194116292807044249877090285019364,-55178529682903448604747302485391223) else (-210793312421066056576149678172289163,-125520054709639082063918016935161363))))))))) else (if kk.val < 40 then (if kk.val < 37 then (if kk.val < 35 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (845413206394999437444463576702869189,39912306057755504532307857066556319) else (if j.val < 2 then (406350619463551291242063609262161744,-148897272650159726834758881801455808) else (42133631062012838912935598630652743,-184252892177193040563671406967364784))) else (if j.val < 4 then (-264782404336855835234331923255635662,-103683704737823032846744137763581734) else (if j.val < 5 then (185148546916532997801171610563823620,-185091414293068999878086738168799774) else (-143007996286656595861083667349601958,-150066345242958197832898029296424138)))) else (if j.val < 9 then (if j.val < 7 then (-425622201040341555163157834735007568,-6955928657701338629938845948908848) else (if j.val < 8 then (-392061410151474141980660567419320878,-30896342623287895682854205009318754) else (-312708443825158432202050639570787228,-79427851423780276858919717818950084))) else (if j.val < 10 then (-61909443379962323574836199810953732,-170027223430905987337703132513998836) else (if j.val < 11 then (-354720257148327945081281410641320710,-55093734049222355096701896661252710) else (-209135208685215676815708690517090196,-127472326255866377074137534548057212))))) else (if kk.val < 36 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (849582985544965735929622509140622246,42500267375043914284071379436803578) else (if j.val < 2 then (409587645400550969185528173289595904,-151789979085773546995573777485388800) else (43892327657747291181528231037993864,-187932841996190907980288121569992012))) else (if j.val < 4 then (-262948722720122243579756000446015902,-104846580031793701505673503300354011) else (if j.val < 5 then (187433140795105155561460375339370088,-188916196264595519918024357327074824) else (-141501049736028140424504551626584340,-152603233292095559551396370487807132)))) else (if j.val < 9 then (if j.val < 7 then (-422360408938953681828833994480042744,-5525266137174028432252563667107896) else (if j.val < 8 then (-389216517599876966284163898903435050,-30080177391073319593598908722299822) else (-310588596397203035124173531479071252,-79910911966557699370548655347191500))) else (if j.val < 10 then (-60377183792372415777837597513670322,-173202315911110330811781169062714530) else (if j.val < 11 then (-352259098307023142143956393460005912,-54915904482667106919825206304052908) else (-207514569515777220229084339537414484,-129325703013860915983077737590706874))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (853780884706757376339088293491567131,45149629251440814476969739460618623) else (if j.val < 2 then (412824527863663344819029850172052448,-154621679632369413159837695289075840) else (45610401783491555587215960834471057,-191531306101826606465307034582642711))) else (if j.val < 4 then (-261148400945740372976691558354200706,-105913087872890067506604124895772354) else (if j.val < 5 then (189690720959514291706394755865424947,-192669794848154270388098044674231061) else (-140038716207559468470226481836504620,-155045924616931722380461532955049592)))) else (if j.val < 9 then (if j.val < 7 then (-419092903958665567923356118006411664,-4016354611890082745222842297637856) else (if j.val < 8 then (-386376699332820216229445643764125731,-29179034548385806823916280853006553) else (-308493661643246780960153120708751668,-80299722266021839418580556762580548))) else (if j.val < 10 then (-58890339032925360642266938997261595,-176288132549884267471844207273541163) else (if j.val < 11 then (-349813305236402213634112920341155289,-54647698673060116553260271500347522) else (-205934118012107654134902587385005440,-131082625958989256919783779799292667))))))) else (if kk.val < 38 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (858004042966469547475972274386224161,47856937731673665108783704078731835) else (if j.val < 2 then (416058275032949342675931429685857408,-157395799704067468727050310668957632) else (47285017752824727128589669096062274,-195051117498013758171928800740602336))) else (if j.val < 4 then (-259383851658478515181860089496987755,-106885739773903448427515056463882769) else (if j.val < 5 then (191918329525672180634413058975481052,-196355328740231487954712924883503639) else (-138623563214381251075910678778986900,-157396940940837291931212189764560220)))) else (if j.val < 9 then (if j.val < 7 then (-415822253305717365369492829626444616,-2432229271080127414799995215900104) else (if j.val < 8 then (-383544427354205668883640983086130278,-28195771160031556202343545032817957) else (-306426032896705757759377060971274596,-80596870540977978380536030217634684))) else (if j.val < 10 then (-57451603267326471292092654232679722,-179287306900219237994437254409967092) else (if j.val < 11 then (-347385291430755587600417967248890083,-54291822608539145508190705797104515) else (-204396325616898377005675170921318905,-132745580560840802667104424322860011))))) else (if kk.val < 39 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (862249830895084713624737841590352047,50618713447919979204839062323284071) else (if j.val < 2 then (419286123685714266929049839735081520,-160115786907534804453707517449686704) else (48913573829564068389424660946437379,-198495130294633657256874890478807504))) else (if j.val < 4 then (-257657243155157171476288174327781494,-107767076441707692331945254904531933) else (if j.val < 5 then (194113238834283683647099919196554957,-199975937273642452761084640686866243) else (-137257917222489322471915915614222478,-159658829044158745353711331763530586)))) else (if j.val < 9 then (if j.val < 7 then (-412550785257464955117795036426683088,-775955340506607586240083821357360) else (if j.val < 8 then (-380721932071189811961064182829482158,-27133275324039553300857794114844704) else (-304387859100627733250016963955466248,-80804975545945426007954575988861560))) else (if j.val < 10 then (-56063432821441560006073772558894497,-182202495336513898538254036715091842) else (if j.val < 11 then (-344977226940967303533050308392850988,-53851013456607293431575840733074278) else (-202903420534255589361759213183024067,-134317079582395209333279691140967647))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (866515841263512828336607595496508191,53431467350239321700279100037999579) else (if j.val < 2 then (422505529973501488173478381585460064,-162785095234909064796377495210840544) else (50493693087542601647415274472344412,-201866203901800265234122602199804416))) else (if j.val < 4 then (-255970508639635966979975206593732848,-108559652190156405861996624918316590) else (if j.val < 5 then (196272942284111299120537891787169623,-203534764588345313469115789570568608) else (-135943872829362641689491175277559236,-161834145071497151113784939940442988)))) else (if j.val < 9 then (if j.val < 7 then (-409280598498657358639200702066054032,949387518978189017852717351301872) else (if j.val < 8 then (-377911211637861334788364740846936070,-25994450598131809173641533244677648) else (-302381054098005289075990967650003784,-80926671008351236578773994734322792))) else (if j.val < 10 then (-54728055326827688623905531160921992,-185036361301690642520939632981968190) else (if j.val < 11 then (-342591047693685098443803629785316068,-53328024007821177784720503941190758) else (-201457396938546302782326235334510175,-135799647444958433311349211127201425)))))))) else (if kk.val < 43 then (if kk.val < 41 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (870799879153250574284347991425747448,56291714912814309830050074913890430) else (if j.val < 2 then (425714159595023809375133021919232080,-165407170786220759915912321791891872) else (52023213658443550161962530488457279,-205167188748486673000526516029588186))) else (if j.val < 4 then (-254325356089286889521195612966159266,-109266020866389734236101286031054045) else (if j.val < 5 then (198395144562143199748287354166387583,-207034945317651941187956223800158949) else (-134683302542257033041082076536439684,-163925440364699247944288361962816550)))) else (if j.val < 9 then (if j.val < 7 then (-406013572076797123011959839672817232,2740719298909174435147638129923544) else (if j.val < 8 then (-375114041905830931920587076021204074,-24782201945629154955639926066834000) else (-300407306537342165214209640125459076,-80964591586092028582137108040025804))) else (if j.val < 10 then (-53447479475769831318474806010193394,-187791561080132230038692161950976623) else (if j.val < 11 then (-340228465432081280790834292959695347,-52725608634622612442574183851608055) else (-200060024798428510236488062263672792,-137195806118032227945833872129735024))))) else (if kk.val < 42 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (875099951612722798338585787703109128,59195988862252665431747982004727746) else (if j.val < 2 then (428909877517732765374201703789426656,-167985438964062000143203374182584224) else (53500178540507658839627161255360584,-208400913483825618708551079303461160))) else (if j.val < 4 then (-252723278568695917210215789885332735,-109888723265226515193926699920190617) else (if j.val < 5 then (200477751420360475333226794543527198,-210479591766787103662972982542887158) else (-133477867010291382016413258354117750,-165935248777875900748632523532943912)))) else (if j.val < 9 then (if j.val < 7 then (-402751375807639371331345961643730680,4594972247376005510281763980914952) else (if j.val < 8 then (-372331986830715803545094865581579673,-23499423166179727745403624886702559) else (-298468090233080692138009354584342504,-80921360301854141675043460500146576))) else (if j.val < 10 then (-52223505220824108692467285585042738,-190470731053919430454845477913670035) else (if j.val < 11 then (-337890978099714463461906400249590126,-52046510737274647155179925661158014) else (-198712860148640075117306609932847649,-138508062491692370113797249475764726))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (879414257018528286685010203426418024,62140850489709103743081535192904180) else (if j.val < 2 then (432090737400168462309430316578808784,-170523293085762122101790671025557008) else (54922825104675942076046862939104578,-211570173593356732036573167337978802))) else (if j.val < 4 then (-251165564849445999288523394601451267,-110430275958072274207952918779765308) else (if j.val < 5 then (202518859157302099349176271009894065,-213871782500847279005941651193454691) else (-132329025554608533068573746336464554,-167866075415935642612951703742194590)))) else (if j.val < 9 then (if j.val < 7 then (-399495480976897389009678314809473680,6509102063466660575409063491786064) else (if j.val < 8 then (-369566409179494911633904987161469676,-22148985736433896472372855600523732) else (-296564674820778923916488900283143548,-80799577397002249051811641627483676))) else (if j.val < 10 then (-51057734278421565108230228332968204,-193076476373623081813353518728682428) else (if j.val < 11 then (-335579880533637904442446096111588002,-51293451596120685819917383698592404) else (-197417255660434279718365733739769682,-139738897158827412993439616892654256))))))) else (if kk.val < 44 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (883741174262883771753317595508637535,65122899618797904212680964264085280) else (if j.val < 2 then (435254970848871480653584167953282736,-173024084346836616102173644181575392) else (56289574432957398714266102712827888,-214677721368513869993645893822951967))) else (if j.val < 4 then (-249653310193791515640703432270385105,-110893161471736653677919344830276871) else (if j.val < 5 then (204516743932499362404042403972603852,-217214552281002643023038418757979552) else (-131238046860689587414108994147970702,-169720386711668613263378824893267094)))) else (if j.val < 9 then (if j.val < 7 then (-396247171223587817410052665925873824,8480097738382115020383187299410960) else (if j.val < 8 then (-366818481406898896373711483480982134,-20733729000114658084328165195278290) else (-294698136587051556723037994215169764,-80601810532200541591290968867864048))) else (if j.val < 10 then (-49951580791119179859123219277140104,-195611360981482255082043785815849968) else (if j.val < 11 then (-333296275323852060817183936171347976,-50469120579003594675464176363742931) else (-196174371381950679198993560037772901,-140890754561912779721528896943300161))))) else (if kk.val < 45 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (888079251888984491820808446367294424,68138783298719507320606749423946744) else (if j.val < 2 then (438400976624052892415614369454444544,-175491113053080245778641214899884032) else (57599020611762851105056777014488889,-217726257148650436166430718768663775))) else (if j.val < 4 then (-248187427194940265200301507106498228,-111279819741502315445389939138701232) else (if j.val < 5 then (206469851033622245749598724118042024,-220510883282026373876148104624553112) else (-130206019729578208131483818285961556,-171500601794329574539694164372909920)))) else (if j.val < 9 then (if j.val < 7 then (-393007553469897030906886844994536064,10504990133131989852818964733785824) else (if j.val < 8 then (-364089196592810866321025807482863902,-19256451628504411421399819060444738) else (-292869369351772231809792246561037312,-80330586263181054752921244542570752))) else (if j.val < 10 then (-48906282043285721648723366758025554,-198077898913726383012255495011481682) else (if j.val < 11 then (-331041083730132282972350093766544202,-49576166618894275075060815284849845) else (-194985185528580568768391608263153536,-141966034400560733494901791936851808))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (892427197276451507989867177941708276,71185203311581432074567556996590310) else (if j.val < 2 then (441527309890444365812844083951252880,-177927621049220509664555748955928112) else (58849920073502178401437515300877077,-220718421764305893709867999433050408))) else (if j.val < 4 then (-246768656572390701090239212295297478,-111592640758714052271924906642782349) else (if j.val < 5 then (208376784186337362875271564077219276,-223763697495527995060918874107746268) else (-129233863776313047307215052762904950,-173209085041570539103136507971546746)))) else (if j.val < 9 then (if j.val < 7 then (-389777568807283275733528761812499680,12580859359281525257582332408647184) else (if j.val < 8 then (-361379379326053978243109376794918907,-17719904272228549953132953037053991) else (-291079095304885780938816884328124064,-79988382708144843954547695836035776))) else (if j.val < 10 then (-47922909133906950806869256143408344,-200478546794548918114023152655829445) else (if j.val < 11 then (-328815056550654900437867209686037906,-48617190882118971960228111646634502) else (-193850505228963070127915840443094030,-142967084245134930032201044165074464))))))))))) else (if kk.val < 69 then (if kk.val < 57 then (if kk.val < 51 then (if kk.val < 48 then (if kk.val < 47 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (896783865958807886727009891141105459,74258922561551198438439668103618997) else (if j.val < 2 then (444632671604746614380069986909951920,-180336785254771727794210391089189248) else (60041181071486843676997135374721084,-223656790084155932970648094172248276))) else (if j.val < 4 then (-245397577829021384065477095018393504,-111833958331671703000953213666016452) else (if j.val < 5 then (210236295009197998746876617086645824,-226975850249073143346979718504793808) else (-128322339995625909612924081767569388,-174848139747831366301485121407757844)))) else (if j.val < 9 then (if j.val < 7 then (-386558003251995210634409893936619552,14704841054568203469733818801641376) else (if j.val < 8 then (-358689696464574711984714479815846424,-16126783321834468622810647431134678) else (-289327875715179245994164801112985616,-79577623325571820411186164154309792))) else (if j.val < 10 then (-47002377500310590172575522504610526,-202815697443970090476333628473918892) else (if j.val < 11 then (-326618784862807928072486092002895650,-47594740549374447548321746510159652) else (-192770977135103813003263014159013243,-143896193256651471322694535204322608))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (901148251144002791541692620837236105,77356770442960536052519016020371725) else (if j.val < 2 then (447715898114397228022113147227755968,-182721712226271592224124505178458928) else (61171853365466873797436292574924090,-226543865599220048119992140401297123))) else (if j.val < 4 then (-244074619711169918490277851900064914,-112006044871686731752143628201680246) else (if j.val < 5 then (212047272670139051664623888585909715,-230150124760115919657272837037081739) else (-127472061115581971457675967337586144,-176420002827147973490548929117545144)))) else (if j.val < 9 then (if j.val < 7 then (-383349498296946281897492057488646768,16874131629438621621755040306641264) else (if j.val < 8 then (-356020667687122640456426616617499001,-14479725699855815150785767922669373) else (-287616121428178111244094143416418592,-79100671724196426487035076017221448))) else (if j.val < 10 then (-46145457247505454422226657406772961,-205091674520192653664076932581268392) else (if j.val < 11 then (-324452710559704681161991626398583152,-46511303622294533107259538058227296) else (-191747097829314261768284248844025787,-144755586937049771139508849024940011)))))) else (if kk.val < 49 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (905519473506401343609027771990139089,80475647266911183696763717406679460) else (if j.val < 2 then (450775951017523748341161287210269824,-185085433671973828797755810132267232) else (62241118180323676254230081618314987,-229382075951035100659114590039588934))) else (if j.val < 4 then (-242800070392108770563198001143406732,-112111107127663753884787404023773750) else (if j.val < 5 then (213808733815247040302408938538258259,-233289227623347073100016542120796537) else (-126683501691392839409807446592507410,-177926840459382655783030025836391230)))) else (if j.val < 9 then (if j.val < 7 then (-380152561197570686525452336042333200,19085992572106400072660248824764144) else (if j.val < 8 then (-353372675781830601027135812812850484,-12781304587038960072562387926544124) else (-285944103101375848245690535410204872,-78559827410876113140594935338317628))) else (if j.val < 10 then (-45352783199699604442571257099131680,-207308728102629535624223945585947886) else (if j.val < 11 then (-322317136617293819102129342446115008,-45369304672908846235505671307449375) else (-190779223960979850858991250340804454,-145547422832314395126491378831925206))))) else (if kk.val < 50 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (909896771290214811621354961626826534,83612527820905380781859478838190984) else (if j.val < 2 then (453811907345364392432936320379971296,-187430902817668835744328062531233056) else (63248278474978581268545980064083962,-232173769327451388018241874167859492))) else (if j.val < 4 then (-241574087356135260694755507476559567,-112151282784241157191109170351212809) else (if j.val < 5 then (215519812813346494821144529795314794,-236395785169613892222448709352941027) else (-125957007877561126305412416142861626,-179370744604210270104337604172997158)))) else (if j.val < 9 then (if j.val < 7 then (-376967574944791103800401951730723552,21337753894713553219508194364617440) else (if j.val < 8 then (-350745976621659722404837744031488855,-11034026019378659311194126674389429) else (-284311961130894204011589678994097380,-77957322408036790589532461655517532))) else (if j.val < 10 then (-44624864638904133372291668371525828,-209469031146077079139977928841161048) else (if j.val < 11 then (-320212237054548174402554736094189680,-44171101456953479545834628288828068) else (-189867582068320319590676428481279973,-146273787090237206689661694330693337))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (914279490769708335151409027876297767,86764464151697273356922011685305851) else (if j.val < 2 then (456822950097270179484940617570035712,-189760991566933184194182664138225056) else (64192749571613968554419515341707441,-234921211639899585906290968496173742))) else (if j.val < 4 then (-240396706914022002180778777112002056,-112128637848464864010846826188140728) else (if j.val < 5 then (217179752358644719076626266743100965,-239472340611517805486709415116058722) else (-125292806845585430037839762366332816,-180753730297102399355494494341439704)))) else (if j.val < 9 then (if j.val < 7 then (-373794807885222965089370324738941216,23626816795579564151074534467099952) else (if j.val < 8 then (-348140708790285346189082033737484296,-9240326257293605571078369794509148) else (-282719715219728501914630900342648104,-77295318652575202176570835503282872))) else (if j.val < 10 then (-43962094685128612844026117659719760,-211574676720329139386924164596568876) else (if j.val < 11 then (-318138066539559913047461527068796065,-42918982308536126999384654892265139) else (-189012278050571320986877604385874386,-146936691813343467169042710635215724)))))))) else (if kk.val < 54 then (if kk.val < 52 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (918667077091805236463760906389037448,89928587637863440648999196947489351) else (if j.val < 2 then (459808359162480577950231785300992848,-192078488359126788188470559397917040) else (65074050176351796291614410169950960,-237626584415678552459769521064645716))) else (if j.val < 4 then (-239267853346081117380694037522199748,-112045164736591552728589335924142468) else (if j.val < 5 then (218787894458800066897788940543524658,-242521351895495026620611606889422528) else (-124691015818095823298127851357367712,-182077733663579410176963115416280016)))) else (if j.val < 9 then (if j.val < 7 then (-370634422958272609443653229867281568,25950655616574272625724266110963384) else (if j.val < 8 then (-345556902821793744734490131333353192,-7402569873529742864731670818976546) else (-281167273564607831387309046297777484,-76575906101912375568713335383794036))) else (if j.val < 10 then (-43364759292686703127400627089451688,-213627675959487640435871096424490228) else (if j.val < 11 then (-316094569610517380191013007739249146,-41615164246255431177619198459324682) else (-188213306249988197558427215027114843,-147538073118122275322378155068027059))))) else (if kk.val < 53 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (923059065526978095112345127389862455,93102110431132882314428830793583372) else (if j.val < 2 then (462767502648284827918117647796795392,-194386096672975464212540929290448800) else (65891793797245019017495047853730023,-240291983328063283059048475391211561))) else (if j.val < 4 then (-238187347634952110611306971195250165,-111902781008418385003379695793406031) else (if j.val < 5 then (220343671834304898879006138725836431,-245545190186167619021978190734382599) else (-124151650695291410895702425083654240,-183344610565501776414479954672783760)))) else (if j.val < 9 then (if j.val < 7 then (-367486486532541411119753049329925344,28306819164089875079418041376825080) else (if j.val < 8 then (-342994490037470779407049397629878712,-5523048460245992603539115367716630) else (-279654441641861676225165550096775956,-75801101476116328277370281718347964))) else (if j.val < 10 then (-42833045838483104977652109951261822,-215629956652644005087375146086895476) else (if j.val < 11 then (-314081589498865495231794122381610769,-40261791704427643655508814143525893) else (-187470558135899453807196146848852565,-148079789832775292215558855831140551))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (927455073138446463416643046675750912,96282326330758349664860976383570031) else (if j.val < 2 then (465699828629990256487218804131892480,-196686434083456962263665336242367104) else (66645680595019153347615898123251244,-242919417288913164919057683320035408))) else (if j.val < 4 then (-237154915784464847717324658073753822,-111703328659547601956475568909380252) else (if j.val < 5 then (221846599734968931824821061125369869,-248546138928561407960385709667889915) else (-123674634260855422876826647850828464,-184556135819427575516537219479900442)))) else (if j.val < 9 then (if j.val < 7 then (-364350976819132685209567244548459784,30692931474345311385239514146924480) else (if j.val < 8 then (-340453310968433257624127418678279231,-3603979911365228135371005237611263) else (-278180930572183536737825631786911660,-74972847565154053734704078184297668))) else (if j.val < 10 then (-42367051288413386199256825311542153,-217583362397895485054327115607188271) else (if j.val < 11 then (-312098876529420341293288885552618778,-38860935840921927603690132718699470) else (-186783830557990989047115577330880618,-148563622758976432632903451989818790))))))) else (if kk.val < 55 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (931854790881366821317532081873448139,99466611160492614529902867827789935) else (if j.val < 2 then (468604857333063911017476163422073056,-198982031830408281536747154864241440) else (67335489660329383938585714876539342,-245510808053032340152826210014244510))) else (if j.val < 4 then (-236170196706083465052494115687252234,-111448573922351725022615688282633552) else (if j.val < 5 then (223296268191727508093233053063333982,-251526393400871489756083888030847792) else (-123259803960414675238706426499847466,-185714002916451987712359690832638230)))) else (if j.val < 9 then (if j.val < 7 then (-361227791861613362606915133393242200,33106692070426225265970706612012344) else (if j.val < 8 then (-337933123346996466898884154709472995,-1647508201722441608609446615649141) else (-276746365058997395365626936380238600,-74093013040897204699634138823209160))) else (if j.val < 10 then (-41966789927606609449056390899361847,-219489652264815873670877118628740855) else (if j.val < 11 then (-310146096096938737394079428269686132,-37414594334690670553674893985812256) else (-186152833582761888321138824557016809,-148991274444343297830956962561898020))))) else (if kk.val < 56 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (936257976131497083437104490870671352,102652422704914314199137389795794900) else (if j.val < 2 then (471482173748171455989152701904739408,-201275334826076984911685134678334352) else (67961071725806850611876973698120302,-248067990262460875706034360703479425))) else (if j.val < 4 then (-235232749676336299049818326811326831,-111140207505282056666624376322358694) else (if j.val < 5 then (224692334702172468192888299876855924,-254488060721468650528311240892491888) else (-122906919238796349697248599507870540,-186819824188730499843580353929324070)))) else (if j.val < 9 then (if j.val < 7 then (-358116757092555581973846682473405232,35545875786164874797412953147077872) else (if j.val < 8 then (-335433609669311910248156594781307033,344296398675083522273890833974364) else (-275350290898557010993720458710604704,-73163392707189690423351119497567144))) else (if j.val < 10 then (-41632200670775187535580855341802872,-221350500903286058502333300329107472) else (if j.val < 11 then (-308222836211993593912267299907260709,-35924691631692012861074512512426237) else (-185577197890250067929115824661988275,-149364369393431279121484935703611453))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (940664445652856500830132762567584616,105837300259792357865172581314826408) else (if j.val < 2 then (474331420674504267483433504453576032,-203568702042741360109414091333250144) else (68522342311541807300147523634547754,-250592711878329049585435976673434710))) else (if j.val < 4 then (-234342061365876348997173821834471633,-110779845222478675562636467149778946) else (if j.val < 5 then (226034517347225215535258833065773699,-257433160234836431513312878072557478) else (-122615668460500114365893379652178542,-187875131365913077742668638932209780)))) else (if j.val < 9 then (if j.val < 7 then (-355017632463717054832872210462762496,38008332201722130664266402096654832) else (if j.val < 8 then (-332954384333039779775035179846752448,2369436720359861553574038877380870) else (-273992182059714651815429776592136120,-72185708136669270025652539042811536))) else (if j.val < 10 then (-41363153923701516001262671153639554,-223167499036146366056144666225863835) else (if j.val < 11 then (-306328614615158463036065206042467761,-34393079571704655517892439383637901) else (-185056481745846232623864670104006684,-149684454666883168269806528415662536))))))))) else (if kk.val < 63 then (if kk.val < 60 then (if kk.val < 58 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (945074068980269344112820684755254141,109018863856656842188378347019811960) else (if j.val < 2 then (477152292197979422584843374694777392,-205864407240748865677050669947532816) else (69019275297615241839159545300398586,-253086634951269545022396856846086951))) else (if j.val < 4 then (-233497552445072543660906565082101270,-110369028956678941854180936970483317) else (if j.val < 5 then (227322588339511372079966037441322172,-260363624233038440765600119684490087) else (-122385675391773880796457312146670240,-188881376462490464791517061059631752)))) else (if j.val < 9 then (if j.val < 7 then (-351930119151527135609488639130541776,40491984757029344389552155337912976) else (if j.val < 8 then (-330495000345455198102532028593296540,4425987763997479230135995325341330) else (-272671447337730220843671096293598732,-71161608639744356473607682795891044))) else (if j.val < 10 then (-41159458029723754168786956920867506,-224942154292051440245145219344702284) else (if j.val < 11 then (-304462885473152914240519796205657160,-32821538345288046902606651232485810) else (-184590177545704283096874834535012026,-149953000820503416692738602629288890))))) else (if kk.val < 59 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (949486762228510726529145228001348300,112194813189943381749470644631061368) else (if j.val < 2 then (479944527577910709058118644671426720,-208164639975027532896697531737196560) else (69451896916029888433018772220511323,-255551336678194519648980924768088266))) else (if j.val < 4 then (-232698583773533082202567908268054762,-109909227906974935946338679101719905) else (if j.val < 5 then (228556367988911296841504048946145870,-263281298971541839343959737222688486) else (-122216505272744987673556141600965978,-189839932961191955913234162801128592)))) else (if j.val < 9 then (if j.val < 7 then (-348853865844065212220250994415220312,42994829567540593420250283792966096) else (if j.val < 8 then (-328054955623177693594164386646630826,6512095479697433975026180173343912) else (-271387436601687209071780983648211672,-70092672523908198918230845967635776))) else (if j.val < 10 then (-41020865294558135615980656958911850,-226675892328959026629312115540071120) else (if j.val < 11 then (-302625045660681272858028640267018132,-31211777741993922926186558509461399) else (-184177717941046381495503596358176888,-150171403126470985492673972603262932))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (953902482303410478118656481825076270,115362926320707121047941801876017334) else (if j.val < 2 then (482707905556488336418673372775697584,-210471506852198666982439232916296208) else (69820280156027668837984027341815443,-257988310710137224507742118893140556))) else (if j.val < 4 then (-231944462179265781040493627210073264,-109401840087323751693208960745502312) else (if j.val < 5 then (229735719073381237758745325780230526,-266187945922761238801870729715052434) else (-122107670475852262663205991379703124,-190752097237315349171432405926017796)))) else (if j.val < 9 then (if j.val < 7 then (-345788474628956531075133429539658416,45514934014769504435517203021144800) else (if j.val < 8 then (-325633698880957152922729149374828812,8625975312724729224881042767431300) else (-270139446626679359272924615866185368,-68980408590819927754966884184827700))) else (if j.val < 10 then (-40947077599798728268801322315521084,-228370058196062161578929452040821680) else (if j.val < 11 then (-300814440629848967206178915986168374,-29565438635516629760842556719950508) else (-183818481564165796706909011482021634,-150340983044292432857684157858289082))))))) else (if kk.val < 61 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (958321221508028336176202891996745503,118521058161151188662212215454640187) else (if j.val < 2 then (485442239046833145268194363174115584,-212787032986816229495400261896757504) else (70124539554279234408806787328837462,-260398968658441032795848731554373570))) else (if j.val < 4 then (-231234445857224813870402021279632229,-108848194021265638308986677637090287) else (if j.val < 5 then (230860541612515645719363368944806149,-269085243237605785721792154410875025) else (-122058635777225315016994379493705860,-191619090193346912203135646149746540)))) else (if j.val < 9 then (if j.val < 7 then (-342733506482722710598769604960346528,48050435122430238173965528138031904) else (if j.val < 8 then (-323230635131796776335356298270442063,10765910540667309521929049276483983) else (-268926726539476843176461389322892280,-67826257839285698157647331266942944))) else (if j.val < 10 then (-40937751624758059686681376672260684,-230025917914181761061227490118909354) else (if j.val < 11 then (-299030369897806050980673017602753834,-27884094673846658884729059898156218) else (-183511798355540886113884889004098721,-150462989898543269019322124249834283))))) else (if kk.val < 62 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (962662889450746387726099385275038040,121701599437664781196798874093815396) else (if j.val < 2 then (488078017606076308602764084587879404,-215081830565439460635876575229962424) else (70312239822080941384798728768573752,-262758659248810544125268370286028608))) else (if j.val < 4 then (-230599249952966323413707397194306341,-108231421244777143356772576446397812) else (if j.val < 5 then (231870490663385078240536116049863296,-271946270470569744322228489141953728) else (-122109266393031392954638836415815308,-192420411279077244677995378203408473)))) else (if j.val < 9 then (if j.val < 7 then (-339708239451763337681786187917412752,50612455447686929966781429733365872) else (if j.val < 8 then (-320867244151923823885455105809632510,12944282844207881823838696999150660) else (-267776404305064426310036919552015520,-66614971642116854463751712447388768))) else (if j.val < 10 then (-41038543624498302847461866111748912,-231620958763683292109319733132904812) else (if j.val < 11 then (-297296908551434817736972161287129224,-26153990993264108620781669479817296) else (-183292593832679185182792395611748876,-150518805097671808748743097238584056))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (967087204979305687316728117857056489,124835161242407031456864016059084426) else (if j.val < 2 then (490753362112308158528679969230622582,-217419069498188347959317575399267404) else (70488441417627096951035875276103960,-265119508274061760454249594898027720))) else (if j.val < 4 then (-229975170033200380384418751740111088,-107588256223743958336704272868026536) else (if j.val < 5 then (232885715319356578585156071319350720,-274828359261418389371316231033410240) else (-122178251829176433276935675879194014,-193199548896953609359370649704251264)))) else (if j.val < 9 then (if j.val < 7 then (-336672700753930289863948671698648561,53173919840092163238943791315180753) else (if j.val < 8 then (-318498686499284036842418348074539794,15131978181963504019979157538392100) else (-266631900412445909742182340326039808,-65380456915980542368429433817548736))) else (if j.val < 10 then (-41157193137925987172180026568134255,-233202716305857366867173202651941151) else (if j.val < 11 then (-295563719136311869182709252296822500,-24406507536853429274549199292311664) else (-183088989551419303298585588842147050,-150548338479874029365791119424232118)))))))) else (if kk.val < 66 then (if kk.val < 64 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (971514699549266224949090882160225504,127952792612695683855096624860124784) else (if j.val < 2 then (493399276509752324469590237562146010,-219770534041025218304339313542381646) else (70601081778865419006256837988466184,-267457773006199839209035896817577412))) else (if j.val < 4 then (-229392713954638867063110839174050193,-106902403813824881835447080915642297) else (if j.val < 5 then (233846305323857051304775877207793280,-277705617619357101044241604982942208) else (-122305178953924494909459551085792396,-193936721854338138131716166500269076)))) else (if j.val < 9 then (if j.val < 7 then (-333646061074106791706119823659860564,55745602068853671935311427085979930) else (if j.val < 8 then (-316146313792486724580200685775246664,17340978860297723010117563753863828) else (-265520165045746558100767676390726464,-64107975734637099733621657062775392))) else (if j.val < 10 then (-41339034644233924648607255352062532,-234749484837755230801317479095505588) else (if j.val < 11 then (-293854725204145240489691721207493204,-22628342517649376483021952005614240) else (-182935670464729617941807681089542750,-150533613721969965088830670454700634))))) else (if kk.val < 65 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (975945461934460259414588995680973271,131052638133844376366587991831017623) else (if j.val < 2 then (496015666053527118291249865826276526,-222137940669069045264531879366571812) else (70650398061478698242612236943512192,-269774554933329319816951860918733136))) else (if j.val < 4 then (-228850991265057837500510734465867067,-106174934555314243339872265285772189) else (if j.val < 5 then (234752265928728056922935863326200832,-280579407870134982067219901802488576) else (-122489366630248734736216174762320853,-194632868471840057364261334998820047)))) else (if j.val < 9 then (if j.val < 7 then (-330627764065920686298629710707795027,58325898616099102769805727294762620) else (if j.val < 8 then (-313809403402392592496018703663803435,19569819949137124099238987694745152) else (-264440303251304441340839260159335360,-62798717884198447869040195162657888))) else (if j.val < 10 then (-41583587905037693085033078317498926,-236262232964452676776427331345356202) else (if j.val < 11 then (-292169089470622378306758331861051046,-20820820520450087769356740078888564) else (-182831816940681294323615917701767694,-150475611343021932953051543160237758))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (980379594744812570959182825479033455,134132909762117469908117198605309469) else (if j.val < 2 then (498602449071403324290231206720844468,-224522933616634983473679719602382922) else (70636648367973985388794021569922792,-272070883064085045943340770850272640))) else (if j.val < 4 then (-228349084483335362726079436274652882,-105406859966154560011184540175862296) else (if j.val < 5 then (235603618903797802391530063829874880,-283451018311556153616678716994031616) else (-122730107085312485030917572840035894,-195288861765248142000688204998394032)))) else (if j.val < 9 then (if j.val < 7 then (-327617234381755436200755626160893885,60913265607453161000113026077564143) else (if j.val < 8 then (-311487211156848358525962034286900118,21817094136219611546346656352890328) else (-263391394316708825216824845684610048,-61453815816122866006777529306237952))) else (if j.val < 10 then (-41890348185243309298663847048138116,-237741860148763805795781303939601951) else (if j.val < 11 then (-290505950791003302129891969456597656,-18985209277555719934210825591562212) else (-182776581940444977529839863515326284,-150375250093512229714128750733343724))))))) else (if kk.val < 67 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (984817211067901328807900766814145110,137191884732240412107235082754631676) else (if j.val < 2 then (501159553704544866252049049873270328,-226927086922154552644664040722612022) else (70560108594828556721834114729747776,-274347716050253654300349292820474968))) else (if j.val < 4 then (-227886052472497247236970213366149897,-104599134839016947583235775260630064) else (if j.val < 5 then (236400399351836191570794438092856576,-286321665281062738787713254537579008) else (-123026669146651957733951324550474888,-195905511692080391476590039548310758)))) else (if j.val < 9 then (if j.val < 7 then (-324613881142929776225595880664484701,63506216617345454403784547343644809) else (if j.val < 8 then (-309178974819398974549826031719950544,24081449485988584192301782616247618) else (-262372495192455632660783880132237760,-60074346938005799855867544394296320))) else (if j.val < 10 then (-42258789437198495911796408369203151,-239189198895595075953125846089996101) else (if j.val < 11 then (-288864427624932512665722660911769372,-17122721947067188100494322265973456) else (-182769094324182939050320484619609994,-150233389240599980640541036140657500))))) else (if kk.val < 68 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (989258431393023645999884284778649776,140227903445746806381840417398270336) else (if j.val < 2 then (503686914920825183191475653828264710,-229351906508049445809367157486656800) else (70421069549775976423079088771235688,-276605944337905764778454622280282524))) else (if j.val < 4 then (-227460933531648413209931696382159067,-103752659567382463255187341368851777) else (if j.val < 5 then (237142652802303492088673587451799808,-289192495243970842086161989215663616) else (-123378301203147091936161383607978627,-196483567424825680737018947913133675)))) else (if j.val < 9 then (if j.val < 7 then (-321617101128730808082130016418655956,66103320449430680986210130583655159) else (if j.val < 8 then (-306883917295092241470509057853238968,26361587180658103265951248059681806) else (-261382643646128751304541524713136192,-58661335934177625457270538745726912))) else (if j.val < 10 then (-42688367204623134541100499403091832,-240605016969768966423623110286990211) else (if j.val < 11 then (-287243621226856573949957872603076436,-15234519407657084132999130355152956) else (-182808461876766696337605301523566926,-150050830872073573826505518340154170))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (993703380791565100201106806751042124,143239367348519144852326361919876060) else (if j.val < 2 then (506184471800064977984568499408466208,-231798832257839859736425420335517192) else (70219834336673589525852384832314076,-278846392325834295294597934177804812))) else (if j.val < 4 then (-227072748237655153043282015742693281,-102868282476873852232545098409556675) else (if j.val < 5 then (237830432577686759635633697198609216,-292064586893839184199751623392070144) else (-123784233899980695700206398010340833,-197023719631253488571767336654271341)))) else (if j.val < 9 then (if j.val < 7 then (-318626281711646656476135077398995908,68703198921849123579827776493910686) else (if j.val < 8 then (-304601249572206099590854251265777405,28656259251972281064391663599482995) else (-260420861152801137916647839143319488,-57215757089224765702757884936954368))) else (if j.val < 10 then (-43178521261334576061357305326134378,-241990019623301665087044410441389422) else (if j.val < 11 then (-285642618574163469883536739626651680,-13321712558352145431056106980290664) else (-182893774075032220643871784866313190,-149828322220552885091484989647653394)))))))))) else (if kk.val < 80 then (if kk.val < 74 then (if kk.val < 71 then (if kk.val < 70 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (998152186350643933528790236337694765,146224736821977845107326901282261599) else (if j.val < 2 then (508652165067102972203422708158509712,-234269240087981429349893195950736340) else (69956715987146543461353757866435672,-281069820520964803214089065331705800))) else (if j.val < 4 then (-226720502028206792221594489915138568,-101946802148409280531816549146292749) else (if j.val < 5 then (238463797396806659757911376903893440,-294938953246048980399825037520012096) else (-124243682593908193526017103761321173,-197526602754231397838661955848168491)))) else (if j.val < 9 then (if j.val < 7 then (-315640803535334259409552818690679115,71304524652957605776461144367918979) else (if j.val < 8 then (-302330173421652680955234787962119985,30964266328611210423060148885583864) else (-259486155544531409031703353360045920,-55738536606769583396077785564738464))) else (if j.val < 10 then (-43728678012988470786859536720298042,-243344851815933702634050005706512296) else (if j.val < 11 then (-284060495053899231437486582192086714,-11385364612955387157229009197460274) else (-183024104611352282086039427724622906,-149566557969072256172474920269811686))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1002604974836348951226344027945960809,149182529090696514167387480936059969) else (if j.val < 2 then (511089934854213180194073503742887400,-236764444008878099082879443552627256) else (69632035325688025612388228431999136,-283276927678996283563053746604647488))) else (if j.val < 4 then (-226403187571187792293496227761707854,-100988969727504158797674707932474904) else (if j.val < 5 then (239042809221290069414439078122565760,-297816543718258403837973949416560128) else (-124755849573812446053770368200204512,-197992797277578115970795497011205978)))) else (if j.val < 9 then (if j.val < 7 then (-312660042979671924598512789428350848,73906018871828827038517303055081998) else (if j.val < 8 then (-300069883868886869547167875798677766,33284455397555862621198017448589828) else (-258577523427908945265219184257004416,-54230554905963933871133830272023104))) else (if j.val < 10 then (-44338252652411028518617190390712653,-244670100429020775636334705047115425) else (if j.val < 11 then (-282496316920654357671744970278991810,-9426493373585827263587031528964346) else (-183198513686152879110151897977386640,-149266182553977932741378818712422194)))))) else (if kk.val < 72 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1007061870570591977616876820409693339,152111316159770474132599470245468177) else (if j.val < 2 then (513497718675220564411788182771030394,-239285698153221781593706208609794266) else (69246119049581975235583864270526736,-285468352924528337919391250343623120))) else (if j.val < 4 then (-226119786909863775798123808743251261,-99995491210046277505641521718538173) else (if j.val < 5 then (239567531311234623109404764356416256,-300698246185133426716434285717006592) else (-125319926068196458087345216620434573,-198422831965956513505764455735947875)))) else (if j.val < 9 then (if j.val < 7 then (-309683374397133545022201385952697730,76506449256427372926726692582549742) else (if j.val < 8 then (-297819571452712206202194033883728072,35615717600270081454508740777283939) else (-257693952395857357147201542159039744,-52692648899014020441957193492403072))) else (if j.val < 10 then (-45006651113976378628278774355141426,-245966296453945268245939580114820016) else (if j.val < 11 then (-280949143541570195467211156711473488,-7446073475270463876720803987257704) else (-183416050088166058400400183554221324,-148927792438687643583578164338808628))))) else (if kk.val < 73 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1011522993511141014592658107275434711,155009722784982139934042044989348936) else (if j.val < 2 then (515875449611109190946548636849908288,-241834198771196005300629515244682560) else (68799298010750466672796472547777936,-287644677837918349834543606471120448))) else (if j.val < 4 then (-225869273420978969060986250646344536,-98967029688312206100901023810507672) else (if j.val < 5 then (240038026487929090469961345546418240,-303584888997492708293865371547096704) else (-125935094055651749405926559950990868,-198817186076267808067521577913601862)))) else (if j.val < 9 then (if j.val < 7 then (-306710172159602644908250657570614828,79104627811886449208874116324482372) else (if j.val < 8 then (-295578424283713469370681376789559875,37956986060204956231370824981851162) else (-256834423035510389619406216526969376,-51125614221171857959633767024534560))) else (if j.val < 10 then (-45733271817117743310639173464061147,-247233917141267371908126683559489989) else (if j.val < 11 then (-279418029445211025822278817070758666,-5445038595305431401194235207894928) else (-183675753077151609780113169299083522,-148551938351740886831675864499826320))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1015988457517242377269014250926993606,157876424494879048543340838863928486) else (if j.val < 2 then (518223054681665409777842432337415188,-244411086182256080395345366731368916) else (68291905683924497908079634003484328,-289806428500616711262716393480683864))) else (if j.val < 4 then (-225650613578403504820482583732968188,-97904207558195411677818660898629512) else (if j.val < 5 then (240454355582893968810062254133454080,-306477242966137329716247924721131776) else (-126600527888370360647437124469079422,-199176291524843913892471204732399506)))) else (if j.val < 9 then (if j.val < 7 then (-303739812517436814136048966296280314,81699408793908587993877294176633610) else (if j.val < 8 then (-293345629920347816969603773208224739,40307233763123807995895873477390620) else (-255997910755891577278206964644566208,-49530207430872305503827955009990240))) else (if j.val < 10 then (-46517507231306511654998496656549391,-248473388123769782780661229893503469) else (if j.val < 11 then (-277902026184123346649990405218664384,-3424283616586380131739923746428720) else (-183976654080547288365646330799438780,-148139127491433417278353791011047990)))))))) else (if kk.val < 77 then (if kk.val < 75 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1020458368789327681750894856873109911,160710145653820390480906939545123551) else (if j.val < 2 then (520540453382630612460787017664490130,-247017446685594913433801865888503088) else (67724276810815387069563115563638052,-291954077502378587635460209082934032))) else (if j.val < 4 then (-225462768559780582042043102063490950,-96807608679005672162383722806858905) else (if j.val < 5 then (240816576060199125563378359585225280,-309376023295550583547761476619168960) else (-127315395745337754202934337112425604,-199500535017155394912080290319532618)))) else (if j.val < 9 then (if j.val < 7 then (-300771675286442264169072186480958130,84289686678554834768417359499258561) else (if j.val < 8 then (-291120377075854512029718458940634052,42665471477778461679187362850014742) else (-255183387445155692313433153041289408,-47907148150338954820840843346528704))) else (if j.val < 10 then (-47358745265208808012291461976400972,-249685085488268677454321884272072602) else (if j.val < 11 then (-276400184030042747857725284182918926,-1384666743319797114726291388541688) else (-184317778225900402229848559303430252,-147689825674349897751953413798608284))))) else (if kk.val < 76 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1024932824468478887492242072325544940,163509657583188952071386857913094264) else (if j.val < 2 then (522827556396072930292582755464560776,-249654314405747108304856846182128184) else (67096746204796453956148731510625920,-294088045891244430285164010978298968))) else (if j.val < 4 then (-225304695684109899930993604702179392,-95677780487016142634756118674064248) else (if j.val < 5 then (241124740799886273558372918982290048,-312281891471980621401083925029539904) else (-128078860926230538513153393250455414,-199790260122627865159623397270703740)))) else (if j.val < 9 then (if j.val < 7 then (-297805145376133534790492861176020974,86874394196423425103104105235038378) else (if j.val < 8 then (-288901857162899181421002904849283048,45030745744497143624144412204482154) else (-254389822972212388001033752464816928,-46257121158040133399344603662140192))) else (if j.val < 10 then (-48256370495835440231532166685549430,-250869337798893569471488826512876089) else (if j.val < 11 then (-274911553512119645747839834803738966,672988439464119004783513982017878) else (-184698145703541699935475006346935924,-147204459445717078169579036643985696))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1029411911386464202232395270073850900,166273776738566250548459831726537460) else (if j.val < 2 then (525084264442502841322031941889766864,-252322673094663962070553004724315012) else (66409647700895786739655543478011760,-296208705080697142236234361077928720))) else (if j.val < 4 then (-225175349708974940377622169113033012,-94515236043846919513444439509789404) else (if j.val < 5 then (241378897036574899874722924613129344,-315195457094074058181671023491948096) else (-128890082999718678837022575929219554,-200045769300021776117062124181551162)))) else (if j.val < 9 then (if j.val < 7 then (-294839614173630354248973804708877986,89452500414109635523791784368588974) else (if j.val < 8 then (-286689265697076154264892288959489918,47402136908053935487832693421062153) else (-253616186541453917738058289496027392,-44580778430872384989846709872013440))) else (if j.val < 10 then (-49209765250658869783930226718842647,-252026428072538543130113369989881933) else (if j.val < 11 then (-273435186808052071187703028405393180,2747890962085693304995423912992764) else (-185116772999202000012628794271054144,-146683418131532364438279269685733072))))))) else (if kk.val < 78 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1033895704951619738583126293330151688,169001362945960169830649435793420648) else (if j.val < 2 then (527310467274582021523666135121590224,-255023457874096397096088390724739256) else (65663313248588862662511754629851412,-298316378696073219482102448289214492))) else (if j.val < 4 then (-225073683998093555165236076123767349,-93320456035693119531611006413909291) else (if j.val < 5 then (241579085431006853644853021414937728,-318117279650444852788884901177244416) else (-129748218813381338850224792271295446,-200267325867614265520634444329661289)))) else (if j.val < 9 then (if j.val < 7 then (-291874480787660084276597208015206557,92023008885108643094360410089917914) else (if j.val < 8 then (-284481803563413614023816774879005895,49778757221807360814069455932413429) else (-252861447915572932600316205141050016,-42878741113664278712170199117853920))) else (if j.val < 10 then (-50218310553384294324463453526029752,-253156595697311625866186911583887452) else (if j.val < 11 then (-271970138999351351423444906666824346,4839280525917211553613458503018968) else (-185572673978729686842365399429653294,-146127055828865501805556430640680322))))) else (if kk.val < 79 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1038384268161697012206264047855498627,171691317703188386035825386138888189) else (if j.val < 2 then (529506042797851271106157657550834460,-257757556912943747817152573429320572) else (64858072126443993644324785909760688,-300411344366700202379853814364925156))) else (if j.val < 4 then (-224998651560365909115877860180236576,-92093890711191670199253687399900025) else (if j.val < 5 then (241725339267520767684041185249842240,-321047870236520473372037862285397568) else (-130652423387731404137233712504155281,-200455155918136060474629258767513058)))) else (if j.val < 9 then (if j.val < 7 then (-288909153171386518051142337388075378,94584955861558657171110449762090746) else (if j.val < 8 then (-282278678160669987889572203104752653,52159749012233698367446303334011977) else (-252124578515161539376827673438259840,-41151601440316759128086026530072576))) else (if j.val < 10 then (-51281386944471163799898359183039032,-254260038294959490466118236860837156) else (if j.val < 11 then (-270515469209965982054914238963501568,6946425626491698173168947889401044) else (-186064860858778421367292853780853590,-145535693348628405816741404564895162))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1042877650733797440767472421060355716,174342582542475956471282448250966996) else (if j.val < 2 then (531670856307218156991498649905662022,-260525813046185703620006138549069328) else (63994250275290475339470533723260048,-302493835458722370577869211072256164))) else (if j.val < 4 then (-224949205977394863589110106074183269,-90835961752077265904173749208668577) else (if j.val < 5 then (241817683775672040300214722535336384,-323987693217097663117050411227369408) else (-131601850686580363826783553832295284,-200609450167731181591069245307494372)))) else (if j.val < 9 then (if j.val < 7 then (-285943049132490776808823829960712020,97137408571184082447824878405706537) else (if j.val < 8 then (-280079104427494572783378821054684528,54544282905753449643915659201155272) else (-251404552403841325860024583081336512,-39399924583135172058286604022282848))) else (if j.val < 10 then (-52398375186433192133645202050005722,-255336913525422186713934555187802361) else (if j.val < 11 then (-269070241627132243489483027336079308,9068621732935048393333066113592364) else (-186592345060660550380696829673039248,-144909620088794921720378416415136828))))))))) else (if kk.val < 86 then (if kk.val < 83 then (if kk.val < 81 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1047375888341768290648041567163259366,176954137454661923711546072671647793) else (if j.val < 2 then (533804759833206139721153272024203936,-263329025330291523693885307105590852) else (63072169742682152344265914509665392,-304564042748207296401611938896525968))) else (if j.val < 4 then (-224924302231214316414668458517350865,-89547064090716664831869652334755517) else (if j.val < 5 then (241856135555196960833779277463206080,-326937167820819435396559344166130112) else (-132595654291122306652495300887060400,-200730365758205472172339846316149960)))) else (if j.val < 9 then (if j.val < 7 then (-282975597230043901419913618046455866,99679463561863775754453239529665746) else (if j.val < 8 then (-277882305772012777846952267656905381,56931556124269172864803185825093695) else (-250700347174045877108028878257591968,-37624250444615736581172189665893920))) else (if j.val < 10 then (-53568656863924650077728421555786965,-256387340830102123435870239754611383) else (if j.val < 11 then (-267633526417699885921740772734230688,11205189539931704981783873060333712) else (-187154137959423153703227414805983152,-144249095854145442864857183350196984))))) else (if kk.val < 82 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1051879001949780718276532743587637132,179524999383756442313869216821914543) else (if j.val < 2 then (535907591587351726759350625595536086,-266167950538048424783407490582590860) else (62092148213063884518813336464749768,-306622116038369929017742445603471192))) else (if j.val < 4 then (-224922897433658785846384167325580016,-88227567658849115842511723075398492) else (if j.val < 5 then (241840702097821421645360028540022912,-329896669681225232030610773085979008) else (-133632987970478371960985605837224264,-200818027982921863456378490582789010)))) else (if j.val < 9 then (if j.val < 7 then (-280006237587030599458282142463157121,102210245108324927400678940913904613) else (if j.val < 8 then (-275687514897370901852446738037373272,59320790849950564530443890522080996) else (-250010944735420108921573696665862112,-35825095382528419009974483533284064))) else (if j.val < 10 then (-54791614886953883441663014028692907,-257411403124419082262352308721647371) else (if j.val < 11 then (-266204400554344856496676693045447392,13355473282543704568854967102458444) else (-187749251543361207350176203941711194,-143554352609193934117176518961861142))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1056386997240535260858819250103543654,182054220779409215826583918881731606) else (if j.val < 2 then (537979175498030259244041492848612568,-269043304589557644936074810350111800) else (61054498644270114846728962314033048,-308668165714397179384904378738526992))) else (if j.val < 4 then (-224943951475101154360311392719420238,-86877819076682381478212472316889172) else (if j.val < 5 then (241771381407080585962899441141696960,-332866532311811237893926608094611776) else (-134713006172931999229008528515132511,-200872531973076391906498186570074508)))) else (if j.val < 9 then (if j.val < 7 then (-277034422600973408319502796872326910,104728903687137918698220481012218667) else (if j.val < 8 then (-273493974547224417403049950413365673,61711232641183319361425934392268343) else (-249335332017636505162054246488473632,-34002953870011987042666559488016960))) else (if j.val < 10 then (-56066633904426627277864270685061012,-258409148420741957887633032677770239) else (if j.val < 11 then (-264781948550134039536919472537319792,15518839110096478128871760460781132) else (-188376698981237447621681212511859868,-142825596176334519687725650272792314))))))) else (if kk.val < 84 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1060883275872176780713835754532242952,184570381865075265058890248589309300) else (if j.val < 2 then (540004651515758461148775486386540176,-271928599969587242361840950172985228) else (59948009530570869197615052734099448,-310679127911309345255043942484916760))) else (if j.val < 4 then (-224993626766959462635161104514794896,-85481103928339520580527805769894424) else (if j.val < 5 then (241635170962735596696804808220879086,-335821995734641436097913104935929267) else (-135843953235846946158051906236774520,-200874136965485906032769627647572648)))) else (if j.val < 9 then (if j.val < 7 then (-274064172572024744050937206771166284,107247393363059910786186234027488460) else (if j.val < 8 then (-271306041485494894401412297266049182,64115859209583439491354157690001527) else (-248678916843157989450290184743034348,-32142468818212359130845358675170224))) else (if j.val < 10 then (-57403327206689922636457124142484442,-259359197580308585296780545145719974) else (if j.val < 11 then (-263370983350670208724245679593972802,17709398264914814067691111279846926) else (-189043580670777178311733624273832613,-142044647206244316429586102555978961))))) else (if kk.val < 85 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1065401394100495957798083926610132448,187014333133813815661382530599987840) else (if j.val < 2 then (542013539889659189683247199888475770,-274878150860476151312104800071134934) else (58796374004966515890798842760105184,-312700771909842216040727687872851072))) else (if j.val < 4 then (-225056204004140976595946705942106588,-84071430744194263527056105069461292) else (if j.val < 5 then (241458399562433544787129363781439509,-338812826424943812532723003926138347) else (-137006490129743989553836540138097634,-200862048620900015648943137515972590)))) else (if j.val < 9 then (if j.val < 7 then (-271085620738728766926536594800174743,109739620567949337622327551641030623) else (if j.val < 8 then (-269112526116176517774585825400600906,66506826901166379900919647430041794) else (-248027593591815245024300966310597856,-30275414772881197302049382743008768))) else (if j.val < 10 then (-58780296095333655689779267774479032,-260303829526809991730034656354245600) else (if j.val < 11 then (-261958905533256579617141091803558552,19897421560114032986945880544384734) else (-189732439585021195175753581946756268,-141247975488065979384667835542470334))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1069924339047283261322877313620543560,189414003015071380184877078106206168) else (if j.val < 2 then (543990585478529354031285866371537880,-277866045128596396340589108386818544) else (57588037614280651153749413467480584,-314710501280240873825145712276515712))) else (if j.val < 4 then (-225138127421353071321007734278183554,-82632422391010783473933241569637118) else (if j.val < 5 then (241227696099470270638837632543088479,-341814778731392384016588880572785695) else (-138209166137590763793153556668689096,-200816922763649423415905029505695120)))) else (if j.val < 9 then (if j.val < 7 then (-268103039625070007721240277475021207,112217317500604873708536230246583983) else (if j.val < 8 then (-266918044431435015238800520547587854,68896862313757054997737848498201928) else (-247387043554509561215282309805250816,-28386743312864019545007883083169504))) else (if j.val < 10 then (-60207475514688562485433339136195426,-261222094605551824177341570304974542) else (if j.val < 11 then (-260550794183345035956885407526531686,22096740224150760338497783828657870) else (-190450668130912493721579220695771176,-140417768001996844133002997744203092)))))))) else (if kk.val < 89 then (if kk.val < 87 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1074452051549790573104239030139605600,191768572154557311747146049384239152) else (if j.val < 2 then (545935552426345733270035854717708477,-280892848992850035610814925741297521) else (56323292547267748641674924322486552,-316708283695297436257221589767592504))) else (if j.val < 4 then (-225238372791339499670830590258857302,-81164348339250333256630065319285174) else (if j.val < 5 then (240943018708660653139813732024298896,-344828031879005780975248417377584986) else (-139451141543272990319539402314213482,-200738749933584733219063138266121350)))) else (if j.val < 9 then (if j.val < 7 then (-265115936262464358185641132115634259,114679725146499382187087305209728753) else (if j.val < 8 then (-264721885106646715036341683908458001,71285289727084591411355146303443483) else (-246756279120241826786765506034755676,-26476877152389204257862076490468316))) else (if j.val < 10 then (-61684259406317939429542971671179788,-262113916872750968620037527203430241) else (if j.val < 11 then (-259145769703024148552518912476135557,24306792751379316726010604767886456) else (-191197288194605123754887437372344448,-139554142211887550201267084434172544))))) else (if kk.val < 88 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1078984455383963526990616119045147416,194077250394793449176407663997654400) else (if j.val < 2 then (547848189375840614936444773702952928,-283959094086976257615394714822498242) else (55002425483929170144996375460062448,-318694054350655668627196353363957856))) else (if j.val < 4 then (-225355920862993158885385445892327354,-79667462287957161914745069917555690) else (if j.val < 5 then (240604315214071919805973721627071894,-347852729509334645911924346668680198) else (-140731578704505824170940142521278788,-200627498030692854170183597837196116)))) else (if j.val < 9 then (if j.val < 7 then (-262123832475153682355953292985363202,117126104025220936888011423753438954) else (if j.val < 8 then (-262523349515508388187436225206532205,73671449888477532417094392040291467) else (-246134320182572019474007378640754120,-24546224505884017662383199409230496))) else (if j.val < 10 then (-63210044464838022723915113987781465,-262979192783484580956698377557385819) else (if j.val < 11 then (-257742962680053039849826172139424252,26527032390847298421755793692661816) else (-191971324661059223783599960099622838,-138657197037923887435093591494666849))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1083521457093700389122057150049638352,196339275706300344838323851520723312) else (if j.val < 2 then (549728229406614310838350486014638434,-287065278540707612096147248503932021) else (53625717619766847751835169434958552,-320667717182874863403573408547024648))) else (if j.val < 4 then (-225489757630888864256908333183232182,-78142003498012906080037371645936118) else (if j.val < 5 then (240211523142224111860662497411248352,-350888980808513163751240044582282577) else (-142049642160179379655556685488509348,-200483113649222429553376005115611896)))) else (if j.val < 9 then (if j.val < 7 then (-259126265212219580116534246448091700,119555733047505170715098592568686540) else (if j.val < 8 then (-260321752086113995524847402092679257,76054698820308339503737477697125174) else (-245520194471873358863778354182285844,-22595180384248104150614426806877636))) else (if j.val < 10 then (-64784230164177742695059996982888180,-263817792484734094785077763569628424) else (if j.val < 11 then (-256341514246593044263244422721216534,28756925896291960510272506416602331) else (-192771805611567772879100419981574237,-137727014205231743176269230459693763))))))) else (if kk.val < 90 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1088063086852124310386903972847853524,198560220443165349841145381607495092) else (if j.val < 2 then (551575591489254039807233913891459552,-290205911573075424074511544444331120) else (52193744096177358234256062870060032,-322623823953158971007422403859161984))) else (if j.val < 4 then (-225638449062351694091895595092471728,-76583918653040245946134547254867408) else (if j.val < 5 then (239764823625282661814362275127886808,-353931233088019093959940915725613044) else (-143404126404322710672067502473876384,-200300756405497952824743786619005856)))) else (if j.val < 9 then (if j.val < 7 then (-256122298473835680423786860859014562,121971380208623100302132197995676722) else (if j.val < 8 then (-258115943464954832347039657509301556,78438061868056247743105548119885748) else (-244912491896595664910457866787672960,-20620069569713960541230187364164064))) else (if j.val < 10 then (-66405880225353880182836752554314304,-264624525618356108195323875061691756) else (if j.val < 11 then (-254940113257569245126598073453872672,30999802904599929292815933244304608) else (-193597361366396098536783497724522490,-136759144206638695201488161735986006))))) else (if kk.val < 91 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1092609101653948092866882846935777132,200726835879756912802156438709718948) else (if j.val < 2 then (553389734222307664080773362611956288,-293393271503143511314519996991049216) else (50706322055663976077680024275865984,-324572805617710472536389609165254784))) else (if j.val < 4 then (-225801722047249641285996452161431184,-75001939153541784995696745269660000) else (if j.val < 5 then (239263778445095411586940034755077324,-356990723693788399293314022719690030) else (-144794812398924447810343869440339008,-200089818818042001080852513912200896)))) else (if j.val < 9 then (if j.val < 7 then (-253112375204825573081938267989310453,124365444039295448098507331256988348) else (if j.val < 8 then (-255906113141513371176526565765523122,80813644128040997740741938571408034) else (-244311032557471734146738480641493008,-18629342623754298087810097510386608))) else (if j.val < 10 then (-68074937746346031902483284690850877,-265409230813591510823821837175487325) else (if j.val < 11 then (-253538738107839150297032960789985072,33247487663330416690998163001463008) else (-194447702206819407441206870940187919,-135762623628439746131889504081714593))))) else (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then (1097160161226475736885105399023609376,202845988478962330051761456077187680) else (if j.val < 2 then (555171200605883690592877631847490176,-296620606181800278009404181331993088) else (49164651934512437841499280492061383,-326508039957157169467874343382183413))) else (if j.val < 4 then (-225977556525975654492651299870453998,-73391017453488823184844292344332868) else (if j.val < 5 then (238709194248236375515714932093892192,-360060678953229900610433207653214362) else (-146219882343215407616917393814619408,-199844382722518973097108972457357968)))) else (if j.val < 9 then (if j.val < 7 then (-250095031272229331735674934451846961,126741570830618632783336534978055385) else (if j.val < 8 then (-253690570402446700583367610004687676,83185372496610220383564416980073015) else (-243713835378056058751516470254271968,-16618365369506402322869798396724512))) else (if j.val < 10 then (-69789845219235992498489642375885552,-266165592481738731295757909503197960) else (if j.val < 11 then (-252135522082124546032897104597914620,35504237718880075744022315775373220) else (-195320858336151466158887223379201996,-134731969020301032140126963903802520))))))))))))
  let Lnum : ℕ → ℤ := fun kk => if kk ≤ 60 then 626667525 else if kk ≤ 82 then 259226025 else if kk ≤ 88 then 101912850 else if kk ≤ 90 then 58681860 else 39716619
  let Ltab : Fin 92 → ℚ := fun kk => (Lnum kk.val : ℚ) / 3125000000
  let coefC : Fin 12 → ℤ × ℤ := fun r => match r.val with | 0 => (2,0) | 1 => (0,1) | 2 => (1,0) | 3 => (0,0) | 4 => (-1,0) | 5 => (0,-1) | 6 => (-2,0) | 7 => (0,-1) | 8 => (-1,0) | 9 => (0,0) | 10 => (1,0) | _ => (0,1)
  let coefS : Fin 12 → ℤ × ℤ := fun r => match r.val with | 0 => (0,0) | 1 => (1,0) | 2 => (0,1) | 3 => (2,0) | 4 => (0,1) | 5 => (1,0) | 6 => (0,0) | 7 => (-1,0) | 8 => (0,-1) | 9 => (-2,0) | 10 => (0,-1) | _ => (-1,0)
  let aval : Fin 12 → ℕ := ![1,2,4,8,3,6,12,11,9,5,10,7]; let K3 : ℤ := 10000000000000
  let R3 : ℤ := 17320508075689
  let Nf : ℕ → ℕ := fun kk =>
    if kk ≤ 60 then 2 else if kk ≤ 82 then 3 else if kk ≤ 88 then 5 else
      if kk ≤ 90 then 8 else 30
  let QkRat : ℕ → ℚ := fun kk =>
    if kk ≤ 60 then 1609/10000 else if kk ≤ 82 then 603/10000 else
      if kk ≤ 88 then 1723/100000 else if kk ≤ 90 then 5394/1000000 else 2016/10000000
  let Qk : ℕ → ℝ := fun kk => (QkRat kk : ℝ)
  let ent : ℕ → ℕ × ℕ × ℕ × ℤ × ℤ × ℤ × ℤ :=
    fun n => tab ⟨n % 403, Nat.mod_lt n (by decide)⟩
  let Rf : ℕ → ℤ := fun n => (ent n).2.2.2.1
  let c0f : ℕ → ℤ := fun n => (ent n).2.2.2.2.1
  let s0f : ℕ → ℤ := fun n => (ent n).2.2.2.2.2.1
  let ivf : ℕ → ℤ := fun n => (ent n).2.2.2.2.2.2
  let cmulI : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun p q =>
    ((p.1*q.1 - p.2*q.2) / SZ, (p.1*q.2 + p.2*q.1) / SZ)
  let powI : ℤ × ℤ → ℕ → ℤ × ℤ := fun base m => Nat.rec (SZ, 0) (fun _ p => cmulI p base) m
  let Wints : ℕ → ℕ → ℤ × ℤ := fun kk a =>
    let N := Nf kk; let numT : ℤ := 19 * (2*(kk:ℤ) + 1)
    let denT : ℤ := 4000; let A : ℤ := denT*denT + 4*numT*numT
    let Y : ℤ := 13*(N:ℤ) + (a:ℤ); let Dre : ℤ := 13*A*24*Y
    let numRe : ℤ := -(2*denT*denT*Y)*(24*Y) + (13*A*12*Y) + 13*(13*A); let Dim : ℤ := 13*A*12*denT*Y
    let numIm : ℤ := -(4*Y*numT*denT)*(12*denT*Y) + (13*numT)*(13*A)
    ((SZ * numRe) / Dre, (SZ * numIm) / Dim)
  let termInt : ℕ → ℕ → ℕ → ℤ × ℤ := fun kk a t =>
    let N := Nf kk; let m := 2*kk + 1
    let n := 13*t + a; let en := ent n
    let p := powI (en.2.2.2.2.1, en.2.2.2.2.2.1) m; let iv := en.2.2.2.2.2.2
    if t < N then (iv*p.1*SZ, -iv*p.2*SZ)
    else
      let w := Wints kk a
      (iv*(p.1*w.1 + p.2*w.2), iv*(p.1*w.2 - p.2*w.1))
  let partialInt : ℕ → ℕ → ℕ → ℤ × ℤ := fun kk a M =>
    Nat.rec (0, 0) (fun t acc => let q := termInt kk a t; (acc.1 + q.1, acc.2 + q.2)) M
  let blockInt : ℕ → ℕ → ℤ × ℤ := fun kk a => partialInt kk a (Nf kk + 1)
  let termDFT : ℕ → ℕ → ℕ → ℤ × ℤ := fun kk ee j =>
    let n := (ee * j) % 12; let c := coefC ⟨n % 12, Nat.mod_lt n (by decide)⟩
    let sn := coefS ⟨n % 12, Nat.mod_lt n (by decide)⟩; let b := storedBlocks ⟨kk % 92, Nat.mod_lt kk (by decide)⟩ ⟨j % 12, Nat.mod_lt j (by decide)⟩
    let Cn := c.1*K3 + c.2*R3; let Sn := sn.1*K3 + sn.2*R3
    (Cn*b.1 - Sn*b.2, Cn*b.2 + Sn*b.1)
  let dftInt : ℕ → ℕ → ℤ × ℤ := fun kk ee =>
    (List.range 12).foldl (fun acc j =>
      let q := termDFT kk ee j; (acc.1 + q.1, acc.2 + q.2)) (0, 0)
  let denom : ℤ := 2 * K3 * SZ^3
  let sK : ℕ → ℂ := fun kk =>
    (1/2 : ℂ) + ((((2*(kk:ℝ)+1)*(19/4000) : ℝ)) : ℂ) * Complex.I
  let tayN : ℤ → ℤ → ℤ := fun Q m =>
    m*27720*Q^11 + m^2*13860*Q^10 + m^3*9240*Q^9 + m^4*6930*Q^8 + m^5*5544*Q^7 + m^6*4620*Q^6 + m^7*3960*Q^5 + m^8*3465*Q^4 + m^9*3080*Q^3 + m^10*2772*Q^2 + m^11*2520*Q + m^12*2310
  let Pcert2 : Fin 403 → Prop := fun i =>
    let ti := tab i
    i.val = 0 ∨ 13 ∣ i.val ∨ (let e2 := ti.1
       let e3 := ti.2.1; let e5 := ti.2.2.1
       let R := ti.2.2.2.1; let c0 := ti.2.2.2.2.1
       let s0 := ti.2.2.2.2.2.1; let iv := ti.2.2.2.2.2.2
       let Q : ℤ := 2^e2 * 3^e3 * 5^e5; let m : ℤ := Q - (i.val : ℤ)
       let A : ℤ := 27720 * Q^12; let TN : ℤ := tayN Q m
       let cnl : ℤ := (e2:ℤ)*6931471803 + (e3:ℤ)*10986122885 + (e5:ℤ)*16094379123; let cnh : ℤ := (e2:ℤ)*6931471808 + (e3:ℤ)*10986122888 + (e5:ℤ)*16094379126
       0 < Q ∧ 8 * |m| ≤ Q ∧ 19 * (1099511627776:ℤ) * (cnl*10*A - TN*100000000000 - A) ≥ R * 4000 * 100000000000 * A - 2 * 4000 * 1099511627776 * A ∧ 19 * (1099511627776:ℤ) * (cnh*10*A - TN*100000000000 + A) ≤ R * 4000 * 100000000000 * A + 2 * 4000 * 1099511627776 * A ∧ |R| * 20 ≤ SZ ∧ |720*SZ^6 - 360*R^2*SZ^4 + 30*R^4*SZ^2 - R^6 - 720*c0*SZ^5| * 10^11 ≤ 720*SZ^6 ∧ |120*R*SZ^4 - 20*R^3*SZ^2 + R^5 - 120*s0*SZ^4| * 10^11 ≤ 120*SZ^5 ∧ |c0| ≤ SZ ∧ |s0| ≤ SZ ∧ 0 ≤ iv ∧ (iv - 4)^2 * (i.val : ℤ) ≤ SZ^2 ∧ SZ^2 ≤ (iv + 4)^2 * (i.val : ℤ))
  have hcert : ∀ i : Fin 403, Pcert2 i := by decide +kernel
  have hblocksEq : ∀ (kk : Fin 92) (j : Fin 12), blockInt kk.val (aval j) = storedBlocks kk j := by
    intro kk <;> fin_cases kk <;> decide +kernel
  have hcheckZ : ∀ (kk : Fin 92) (ee : Fin 12), ee.val = 0 ∨ (((dftInt kk.val ee.val).1^2 + (dftInt kk.val ee.val).2^2) * (3125000000:ℤ)^2 ≥ (Lnum kk.val)^2 * denom^2) := by decide +kernel
  have hstoredBound : ∀ (kk : Fin 92) (j : Fin 12), (storedBlocks kk j).1^2 + (storedBlocks kk j).2^2 ≤ (200 * SZ^3)^2 := by decide +kernel
  clear_value tab storedBlocks
  have hLformula : ∀ kk : Fin 92, Ltab kk = (3/250 : ℚ) + 12*((487/5000 : ℚ)*(QkRat kk.val + 1/10^5) + 13/500000) + 3/20000 := by
    intro kk; dsimp only [Ltab, Lnum, QkRat]; split_ifs <;> norm_num
  have entry_good : ∀ (n : ℕ) (hn : 0 < n) (hn403 : n < 403) (hndiv : ¬ 13 ∣ n), |(19/4000 : ℝ) * Real.log n - (((tab ⟨n, hn403⟩).2.2.2.1 : ℝ)/Sr)| ≤ 2/10^11 ∧ |Real.cos ((19/4000 : ℝ) * Real.log n) - (((tab ⟨n, hn403⟩).2.2.2.2.1 : ℝ)/Sr)| ≤ 1/10^10 ∧ |Real.sin ((19/4000 : ℝ) * Real.log n) - (((tab ⟨n, hn403⟩).2.2.2.2.2.1 : ℝ)/Sr)| ≤ 1/10^10 ∧ |(n:ℝ)^(-(1/2):ℝ) - (((tab ⟨n, hn403⟩).2.2.2.2.2.2 : ℝ)/Sr)| ≤ 4/Sr := by
    intro n hn hn403 hndiv <;> have hc := hcert ⟨n, hn403⟩
    dsimp only [Pcert2] at hc <;> rcases hc with h0 | hdiv | hconj
    · exact absurd h0 (ne_of_gt hn)
    · exact absurd hdiv hndiv
    · rcases hconj with ⟨hQpos, hxsmallI, hlowI, hhighI, hR20, hpc, hps, hc0le, hs0le, hiv0, hliv, hhiv⟩
      let en := tab ⟨n, hn403⟩; let e2 := en.1
      let e3 := en.2.1; let e5 := en.2.2.1
      let R := en.2.2.2.1; let c0 := en.2.2.2.2.1
      let s0 := en.2.2.2.2.2.1; let iv := en.2.2.2.2.2.2
      let Q : ℤ := 2^e2 * 3^e3 * 5^e5; let m : ℤ := Q - (n:ℤ)
      let A : ℤ := 27720 * Q^12; let TN : ℤ := tayN Q m
      let T : ℝ := (TN:ℝ)/(A:ℝ)
      let xr : ℝ := (((2:ℝ)^e2 * (3:ℝ)^e3 * (5:ℝ)^e5) - (n:ℝ)) / ((2:ℝ)^e2 * (3:ℝ)^e3 * (5:ℝ)^e5)
      have hQpos' : 0 < Q := by simpa only [Q, e2, e3, e5, en] using hQpos
      have hxsmallI' : 8 * |m| ≤ Q := by simpa only [Q, m, e2, e3, e5, en] using hxsmallI
      have hxr_eq : xr = (m:ℝ)/(Q:ℝ) := by
        dsimp only [xr, m, Q, en, e2, e3, e5]; push_cast; ring
      have hQ0 : (0:ℝ) < (Q:ℝ) := by exact_mod_cast hQpos'
      have hQne : (Q:ℝ) ≠ 0 := ne_of_gt hQ0
      have hxsmallR : |xr| ≤ 1/8 := by
        rw [hxr_eq]
        have h8 : (8:ℝ) * |(m:ℝ)| ≤ (Q:ℝ) := by
          have h := (Int.cast_le (R := ℝ)).mpr hxsmallI' <;> push_cast at h
          simpa only [Int.cast_abs] using h
        have hm : |(m:ℝ)| ≤ (Q:ℝ)/8 := by linarith
        rw [abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0] <;> linarith
      have hTcast : T = xr + xr^2/2 + xr^3/3 + xr^4/4 + xr^5/5 + xr^6/6 + xr^7/7 + xr^8/8 + xr^9/9 + xr^10/10 + xr^11/11 + xr^12/12 := by
        dsimp only [T, A, TN, tayN] <;> rw [hxr_eq]
        rw [tay_frac_eq_x7v2q Q m hQne] <;> push_cast
        ring
      have hlowI' : 19 * (1099511627776:ℤ) * (((e2:ℤ)*6931471803 + (e3:ℤ)*10986122885 + (e5:ℤ)*16094379123)*10*A - TN*100000000000 - A) ≥ R * 4000 * 100000000000 * A - 2 * 4000 * 1099511627776 * A := by
        simpa only [A, TN, R, tayN, e2, e3, e5, en] using hlowI
      have hhighI' : 19 * (1099511627776:ℤ) * (((e2:ℤ)*6931471808 + (e3:ℤ)*10986122888 + (e5:ℤ)*16094379126)*10*A - TN*100000000000 + A) ≤ R * 4000 * 100000000000 * A + 2 * 4000 * 1099511627776 * A := by
        simpa only [A, TN, R, tayN, e2, e3, e5, en] using hhighI
      have hlowR : (R:ℝ)/1099511627776 - 2/10^11 ≤ (19/4000 : ℝ) * ((e2:ℝ)*(6931471803/10^10) + (e3:ℝ)*(10986122885/10^10) + (e5:ℝ)*(16094379123/10^10) - T - 1/10^11) := by
        dsimp only [T]
        have hApos : (0:ℝ) < (A:ℝ) := by
          dsimp only [A]; push_cast; exact mul_pos (by norm_num) (pow_pos hQ0 12)
        have hDpos : (0:ℝ) < 4000 * 100000000000 * 1099511627776 * (A:ℝ) := by positivity
        apply le_of_mul_le_mul_left _ hDpos <;> have h := (Int.cast_le (R := ℝ)).mpr hlowI'
        push_cast at h <;> convert h using 1 <;> field_simp [ne_of_gt hApos] <;> ring
      have hhighR : (19/4000 : ℝ) * ((e2:ℝ)*(6931471808/10^10) + (e3:ℝ)*(10986122888/10^10) + (e5:ℝ)*(16094379126/10^10) - T + 1/10^11) ≤ (R:ℝ)/1099511627776 + 2/10^11 := by
        dsimp only [T]
        have hApos : (0:ℝ) < (A:ℝ) := by
          dsimp only [A]; push_cast; exact mul_pos (by norm_num) (pow_pos hQ0 12)
        have hDpos : (0:ℝ) < 4000 * 100000000000 * 1099511627776 * (A:ℝ) := by positivity
        apply le_of_mul_le_mul_left _ hDpos <;> have h := (Int.cast_le (R := ℝ)).mpr hhighI'
        push_cast at h <;> convert h using 1 <;> field_simp [ne_of_gt hApos] <;> ring
      have htheta : |(19/4000 : ℝ) * Real.log n - (R:ℝ)/Sr| ≤ 2/10^11 := by
        apply log_smooth_sound_x7v2q (n := n) (e2 := e2) (e3 := e3) (e5 := e5)
          (R := R) (T := T) (x := xr) hn ?_ hxsmallR hTcast hlowR hhighR
        rfl
      have hR20' : |R| * 20 ≤ SZ := by simpa only [R] using hR20
      have hpc' : |720*SZ^6 - 360*R^2*SZ^4 + 30*R^4*SZ^2 - R^6 - 720*c0*SZ^5| * 10^11 ≤ 720*SZ^6 := by simpa only [R, c0] using hpc
      have hps' : |120*R*SZ^4 - 20*R^3*SZ^2 + R^5 - 120*s0*SZ^4| * 10^11 ≤ 120*SZ^5 := by simpa only [R, s0] using hps
      have hSZpos : (0:ℤ) < SZ := by decide
      have hszcast : ((SZ:ℤ):ℝ) = Sr := by dsimp only [SZ, Sr]; norm_num
      have hbcos := base_cos_bound_x7v2q (R := R) (c0 := c0) (S := SZ) hSZpos hR20' hpc' <;> rw [hszcast] at hbcos
      have hbsin := base_sin_bound_x7v2q (R := R) (s0 := s0) (S := SZ) hSZpos hR20' hps' <;> rw [hszcast] at hbsin
      have hbase_cos : |Real.cos ((19/4000 : ℝ) * Real.log n) - (c0:ℝ)/Sr| ≤ 1/10^10 := by
        have htr := Real.abs_cos_sub_cos_le ((19/4000 : ℝ) * Real.log n) ((R:ℝ)/Sr)
        have heqs : Real.cos ((19/4000 : ℝ) * Real.log n) - (c0:ℝ)/Sr = (Real.cos ((19/4000 : ℝ) * Real.log n) - Real.cos ((R:ℝ)/Sr)) + (Real.cos ((R:ℝ)/Sr) - (c0:ℝ)/Sr) := by ring
        rw [heqs]
        calc _ ≤ |Real.cos ((19/4000 : ℝ) * Real.log n) - Real.cos ((R:ℝ)/Sr)| + |Real.cos ((R:ℝ)/Sr) - (c0:ℝ)/Sr| := abs_add_le _ _
          _ ≤ 2/10^11 + (1/10^11 + 1/10^12) := by linarith [htr, htheta, hbcos]
          _ ≤ 1/10^10 := by norm_num
      have hbase_sin : |Real.sin ((19/4000 : ℝ) * Real.log n) - (s0:ℝ)/Sr| ≤ 1/10^10 := by
        have htr := Real.abs_sin_sub_sin_le ((19/4000 : ℝ) * Real.log n) ((R:ℝ)/Sr)
        have heqs : Real.sin ((19/4000 : ℝ) * Real.log n) - (s0:ℝ)/Sr = (Real.sin ((19/4000 : ℝ) * Real.log n) - Real.sin ((R:ℝ)/Sr)) + (Real.sin ((R:ℝ)/Sr) - (s0:ℝ)/Sr) := by ring
        rw [heqs]
        calc _ ≤ |Real.sin ((19/4000 : ℝ) * Real.log n) - Real.sin ((R:ℝ)/Sr)| + |Real.sin ((R:ℝ)/Sr) - (s0:ℝ)/Sr| := abs_add_le _ _
          _ ≤ 2/10^11 + (1/10^11 + 1/10^12) := by linarith [htr, htheta, hbsin]
          _ ≤ 1/10^10 := by norm_num
      have hinv : |(n:ℝ)^(-(1/2):ℝ) - (iv:ℝ)/Sr| ≤ 4/Sr := by
        have h := invsqrt_bound_x7v2q (n := n) (iv := iv) hn (by simpa only [iv] using hiv0)
          (by simpa only [iv, SZ] using hliv) (by simpa only [iv, SZ] using hhiv)
        simpa only [SZ, Sr] using h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [en, R] using htheta
      · simpa only [en, c0] using hbase_cos
      · simpa only [en, s0] using hbase_sin
      · simpa only [en, iv] using hinv
  let Short4 : ℕ → ℕ → ℂ := fun kk a =>
    (∑ m ∈ Finset.range (Nf kk), (((13*m + a : ℕ) : ℂ)) ^ (-(sK kk))) + ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (1 - sK kk) / (13*(sK kk - 1)) + ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk)) / 2 + 13 * sK kk * ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk) - 1)) / 12))
  let centF : Fin 92 → Fin 12 → ℂ := fun kk j =>
    let b := storedBlocks kk j
    ((b.1 : ℂ)/((Sr:ℂ)^3)) + (((b.2 : ℂ)/((Sr:ℂ)^3)) * Complex.I)
  have hNge : ∀ kk < 92, 1 ≤ Nf kk := by
    intro kk hkk <;> dsimp only [Nf]
    split_ifs <;> norm_num
  have hNle : ∀ kk < 92, Nf kk ≤ 30 := by
    intro kk hkk <;> dsimp only [Nf]
    split_ifs <;> norm_num
  have hqbound : ∀ kk < 92, (Nf kk + 1/13 : ℝ)^(-(5/2):ℝ) ≤ Qk kk := by
    intro kk hkk
    have hpos : (0:ℝ) < (Nf kk : ℝ) + 1/13 := by positivity
    apply rpow_neg_five_halves_le_x7v2q hpos
    · dsimp only [Qk, QkRat]; split_ifs <;> norm_num
    · dsimp only [Qk, QkRat, Nf]
      split_ifs <;> norm_num
  have hQnn : ∀ kk, 0 ≤ Qk kk := by
    intro kk <;> dsimp only [Qk, QkRat]; split_ifs <;> norm_num
  have hskre : ∀ kk, (sK kk).re = 1/2 := by
    intro kk; dsimp only [sK]; simp
  have hskim : ∀ kk, (sK kk).im = (2*(kk:ℝ)+1)*(19/4000) := by
    intro kk; dsimp only [sK]; simp
  have block_sound : ∀ (kk : ℕ) (hkk : kk < 92) (j : Fin 12), ‖Short4 kk (aval j) - centF ⟨kk, hkk⟩ j‖ ≤ 1/200000 := by
    intro kk hkk j; let a := aval j
    have ha1 : 1 ≤ a := by
      have h : ∀ jj : Fin 12, 1 ≤ aval jj := by decide
      exact h j
    have ha12 : a ≤ 12 := by
      have h : ∀ jj : Fin 12, aval jj ≤ 12 := by decide
      exact h j
    have ha_ne0 : a ≠ 0 := by omega
    have hndiv : ¬ 13 ∣ a := by
      have h : ∀ jj : Fin 12, ¬ 13 ∣ aval jj := by decide
      exact h j
    let aZ : ZMod 13 := (2 : ZMod 13) ^ (j : ℕ)
    have haZval : aZ.val = a := by
      have h : ∀ jj : Fin 12, ((2 : ZMod 13) ^ (jj : ℕ)).val = aval jj := by decide
      exact h j
    let α : ℝ := (a : ℝ)/13
    have hαdef : α = (aZ.val : ℝ)/13 := by rw [haZval]
    have hN1 : 1 ≤ Nf kk := hNge kk hkk <;> have hN30 : Nf kk ≤ 30 := hNle kk hkk
    have hgrid : 0 ≤ (2*(kk:ℝ)+1)*(19/4000) ∧ (2*(kk:ℝ)+1)*(19/4000) ≤ 1 := by
      have hk0 : (0:ℝ) ≤ kk := Nat.cast_nonneg kk; have hk91 : (kk:ℝ) ≤ 91 := by exact_mod_cast (show kk ≤ 91 by omega)
      constructor <;> nlinarith
    have hskre_k : (sK kk).re = 1/2 := hskre kk <;> have hskim_k : (sK kk).im = (2*(kk:ℝ)+1)*(19/4000) := hskim kk
    have ht0 : 0 ≤ (sK kk).im := by rw [hskim_k]; exact hgrid.1
    have ht1 : (sK kk).im ≤ 1 := by rw [hskim_k]; exact hgrid.2
    have hEblock := block_short4_error_x7v2q aZ (by rw [haZval]; exact ha_ne0)
      (Nf kk) hN1 (sK kk) hskre_k ht0 ht1 α hαdef (hQnn kk) (hqbound kk hkk)
    have hEblock' : ‖(fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a (sK kk) - Short4 kk a‖ ≤ (487/5000 : ℝ)*(Qk kk + 1/10^5) + 13/500000 := by
      simpa only [haZval, Short4, add_assoc] using hEblock
    have hcenter_eq : ∀ (b : ℤ × ℤ), ((b.1 : ℂ)/((Sr:ℂ)^3)) + (((b.2 : ℂ)/((Sr:ℂ)^3)) * Complex.I) =
          ((((b.1 : ℝ)/(Sr^3) : ℝ)) : ℂ) + (((((b.2 : ℝ)/(Sr^3) : ℝ)) : ℂ) * Complex.I) := by
      intro b
      have hSrne : (Sr:ℂ) ≠ 0 := by norm_num [Sr]
      have e1 : ((b.1 : ℂ)/((Sr:ℂ)^3)) = (((b.1 : ℝ)/(Sr^3) : ℝ) : ℂ) := by
        push_cast; field_simp
      have e2 : ((b.2 : ℂ)/((Sr:ℂ)^3)) = (((b.2 : ℝ)/(Sr^3) : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [e1, e2]
    have hpart_sum : ∀ M : ℕ, ((partialInt kk a M).1 : ℂ)/((Sr:ℂ)^3) + (((partialInt kk a M).2 : ℂ)/((Sr:ℂ)^3))*I =
          ∑ t ∈ Finset.range M, (((termInt kk a t).1 : ℂ)/((Sr:ℂ)^3) + (((termInt kk a t).2 : ℂ)/((Sr:ℂ)^3))*I) := by
      intro M <;> induction M with
      | zero => simp [partialInt]
      | succ M ih =>
        have hstep : partialInt kk a (M+1) = (let q := termInt kk a M;
             ((partialInt kk a M).1 + q.1, (partialInt kk a M).2 + q.2)) := by
          dsimp only [partialInt]
        rw [Finset.sum_range_succ, ← ih, hstep] <;> dsimp only
        push_cast <;> ring
    have phase_at : ∀ (n : ℕ) (hn : 0 < n) (hn403 : n < 403) (hndiv : ¬ 13 ∣ n), |Real.cos ((sK kk).im * Real.log n) - ((powI (c0f n, s0f n) (2*kk+1)).1 : ℝ)/Sr| ≤ 23/500000000 ∧ |Real.sin ((sK kk).im * Real.log n) - ((powI (c0f n, s0f n) (2*kk+1)).2 : ℝ)/Sr| ≤ 23/500000000 := by
      intro n hn hn403 hndiv <;> have hmod403 : n % 403 = n := Nat.mod_eq_of_lt hn403
      have hent_eq : ent n = tab ⟨n, hn403⟩ := by
        dsimp only [ent]; congr 1; apply Fin.ext; exact hmod403
      have hgood := entry_good n hn hn403 hndiv <;> rw [← hent_eq] at hgood
      have hgc : |Real.cos ((19/4000:ℝ)*Real.log n) - ((c0f n:ℝ)/Sr)| ≤ 1/10^10 := by
        simpa only [c0f] using hgood.2.1
      have hgs : |Real.sin ((19/4000:ℝ)*Real.log n) - ((s0f n:ℝ)/Sr)| ≤ 1/10^10 := by
        simpa only [s0f] using hgood.2.2.1
      let θn : ℝ := (19/4000:ℝ)*Real.log n; let m : ℕ := 2*kk+1
      let base : ℤ × ℤ := (c0f n, s0f n)
      have hf0 : powI base 0 = (SZ,0) := by dsimp only [powI]; rfl
      have hfstep : ∀ q:ℕ, powI base (q+1) = (((powI base q).1 * (c0f n) - (powI base q).2 * (s0f n)) / SZ, ((powI base q).1 * (s0f n) + (powI base q).2 * (c0f n)) / SZ) := by
        intro q; dsimp only [powI, cmulI, base]
      have hxy : Real.cos θn ^2 + Real.sin θn ^2 = 1 := by
        have := Real.sin_sq_add_cos_sq θn; nlinarith
      have hm : m ≤ 200 := by dsimp only [m]; omega
      have hpow := pow_fixed_sound_x7v2q (powI base) (c0f n) (s0f n)
        (Real.cos θn) (Real.sin θn) hf0 hfstep hxy
        (by dsimp only [θn]; simpa only [Sr] using hgc)
        (by dsimp only [θn]; simpa only [Sr] using hgs) m hm
      have hphaseC := hpow.1 <;> have hphaseS := hpow.2
      rw [(complex_cos_sin_pow_x7v2q θn m).1] at hphaseC <;> rw [(complex_cos_sin_pow_x7v2q θn m).2] at hphaseS
      have hang : (m:ℝ)*θn = (sK kk).im * Real.log n := by
        dsimp only [m, θn]; rw [hskim_k]; push_cast; ring
      rw [hang] at hphaseC hphaseS
      have hmle : (m:ℝ) ≤ 183 := by
        dsimp only [m]; push_cast
        have hk91 : (kk:ℝ) ≤ 91 := by exact_mod_cast (show kk ≤ 91 by omega)
        linarith
      have hphaseB : (m:ℝ)*(1/4000000000) ≤ 23/500000000 := by
        have : (m:ℝ)*(1/4000000000) ≤ 183*(1/4000000000) :=
          mul_le_mul_of_nonneg_right hmle (by norm_num)
        norm_num at this ⊢; linarith
      refine ⟨?_, ?_⟩
      · have := hphaseC; linarith [this, hphaseB]
      · have := hphaseS; linarith [this, hphaseB]
    have hint : ∀ t : ℕ, t < Nf kk → ‖(((13*t + a : ℕ) : ℂ)) ^ (-(sK kk)) - (((termInt kk a t).1 : ℂ)/((Sr:ℂ)^3) + (((termInt kk a t).2 : ℂ)/((Sr:ℂ)^3))*I)‖ ≤ 1/10000000 := by
      intro t ht; let n := 13*t + a
      have hnpos : 0 < n := by dsimp only [n]; omega
      have hn403 : n < 403 := by dsimp only [n]; omega
      have hndiv' : ¬ 13 ∣ n := by
        dsimp only [n] <;> intro hd
        have hmod : (13*t + a) % 13 = a % 13 := by omega
        have hzero : (13*t + a) % 13 = 0 := Nat.mod_eq_zero_of_dvd hd <;> have hamod : a % 13 = a := Nat.mod_eq_of_lt (by omega)
        omega
      have hmod403 : n % 403 = n := Nat.mod_eq_of_lt hn403
      have hent_eq : ent n = tab ⟨n, hn403⟩ := by
        dsimp only [ent]; congr 1; apply Fin.ext; exact hmod403
      have hgood := entry_good n hnpos hn403 hndiv' <;> rw [← hent_eq] at hgood
      have hinv := hgood.2.2.2
      have hinv' : |(n:ℝ)^(-(1/2):ℝ) - ((ivf n:ℝ)/Sr)| ≤ 4/1099511627776 := by
        simpa only [ivf, Sr] using hinv
      let m : ℕ := 2*kk+1; let p : ℤ × ℤ := powI (c0f n, s0f n) m
      have hph := phase_at n hnpos hn403 hndiv'
      have hcosC : |Real.cos ((sK kk).im * Real.log n) - ((p.1:ℝ)/Sr)| ≤ 23/500000000 := by
        simpa only [p, m] using hph.1
      have hsinC : |Real.sin ((sK kk).im * Real.log n) - ((p.2:ℝ)/Sr)| ≤ 23/500000000 := by
        simpa only [p, m] using hph.2
      have hcp := cpow_neg_line_x7v2q (x := (n:ℝ)) (by positivity) (sK kk).im
      have hexp : (-(sK kk) : ℂ) = -((1/2 : ℂ) + (((sK kk).im : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [hskre_k]
      have hactual : ((n:ℕ):ℂ) ^ (-(sK kk)) = ((((n:ℝ)^(-(1/2):ℝ) : ℝ)) : ℂ) * ((((Real.cos ((sK kk).im * Real.log (n:ℝ)) : ℝ)) : ℂ) - ((((Real.sin ((sK kk).im * Real.log (n:ℝ)) : ℝ)) : ℂ) * Complex.I)) := by
        have hncast : ((n:ℕ):ℂ) = ((n:ℝ):ℂ) := by push_cast; ring
        rw [hncast, hexp, hcp]
      have hterm : termInt kk a t = ((ivf n) * (p.1) * SZ, -((ivf n) * (p.2) * SZ)) := by
        dsimp only [termInt, p, m, n] <;> rw [if_pos ht]; apply Prod.ext <;> ring
      have hcenter_eq : (((termInt kk a t).1 : ℂ)/((Sr:ℂ)^3) + (((termInt kk a t).2 : ℂ)/((Sr:ℂ)^3))*I) =
          (((((ivf n : ℝ)/Sr) * ((p.1:ℝ)/Sr) : ℝ)) : ℂ) + ((((-((ivf n : ℝ)/Sr) * ((p.2:ℝ)/Sr)) : ℝ)) : ℂ) * Complex.I := by
        rw [hterm] <;> push_cast
        have hSZcast : ((SZ:ℤ):ℂ) = (Sr:ℂ) := by dsimp only [SZ, Sr]; norm_num
        have hSrne : (Sr:ℂ) ≠ 0 := by norm_num [Sr]
        rw [hSZcast] <;> field_simp <;> ring
      have hz1le : (n:ℝ)^(-(1/2):ℝ) ≤ 1 := by
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hnpos
        have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) hn1
          (by norm_num : (-(1/2):ℝ) ≤ 0)
        simpa using h
      have hz1nn : 0 ≤ (n:ℝ)^(-(1/2):ℝ) := Real.rpow_nonneg (by positivity) _
      have hbdry := interior_diff_bound_x7v2q
        (z1 := (n:ℝ)^(-(1/2):ℝ)) (z2 := (ivf n : ℝ)/Sr)
        (ca := Real.cos ((sK kk).im * Real.log n))
        (sa := Real.sin ((sK kk).im * Real.log n))
        (C := (p.1:ℝ)/Sr) (Sp := (p.2:ℝ)/Sr)
        hz1nn hz1le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) hcosC hsinC hinv'
      convert hbdry using 2 <;> rw [hactual, hcenter_eq]
      push_cast <;> ring_nf <;> try simp only [Complex.I_sq] <;> ring
    have hbd : ‖(((13*(Nf kk) + a : ℕ) : ℂ)) ^ (1 - sK kk) / (13*(sK kk - 1)) + ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk)) / 2 + 13 * sK kk * ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk) - 1)) / 12) - (((termInt kk a (Nf kk)).1 : ℂ)/((Sr:ℂ)^3) + (((termInt kk a (Nf kk)).2 : ℂ)/((Sr:ℂ)^3))*I)‖ ≤ 1/1000000 := by
      let Y : ℕ := 13*(Nf kk) + a
      have hN2 : 2 ≤ Nf kk := by dsimp only [Nf]; split_ifs <;> norm_num
      have hY27n : 27 ≤ Y := by dsimp only [Y]; omega
      have hY402n : Y ≤ 402 := by dsimp only [Y]; omega
      have hYposn : 0 < Y := by omega
      have hY27 : (27:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hY27n
      have hY402 : (Y:ℝ) ≤ 402 := by exact_mod_cast hY402n
      have hYpos : (0:ℝ) < (Y:ℝ) := by exact_mod_cast hYposn
      let tval : ℝ := (sK kk).im <;> have ht0v : 0 ≤ tval := ht0
      have ht1v : tval ≤ 1 := ht1
      have hsK_eq : sK kk = (1/2 : ℂ) + ((tval:ℝ):ℂ)*Complex.I := by
        apply Complex.ext <;> simp [tval, hskre_k]
      let Wre : ℝ := -((Y:ℝ))/(26*(1/4+tval^2)) + 1/2 + 13/(24*(Y:ℝ)); let Wim : ℝ := -((Y:ℝ))*tval/(13*(1/4+tval^2)) + 13*tval/(12*(Y:ℝ))
      let pY : ℤ × ℤ := powI (c0f Y, s0f Y) (2*kk+1); let w : ℤ × ℤ := Wints kk a
      have hbdecomp := short4_boundary_decomp_x7v2q (Y := (Y:ℝ)) (t := tval) hYpos
      have hbd_eq : ((Y:ℂ)^(1 - sK kk)/(13*(sK kk - 1)) + ((Y:ℂ)^(-(sK kk))/2 + 13*sK kk*((Y:ℂ)^(-(sK kk) - 1))/12)) =
          (Y:ℂ)^(-(sK kk)) * (((Wre:ℝ):ℂ) + ((Wim:ℝ):ℂ)*I) := by
        have hYc : ((Y:ℝ):ℂ) = ((Y:ℕ):ℂ) := by push_cast; ring
        simpa only [Wre, Wim, ← hsK_eq, add_assoc, hYc] using hbdecomp
      let ang : ℝ := tval * Real.log (Y:ℝ) <;> have hcpY := cpow_neg_line_x7v2q (x := (Y:ℝ)) hYpos tval
      have hexpY : (-(sK kk) : ℂ) = -((1/2 : ℂ) + ((tval:ℝ):ℂ)*Complex.I) := by
        rw [← hsK_eq]
      have hactY : ((Y:ℕ):ℂ)^(-(sK kk)) = ((((Y:ℝ)^(-(1/2):ℝ) : ℝ)):ℂ) * ((((Real.cos ang : ℝ)):ℂ) - ((((Real.sin ang : ℝ)):ℂ))*I) := by
        have hYcast : ((Y:ℕ):ℂ) = ((Y:ℝ):ℂ) := by push_cast; ring
        rw [hYcast, hexpY, hcpY]
      have htermY : termInt kk a (Nf kk) = ((ivf Y) * (pY.1 * w.1 + pY.2 * w.2), (ivf Y) * (pY.1 * w.2 - pY.2 * w.1)) := by
        dsimp only [termInt, pY, w, Y] <;> rw [if_neg (lt_irrefl (Nf kk))]
      have hcenterY_eq : (((termInt kk a (Nf kk)).1:ℂ)/((Sr:ℂ)^3) + (((termInt kk a (Nf kk)).2:ℂ)/((Sr:ℂ)^3))*I) =
          ((((ivf Y:ℝ)/Sr):ℂ) * (((((pY.1:ℝ)/Sr):ℂ) - ((((pY.2:ℝ)/Sr):ℂ))*I)) * (((((w.1:ℝ)/Sr):ℂ) + ((((w.2:ℝ)/Sr):ℂ))*I))) := by
        rw [htermY]; push_cast
        have hSrne : (Sr:ℂ) ≠ 0 := by norm_num [Sr]
        field_simp [hSrne] <;> ring_nf <;> try simp only [Complex.I_sq] <;> ring
      let numT : ℤ := 19 * (2*(kk:ℤ) + 1); let denT : ℤ := 4000
      let Aint : ℤ := denT*denT + 4*numT*numT; let Yz : ℤ := 13*(Nf kk:ℤ) + (a:ℤ)
      let Dre : ℤ := 13*Aint*24*Yz; let numRe : ℤ := -(2*denT*denT*Yz)*(24*Yz) + (13*Aint*12*Yz) + 13*(13*Aint)
      let Dim : ℤ := 13*Aint*12*denT*Yz; let numIm : ℤ := -(4*Yz*numT*denT)*(12*denT*Yz) + (13*numT)*(13*Aint)
      have hwdef : w = ((SZ * numRe) / Dre, (SZ * numIm) / Dim) := by
        dsimp only [w, Wints, numRe, Dre, numIm, Dim, Aint, Yz, numT, denT]
      have hDre_pos : (0:ℤ) < Dre := by
        dsimp only [Dre, Aint, denT, numT, Yz] <;> positivity
      have hDim_pos : (0:ℤ) < Dim := by
        dsimp only [Dim, Aint, denT, numT, Yz] <;> positivity
      have hYz_cast : (Yz:ℝ) = (Y:ℝ) := by dsimp only [Yz, Y]; push_cast; ring
      have htval_eq : tval = (numT:ℝ)/(denT:ℝ) := by
        dsimp only [tval, numT, denT] <;> rw [hskim_k]; push_cast; ring
      have hWre_exact : (numRe:ℝ)/(Dre:ℝ) = Wre := by
        dsimp only [Wre, numRe, Dre, Aint] <;> rw [htval_eq]
        push_cast <;> rw [hYz_cast]
        have hdenT0 : (denT:ℝ) ≠ 0 := by dsimp only [denT]; norm_num
        have hA0 : (denT:ℝ)^2 + (numT:ℝ)^2 * 4 ≠ 0 := by dsimp only [denT, numT]; positivity
        have hB0 : (numT:ℝ)^2 * (denT:ℝ) * 4 + (denT:ℝ)^3 ≠ 0 := by dsimp only [denT, numT]; positivity
        field_simp [hdenT0, hA0, hB0] <;> ring
      have hWim_exact : (numIm:ℝ)/(Dim:ℝ) = Wim := by
        dsimp only [Wim, numIm, Dim, Aint] <;> rw [htval_eq]
        push_cast <;> rw [hYz_cast]
        have hdenT0 : (denT:ℝ) ≠ 0 := by dsimp only [denT]; norm_num
        have hA0 : (denT:ℝ)^2 + (numT:ℝ)^2 * 4 ≠ 0 := by dsimp only [denT, numT]; positivity
        have hB0 : (numT:ℝ)^2 * (denT:ℝ) * 4 + (denT:ℝ)^3 ≠ 0 := by dsimp only [denT, numT]; positivity
        field_simp [hdenT0, hA0, hB0] <;> ring
      have hWre_approx : |(w.1:ℝ)/Sr - Wre| ≤ 1/1099511627776 := by
        have hw1 : w.1 = (SZ * numRe) / Dre := by rw [hwdef]
        rw [hw1] <;> have hrnd := int_div_round_den_x7v2q (SZ * numRe) Dre hDre_pos
        have h1 : ((SZ * numRe : ℤ):ℝ) / (Dre:ℝ) = Sr * Wre := by
          rw [Int.cast_mul, mul_div_assoc, hWre_exact] <;> dsimp only [SZ, Sr]; norm_num
        have hrnd' : |((((SZ * numRe) / Dre : ℤ):ℝ)) - Sr * Wre| ≤ 1 := by
          simpa only [h1] using hrnd
        have hSrne : (Sr:ℝ) ≠ 0 := by norm_num [Sr]
        have he : ((((SZ * numRe) / Dre : ℤ):ℝ) / Sr) - Wre = (((((SZ * numRe) / Dre : ℤ):ℝ)) - Sr * Wre) / Sr := by
          field_simp [hSrne] <;> ring
        rw [he, abs_div, abs_of_pos (by norm_num [Sr] : (0:ℝ) < Sr)]
        have hSrval : Sr = 1099511627776 := by norm_num [Sr]
        have := div_le_div_of_nonneg_right hrnd' (le_of_lt (by norm_num [Sr] : (0:ℝ) < Sr)) <;> simpa only [hSrval] using this
      have hWim_approx : |(w.2:ℝ)/Sr - Wim| ≤ 1/1099511627776 := by
        have hw2 : w.2 = (SZ * numIm) / Dim := by rw [hwdef]
        rw [hw2] <;> have hrnd := int_div_round_den_x7v2q (SZ * numIm) Dim hDim_pos
        have h1 : ((SZ * numIm : ℤ):ℝ) / (Dim:ℝ) = Sr * Wim := by
          rw [Int.cast_mul, mul_div_assoc, hWim_exact] <;> dsimp only [SZ, Sr]; norm_num
        have hrnd' : |((((SZ * numIm) / Dim : ℤ):ℝ)) - Sr * Wim| ≤ 1 := by
          simpa only [h1] using hrnd
        have hSrne : (Sr:ℝ) ≠ 0 := by norm_num [Sr]
        have he : ((((SZ * numIm) / Dim : ℤ):ℝ) / Sr) - Wim = (((((SZ * numIm) / Dim : ℤ):ℝ)) - Sr * Wim) / Sr := by
          field_simp [hSrne] <;> ring
        rw [he, abs_div, abs_of_pos (by norm_num [Sr] : (0:ℝ) < Sr)]
        have hSrval : Sr = 1099511627776 := by norm_num [Sr]
        have := div_le_div_of_nonneg_right hrnd' (le_of_lt (by norm_num [Sr] : (0:ℝ) < Sr)) <;> simpa only [hSrval] using this
      have hWb := W_bound_x7v2q hY27 hY402 ht0v ht1v
      have hWb' : |Wre| + |Wim| ≤ 6 * Real.sqrt (Y:ℝ) := by
        simpa only [Wre, Wim, tval] using hWb
      have hYndiv : ¬ 13 ∣ Y := by
        dsimp only [Y]; intro hd
        have hmod : (13*(Nf kk)+a) % 13 = a % 13 := by omega
        have hzero : (13*(Nf kk)+a) % 13 = 0 := Nat.mod_eq_zero_of_dvd hd <;> have hamod : a % 13 = a := Nat.mod_eq_of_lt (by omega)
        omega
      have hphY := phase_at Y hYposn (by omega) hYndiv
      have hcosY : |Real.cos ((sK kk).im * Real.log (Y:ℝ)) - ((pY.1:ℝ)/Sr)| ≤ 23/500000000 := by
        simpa only [pY] using hphY.1
      have hsinY : |Real.sin ((sK kk).im * Real.log (Y:ℝ)) - ((pY.2:ℝ)/Sr)| ≤ 23/500000000 := by
        simpa only [pY] using hphY.2
      have hangY : ang = (sK kk).im * Real.log (Y:ℝ) := by
        dsimp only [ang, tval]
      have hcosYa : |Real.cos ang - ((pY.1:ℝ)/Sr)| ≤ 23/500000000 := by rwa [hangY]
      have hsinYa : |Real.sin ang - ((pY.2:ℝ)/Sr)| ≤ 23/500000000 := by rwa [hangY]
      have hmodY403 : Y < 403 := by omega
      have hentY : ent Y = tab ⟨Y, hmodY403⟩ := by
        dsimp only [ent]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hmodY403
      have hgoodY := entry_good Y hYposn hmodY403 hYndiv <;> rw [← hentY] at hgoodY
      have hinvY : |(Y:ℝ)^(-(1/2):ℝ) - ((ivf Y:ℝ)/Sr)| ≤ 4/1099511627776 := by
        simpa only [ivf, Sr] using hgoodY.2.2.2
      have hC2 : |((pY.1:ℝ)/Sr)| ≤ 2 := by
        have hca1 := Real.abs_cos_le_one ang <;> rw [abs_le] at hcosYa hca1 ⊢
        constructor <;> linarith [hcosYa.1, hcosYa.2, hca1.1, hca1.2]
      have hSp2 : |((pY.2:ℝ)/Sr)| ≤ 2 := by
        have hsa1 := Real.abs_sin_le_one ang <;> rw [abs_le] at hsinYa hsa1 ⊢
        constructor <;> linarith [hsinYa.1, hsinYa.2, hsa1.1, hsa1.2]
      have hcs : Real.cos ang ^ 2 + Real.sin ang ^ 2 = 1 := by simpa only [add_comm] using Real.sin_sq_add_cos_sq ang
      have hbdiff := boundary_diff_bound_x7v2q (Y := (Y:ℝ))
        (z1 := (Y:ℝ)^(-(1/2):ℝ)) (z2 := (ivf Y:ℝ)/Sr)
        (ca := Real.cos ang) (sa := Real.sin ang)
        (C := (pY.1:ℝ)/Sr) (Sp := (pY.2:ℝ)/Sr)
        (Wre := Wre) (Wim := Wim) (WrI := w.1) (WiI := w.2)
        hY27 hY402 rfl (Real.abs_cos_le_one ang) (Real.abs_sin_le_one ang) hcs
        hcosYa hsinYa hC2 hSp2 hinvY hWb'
        (by simpa only [Sr] using hWre_approx) (by simpa only [Sr] using hWim_approx)
      have hactual_bd : ((Y:ℂ)^(1 - sK kk)/(13*(sK kk-1)) + ((Y:ℂ)^(-(sK kk))/2 + 13*sK kk*((Y:ℂ)^(-(sK kk)-1))/12)) =
          (((Y:ℝ)^(-(1/2):ℝ):ℝ):ℂ) * ((((Real.cos ang:ℝ)):ℂ) + (((-(Real.sin ang):ℝ)):ℂ)*I) * (((Wre:ℝ):ℂ) + ((Wim:ℝ):ℂ)*I) := by
        rw [hbd_eq, hactY]
        have hph_eq : ((((Real.cos ang:ℝ)):ℂ) - ((((Real.sin ang:ℝ)):ℂ))*I) = ((((Real.cos ang:ℝ)):ℂ) + (((-(Real.sin ang):ℝ)):ℂ)*I) := by
          rw [Complex.ofReal_neg]; ring
        rw [hph_eq]
      have hactual_bd2 : (((13*(Nf kk) + a : ℕ) : ℂ)) ^ (1 - sK kk) / (13*(sK kk - 1)) + ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk)) / 2 + 13 * sK kk * ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk) - 1)) / 12) =
          (((Y:ℝ)^(-(1/2):ℝ):ℝ):ℂ) * ((((Real.cos ang:ℝ)):ℂ) + (((-(Real.sin ang):ℝ)):ℂ)*I) * (((Wre:ℝ):ℂ) + ((Wim:ℝ):ℂ)*I) := by
        simpa only [Y] using hactual_bd
      convert hbdiff using 2 <;> rw [hactual_bd2, hcenterY_eq]
      push_cast
      have hSrval : (Sr:ℂ) = 1099511627776 := by norm_num [Sr]
      rw [hSrval] <;> ring_nf <;> try simp only [Complex.I_sq] <;> ring
    let termC : ℕ → ℂ := fun t =>
      (((termInt kk a t).1 : ℂ)/((Sr:ℂ)^3) + (((termInt kk a t).2 : ℂ)/((Sr:ℂ)^3))*I)
    have hShort_split : Short4 kk a = (∑ t ∈ Finset.range (Nf kk), (((13*t + a : ℕ) : ℂ)) ^ (-(sK kk))) + ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (1 - sK kk) / (13*(sK kk - 1)) + ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk)) / 2 + 13 * sK kk * ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk) - 1)) / 12)) := by
      rfl
    have hblock_center_split : (((blockInt kk a).1 : ℂ)/((Sr:ℂ)^3) + (((blockInt kk a).2 : ℂ)/((Sr:ℂ)^3))*I) =
          (∑ t ∈ Finset.range (Nf kk), termC t) + termC (Nf kk) := by
      dsimp only [blockInt] <;> have h := hpart_sum (Nf kk + 1)
      have h' : (((partialInt kk a (Nf kk + 1)).1 : ℂ)/((Sr:ℂ)^3) + (((partialInt kk a (Nf kk + 1)).2 : ℂ)/((Sr:ℂ)^3))*I) =
          ∑ t ∈ Finset.range (Nf kk + 1), termC t := by
        simpa only [termC] using h
      rw [h', Finset.sum_range_succ]
    have hsumdiff : ‖(∑ t ∈ Finset.range (Nf kk), (((13*t + a : ℕ) : ℂ)) ^ (-(sK kk))) - (∑ t ∈ Finset.range (Nf kk), termC t)‖ ≤ (Nf kk : ℝ) * (1/10000000) := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ t ∈ Finset.range (Nf kk), (((((13*t + a : ℕ) : ℂ)) ^ (-(sK kk))) - termC t)‖
          ≤ ∑ t ∈ Finset.range (Nf kk), ‖((((13*t + a : ℕ) : ℂ)) ^ (-(sK kk))) - termC t‖ :=
              norm_sum_le _ _
        _ ≤ ∑ t ∈ Finset.range (Nf kk), (1/10000000 : ℝ) := by
              apply Finset.sum_le_sum <;> intro t ht
              exact hint t (Finset.mem_range.mp ht)
        _ = (Nf kk : ℝ) * (1/10000000) := by simp
    have hblock_total : ‖Short4 kk a - ((((blockInt kk a).1 : ℂ)/((Sr:ℂ)^3)) + ((((blockInt kk a).2 : ℂ)/((Sr:ℂ)^3))*I))‖ ≤ 1/200000 := by
      let bd : ℂ := ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (1 - sK kk) / (13*(sK kk - 1)) + ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk)) / 2 + 13 * sK kk * ((((13*(Nf kk) + a : ℕ) : ℂ)) ^ (-(sK kk) - 1)) / 12))
      have hsplit : Short4 kk a - ((((blockInt kk a).1 : ℂ)/((Sr:ℂ)^3)) + ((((blockInt kk a).2 : ℂ)/((Sr:ℂ)^3))*I)) =
          ((∑ t ∈ Finset.range (Nf kk), (((13*t + a : ℕ) : ℂ)) ^ (-(sK kk))) - (∑ t ∈ Finset.range (Nf kk), termC t)) + (bd - termC (Nf kk)) := by
        rw [hShort_split, hblock_center_split] <;> ring
      rw [hsplit]
      have hbd' : ‖bd - termC (Nf kk)‖ ≤ 1/1000000 := by
        simpa only [bd, termC] using hbd
      calc ‖((∑ t ∈ Finset.range (Nf kk), (((13*t + a : ℕ) : ℂ)) ^ (-(sK kk))) - (∑ t ∈ Finset.range (Nf kk), termC t)) + (bd - termC (Nf kk))‖
          ≤ ‖(∑ t ∈ Finset.range (Nf kk), (((13*t + a : ℕ) : ℂ)) ^ (-(sK kk))) - (∑ t ∈ Finset.range (Nf kk), termC t)‖ + ‖bd - termC (Nf kk)‖ := norm_add_le _ _
        _ ≤ (Nf kk : ℝ) * (1/10000000) + 1/1000000 := by linarith [hsumdiff, hbd']
        _ ≤ 1/200000 := by
            have hN30R : (Nf kk : ℝ) ≤ 30 := by exact_mod_cast hN30
            nlinarith
    have hcent_eq : ((((blockInt kk a).1 : ℂ)/((Sr:ℂ)^3)) + ((((blockInt kk a).2 : ℂ)/((Sr:ℂ)^3))*I)) = centF ⟨kk, hkk⟩ j := by
      have hb := hblocksEq ⟨kk, hkk⟩ j <;> dsimp only [centF]
      rw [← hb]
    rw [← hcent_eq] <;> exact hblock_total
  let zeta13 : ℂ := (Real.sqrt 3 : ℂ)/2 + Complex.I/2
  let wrat : ℕ → ℂ := fun n =>
    let c := coefC ⟨n % 12, Nat.mod_lt n (by decide)⟩; let sn := coefS ⟨n % 12, Nat.mod_lt n (by decide)⟩
    let Cn : ℤ := c.1*K3 + c.2*R3; let Sn : ℤ := sn.1*K3 + sn.2*R3
    (((Cn:ℂ)/(2*(K3:ℂ))) + (((Sn:ℂ)/(2*(K3:ℂ)))*Complex.I))
  have hcoefB : ∀ r : Fin 12, |(coefC r).2| ≤ 1 ∧ |(coefS r).2| ≤ 1 := by decide
  have hsqrt3_real_sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hζ12 : zeta13 ^ 12 = 1 := by
    have hrad : zeta13 = Complex.exp (2 * Real.pi * Complex.I / 12) := by
      dsimp only [zeta13]; rw [← thirteen_generator_radical_x7v2q]
    rw [hrad, ← Complex.exp_nat_mul]
    have harg : ((12 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 12) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [harg, Complex.exp_two_pi_mul_I]
  let quadQ : ℤ → ℤ → ℤ → ℤ → ℂ := fun a b c d =>
    ((((a:ℂ) + (b:ℂ)*(Real.sqrt 3:ℂ))/2) + (((((c:ℂ) + (d:ℂ)*(Real.sqrt 3:ℂ))/2))*Complex.I))
  let stepQ : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p =>
    ((3*p.2.1 - p.2.2.1)/2, (p.1 - p.2.2.2)/2, (p.1 + 3*p.2.2.2)/2, (p.2.1 + p.2.2.1)/2)
  let iterQ : ℕ → ℤ × ℤ × ℤ × ℤ := fun n => Nat.rec (2,0,0,0) (fun _ p => stepQ p) n
  have hstepQ : ∀ (a b c d : ℤ), (2:ℤ) ∣ (3*b - c) → (2:ℤ) ∣ (a - d) → (2:ℤ) ∣ (a + 3*d) → (2:ℤ) ∣ (b + c) → quadQ ((3*b - c)/2) ((a - d)/2) ((a + 3*d)/2) ((b + c)/2) = quadQ a b c d * zeta13 := by
    intro a b c d h1 h2 h3 h4
    have hc1 : (((3*b - c)/2 : ℤ) : ℂ) = (((3*b - c : ℤ) : ℂ) / 2) := by
      simpa only [Int.cast_ofNat] using Int.cast_div_charZero (k := ℂ) h1
    have hc2 : (((a - d)/2 : ℤ) : ℂ) = (((a - d : ℤ) : ℂ) / 2) := by
      simpa only [Int.cast_ofNat] using Int.cast_div_charZero (k := ℂ) h2
    have hc3 : (((a + 3*d)/2 : ℤ) : ℂ) = (((a + 3*d : ℤ) : ℂ) / 2) := by
      simpa only [Int.cast_ofNat] using Int.cast_div_charZero (k := ℂ) h3
    have hc4 : (((b + c)/2 : ℤ) : ℂ) = (((b + c : ℤ) : ℂ) / 2) := by
      simpa only [Int.cast_ofNat] using Int.cast_div_charZero (k := ℂ) h4
    apply Complex.ext <;> simp only [quadQ, zeta13, hc1, hc2, hc3, hc4, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_natCast_re, Complex.div_natCast_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] <;>
      push_cast <;> ring_nf <;> (simp only [sqrt3_r_sq_x7v2q] <;> ring_nf)
  have hdivAll : ∀ n : Fin 11, (3*(iterQ n.val).2.1 - (iterQ n.val).2.2.1) % 2 = 0 ∧ ((iterQ n.val).1 - (iterQ n.val).2.2.2) % 2 = 0 ∧ ((iterQ n.val).1 + 3*(iterQ n.val).2.2.2) % 2 = 0 ∧ ((iterQ n.val).2.1 + (iterQ n.val).2.2.1) % 2 = 0 := by
    decide +kernel
  have hiterQ : ∀ n : ℕ, n ≤ 11 → zeta13 ^ n = quadQ (iterQ n).1 (iterQ n).2.1 (iterQ n).2.2.1 (iterQ n).2.2.2 := by
    intro n <;> induction n with
    | zero => intro _; dsimp only [iterQ, quadQ]; apply Complex.ext <;> simp
    | succ n ih =>
      intro hn <;> rw [pow_succ, ih (by omega)]
      dsimp only [iterQ, stepQ] <;> have hd := hdivAll ⟨n, by omega⟩
      exact (hstepQ (iterQ n).1 (iterQ n).2.1 (iterQ n).2.2.1 (iterQ n).2.2.2
        (Int.dvd_iff_emod_eq_zero.mpr hd.1)
        (Int.dvd_iff_emod_eq_zero.mpr hd.2.1)
        (Int.dvd_iff_emod_eq_zero.mpr hd.2.2.1)
        (Int.dvd_iff_emod_eq_zero.mpr hd.2.2.2)).symm
  have htabQ : ∀ r : Fin 12, iterQ r.val = ((coefC r).1, (coefC r).2, (coefS r).1, (coefS r).2) := by
    decide +kernel
  have hcoeff_base : ∀ r : Fin 12, zeta13 ^ (r:ℕ) = ((((coefC r).1:ℂ) + ((coefC r).2:ℂ)*(Real.sqrt 3:ℂ))/2) + (((((coefS r).1:ℂ) + ((coefS r).2:ℂ)*(Real.sqrt 3:ℂ))/2)*Complex.I) := by
    intro r <;> rw [hiterQ r.val (by omega), htabQ r]
  have hcoeff : ∀ n : ℕ, zeta13 ^ n = ((((coefC ⟨n % 12, Nat.mod_lt n (by decide)⟩).1:ℂ) + ((coefC ⟨n % 12, Nat.mod_lt n (by decide)⟩).2:ℂ)*(Real.sqrt 3:ℂ))/2) + (((((coefS ⟨n % 12, Nat.mod_lt n (by decide)⟩).1:ℂ) + ((coefS ⟨n % 12, Nat.mod_lt n (by decide)⟩).2:ℂ)*(Real.sqrt 3:ℂ))/2)*Complex.I) := by
    intro n <;> have hn : n = 12*(n/12) + n%12 := (Nat.div_add_mod n 12).symm
    conv_lhs => rw [hn, pow_add, pow_mul, hζ12, one_pow, one_mul]
    exact hcoeff_base ⟨n % 12, Nat.mod_lt n (by decide)⟩
  have hR3near : |((R3:ℝ)/(K3:ℝ)) - Real.sqrt 3| ≤ 1/10^12 := by
    have h := sqrt3_near_x7v2q
    have eR : (R3:ℝ)/(K3:ℝ) = (17320508075689/10000000000000:ℝ) := by
      dsimp only [R3, K3]; norm_num
    rw [eR]
    have h13 : (1/10^13:ℝ) ≤ 1/10^12 := by norm_num
    linarith [h]
  have hweight_diff : ∀ n : ℕ, ‖zeta13 ^ n - wrat n‖ ≤ 1/10^12 := by
    intro n
    have hsq : ((Real.sqrt 3 : ℂ) - ((R3:ℂ)/(K3:ℂ))) = (((Real.sqrt 3 - (R3:ℝ)/(K3:ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    have hnorm_sq : ‖(Real.sqrt 3 : ℂ) - ((R3:ℂ)/(K3:ℂ))‖ ≤ 1/10^12 := by
      rw [hsq, Complex.norm_real, Real.norm_eq_abs] <;> have := hR3near
      rw [abs_sub_comm] at this <;> exact this
    rw [hcoeff n]
    have hc1 : |((coefC ⟨n % 12, Nat.mod_lt n (by decide)⟩).2 : ℝ)| ≤ 1 := by
      exact_mod_cast (hcoefB ⟨n % 12, Nat.mod_lt n (by decide)⟩).1
    have hs1 : |((coefS ⟨n % 12, Nat.mod_lt n (by decide)⟩).2 : ℝ)| ≤ 1 := by
      exact_mod_cast (hcoefB ⟨n % 12, Nat.mod_lt n (by decide)⟩).2
    let r : Fin 12 := ⟨n % 12, Nat.mod_lt n (by decide)⟩
    have hwrat : wrat n = ((coefC r).1:ℂ)/2 + ((coefC r).2:ℂ)/2 * ((R3:ℂ)/(K3:ℂ)) + ((((coefS r).1:ℂ)/2 + ((coefS r).2:ℂ)/2 * ((R3:ℂ)/(K3:ℂ))) * Complex.I) := by
      dsimp only [wrat, r] <;> push_cast
      ring
    rw [hwrat]
    have hdiff_eq : ((((coefC r).1:ℂ) + ((coefC r).2:ℂ)*(Real.sqrt 3:ℂ))/2) + (((((coefS r).1:ℂ) + ((coefS r).2:ℂ)*(Real.sqrt 3:ℂ))/2)*Complex.I) - (((coefC r).1:ℂ)/2 + ((coefC r).2:ℂ)/2 * ((R3:ℂ)/(K3:ℂ)) + ((((coefS r).1:ℂ)/2 + ((coefS r).2:ℂ)/2 * ((R3:ℂ)/(K3:ℂ))) * Complex.I)) =
      ((((coefC r).2:ℂ)/2) + ((((coefS r).2:ℂ)/2)*Complex.I)) * ((Real.sqrt 3 : ℂ) - ((R3:ℂ)/(K3:ℂ))) := by ring
    rw [hdiff_eq, norm_mul]
    have hcoefnorm : ‖(((coefC r).2:ℂ)/2) + ((((coefS r).2:ℂ)/2)*Complex.I)‖ ≤ 1 := by
      calc ‖(((coefC r).2:ℂ)/2) + ((((coefS r).2:ℂ)/2)*Complex.I)‖
          ≤ |((((coefC r).2:ℂ)/2) + ((((coefS r).2:ℂ)/2)*Complex.I)).re| + |((((coefC r).2:ℂ)/2) + ((((coefS r).2:ℂ)/2)*Complex.I)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |((coefC r).2 : ℝ)/2| + |((coefS r).2 : ℝ)/2| := by
            simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        _ ≤ 1 := by
            have := hcoefB r
            have h1 : |((coefC r).2 : ℝ)| ≤ 1 := by exact_mod_cast this.1
            have h2 : |((coefS r).2 : ℝ)| ≤ 1 := by exact_mod_cast this.2
            rw [abs_div, abs_div] <;> linarith
    calc ‖(((coefC r).2:ℂ)/2) + ((((coefS r).2:ℂ)/2)*Complex.I)‖ * ‖(Real.sqrt 3 : ℂ) - ((R3:ℂ)/(K3:ℂ))‖
        ≤ 1 * (1/10^12) := mul_le_mul hcoefnorm hnorm_sq (norm_nonneg _) (by norm_num)
      _ = 1/10^12 := by norm_num
  have hzeta_norm : ‖zeta13‖ = 1 := by
    have hsq : ‖zeta13‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [zeta13, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat, Complex.normSq_apply]
      nlinarith [hsqrt3_real_sq]
    nlinarith [norm_nonneg zeta13]
  have hweightnorm : ∀ n : ℕ, ‖zeta13 ^ n‖ = 1 := by
    intro n; rw [norm_pow, hzeta_norm, one_pow]
  have hcent_bound : ∀ (kk : Fin 92) (j : Fin 12), ‖centF kk j‖ ≤ 200 := by
    intro kk j <;> have hb := hstoredBound kk j
    have hSzcast : ((SZ:ℤ):ℝ) = Sr := by dsimp only [SZ,Sr]; norm_num
    have hbR : ((storedBlocks kk j).1 : ℝ)^2 + ((storedBlocks kk j).2 : ℝ)^2 ≤ (200 * (SZ:ℝ)^3)^2 := by
      have hcast : (((storedBlocks kk j).1^2 + (storedBlocks kk j).2^2 : ℤ) : ℝ) ≤ (((200 * SZ^3)^2 : ℤ) : ℝ) := by exact_mod_cast hb
      push_cast at hcast <;> ring_nf at hcast ⊢
      exact hcast
    have hSr3c : ((Sr:ℂ)^3) = ((Sr^3:ℝ):ℂ) := by push_cast; ring
    have hSr3ne : (Sr^3:ℝ) ≠ 0 := by dsimp only [Sr]; norm_num
    have hre : (centF kk j).re = ((storedBlocks kk j).1 : ℝ)/(Sr^3) := by
      have hd1 : ((storedBlocks kk j).1 : ℂ) / ((Sr^3:ℝ):ℂ) = ((((storedBlocks kk j).1 : ℝ)/(Sr^3) : ℝ) : ℂ) := by
        rw [Complex.div_ofReal] <;> apply Complex.ext
        · simp [Complex.intCast_re, Complex.intCast_im, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.div_ofReal_im]
        · simp [Complex.intCast_re, Complex.intCast_im, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.div_ofReal_im]
      have hd2 : ((storedBlocks kk j).2 : ℂ) / ((Sr^3:ℝ):ℂ) = ((((storedBlocks kk j).2 : ℝ)/(Sr^3) : ℝ) : ℂ) := by
        rw [Complex.div_ofReal] <;> apply Complex.ext
        · simp [Complex.intCast_re, Complex.intCast_im, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.div_ofReal_im]
        · simp [Complex.intCast_re, Complex.intCast_im, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.div_ofReal_im]
      dsimp only [centF]; rw [hSr3c, hd1, hd2] <;> simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (centF kk j).im = ((storedBlocks kk j).2 : ℝ)/(Sr^3) := by
      have hd1 : ((storedBlocks kk j).1 : ℂ) / ((Sr^3:ℝ):ℂ) = ((((storedBlocks kk j).1 : ℝ)/(Sr^3) : ℝ) : ℂ) := by
        rw [Complex.div_ofReal] <;> apply Complex.ext
        · simp [Complex.intCast_re, Complex.intCast_im, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.div_ofReal_im]
        · simp [Complex.intCast_re, Complex.intCast_im, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.div_ofReal_im]
      have hd2 : ((storedBlocks kk j).2 : ℂ) / ((Sr^3:ℝ):ℂ) = ((((storedBlocks kk j).2 : ℝ)/(Sr^3) : ℝ) : ℂ) := by
        rw [Complex.div_ofReal] <;> apply Complex.ext
        · simp [Complex.intCast_re, Complex.intCast_im, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.div_ofReal_im]
        · simp [Complex.intCast_re, Complex.intCast_im, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.div_ofReal_im]
      dsimp only [centF]; rw [hSr3c, hd1, hd2] <;> simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hsqnorm : ‖centF kk j‖^2 ≤ 200^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hSr3 : Sr^3 = (SZ:ℝ)^3 := by rw [hSzcast]
      rw [hSr3]
      have hdenpos : (0:ℝ) < ((SZ:ℝ)^3)^2 := by positivity
      calc ((storedBlocks kk j).1 : ℝ) / ((SZ:ℝ)^3) * (((storedBlocks kk j).1 : ℝ) / ((SZ:ℝ)^3)) + ((storedBlocks kk j).2 : ℝ) / ((SZ:ℝ)^3) * (((storedBlocks kk j).2 : ℝ) / ((SZ:ℝ)^3))
          = (((storedBlocks kk j).1 : ℝ)^2 + ((storedBlocks kk j).2 : ℝ)^2) / (((SZ:ℝ)^3)^2) := by
              field_simp [ne_of_gt hdenpos] <;> ring
        _ ≤ (200 * (SZ:ℝ)^3)^2 / (((SZ:ℝ)^3)^2) := by
              exact div_le_div_of_nonneg_right hbR (le_of_lt hdenpos)
        _ = 200^2 := by field_simp [ne_of_gt hdenpos] <;> ring
    nlinarith [norm_nonneg (centF kk j)]
  let approxDFT : ℕ → ℕ → ℂ := fun kk ee =>
    let D := dftInt kk ee
    (((D.1:ℂ)/(denom:ℂ)) + (((D.2:ℂ)/(denom:ℂ))*Complex.I))
  have hfold : ∀ (kk ee : ℕ) (M : ℕ), (List.range M).foldl (fun acc j => let q := termDFT kk ee j;
        (acc.1 + q.1, acc.2 + q.2)) (0,0) =
      (∑ j ∈ Finset.range M, (termDFT kk ee j).1, ∑ j ∈ Finset.range M, (termDFT kk ee j).2) := by
    intro kk ee M <;> induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.foldl_append, ih] <;> simp only [List.foldl, Finset.sum_range_succ]
  have htermDFT_eq : ∀ (kk : Fin 92) (ee : Fin 12) (j : Fin 12), wrat (ee.val * j.val) * centF kk j =
        (((termDFT kk.val ee.val j.val).1 : ℂ)/(denom:ℂ)) + ((((termDFT kk.val ee.val j.val).2 : ℂ)/(denom:ℂ)) * Complex.I) := by
    intro kk ee j
    have hkkF : (⟨kk.val % 92, Nat.mod_lt kk.val (by decide)⟩ : Fin 92) = kk :=
      Fin.ext (Nat.mod_eq_of_lt kk.isLt)
    have hjF : (⟨j.val % 12, Nat.mod_lt j.val (by decide)⟩ : Fin 12) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have hnF : (⟨((ee.val * j.val) % 12) % 12, Nat.mod_lt ((ee.val * j.val) % 12) (by decide)⟩ : Fin 12) = ⟨(ee.val * j.val) % 12, Nat.mod_lt (ee.val * j.val) (by decide)⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))
    dsimp only [termDFT, wrat, centF] <;> rw [hkkF, hjF, hnF]
    push_cast
    have hSZc : ((SZ:ℤ):ℂ) = (Sr:ℂ) := by dsimp only [SZ,Sr]; norm_num
    have hSrne : (Sr:ℂ) ≠ 0 := by norm_num [Sr]
    have hK3ne : (K3:ℂ) ≠ 0 := by dsimp only [K3]; norm_num
    have hden : (denom:ℂ) = 2 * (K3:ℂ) * (Sr:ℂ)^3 := by
      dsimp only [denom]; push_cast; rw [hSZc]
    rw [hden] <;> field_simp [hSrne, hK3ne] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  have happrox_eq : ∀ (kk : Fin 92) (ee : Fin 12), approxDFT kk.val ee.val = ∑ j : Fin 12, wrat (ee.val * j.val) * centF kk j := by
    intro kk ee <;> have hf := hfold kk.val ee.val 12
    have hD : dftInt kk.val ee.val = (∑ j ∈ Finset.range 12, (termDFT kk.val ee.val j).1, ∑ j ∈ Finset.range 12, (termDFT kk.val ee.val j).2) := by
      dsimp only [dftInt]; exact hf
    rw [show approxDFT kk.val ee.val = ((((∑ j ∈ Finset.range 12, (termDFT kk.val ee.val j).1) : ℤ):ℂ)/(denom:ℂ)) + (((((∑ j ∈ Finset.range 12, (termDFT kk.val ee.val j).2) : ℤ):ℂ)/(denom:ℂ))*Complex.I) by
          dsimp only [approxDFT]; rw [hD]]
    rw [Finset.sum_fin_eq_sum_range (fun j : Fin 12 => wrat (ee.val * j.val) * centF kk j)]
    have hterms : ∀ i ∈ Finset.range 12, (if h : i < 12 then wrat (ee.val * i) * centF kk ⟨i, h⟩ else 0) =
        (((termDFT kk.val ee.val i).1 : ℂ)/(denom:ℂ)) + ((((termDFT kk.val ee.val i).2 : ℂ)/(denom:ℂ)) * Complex.I) := by
      intro i hi <;> have hi12 : i < 12 := Finset.mem_range.mp hi
      rw [dif_pos hi12] <;> simpa only [Fin.val_mk] using htermDFT_eq kk ee ⟨i, hi12⟩
    conv_rhs => rw [Finset.sum_congr rfl hterms]
    conv_rhs => rw [Finset.sum_add_distrib]
    have h1 : (((∑ j ∈ Finset.range 12, (termDFT kk.val ee.val j).1 : ℤ) : ℂ)/(denom:ℂ)) = ∑ j ∈ Finset.range 12, (((termDFT kk.val ee.val j).1 : ℂ)/(denom:ℂ)) := by
      rw [Int.cast_sum, Finset.sum_div]
    have h2 : ((((∑ j ∈ Finset.range 12, (termDFT kk.val ee.val j).2 : ℤ) : ℂ)/(denom:ℂ))*Complex.I) = ∑ j ∈ Finset.range 12, ((((termDFT kk.val ee.val j).2 : ℂ)/(denom:ℂ))*Complex.I) := by
      rw [Int.cast_sum, Finset.sum_div, Finset.sum_mul]
    rw [h1, h2] <;> ring
  have hLposQ : ∀ kk : Fin 92, (0:ℚ) < Ltab kk := by
    intro kk; dsimp only [Ltab, Lnum]; split_ifs <;> norm_num
  have hBlock_short : ∀ j : Fin 12, ‖(fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) ((2 : ZMod 13) ^ (j:ℕ)).val (sK k) - Short4 k (aval j)‖ ≤ (487/5000 : ℝ)*(Qk k + 1/10^5) + 13/500000 := by
    intro j; let a := aval j
    have ha1 : 1 ≤ a := by
      have h : ∀ jj : Fin 12, 1 ≤ aval jj := by decide
      exact h j
    have ha12 : a ≤ 12 := by
      have h : ∀ jj : Fin 12, aval jj ≤ 12 := by decide
      exact h j
    have ha_ne0 : a ≠ 0 := by omega
    let aZ : ZMod 13 := (2 : ZMod 13) ^ (j : ℕ)
    have haZval : aZ.val = a := by
      have h : ∀ jj : Fin 12, ((2 : ZMod 13) ^ (jj : ℕ)).val = aval jj := by decide
      exact h j
    let α : ℝ := (a : ℝ)/13
    have hαdef : α = (aZ.val : ℝ)/13 := by rw [haZval]
    have hN1 : 1 ≤ Nf k := hNge k hk
    have hgrid : 0 ≤ (2*(k:ℝ)+1)*(19/4000) ∧ (2*(k:ℝ)+1)*(19/4000) ≤ 1 := by
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k; have hk91 : (k:ℝ) ≤ 91 := by exact_mod_cast (show k ≤ 91 by omega)
      constructor <;> nlinarith
    have ht0 : 0 ≤ (sK k).im := by rw [hskim k]; exact hgrid.1
    have ht1 : (sK k).im ≤ 1 := by rw [hskim k]; exact hgrid.2
    have hE := block_short4_error_x7v2q aZ (by rw [haZval]; exact ha_ne0)
      (Nf k) hN1 (sK k) (hskre k) ht0 ht1 α hαdef (hQnn k) (hqbound k hk)
    have haZval2 : ((2 : ZMod 13) ^ (j : ℕ)).val = aval j := by
      dsimp only [aZ] at haZval; simpa only [a] using haZval
    simpa only [aZ, haZval2, Short4, add_assoc] using hE
  let Eblk : ℝ := (487/5000 : ℝ)*(Qk k + 1/10^5) + 13/500000
  let ShortSum : ℂ := ∑ j : Fin 12, zeta13 ^ (e.val * j.val) * Short4 k (aval j)
  let approxSum : ℂ := ∑ j : Fin 12, wrat (e.val * j.val) * centF ⟨k, hk⟩ j
  let BlockSum : ℂ := ∑ j : Fin 12, zeta13 ^ (e.val * j.val) * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) ((2 : ZMod 13) ^ (j:ℕ)).val (sK k)
  have hShort_approx : ‖ShortSum - approxSum‖ ≤ 1/10000 := by
    have hdecomp : ShortSum - approxSum = (∑ j : Fin 12, zeta13 ^ (e.val * j.val) * (Short4 k (aval j) - centF ⟨k, hk⟩ j)) + (∑ j : Fin 12, (zeta13 ^ (e.val * j.val) - wrat (e.val * j.val)) * centF ⟨k, hk⟩ j) := by
      dsimp only [ShortSum, approxSum] <;> rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl <;> intro j _
      ring
    have h1 : ‖∑ j : Fin 12, zeta13 ^ (e.val * j.val) * (Short4 k (aval j) - centF ⟨k, hk⟩ j)‖ ≤ 12 * (1/200000) := by
      calc ‖∑ j : Fin 12, zeta13 ^ (e.val * j.val) * (Short4 k (aval j) - centF ⟨k, hk⟩ j)‖
          ≤ ∑ j : Fin 12, ‖zeta13 ^ (e.val * j.val) * (Short4 k (aval j) - centF ⟨k, hk⟩ j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 12, (1/200000 : ℝ) := by
            apply Finset.sum_le_sum <;> intro j _
            rw [norm_mul, hweightnorm] <;> simpa using block_sound k hk j
        _ = 12 * (1/200000) := by simp <;> ring
    have h2 : ‖∑ j : Fin 12, (zeta13 ^ (e.val * j.val) - wrat (e.val * j.val)) * centF ⟨k, hk⟩ j‖ ≤ 12 * (1/10^12) * 200 := by
      calc ‖∑ j : Fin 12, (zeta13 ^ (e.val * j.val) - wrat (e.val * j.val)) * centF ⟨k, hk⟩ j‖
          ≤ ∑ j : Fin 12, ‖(zeta13 ^ (e.val * j.val) - wrat (e.val * j.val)) * centF ⟨k, hk⟩ j‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _j : Fin 12, ((1/10^12) * 200) := by
            apply Finset.sum_le_sum <;> intro j _
            rw [norm_mul] <;> have hw := hweight_diff (e.val * j.val)
            have hcb := hcent_bound ⟨k, hk⟩ j <;> exact mul_le_mul hw hcb (norm_nonneg _) (by norm_num)
        _ = 12 * (1/10^12) * 200 := by simp <;> ring
    rw [hdecomp]
    calc ‖(∑ j : Fin 12, zeta13 ^ (e.val * j.val) * (Short4 k (aval j) - centF ⟨k, hk⟩ j)) + (∑ j : Fin 12, (zeta13 ^ (e.val * j.val) - wrat (e.val * j.val)) * centF ⟨k, hk⟩ j)‖
        ≤ ‖∑ j : Fin 12, zeta13 ^ (e.val * j.val) * (Short4 k (aval j) - centF ⟨k, hk⟩ j)‖ + ‖∑ j : Fin 12, (zeta13 ^ (e.val * j.val) - wrat (e.val * j.val)) * centF ⟨k, hk⟩ j‖ := norm_add_le _ _
      _ ≤ 12 * (1/200000) + 12 * (1/10^12) * 200 := by linarith [h1, h2]
      _ ≤ 1/10000 := by norm_num
  have hBlockShort : ‖BlockSum - ShortSum‖ ≤ 12 * Eblk := by
    have hdiff : BlockSum - ShortSum = ∑ j : Fin 12, zeta13 ^ (e.val * j.val) * ((fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) ((2 : ZMod 13) ^ (j:ℕ)).val (sK k) - Short4 k (aval j)) := by
      dsimp only [BlockSum, ShortSum] <;> rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl <;> intro j _
      ring
    rw [hdiff]
    calc ‖∑ j : Fin 12, zeta13 ^ (e.val * j.val) * ((fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) ((2 : ZMod 13) ^ (j:ℕ)).val (sK k) - Short4 k (aval j))‖
        ≤ ∑ j : Fin 12, ‖zeta13 ^ (e.val * j.val) * ((fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) ((2 : ZMod 13) ^ (j:ℕ)).val (sK k) - Short4 k (aval j))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 12, Eblk := by
          apply Finset.sum_le_sum <;> intro j _
          rw [norm_mul, hweightnorm] <;> simpa only [Eblk, one_mul] using hBlock_short j
      _ = 12 * Eblk := by simp <;> ring
  have happrox_lower : (Ltab ⟨k, hk⟩ : ℝ) ≤ ‖approxDFT k e.val‖ := by
    have hch := hcheckZ ⟨k, hk⟩ e <;> rcases hch with hzero | hineq
    · exact absurd hzero (ne_of_gt hepos)
    · have hineqR : (((dftInt k e.val).1 : ℝ)/(denom:ℝ))^2 + (((dftInt k e.val).2 : ℝ)/(denom:ℝ))^2 ≥ (Ltab ⟨k, hk⟩ : ℝ)^2 := by
        have hZR : ((((dftInt k e.val).1 : ℝ)^2 + ((dftInt k e.val).2 : ℝ)^2) * (3125000000:ℝ)^2 ≥ (Lnum k : ℝ)^2 * (denom:ℝ)^2) := by exact_mod_cast hineq
        have hLtabR : (Ltab ⟨k, hk⟩ : ℝ) = (Lnum k : ℝ) / 3125000000 := by
          dsimp only [Ltab]; push_cast; ring
        have hDpos : (0:ℝ) < (denom:ℝ) := by dsimp only [denom, K3, SZ]; positivity
        have hDne : (denom:ℝ) ≠ 0 := ne_of_gt hDpos
        have hKne : (3125000000:ℝ) ≠ 0 := by norm_num
        rw [hLtabR] <;> field_simp [hDne, hKne]
        nlinarith [hZR]
      have hnorm_sq : ‖approxDFT k e.val‖^2 = (((dftInt k e.val).1 : ℝ)/(denom:ℝ))^2 + (((dftInt k e.val).2 : ℝ)/(denom:ℝ))^2 := by
        dsimp only [approxDFT] <;> rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im, Complex.intCast_re, Complex.intCast_im, Complex.normSq_intCast]
        ring
      have hLposR : (0:ℝ) < (Ltab ⟨k, hk⟩ : ℝ) := by
        have := hLposQ ⟨k, hk⟩ <;> exact_mod_cast this
      have hsq : (Ltab ⟨k, hk⟩ : ℝ)^2 ≤ ‖approxDFT k e.val‖^2 := by
        rw [hnorm_sq]; exact hineqR
      exact (sq_le_sq₀ hLposR.le (norm_nonneg _)).mp hsq
  have hLval_eq : (Ltab ⟨k, hk⟩ : ℝ) = (3/250 : ℝ) + 12 * Eblk + 3/20000 := by
    have h := hLformula ⟨k, hk⟩
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at hcast <;> simpa only [Eblk, Qk] using hcast
  have happrox_eq_k : approxDFT k e.val = approxSum := by
    simpa only [approxSum] using happrox_eq ⟨k, hk⟩ e
  have hfinal : (3/250 : ℝ) ≤ ‖BlockSum‖ := by
    have hshort_lower : (Ltab ⟨k, hk⟩ : ℝ) - 1/10000 ≤ ‖ShortSum‖ := by
      have htri := norm_sub_norm_le (approxDFT k e.val) ShortSum <;> rw [norm_sub_rev, happrox_eq_k] at htri
      have hl := happrox_lower; rw [happrox_eq_k] at hl <;> linarith [htri, hl, hShort_approx]
    have hblock_lower : ‖ShortSum‖ - 12 * Eblk ≤ ‖BlockSum‖ := by
      have htri := norm_sub_norm_le ShortSum BlockSum <;> rw [norm_sub_rev] at htri
      linarith [htri, hBlockShort]
    have hcomb : (Ltab ⟨k, hk⟩ : ℝ) - 1/10000 - 12 * Eblk ≤ ‖BlockSum‖ := by
      linarith [hshort_lower, hblock_lower]
    have harith : (3/250 : ℝ) ≤ (Ltab ⟨k, hk⟩ : ℝ) - 1/10000 - 12 * Eblk := by
      rw [hLval_eq]; linarith
    linarith
  -- match the goal with BlockSum
  have heq_goal : (∑ j : Fin 12, ((Real.sqrt 3 : ℂ)/2 + Complex.I/2) ^ (e.val * j.val) * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) ((2 : ZMod 13) ^ (j:ℕ)).val
        ⟨1/2, (2*(k:ℝ)+1)*(19/4000)⟩) = BlockSum := by
    dsimp only [BlockSum] <;> apply Finset.sum_congr rfl
    intro j _
    have hsk : (⟨(1/2:ℝ), (2*(k:ℝ)+1)*(19/4000)⟩ : ℂ) = sK k := by
      apply Complex.ext <;> simp [sK, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simpa only [hsk, zeta13]
  rw [heq_goal] <;> exact hfinal
/-- LEAF Grid location step. Every lower grid point lies on the unit height segment. -/
theorem thirteen_grid_range_x7v2q (k : ℕ) (hk : k < 92) :
    0 ≤ (2 * (k : ℝ) + 1) * (19 / 4000) ∧
      (2 * (k : ℝ) + 1) * (19 / 4000) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk91 : (k : ℝ) ≤ 91 := by exact_mod_cast (show k ≤ 91 by omega)
  constructor <;> linarith

/-! Auxiliary lemmas for the conductor thirteen lower grid, tag x7v2q -/

private lemma sum_Icc13_eq_sum_zmod_x7v2q (g : ZMod 13 → ℂ) :
    (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), g (a : ZMod 13)) = ∑ a : ZMod 13, g a := by
  symm
  refine Finset.sum_bij (fun a _ => if a.val = 0 then 13 else a.val) ?_ ?_ ?_ ?_
  · intro a _
    split_ifs with h
    · exact Finset.mem_Icc.mpr (by norm_num)
    · have hlt := ZMod.val_lt a
      have hpos : 0 < a.val := Nat.pos_of_ne_zero h
      simp only [Finset.mem_Icc]
      constructor <;> omega
  · intro a _ b _ hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · rw [(ZMod.val_eq_zero a).mp ha, (ZMod.val_eq_zero b).mp hb]
    · rw [if_pos ha, if_neg hb] at hab
      have := ZMod.val_lt b
      omega
    · rw [if_neg ha, if_pos hb] at hab
      have := ZMod.val_lt a
      omega
    · rw [if_neg ha, if_neg hb] at hab
      have hcast : ((a.val : ℕ) : ZMod 13) = a := ZMod.natCast_zmod_val a
      have hcastb : ((b.val : ℕ) : ZMod 13) = b := ZMod.natCast_zmod_val b
      have := congrArg (fun n : ℕ => (n : ZMod 13)) hab
      push_cast at this
      rw [hcast, hcastb] at this
      exact this
  · intro b hb
    rw [Finset.mem_Icc] at hb
    by_cases h13 : b = 13
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      simp [h13]
    · have hlt : b < 13 := by omega
      refine ⟨(b : ZMod 13), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hlt]
      have hne : b ≠ 0 := by omega
      simp [hne]
  · intro a _
    congr 1
    by_cases h0 : a.val = 0
    · rw [if_pos h0]
      have ha0 : a = 0 := (ZMod.val_eq_zero a).mp h0
      rw [ha0]; decide
    · rw [if_neg h0]
      exact (ZMod.natCast_zmod_val a).symm

private lemma em2_main_term_eq_x7v2q (s : ℂ) (hs1 : s ≠ 1) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 12) :
    (13 : ℂ) ^ (-s) *
      ((∑ n ∈ Finset.range 100, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
        (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (1 - s) / (s - 1) +
        (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s) / 2 +
        s * (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s - 1) / 12)
    = (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a s + 13 * s * (((1300 + a : ℕ) : ℂ) ^ (-s - 1)) / 12 := by
  set α : ℝ := (a : ℝ) / 13 with hαdef
  have hα0 : 0 < α := by rw [hαdef]; positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef]
    have haR : (a : ℝ) ≤ 13 := by exact_mod_cast (by omega : a ≤ 13)
    linarith
  have hcast (n : ℕ) : ((n : ℂ) + (a : ℂ) / 13) = ((n : ℂ) + (α : ℂ)) := by
    rw [hαdef]; push_cast; ring
  have hCsum : (∑ n ∈ Finset.range 100, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) =
      (∑ n ∈ Finset.range 100, ((n : ℂ) + (α : ℂ)) ^ (-s)) := by
    apply Finset.sum_congr rfl; intro n _; rw [hcast n]
  have hA : (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (1 - s) / (s - 1) =
      ((((100 : ℕ) : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1)) := by rw [hcast 100]
  have hB : (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s) / 2 =
      ((((100 : ℕ) : ℂ) + (α : ℂ)) ^ (-s) / 2) := by rw [hcast 100]
  have hC : s * (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s - 1) / 12 =
      s * ((((100 : ℕ) : ℂ) + (α : ℂ)) ^ (-s - 1)) / 12 := by rw [hcast 100]
  rw [hCsum, hA, hB, hC]
  have h1 := scaled_sum_gen_x7v2q 100 (α := α) hα0.le (s := s)
  have h2 := scaled_A_gen_x7v2q 100 (α := α) hα0.le (s := s) hs1
  have h3 := scaled_B_gen_x7v2q 100 (α := α) hα0.le (s := s)
  have h4 := scaled_C_gen_x7v2q 100 (α := α) hα0.le (s := s)
  have hbaseC (n : ℕ) : ((((13 : ℝ) * ((n : ℝ) + α) : ℝ)) : ℂ) =
      ((13 * n + a : ℕ) : ℂ) := by
    rw [hαdef]; push_cast; field_simp
  have hsumval : (∑ n ∈ Finset.range 100, ((((13 : ℝ) * ((n : ℝ) + α) : ℝ)) : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.range 100, (((13 * n + a : ℕ) : ℂ)) ^ (-s) := by
    apply Finset.sum_congr rfl; intro n _
    rw [hbaseC n]
  have hbase100 : ((((13 : ℝ) * (((100 : ℕ) : ℝ) + α)) : ℝ) : ℂ) =
      ((1300 + a : ℕ) : ℂ) := by
    rw [hαdef]; push_cast; field_simp; norm_num
  have h2' : (13 : ℂ) ^ (-s) * ((((100 : ℕ) : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1)) =
      ((((1300 + a : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1))) := by
    rw [h2, hbase100]
  have h3' : (13 : ℂ) ^ (-s) * ((((100 : ℕ) : ℂ) + (α : ℂ)) ^ (-s) / 2) =
      (((1300 + a : ℕ) : ℂ) ^ (-s) / 2) := by
    rw [h3, hbase100]
  have h4' : (13 : ℂ) ^ (-s) * (s * ((((100 : ℕ) : ℂ) + (α : ℂ)) ^ (-s - 1)) / 12) =
      13 * s * (((1300 + a : ℕ) : ℂ) ^ (-s - 1)) / 12 := by
    rw [h4, hbase100]
  rw [mul_add, mul_add, mul_add, h1, hsumval, h2', h3', h4']

private lemma em2_main_eq_approx_add_x7v2q (χ : DirichletCharacter ℂ 13) (s : ℂ) (hs1 : s ≠ 1) :
    (13 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ (a : ZMod 13) *
      ((∑ n ∈ Finset.range 100, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
        (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (1 - s) / (s - 1) +
        (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s) / 2 +
        s * (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s - 1) / 12)
    = (∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s) +
      (∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), χ (a : ZMod 13) *
        (13 * s * (((1300 + a : ℕ) : ℂ) ^ (-s - 1)) / 12)) := by
  have hZ : (∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s) =
      ∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), χ (a : ZMod 13) * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a s := by
    rw [← sum_Icc13_eq_sum_zmod_x7v2q (fun a : ZMod 13 => χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s)]
    have hset : (Finset.Icc 1 13 : Finset ℕ) = insert 13 ((Finset.Icc 1 12 : Finset ℕ)) := by
      ext n; simp [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have hzero : χ ((13 : ℕ) : ZMod 13) * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) (((13 : ℕ) : ZMod 13)).val s = 0 := by
      have h13 : ((13 : ℕ) : ZMod 13) = 0 := by decide
      rw [h13]
      have hχ0 : χ 0 = 0 := χ.map_zero' (by norm_num : (13 : ℕ) ≠ 1)
      rw [hχ0, zero_mul]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Icc] at ha
    have hlt : a < 13 := by omega
    have hval : ((a : ℕ) : ZMod 13) = (a : ZMod 13) := rfl
    simp only
    rw [ZMod.val_natCast_of_lt hlt]
  have hL : (13 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ (a : ZMod 13) *
      ((∑ n ∈ Finset.range 100, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
        (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (1 - s) / (s - 1) +
        (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s) / 2 +
        s * (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s - 1) / 12)
      = ∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), (χ (a : ZMod 13) * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a s +
        χ (a : ZMod 13) * (13 * s * (((1300 + a : ℕ) : ℂ) ^ (-s - 1)) / 12)) := by
    rw [Finset.mul_sum]
    have hset : (Finset.Icc 1 13 : Finset ℕ) = insert 13 ((Finset.Icc 1 12 : Finset ℕ)) := by
      ext n; simp [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have hzero : (13 : ℂ) ^ (-s) * (χ ((13 : ℕ) : ZMod 13) *
      ((∑ n ∈ Finset.range 100, ((n : ℂ) + ((13 : ℕ) : ℂ) / 13) ^ (-s)) +
        (((100 : ℕ) : ℂ) + ((13 : ℕ) : ℂ) / 13) ^ (1 - s) / (s - 1) +
        (((100 : ℕ) : ℂ) + ((13 : ℕ) : ℂ) / 13) ^ (-s) / 2 +
        s * (((100 : ℕ) : ℂ) + ((13 : ℕ) : ℂ) / 13) ^ (-s - 1) / 12)) = 0 := by
      have h13 : ((13 : ℕ) : ZMod 13) = 0 := by decide
      rw [h13]
      have hχ0 : χ 0 = 0 := χ.map_zero' (by norm_num : (13 : ℕ) ≠ 1)
      rw [hχ0, zero_mul, mul_zero]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Icc] at ha
    have hterm := em2_main_term_eq_x7v2q s hs1 a ha.1 ha.2
    rw [mul_left_comm]
    rw [hterm]
    ring
  rw [hZ, hL, ← Finset.sum_add_distrib]

private lemma thirteen_c_sum_bound_x7v2q (χ : DirichletCharacter ℂ 13) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), χ (a : ZMod 13) *
      (13 * (⟨1 / 2, t⟩ : ℂ) * (((1300 + a : ℕ) : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ) - 1)) / 12)‖ ≤ 9 / 25000 := by
  set s : ℂ := ⟨1 / 2, t⟩ with hs
  have hsre : s.re = 1 / 2 := by rw [hs]
  have hsnorm : ‖s‖ ≤ 1119 / 1000 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hsq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + t ^ 2 := by
      rw [hs, Complex.sq_norm, Complex.normSq_apply]; simp; ring
    nlinarith [norm_nonneg s]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), ‖χ (a : ZMod 13) *
        (13 * s * (((1300 + a : ℕ) : ℂ) ^ (-s - 1)) / 12)‖
      ≤ ∑ _a ∈ (Finset.Icc 1 12 : Finset ℕ), (3 / 100000 : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        rw [Finset.mem_Icc] at ha
        have hchi : ‖χ (a : ZMod 13)‖ ≤ 1 := χ.norm_le_one _
        have h13 : ‖(13 : ℂ)‖ = 13 := by norm_num
        have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
        have hX : ‖(((1300 + a : ℕ) : ℂ) ^ (-s - 1))‖ ≤ 1 / 46800 := by
          have hbasecast : (((1300 + a : ℕ) : ℂ)) = ((((1300 + a : ℕ) : ℝ) : ℂ)) := by
            push_cast; rfl
          rw [hbasecast,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < ((1300 + a : ℕ) : ℝ))]
          have hre : ((-s - 1 : ℂ)).re = -(3 / 2 : ℝ) := by
            have e : (-s - 1 : ℂ) = -(s + 1) := by ring
            rw [e, Complex.neg_re, Complex.add_re, hsre]; norm_num
          rw [hre, Real.rpow_neg (by positivity) (3 / 2)]
          have hXge : (1300 : ℝ) ≤ ((1300 + a : ℕ) : ℝ) := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
          have hsqrt : (36 : ℝ) ≤ Real.sqrt ((1300 + a : ℕ) : ℝ) :=
            Real.le_sqrt_of_sq_le (by linarith)
          have h1 : (((1300 + a : ℕ) : ℝ)) ^ (3 / 2 : ℝ) = ((1300 + a : ℕ) : ℝ) * Real.sqrt ((1300 + a : ℕ) : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
              Real.rpow_one, ← Real.sqrt_eq_rpow]
          rw [h1]
          have hprod : (46800 : ℝ) ≤ ((1300 + a : ℕ) : ℝ) * Real.sqrt ((1300 + a : ℕ) : ℝ) := by
            have h36 : (0 : ℝ) ≤ 36 := by norm_num
            nlinarith
          simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 46800) hprod
        have hstep : ‖s‖ * ‖(((1300 + a : ℕ) : ℂ) ^ (-s - 1))‖ ≤ (1119 / 1000) * (1 / 46800) := by
          exact mul_le_mul hsnorm hX (norm_nonneg _) (by norm_num)
        have htarget : ‖χ (a : ZMod 13) * (13 * s * (((1300 + a : ℕ) : ℂ) ^ (-s - 1)) / 12)‖ =
            ‖χ (a : ZMod 13)‖ * (13 * ‖s‖ * ‖(((1300 + a : ℕ) : ℂ) ^ (-s - 1))‖ / 12) := by
          rw [norm_mul, norm_div, norm_mul, norm_mul, h13, h12]
        rw [htarget]
        have hb : 13 * ‖s‖ * ‖(((1300 + a : ℕ) : ℂ) ^ (-s - 1))‖ / 12 ≤
            13 * (((1119 / 1000) * (1 / 46800)) / 12) := by
          have h1 := div_le_div_of_nonneg_right hstep (by norm_num : (0:ℝ) ≤ 12)
          nlinarith
        calc ‖χ (a : ZMod 13)‖ * (13 * ‖s‖ * ‖(((1300 + a : ℕ) : ℂ) ^ (-s - 1))‖ / 12)
            ≤ 1 * (13 * (((1119 / 1000) * (1 / 46800)) / 12)) := by
              exact mul_le_mul hchi hb (by positivity) (by norm_num)
          _ ≤ 3 / 100000 := by norm_num
    _ = 9 / 25000 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      norm_num [Nat.card_Icc]

private lemma thirteen_em2_error_bound_x7v2q (χ : DirichletCharacter ℂ 13) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖DirichletCharacter.LFunction χ ⟨1 / 2, t⟩ -
      (13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ (a : ZMod 13) *
        ((∑ n ∈ Finset.range 100, ((n : ℂ) + (a : ℂ) / 13) ^ (-(⟨1 / 2, t⟩ : ℂ))) +
          (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (1 - (⟨1 / 2, t⟩ : ℂ)) / ((⟨1 / 2, t⟩ : ℂ) - 1) +
          (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-(⟨1 / 2, t⟩ : ℂ)) / 2 +
          (⟨1 / 2, t⟩ : ℂ) * (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-(⟨1 / 2, t⟩ : ℂ) - 1) / 12)‖ ≤ 5 / 10000 := by
  set s : ℂ := ⟨1 / 2, t⟩ with hs
  have hsre : s.re = 1 / 2 := by rw [hs]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hsre] at this; norm_num at this
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  have hEM := LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.LFunction_EM2_bound_proved χ (s := s) hpos hs1 100
  refine hEM.trans ?_
  push_cast
  have hnorm1 : ‖s‖ ≤ 1119 / 1000 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hsq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + t ^ 2 := by
      rw [hs, Complex.sq_norm, Complex.normSq_apply]; simp; ring
    nlinarith [norm_nonneg s]
  have hnorm2 : ‖s + 1‖ ≤ 1803 / 1000 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hsq : ‖s + 1‖ ^ 2 = (3 / 2) ^ 2 + t ^ 2 := by
      have hsp : s + 1 = ⟨3 / 2, t⟩ := by rw [hs]; apply Complex.ext <;> simp <;> norm_num
      rw [hsp, Complex.sq_norm, Complex.normSq_apply]; simp; ring
    nlinarith [norm_nonneg (s + 1)]
  have h13 : (13 : ℝ) ^ (-s.re) ≤ 2774 / 10000 := by
    rw [hsre]
    have hsq : ((13 : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / 13 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 13)] <;> norm_num
    have hnn : (0 : ℝ) ≤ (13 : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by norm_num) _
    rw [← sq_le_sq₀ hnn (by norm_num)]
    rw [hsq]; norm_num
  have hsum : (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ (a : ZMod 13)‖ *
      (100 + (a : ℝ) / 13) ^ (-s.re - 1)) ≤ 13 / 1000 := by
    have hterm : ∀ a ∈ (Finset.Icc 1 13 : Finset ℕ),
        ‖χ (a : ZMod 13)‖ * (100 + (a : ℝ) / 13) ^ (-s.re - 1) ≤ 1 / 1000 := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have hchi : ‖χ (a : ZMod 13)‖ ≤ 1 := χ.norm_le_one _
      by_cases h13a : a = 13
      · subst h13a
        have h0 : ((13 : ℕ) : ZMod 13) = 0 := by decide
        rw [h0]
        have hχ0 : χ 0 = 0 := χ.map_zero' (by norm_num : (13 : ℕ) ≠ 1)
        rw [hχ0, norm_zero, zero_mul]
        norm_num
      · have hle : ((100 : ℕ) : ℝ) ≤ 100 + (a : ℝ) / 13 := by
          have : (0 : ℝ) ≤ (a : ℝ) / 13 := by positivity
          linarith
        have hp : (100 + (a : ℝ) / 13) ^ (-s.re - 1) ≤ ((100 : ℕ) : ℝ) ^ (-s.re - 1) := by
          rw [hsre]
          exact Real.rpow_le_rpow_of_nonpos (by norm_num) hle (by norm_num)
        have h100 : ((100 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 1) = 1 / 1000 := by
          have h : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
          rw [h, show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 10)]
          norm_num [Real.rpow_neg_one]
        rw [hsre] at hp
        have hnn : (0 : ℝ) ≤ (100 + (a : ℝ) / 13) ^ (-(1 / 2 : ℝ) - 1) :=
          Real.rpow_nonneg (by positivity) _
        calc ‖χ (a : ZMod 13)‖ * (100 + (a : ℝ) / 13) ^ (-(1 / 2 : ℝ) - 1)
            ≤ 1 * (100 + (a : ℝ) / 13) ^ (-(1 / 2 : ℝ) - 1) := by
              exact mul_le_mul_of_nonneg_right hchi hnn
          _ ≤ ((100 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 1) := by rw [one_mul]; exact hp
          _ = 1 / 1000 := h100
    calc ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ (a : ZMod 13)‖ *
          (100 + (a : ℝ) / 13) ^ (-s.re - 1)
        ≤ ∑ _a ∈ (Finset.Icc 1 13 : Finset ℕ), (1 / 1000 : ℝ) := by
          exact Finset.sum_le_sum fun a ha => hterm a ha
      _ = 13 / 1000 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          norm_num [Nat.card_Icc]
  have hss : ((∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ (a : ZMod 13)‖ *
      (100 + (a : ℝ) / 13) ^ (-s.re - 1)) / (s.re + 1)) ≤
      (13 / 1000) / (3 / 2) := by
    exact div_le_div₀ (by norm_num : (0:ℝ) ≤ 13 / 1000) hsum
      (by norm_num : (0:ℝ) < 3 / 2) (by rw [hsre]; norm_num : (3 / 2 : ℝ) ≤ s.re + 1)
  have hprod : ‖s‖ * ‖s + 1‖ / 12 ≤ (1119 / 1000) * (1803 / 1000) / 12 := by
    have := mul_le_mul hnorm1 hnorm2 (norm_nonneg (s + 1)) (by norm_num)
    nlinarith
  have h13nn : 0 ≤ (13 : ℝ) ^ (-s.re) := Real.rpow_nonneg (by norm_num) _
  have hAB : ‖s‖ * ‖s + 1‖ / 12 * (13 : ℝ) ^ (-s.re) ≤
      ((1119 / 1000) * (1803 / 1000) / 12) * (2774 / 10000) := by
    exact mul_le_mul hprod h13 h13nn (by norm_num)
  have hABnn : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 * (13 : ℝ) ^ (-s.re) := by positivity
  have hCnn : 0 ≤ (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ (a : ZMod 13)‖ *
      (100 + (a : ℝ) / 13) ^ (-s.re - 1)) / (s.re + 1) := by positivity
  have hconstnn : (0 : ℝ) ≤ ((1119 / 1000) * (1803 / 1000) / 12) * (2774 / 10000) := by norm_num
  have hfin := mul_le_mul hAB hss hCnn hconstnn
  have hval : ((((1119 : ℝ) / 1000) * ((1803 : ℝ) / 1000) / 12) * (2774 / 10000)) *
      ((13 / 1000) / (3 / 2)) ≤ 5 / 10000 := by norm_num
  have hEqR : ‖s‖ * ‖s + 1‖ / 12 * (13 : ℝ) ^ (-s.re) *
      (∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ (a : ZMod 13)‖ *
        (100 + (a : ℝ) / 13) ^ (-s.re - 1)) / (s.re + 1) =
      (‖s‖ * ‖s + 1‖ / 12 * (13 : ℝ) ^ (-s.re)) *
      ((∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), ‖χ (a : ZMod 13)‖ *
        (100 + (a : ℝ) / 13) ^ (-s.re - 1)) / (s.re + 1)) := by ring
  rw [hEqR]
  exact hfin.trans hval


private lemma thirteen_truncation_error_x7v2q (χ : DirichletCharacter ℂ 13) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖DirichletCharacter.LFunction χ ⟨1 / 2, t⟩ -
      (∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val ⟨1 / 2, t⟩)‖ ≤ 1 / 1000 := by
  set s : ℂ := ⟨1 / 2, t⟩ with hs
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hs] at this; simp at this
  have hmain := em2_main_eq_approx_add_x7v2q χ s hs1
  have hEM := thirteen_em2_error_bound_x7v2q χ t ht0 ht1
  have hC := thirteen_c_sum_bound_x7v2q χ t ht0 ht1
  have hEq : DirichletCharacter.LFunction χ s -
      (∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s) =
      (DirichletCharacter.LFunction χ s -
        (13 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ (a : ZMod 13) *
          ((∑ n ∈ Finset.range 100, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
            (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (1 - s) / (s - 1) +
            (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s) / 2 +
            s * (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s - 1) / 12)) +
      (∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), χ (a : ZMod 13) *
        (13 * s * (((1300 + a : ℕ) : ℂ) ^ (-s - 1)) / 12)) := by
    rw [hmain]; ring
  calc ‖DirichletCharacter.LFunction χ s - (∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s)‖
      = ‖(DirichletCharacter.LFunction χ s -
          (13 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ (a : ZMod 13) *
            ((∑ n ∈ Finset.range 100, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
              (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (1 - s) / (s - 1) +
              (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s) / 2 +
              s * (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s - 1) / 12)) +
        (∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), χ (a : ZMod 13) *
          (13 * s * (((1300 + a : ℕ) : ℂ) ^ (-s - 1)) / 12))‖ := by rw [hEq]
    _ ≤ ‖DirichletCharacter.LFunction χ s -
          (13 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ (a : ZMod 13) *
            ((∑ n ∈ Finset.range 100, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
              (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (1 - s) / (s - 1) +
              (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s) / 2 +
              s * (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s - 1) / 12)‖ +
        ‖∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), χ (a : ZMod 13) *
          (13 * s * (((1300 + a : ℕ) : ℂ) ^ (-s - 1)) / 12)‖ := norm_add_le _ _
    _ ≤ 5 / 10000 + 9 / 25000 := by
        have hEM' : ‖DirichletCharacter.LFunction χ s -
          (13 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 13 : Finset ℕ), χ (a : ZMod 13) *
            ((∑ n ∈ Finset.range 100, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
              (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (1 - s) / (s - 1) +
              (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s) / 2 +
              s * (((100 : ℕ) : ℂ) + (a : ℂ) / 13) ^ (-s - 1) / 12)‖ ≤ 5 / 10000 := by
          simpa only [← hs] using hEM
        exact add_le_add hEM' hC
    _ ≤ 1 / 1000 := by norm_num

private theorem thirteen_grid_lower_x7v2q (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : k < 92) :
    1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  obtain ⟨ht0, ht1⟩ := thirteen_grid_range_x7v2q k hk
  have herr := thirteen_truncation_error_x7v2q χ _ ht0 ht1
  have hfinite := thirteen_finite_lower_x7v2q χ hχ k hk
  have htriangle := norm_sub_norm_le
    (∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩)
    (DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩)
  rw [norm_sub_rev] at htriangle
  linarith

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
  exact thirteen_grid_lower_x7v2q χ hχ k hk

private theorem thirteen_grid_upper_x7v2q (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : k < 11) :
    1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 89396 / 100000 + (2 * k + 1) * (1 / 200)⟩‖ := by
  have hgrid : 0 ≤ 89396 / 100000 + (2 * (k : ℝ) + 1) * (1 / 200) ∧
      89396 / 100000 + (2 * (k : ℝ) + 1) * (1 / 200) ≤ 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk10 : (k : ℝ) ≤ 10 := by exact_mod_cast (show k ≤ 10 by omega)
    constructor <;> nlinarith
  have herr := thirteen_truncation_error_x7v2q χ _ hgrid.1 hgrid.2
  have hfinite := thirteen_finite_upper_q3m8v χ hχ k hk
  have htriangle := norm_sub_norm_le
    (∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val ⟨1 / 2, 89396 / 100000 + (2 * k + 1) * (1 / 200)⟩)
    (DirichletCharacter.LFunction χ ⟨1 / 2, 89396 / 100000 + (2 * k + 1) * (1 / 200)⟩)
  rw [norm_sub_rev] at htriangle
  linarith

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11], critical
line step at conductor `13`, standard numerical reduction, grid lower bounds above the zero:
for `χ` primitive modulo `13` and `k < 11`,
`‖L(1/2 + (89396/100000 + (2k+1)/200) i, χ)‖ ≥ 1/100`. Numerically the minimum over the `11`
characters and the `11` points is about `0.013235`, at the character with `χ(2) = exp(5πi/6)` and
the first point. Class MEDIUM: `11` certified interval evaluations per character. -/
theorem thirteen_grid_upper (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13)
    (k : ℕ) (hk : k < 11) :
    1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 89396 / 100000 + (2 * k + 1) * (1 / 200)⟩‖ := by
  subst hq
  exact thirteen_grid_upper_x7v2q χ hχ k hk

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
  have hbound : 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (763 / 256000)⟩‖ := seventeen_grid_lower_cert_e9w4 χ hχ hq k hk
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
  have hbound : 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := seventeen_grid_upper_cert_e9w4 χ hχ hq k hk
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
