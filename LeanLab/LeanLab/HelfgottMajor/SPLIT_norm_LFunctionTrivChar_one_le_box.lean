import Mathlib
import LeanLab.PNTPort.StrongPNT.StrongPNT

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


/-! ### Transplanted Euler Maclaurin development

The material below is the fully proved development of
`HelfgottMajor/SPLIT_norm_LFunctionTrivChar_one_box_sides` (the downstream split of this
file) together with the `Feed1122ZetaEM4` Euler Maclaurin chain it uses, moved in here so
the four side leaves close from Mathlib plus the clean PNT port `PNTPort.StrongPNT`.
Everything is private helper material above its use site. -/

section Feed1122ZetaEM4Transplant

open Complex Set MeasureTheory Filter Topology

lemma hasDerivWithinAt_fract (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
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
lemma continuous_B2fract : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6)
    (by fun_prop) (by norm_num)
  exact this


/-- A bounded measurable real weight times `x^a`, `Re a < -1`, is integrable on `(1, ∞)`. -/
lemma integrableOn_weight_cpow {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi 1) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hg).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)

/-- `|1/2 - {x}| ≤ 1/2`. -/
lemma abs_half_sub_fract_le (x : ℝ) : |1 / 2 - Int.fract x| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> linarith

/-- `|B₂({x})| ≤ 1/6`. -/
lemma abs_B2_le (x : ℝ) : |(Int.fract x) ^ 2 - Int.fract x + 1 / 6| ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> nlinarith


/-- generic integration by parts on `Ioi 1` against a continuous weight `P` with right
derivative `p`, constant `P0` at the integers. -/
lemma ibp_gen {P p : ℝ → ℝ} (hPc : Continuous P) (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x)
    (hPm : Measurable P) (hpm : Measurable p) {C C' : ℝ} (hPb : ∀ x, |P x| ≤ C)
    (hpb : ∀ x, |p x| ≤ C') {P0 : ℝ} (hP0 : ∀ n : ℕ, P n = P0) {a : ℂ} (ha : a.re < -1) :
    (∫ x in Ioi (1 : ℝ), ((p x : ℝ) : ℂ) * (x : ℂ) ^ a) +
      a * ∫ x in Ioi (1 : ℝ), ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) = -(P0 : ℂ) := by
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * (x : ℂ) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi 1) := integrableOn_weight_cpow hpm hpb ha
  have i2 : IntegrableOn f2 (Ioi 1) := integrableOn_weight_cpow hPm hPb (by simp; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi 1) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by
    intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ a) (a * x ^ (a - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc 1 b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, 1 ≤ n → ∫ x in (1 : ℝ)..n, (f1 x + a * f2 x) = G n - G 1 := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n)
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hGn : ∀ n : ℕ, G n = (P0 : ℂ) * (n : ℂ) ^ a := by
    intro n
    simp only [hG, hP0]
    rfl
  have hG1 : G 1 = (P0 : ℂ) := by
    have := hGn 1
    simpa using this
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi (1 : ℝ), (f1 x + a * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi 1 i12 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ a.re) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply, neg_neg]
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + a * f2 x)) atTop
      (𝓝 (-(P0 : ℂ))) := by
    have : Tendsto (fun n : ℕ => G n - G 1) atTop (𝓝 ((P0 : ℂ) * 0 - P0)) := by
      simp_rw [hGn, hG1]
      exact ((hpow.const_mul _).sub_const _)
    rw [show ((P0 : ℂ) * 0 - P0) = -(P0 : ℂ) by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  exact hval

/-- Integration by parts on `Ioi 1`, first step: `∫ (1/2 - {x}) x^(-s-1) + (s+1)/2 ∫ B₂({x}) x^(-s-2) = 1/12`. -/
lemma ibp_Ioi {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1)) +
      (s + 1) / 2 * ∫ x in Ioi (1 : ℝ), (((Int.fract x) ^ 2 - Int.fract x + 1 / 6 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 2) = 1 / 12 := by
  set B : ℝ → ℝ := fun x => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 with hBdef
  set f1 : ℝ → ℂ := fun x => (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1) with hf1
  set f2 : ℝ → ℂ := fun x => ((B x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2) with hf2
  set G : ℝ → ℂ := fun x => -((B x / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) with hG
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have i1 : IntegrableOn f1 (Ioi 1) :=
    integrableOn_weight_cpow (measurable_const.sub hmf) abs_half_sub_fract_le
      (by simp; linarith)
  have i2 : IntegrableOn f2 (Ioi 1) :=
    integrableOn_weight_cpow (((hmf.pow_const 2).sub hmf).add_const _) abs_B2_le
      (by simp; linarith)
  have i12 : IntegrableOn (fun x => f1 x + (s + 1) / 2 * f2 x) (Ioi 1) :=
    i1.add (i2.const_mul _)
  have hr : (-s - 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  -- right derivative of G
  have hderiv : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivWithinAt G (f1 x + (s + 1) / 2 * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hfr := hasDerivWithinAt_fract x
    have hB : HasDerivWithinAt (fun y => B y / 2) ((2 * Int.fract x * 1 - 1) / 2) (Ioi x) x := by
      have := ((hfr.pow 2).sub hfr).add_const (1 / 6 : ℝ)
      simpa [hBdef] using this.div_const 2
    have hBc := hB.ofReal_comp
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s - 1)) ((-s - 1) * x ^ (-s - 1 - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hBc.neg).mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2, hBdef, Pi.neg_apply]
    have e : (-s - 1 - 1) = -s - 2 := by ring
    rw [e]
    push_cast
    ring
  have hcont : Continuous B := continuous_B2fract
  have hGcont : ∀ b : ℝ, 1 ≤ b → ContinuousOn G (Icc 1 b) := by
    intro b _
    refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_ofReal.comp ((hcont.div_const 2))).neg.continuousOn
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, 1 ≤ n →
      ∫ x in (1 : ℝ)..n, (f1 x + (s + 1) / 2 * f2 x) = G n - G 1 := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n hn')
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hGn : ∀ n : ℕ, G n = -(1 / 12) * (n : ℂ) ^ (-s - 1) := by
    intro n
    simp only [hG, hBdef, Int.fract_natCast]
    push_cast
    ring
  have hG1 : G 1 = -(1 / 12) := by
    have := hGn 1
    simpa using this
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + (s + 1) / 2 * f2 x)) atTop
      (𝓝 (∫ x in Ioi (1 : ℝ), (f1 x + (s + 1) / 2 * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi 1 i12 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := s.re + 1) (by linarith)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply]
      congr 1
      ring
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
    simp
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..n, (f1 x + (s + 1) / 2 * f2 x)) atTop
      (𝓝 (1 / 12)) := by
    have : Tendsto (fun n : ℕ => G n - G 1) atTop (𝓝 (-(1 / 12) * 0 - -(1 / 12))) := by
      simp_rw [hGn, hG1]
      exact ((hpow.const_mul _).sub_const _)
    rw [show (-(1 / 12) * 0 - -(1 / 12) : ℂ) = 1 / 12 by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  exact hval

/-- Euler Maclaurin with one Bernoulli term, `ζ(s) = (s+2)(s+3)/(12(s-1)) - s(s+1)/2 ∫ B₂({u}) u^(-s-2)`, from the lab `ZetaAltFormula`. -/
theorem riemannZeta_eq_EM2 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) / 2 *
      ∫ u in Ioi (1 : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-s - 2) := by
  have hI := ibp_Ioi hs
  rw [ZetaAltFormula hs h1, riemannZeta1]
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hre : (-s - 1).re < -1 := by simp; linarith
  have ipow : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hre one_pos
  have i1 : IntegrableOn (fun x : ℝ => (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))
      (Ioi 1) :=
    integrableOn_weight_cpow (measurable_const.sub measurable_fract) abs_half_sub_fract_le hre
  have hpow : ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt hre one_pos]
    have : (-s - 1 + 1) = -s := by ring
    rw [this]
    simp
  have hsplit : ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      1 / 2 * (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1)) -
        ∫ x in Ioi (1 : ℝ), (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    rw [← integral_const_mul, ← integral_sub (ipow.const_mul _) i1]
    congr 1
    ext x
    push_cast
    ring
  rw [hsplit, hpow]
  set J := ∫ u in Ioi (1 : ℝ), (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
    (u : ℂ) ^ (-s - 2)
  set I1 := ∫ x in Ioi (1 : ℝ), (((1 / 2 - Int.fract x : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1)
  have hI1 : I1 = 1 / 12 - (s + 1) / 2 * J := by linear_combination hI
  rw [hI1]
  field_simp
  ring


/-- `|B₃({x})/3| ≤ 1`, a crude bound. -/
lemma abs_B3_le (x : ℝ) : |((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

/-- `|B₄({x})/12| ≤ 1/360`, since `B₄(y) = y²(1-y)² - 1/30`. -/
lemma abs_B4_le (x : ℝ) :
    |((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12| ≤ 1 / 360 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have e : (Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 =
      (Int.fract x * (1 - Int.fract x)) ^ 2 := by ring
  have hy : 0 ≤ Int.fract x * (1 - Int.fract x) := mul_nonneg h0 (by linarith)
  have hy' : Int.fract x * (1 - Int.fract x) ≤ 1 / 4 := by nlinarith [sq_nonneg (Int.fract x - 1 / 2)]
  rw [abs_le]; constructor <;> nlinarith

/-- `|B₃({x})|/3 ≤ 1`. -/
lemma abs_B3d_le (x : ℝ) : |(Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x| / 3 ≤ 1 := by
  have := abs_B3_le x
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)] at this
  exact this

/-- step three: `∫ B₂ x^(-s-2) = (s+2) ∫ (B₃/3) x^(-s-3)`. -/
lemma ibp3 {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), (((Int.fract x) ^ 2 - Int.fract x + 1 / 6 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) =
      (s + 2) * ∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 +
        1 / 2 * Int.fract x) / 3 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 3) := by
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have hc : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3 := by
    have := ContinuousOn.comp_fract'' (f := fun y : ℝ => (y ^ 3 - 3 / 2 * y ^ 2 + 1 / 2 * y) / 3)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3)
      ((Int.fract x) ^ 2 - Int.fract x + 1 / 6) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 3).sub ((hf.pow 2).const_mul (3 / 2))).add (hf.const_mul (1 / 2)))).div_const 3
    convert this using 1
    simp
    ring
  have h := ibp_gen hc hd (by fun_prop) (((hmf.pow_const 2).sub hmf).add_const _)
    abs_B3_le abs_B2_le (P0 := 0) (by intro n; simp) (a := -s - 2) (by simp; linarith)
  have e : (-s - 2 - 1) = -s - 3 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- step four: `∫ (B₃/3) x^(-s-3) = 1/360 + (s+3) ∫ (B₄/12) x^(-s-4)`. -/
lemma ibp4 {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 +
        1 / 2 * Int.fract x) / 3 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 3)) =
      1 / 360 + (s + 3) * ∫ x in Ioi (1 : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
        (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4) := by
  have hmf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have hc : Continuous fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 4 - 2 * y ^ 3 + y ^ 2 - 1 / 30) / 12) (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ =>
      ((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
      (((Int.fract x) ^ 3 - 3 / 2 * (Int.fract x) ^ 2 + 1 / 2 * Int.fract x) / 3) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((hf.pow 4).sub ((hf.pow 3).const_mul 2)).add (hf.pow 2)).sub_const
      (1 / 30 : ℝ)).div_const 12
    convert this using 1
    simp
    ring
  have h := ibp_gen hc hd (by fun_prop) (by fun_prop) abs_B4_le abs_B3_le
    (P0 := -1 / 360) (by intro n; simp; norm_num) (a := -s - 3) (by simp; linarith)
  have e : (-s - 3 - 1) = -s - 4 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- second order Euler Maclaurin: `ζ(s) = M₂(s) - s(s+1)(s+2)/720 - s(s+1)(s+2)(s+3)/2 · ∫ (B₄({u})/12) u^(-s-4)`. -/
theorem riemannZeta_eq_EM4 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 -
      s * (s + 1) * (s + 2) * (s + 3) / 2 * ∫ x in Ioi (1 : ℝ),
        ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) *
          (x : ℂ) ^ (-s - 4) := by
  rw [riemannZeta_eq_EM2 hs h1, ibp3 hs, ibp4 hs]
  ring

/-- a bounded real weight against `x^a` on `Ioi 1`: `‖∫‖ ≤ C / (-Re a - 1)`. -/
lemma norm_weight_int_le {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {a : ℂ} (ha : a.re < -1) :
    ‖∫ x in Ioi (1 : ℝ), ((g x : ℝ) : ℂ) * (x : ℂ) ^ a‖ ≤ C / (-a.re - 1) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul C
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt ha one_pos
  have hval : ∫ x in Ioi (1 : ℝ), C * x ^ a.re = C / (-a.re - 1) := by
    rw [integral_const_mul, hI, Real.one_rpow]
    have hp : a.re + 1 ≠ 0 := by linarith
    have hq : -a.re - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ hint ?_
  · exact (integrableOn_weight_cpow hg hC ha).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)


end Feed1122ZetaEM4Transplant

section BoxSidesTransplant

open Real Complex MeasureTheory Filter Topology

/-! ### Stage 1: Euler Maclaurin with three Bernoulli terms (EM6) -/

/-- `|B₅({x})| ≤ 6`, crude. -/
private lemma abs_B5poly_le (x : ℝ) :
    |Int.fract x ^ 5 - 5 / 2 * Int.fract x ^ 4 + 5 / 3 * Int.fract x ^ 3 -
      1 / 6 * Int.fract x| ≤ 6 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h3 : Int.fract x ^ 3 ≤ 1 := pow_le_one₀ h0 h1.le
  have h4 : Int.fract x ^ 4 ≤ 1 := pow_le_one₀ h0 h1.le
  have h5 : Int.fract x ^ 5 ≤ 1 := pow_le_one₀ h0 h1.le
  have h6 : (0:ℝ) ≤ Int.fract x ^ 5 := by positivity
  have h7 : (0:ℝ) ≤ Int.fract x ^ 3 := by positivity
  have h8 : (0:ℝ) ≤ Int.fract x ^ 4 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- `|B₅({x})/60| ≤ 1/4`. -/
private lemma abs_B5_le (x : ℝ) :
    |(Int.fract x ^ 5 - 5 / 2 * Int.fract x ^ 4 + 5 / 3 * Int.fract x ^ 3 -
      1 / 6 * Int.fract x) / 60| ≤ 1 / 4 := by
  have h := abs_B5poly_le x
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 60)]
  linarith

/-- `|B₆({x})| ≤ 1/42`, since `B₆(y) = 1/42 - w²/2 - w³`, `w = y(1-y) ∈ [0,1/4]`. -/
private lemma abs_B6poly_le (x : ℝ) :
    |Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
      1 / 2 * Int.fract x ^ 2 + 1 / 42| ≤ 1 / 42 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  set y := Int.fract x with hy
  have hy0 : 0 ≤ y := h0
  have hy1 : y ≤ 1 := h1.le
  set w := y * (1 - y) with hw
  have hw0 : 0 ≤ w := by rw [hw]; nlinarith
  have hw1 : w ≤ 1 / 4 := by rw [hw]; nlinarith [sq_nonneg (y - 1/2)]
  have key : y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42 =
      1 / 42 - w ^ 2 / 2 - w ^ 3 := by rw [hw]; ring
  rw [key, abs_le]
  constructor <;> nlinarith

/-- `|B₆({x})/360| ≤ 1/15120`. -/
private lemma abs_B6_le (x : ℝ) :
    |(Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
      1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360| ≤ 1 / 15120 := by
  have h := abs_B6poly_le x
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 360)]
  linarith

/-- `B₅({x})/60` is continuous. -/
private lemma continuous_B5fract : Continuous fun x : ℝ =>
    (Int.fract x ^ 5 - 5 / 2 * Int.fract x ^ 4 + 5 / 3 * Int.fract x ^ 3 -
      1 / 6 * Int.fract x) / 60 := by
  have := ContinuousOn.comp_fract''
    (f := fun y : ℝ => (y ^ 5 - 5 / 2 * y ^ 4 + 5 / 3 * y ^ 3 - 1 / 6 * y) / 60)
    (by fun_prop) (by norm_num)
  exact this

/-- right derivative of `B₅({x})/60` is `B₄({x})/12`. -/
private lemma deriv_B5fract (x : ℝ) : HasDerivWithinAt (fun x : ℝ =>
    (Int.fract x ^ 5 - 5 / 2 * Int.fract x ^ 4 + 5 / 3 * Int.fract x ^ 3 -
      1 / 6 * Int.fract x) / 60)
    ((Int.fract x ^ 4 - 2 * Int.fract x ^ 3 + Int.fract x ^ 2 - 1 / 30) / 12)
    (Set.Ioi x) x := by
  have hf := hasDerivWithinAt_fract x
  have := ((((hf.pow 5).sub ((hf.pow 4).const_mul (5 / 2))).add
    ((hf.pow 3).const_mul (5 / 3))).sub (hf.const_mul (1 / 6))).div_const 60
  convert this using 1
  simp
  ring

/-- `B₆({x})/360` is continuous. -/
private lemma continuous_B6fract : Continuous fun x : ℝ =>
    (Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
      1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 := by
  have := ContinuousOn.comp_fract''
    (f := fun y : ℝ => (y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42) / 360)
    (by fun_prop) (by norm_num)
  exact this

/-- right derivative of `B₆({x})/360` is `B₅({x})/60`. -/
private lemma deriv_B6fract (x : ℝ) : HasDerivWithinAt (fun x : ℝ =>
    (Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
      1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360)
    ((Int.fract x ^ 5 - 5 / 2 * Int.fract x ^ 4 + 5 / 3 * Int.fract x ^ 3 -
      1 / 6 * Int.fract x) / 60)
    (Set.Ioi x) x := by
  have hf := hasDerivWithinAt_fract x
  have := (((((hf.pow 6).sub ((hf.pow 5).const_mul 3)).add
    ((hf.pow 4).const_mul (5 / 2))).sub ((hf.pow 2).const_mul (1 / 2))).add_const
    (1 / 42)).div_const 360
  convert this using 1
  simp
  ring

/-- step five: `∫ (B₄/12) x^(-s-4) = (s+4) ∫ (B₅/60) x^(-s-5)`. -/
private lemma ibp5 {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 4 - 2 * Int.fract x ^ 3 +
        Int.fract x ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) =
      (s + 4) * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 5 - 5 / 2 * Int.fract x ^ 4 +
        5 / 3 * Int.fract x ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 5) := by
  have h := ibp_gen continuous_B5fract deriv_B5fract
    (by fun_prop) (by fun_prop) abs_B5_le abs_B4_le
    (P0 := 0) (by intro n; simp) (a := -s - 4) (by simp; linarith)
  have e : (-s - 4 - 1) = -s - 5 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- step six: `∫ (B₅/60) x^(-s-5) = -1/15120 + (s+5) ∫ (B₆/360) x^(-s-6)`. -/
private lemma ibp6 {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 5 - 5 / 2 * Int.fract x ^ 4 +
        5 / 3 * Int.fract x ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 5)) =
      -1 / 15120 + (s + 5) * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 -
        3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 +
        1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  have h := ibp_gen continuous_B6fract deriv_B6fract
    (by fun_prop) (by fun_prop) abs_B6_le abs_B5_le
    (P0 := 1 / 15120) (by intro n; simp; norm_num) (a := -s - 5) (by simp; linarith)
  have e : (-s - 5 - 1) = -s - 6 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- third order Euler Maclaurin:
`ζ(s) = (s+2)(s+3)/(12(s-1)) - s(s+1)(s+2)/720 + s(s+1)(s+2)(s+3)(s+4)/30240 - s(s+1)(s+2)(s+3)(s+4)(s+5)/2 ∫ (B₆({x})/360) x^(-s-6)`. -/
private theorem riemannZeta_eq_EM6 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 -
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 *
        ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
          5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
            (x : ℂ) ^ (-s - 6) := by
  have hJ : (∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 4 - 2 * Int.fract x ^ 3 +
      Int.fract x ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) =
      (s + 4) * (-1 / 15120 + (s + 5) * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 -
        3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 +
        1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)) := by
    rw [ibp5 hs]
    congr 1
    exact ibp6 hs
  rw [riemannZeta_eq_EM4 hs h1, hJ]
  ring



/-- the parent formula: `g s = P(s) - Q6(s) * J6(s)` on `Re s > 0`, `s ≠ 1`. -/
private theorem LFunctionTrivChar₁_eq_EM6 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s =
      ((s + 2) * (s + 3) / 12 - (s - 1) * s * (s + 1) * (s + 2) / 720 +
        (s - 1) * s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 -
        (s - 1) * s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 *
          ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
            5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
              (x : ℂ) ^ (-s - 6)) := by
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h1]
  simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul]
  rw [riemannZeta_eq_EM6 hs h1]
  field_simp [sub_ne_zero.mpr h1]
  ring

/-- derivative of the third order Euler Maclaurin remainder in `s`. -/
private lemma hasDerivAt_J6 {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => ∫ x in Set.Ioi (1 : ℝ),
        (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
          1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-z - 6))
      (∫ x in Set.Ioi (1 : ℝ),
        (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
          1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) *
            (-(Real.log x))) s := by
  set g : ℝ → ℝ := fun x => (Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
    5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 with hg
  have hgmeas : Measurable g := by rw [hg]; fun_prop
  have hgbd : ∀ x, |g x| ≤ 1 / 15120 := fun x => by rw [hg]; exact abs_B6_le x
  set F : ℂ → ℝ → ℂ := fun z x => ((g x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 6) with hF
  set F' : ℂ → ℝ → ℂ := fun z x => ((g x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 6) * (-(Real.log x))
    with hF'
  set ε : ℝ := s.re / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set bound : ℝ → ℝ := fun x => (1 / 15120) * (x ^ (-s.re / 2 - 6) * |Real.log x|) with hbound
  let μ : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  have hmem : ∀ᵐ x ∂μ, 1 < x := by
    have h : ∀ᵐ x ∂μ, x ∈ Set.Ioi (1 : ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [h] with x hx
    exact hx
  have hgm : Measurable fun x : ℝ => ((g x : ℝ) : ℂ) := Complex.measurable_ofReal.comp hgmeas
  have hcp : ∀ z : ℂ, Measurable fun x : ℝ => (x : ℂ) ^ (-z - 6) :=
    fun z => Complex.measurable_ofReal.pow_const _
  have hlogm : Measurable fun x : ℝ => (-(Real.log x) : ℂ) :=
    (Complex.measurable_ofReal.comp Real.measurable_log).neg
  have hF_meas : ∀ᶠ z : ℂ in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    filter_upwards with z
    have h : AEStronglyMeasurable (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 6)) μ :=
      (hgm.mul (hcp z)).aestronglyMeasurable
    simpa only [hF] using h
  have hF_int : Integrable (F s) μ := by
    have hi := integrableOn_weight_cpow hgmeas hgbd (a := -s - 6)
      (by simp; linarith)
    simpa only [hF, μ, IntegrableOn] using hi
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    have h : AEStronglyMeasurable
        (fun x : ℝ => (((g x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)) * (-(Real.log x) : ℂ)) μ :=
      ((hgm.mul (hcp s)).mul hlogm).aestronglyMeasurable
    simpa only [hF', Pi.mul_apply, Pi.neg_apply, Complex.ofReal_neg] using h
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [hmem] with x hx z hz
    have hx1 : (1:ℝ) ≤ x := le_of_lt hx
    have hx0 : (0:ℝ) < x := lt_trans zero_lt_one hx
    have hzre : s.re / 2 ≤ z.re := by
      have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
        simpa using Complex.abs_re_le_norm (z - s)
      have h2 : ‖z - s‖ < ε := by simpa [Complex.dist_eq] using hz
      have h3 : |z.re - s.re| < ε := lt_of_le_of_lt h1 h2
      rw [abs_lt] at h3
      rw [hε] at h3
      linarith [h3.1]
    have e1 : ‖F' z x‖ = |g x| * x ^ (-z.re - 6) * |Real.log x| := by
      rw [hF']
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    have hbd : |g x| ≤ 1 / 15120 := hgbd x
    have hmono : x ^ (-z.re - 6) ≤ x ^ (-s.re / 2 - 6) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hp : (0:ℝ) ≤ x ^ (-z.re - 6) := Real.rpow_nonneg hx0.le _
    have hp2 : (0:ℝ) ≤ x ^ (-s.re / 2 - 6) := Real.rpow_nonneg hx0.le _
    have hlg : (0:ℝ) ≤ |Real.log x| := abs_nonneg _
    rw [e1, hbound]
    have := mul_le_mul (mul_le_mul hbd hmono hp (by norm_num : (0:ℝ) ≤ 1 / 15120)) le_rfl hlg
      (by positivity)
    calc |g x| * x ^ (-z.re - 6) * |Real.log x|
        ≤ 1 / 15120 * x ^ (-s.re / 2 - 6) * |Real.log x| := this
      _ = 1 / 15120 * (x ^ (-s.re / 2 - 6) * |Real.log x|) := by rw [mul_assoc]
  have hbound_int : Integrable bound μ := by
    have hi := integrable_log_over_pow (r := -s.re / 2 - 5) (by linarith) (N := 1) (by norm_num)
    have h1 : Integrable (fun x : ℝ => (1 / 15120) * (‖x ^ (-s.re / 2 - 5 - 1)‖ * ‖Real.log x‖)) μ := by
      simpa only [μ, Nat.cast_one] using hi.const_mul (1 / 15120)
    have he : (-s.re / 2 - 5 - 1 : ℝ) = -s.re / 2 - 6 := by ring
    rw [he] at h1
    refine h1.congr ?_
    filter_upwards [hmem] with x hx
    simp only [hbound, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hx),
      Real.abs_rpow_of_nonneg (le_of_lt (lt_trans zero_lt_one hx))]
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun z => F z x) (F' z x) z := by
    filter_upwards [hmem] with x hx z _
    have hx0 : (0:ℝ) < x := lt_trans zero_lt_one hx
    have hxc : ((x : ℂ)) ≠ 0 := by
      simpa using (Complex.ofReal_ne_zero.mpr hx0.ne')
    have hA : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 6))
        ((x : ℂ) ^ (-z - 6) * (Real.log x : ℂ) * (-1)) z := by
      have hbase : HasDerivAt (fun u : ℂ => (x : ℂ) ^ u)
          ((x : ℂ) ^ (-z - 6) * (Real.log x : ℂ) * 1) (-z - 6) := by
        have h := HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w : ℂ => w) (f' := 1)
          (hasDerivAt_id (-z - 6)) (Or.inl hxc)
        have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
          rw [← Complex.ofReal_log hx0.le]
        rw [hlog] at h
        simpa using h
      have hinner : HasDerivAt (fun w : ℂ => -w - 6) (-1) z := by
        simpa using ((hasDerivAt_id z).neg.sub_const 6)
      have h3 := hbase.comp z hinner
      convert h3 using 2 <;> simp [Function.comp_apply] <;> ring
    have h4 := hA.const_mul (((g x : ℝ) : ℂ))
    have hfuneq : (fun w : ℂ => F w x) =
        fun y : ℂ => ((g x : ℝ) : ℂ) * ((x : ℂ) ^ (-y - 6)) := by
      funext y
      rfl
    have hdeq : F' z x = ((g x : ℝ) : ℂ) * ((x : ℂ) ^ (-z - 6) * (Real.log x : ℂ) * (-1)) := by
      rw [hF']
      set A := (x : ℂ) ^ (-z - 6) with hAe
      set L := ((Real.log x : ℝ) : ℂ) with hLe
      ring
    rw [hfuneq, hdeq]
    exact h4
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s hεpos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  simpa only [hF, hF', hg, μ, Complex.ofReal_neg] using key


/-! ### Stage 3: the polynomial forms and the derivative formula -/

private lemma Ppoly_eq (s : ℂ) :
    ((s + 2) * (s + 3) / 12 - (s - 1) * s * (s + 1) * (s + 2) / 720 +
      (s - 1) * s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240) =
      (s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 := by
  ring

private lemma Q6poly_eq (s : ℂ) :
    (s - 1) * s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 =
      (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 := by
  ring

private lemma hasDerivAt_Ppoly (s : ℂ) :
    HasDerivAt (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 +
      12660 * z + 15120) / 30240)
      ((6 * s ^ 5 + 45 * s ^ 4 - 68 * s ^ 3 - 207 * s ^ 2 + 5072 * s + 12660) / 30240) s := by
  have h6 : HasDerivAt (fun z : ℂ => z ^ 6) (6 * s ^ 5) s := by
    simpa using hasDerivAt_pow 6 s
  have h5 : HasDerivAt (fun z : ℂ => 9 * z ^ 5) (9 * (5 * s ^ 4)) s := by
    have := (hasDerivAt_pow 5 s).const_mul (9:ℂ)
    simpa using this
  have h4 : HasDerivAt (fun z : ℂ => 17 * z ^ 4) (17 * (4 * s ^ 3)) s := by
    have := (hasDerivAt_pow 4 s).const_mul (17:ℂ)
    simpa using this
  have h3 : HasDerivAt (fun z : ℂ => 69 * z ^ 3) (69 * (3 * s ^ 2)) s := by
    have := (hasDerivAt_pow 3 s).const_mul (69:ℂ)
    simpa using this
  have h2 : HasDerivAt (fun z : ℂ => 2536 * z ^ 2) (2536 * (2 * s)) s := by
    have := (hasDerivAt_pow 2 s).const_mul (2536:ℂ)
    simpa using this
  have h1 : HasDerivAt (fun z : ℂ => 12660 * z) (12660 * 1) s := by
    have := (hasDerivAt_id s).const_mul (12660:ℂ)
    simpa using this
  have hsum : HasDerivAt (fun z : ℂ => z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 +
      2536 * z ^ 2 + 12660 * z + 15120)
      (6 * s ^ 5 + 9 * (5 * s ^ 4) - 17 * (4 * s ^ 3) - 69 * (3 * s ^ 2) + 2536 * (2 * s) +
        12660 * 1) s := by
    have h := ((((((h6.add h5).sub h4).sub h3).add h2).add h1).add_const 15120)
    simpa only [Pi.add_apply, Pi.sub_apply] using h
  have := hsum.div_const 30240
  convert this using 1
  ring

private lemma hasDerivAt_Q6poly (s : ℂ) :
    HasDerivAt (fun z : ℂ => (z ^ 7 + 14 * z ^ 6 + 70 * z ^ 5 + 140 * z ^ 4 + 49 * z ^ 3 -
      154 * z ^ 2 - 120 * z) / 2)
      ((7 * s ^ 6 + 84 * s ^ 5 + 350 * s ^ 4 + 560 * s ^ 3 + 147 * s ^ 2 - 308 * s - 120) / 2) s := by
  have h7 : HasDerivAt (fun z : ℂ => z ^ 7) (7 * s ^ 6) s := by
    simpa using hasDerivAt_pow 7 s
  have h6 : HasDerivAt (fun z : ℂ => 14 * z ^ 6) (14 * (6 * s ^ 5)) s := by
    have := (hasDerivAt_pow 6 s).const_mul (14:ℂ)
    simpa using this
  have h5 : HasDerivAt (fun z : ℂ => 70 * z ^ 5) (70 * (5 * s ^ 4)) s := by
    have := (hasDerivAt_pow 5 s).const_mul (70:ℂ)
    simpa using this
  have h4 : HasDerivAt (fun z : ℂ => 140 * z ^ 4) (140 * (4 * s ^ 3)) s := by
    have := (hasDerivAt_pow 4 s).const_mul (140:ℂ)
    simpa using this
  have h3 : HasDerivAt (fun z : ℂ => 49 * z ^ 3) (49 * (3 * s ^ 2)) s := by
    have := (hasDerivAt_pow 3 s).const_mul (49:ℂ)
    simpa using this
  have h2 : HasDerivAt (fun z : ℂ => 154 * z ^ 2) (154 * (2 * s)) s := by
    have := (hasDerivAt_pow 2 s).const_mul (154:ℂ)
    simpa using this
  have h1 : HasDerivAt (fun z : ℂ => 120 * z) (120 * 1) s := by
    have := (hasDerivAt_id s).const_mul (120:ℂ)
    simpa using this
  have hsum : HasDerivAt (fun z : ℂ => z ^ 7 + 14 * z ^ 6 + 70 * z ^ 5 + 140 * z ^ 4 + 49 * z ^ 3 -
      154 * z ^ 2 - 120 * z)
      (7 * s ^ 6 + 14 * (6 * s ^ 5) + 70 * (5 * s ^ 4) + 140 * (4 * s ^ 3) + 49 * (3 * s ^ 2) -
        154 * (2 * s) - 120 * 1) s := by
    have h := ((((((h7.add h6).add h5).add h4).add h3).sub h2).sub h1)
    convert h using 1
  have := hsum.div_const 2
  convert this using 1
  ring

private lemma hasDerivAt_Ppoly' (s : ℂ) :
    HasDerivAt (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z +
      12660) / 30240)
      ((30 * s ^ 4 + 180 * s ^ 3 - 204 * s ^ 2 - 414 * s + 5072) / 30240) s := by
  have h5 : HasDerivAt (fun z : ℂ => 6 * z ^ 5) (6 * (5 * s ^ 4)) s := by
    have := (hasDerivAt_pow 5 s).const_mul (6:ℂ)
    simpa using this
  have h4 : HasDerivAt (fun z : ℂ => 45 * z ^ 4) (45 * (4 * s ^ 3)) s := by
    have := (hasDerivAt_pow 4 s).const_mul (45:ℂ)
    simpa using this
  have h3 : HasDerivAt (fun z : ℂ => 68 * z ^ 3) (68 * (3 * s ^ 2)) s := by
    have := (hasDerivAt_pow 3 s).const_mul (68:ℂ)
    simpa using this
  have h2 : HasDerivAt (fun z : ℂ => 207 * z ^ 2) (207 * (2 * s)) s := by
    have := (hasDerivAt_pow 2 s).const_mul (207:ℂ)
    simpa using this
  have h1 : HasDerivAt (fun z : ℂ => 5072 * z) (5072 * 1) s := by
    have := (hasDerivAt_id s).const_mul (5072:ℂ)
    simpa using this
  have hsum : HasDerivAt (fun z : ℂ => 6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 +
      5072 * z + 12660)
      (6 * (5 * s ^ 4) + 45 * (4 * s ^ 3) - 68 * (3 * s ^ 2) - 207 * (2 * s) + 5072 * 1) s := by
    have h := (((((h5.add h4).sub h3).sub h2).add h1).add_const 12660)
    simpa only [Pi.add_apply, Pi.sub_apply] using h
  have := hsum.div_const 30240
  convert this using 1
  ring

/-- the derivative formula for `g = LFunctionTrivChar₁ 1 = (s-1)ζ(s)`, in terms of the third
order Euler Maclaurin remainder. -/
private theorem deriv_LFunctionTrivChar₁_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s =
      (6 * s ^ 5 + 45 * s ^ 4 - 68 * s ^ 3 - 207 * s ^ 2 + 5072 * s + 12660) / 30240 -
      ((7 * s ^ 6 + 84 * s ^ 5 + 350 * s ^ 4 + 560 * s ^ 3 + 147 * s ^ 2 - 308 * s - 120) / 2 *
          (∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
            5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
              (x : ℂ) ^ (-s - 6)) +
        (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 *
          (∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
            5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
              (x : ℂ) ^ (-s - 6) * (-(Real.log x)))) := by
  set Jf : ℂ → ℂ := fun z : ℂ => ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 -
    3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
      (x : ℂ) ^ (-z - 6) with hJf
  set Jf' : ℂ := ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
    5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
      (x : ℂ) ^ (-s - 6) * (-(Real.log x)) with hJf'
  have hJder : HasDerivAt Jf Jf' s := by
    rw [hJf, hJf']
    exact hasDerivAt_J6 hs
  have hev : (fun z : ℂ => DirichletCharacter.LFunctionTrivChar₁ 1 z) =ᶠ[𝓝 s]
      (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z +
        15120) / 30240 - (z ^ 7 + 14 * z ^ 6 + 70 * z ^ 5 + 140 * z ^ 4 + 49 * z ^ 3 -
          154 * z ^ 2 - 120 * z) / 2 * Jf z) := by
    have hopen : {z : ℂ | 0 < z.re ∧ z ≠ 1} ∈ 𝓝 s :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).mem_nhds ⟨hs, h1⟩
    filter_upwards [hopen] with z hz
    have h := LFunctionTrivChar₁_eq_EM6 hz.1 hz.2
    rw [hJf]
    simp only
    rw [h, Ppoly_eq, Q6poly_eq]
  have hd : HasDerivAt (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 +
      2536 * z ^ 2 + 12660 * z + 15120) / 30240 - (z ^ 7 + 14 * z ^ 6 + 70 * z ^ 5 +
        140 * z ^ 4 + 49 * z ^ 3 - 154 * z ^ 2 - 120 * z) / 2 * Jf z)
      ((6 * s ^ 5 + 45 * s ^ 4 - 68 * s ^ 3 - 207 * s ^ 2 + 5072 * s + 12660) / 30240 -
        ((7 * s ^ 6 + 84 * s ^ 5 + 350 * s ^ 4 + 560 * s ^ 3 + 147 * s ^ 2 - 308 * s - 120) / 2 *
          Jf s + (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 -
            120 * s) / 2 * Jf')) s := by
    have hmul := (hasDerivAt_Q6poly s).mul hJder
    have hsub := (hasDerivAt_Ppoly s).sub hmul
    convert hsub using 1
  rw [hev.deriv_eq]
  exact hd.deriv


/-! ### Stage 4a: bounds on the remainder and on `P''` -/

private lemma norm_J6_le {s : ℂ} (hs : 0 < s.re) :
    ‖∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
      5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 6)‖ ≤ (1 / 15120) / (s.re + 5) := by
  have h := norm_weight_int_le
    (g := fun x : ℝ => (Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
      1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360) (by fun_prop) abs_B6_le
    (a := -s - 6) (by simp; linarith)
  have e : (-(-s - 6).re - 1) = s.re + 5 := by simp; ring
  rw [e] at h
  exact h

private lemma norm_J6'_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
      5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 6) * (-(Real.log x))‖ ≤
      (1 / 15120) / ((s.re + 4) * (s.re + 5)) := by
  have hσ : (0:ℝ) < s.re := by linarith
  have hbdd : ∀ x ∈ Set.Ioi (1:ℝ),
      ‖(((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
        1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) *
          (-(Real.log x))‖ ≤ (1 / 15120) * (x ^ (-s.re - 6) * (x - 1)) := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    have hx0 : (0:ℝ) < x := lt_trans zero_lt_one hx
    have hW : ‖(((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
        1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ)‖ ≤ 1 / 15120 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_B6_le x
    have hcp : ‖(x : ℂ) ^ (-s - 6)‖ = x ^ (-s.re - 6) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp
    have hlog : |Real.log x| ≤ x - 1 := by
      have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
      have h2 : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx)
      rw [abs_of_nonneg h2]; exact h1
    have hpos : (0:ℝ) ≤ x ^ (-s.re - 6) := Real.rpow_nonneg hx0.le _
    calc ‖(((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
        1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) *
          (-(Real.log x))‖
        = ‖(((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
          1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ)‖ * ‖(x : ℂ) ^ (-s - 6)‖ *
            ‖(-(Real.log x) : ℂ)‖ := by simp only [norm_mul]
      _ = ‖(((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 -
          1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ)‖ * x ^ (-s.re - 6) *
            |Real.log x| := by
            rw [hcp]; simp [Real.norm_eq_abs]
      _ ≤ (1 / 15120) * x ^ (-s.re - 6) * (x - 1) := by
            refine mul_le_mul (mul_le_mul hW le_rfl hpos (by norm_num)) hlog (abs_nonneg _)
              (by positivity)
      _ = (1 / 15120) * (x ^ (-s.re - 6) * (x - 1)) := by rw [mul_assoc]
  have hI1 : IntegrableOn (fun x : ℝ => x ^ (-s.re - 5)) (Set.Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hI2 : IntegrableOn (fun x : ℝ => x ^ (-s.re - 6)) (Set.Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hI12 : IntegrableOn (fun x : ℝ => x ^ (-s.re - 6) * (x - 1)) (Set.Ioi (1:ℝ)) := by
    refine (hI1.sub hI2).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hx
    have hx0 : (0:ℝ) < x := lt_trans zero_lt_one hx
    simp only [Pi.sub_apply]
    have hh := Real.rpow_add hx0 (-s.re - 6) 1
    rw [show (-s.re - 6 + 1) = -s.re - 5 from by ring, Real.rpow_one] at hh
    rw [hh, mul_sub, mul_one]
  have hval : ∫ x in Set.Ioi (1:ℝ), (x ^ (-s.re - 6) * (x - 1)) =
      1 / ((s.re + 4) * (s.re + 5)) := by
    have e1 : ∀ x ∈ Set.Ioi (1:ℝ), x ^ (-s.re - 6) * (x - 1) =
        x ^ (-s.re - 5) - x ^ (-s.re - 6) := by
      intro x hx
      rw [Set.mem_Ioi] at hx
      have hx0 : (0:ℝ) < x := lt_trans zero_lt_one hx
      have hh := Real.rpow_add hx0 (-s.re - 6) 1
      rw [show (-s.re - 6 + 1) = -s.re - 5 from by ring, Real.rpow_one] at hh
      rw [hh, mul_sub, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_sub hI1 hI2,
      integral_Ioi_rpow_of_lt (by linarith : (-s.re - 5 : ℝ) < -1) one_pos,
      integral_Ioi_rpow_of_lt (by linarith : (-s.re - 6 : ℝ) < -1) one_pos]
    rw [show (-s.re - 5 + 1 : ℝ) = -s.re - 4 from by ring,
      show (-s.re - 6 + 1 : ℝ) = -s.re - 5 from by ring,
      Real.one_rpow, Real.one_rpow,
      show -s.re - 4 = -(s.re + 4) from by ring,
      show -s.re - 5 = -(s.re + 5) from by ring]
    simp only [div_neg, neg_neg, neg_div]
    have h4 : s.re + 4 ≠ 0 := by linarith
    have h5 : s.re + 5 ≠ 0 := by linarith
    field_simp
    ring
  calc ‖∫ x in Set.Ioi (1:ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
      5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
        (x : ℂ) ^ (-s - 6) * (-(Real.log x))‖
      ≤ ∫ x in Set.Ioi (1:ℝ), ‖(((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
        5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) *
          (x : ℂ) ^ (-s - 6) * (-(Real.log x))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (1:ℝ), (1 / 15120) * (x ^ (-s.re - 6) * (x - 1)) := by
        refine integral_mono_ae ?_ ?_ ?_
        · refine Integrable.mono' (hI12.const_mul (1/15120)) ?_ ?_
          · have hm1 : Measurable fun x : ℝ => (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 +
                5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) :=
              Complex.measurable_ofReal.comp (by fun_prop)
            have hm2 : Measurable fun x : ℝ => (x : ℂ) ^ (-s - 6) :=
              Complex.measurable_ofReal.pow_const _
            have hm3 : Measurable fun x : ℝ => (-(Real.log x) : ℂ) :=
              (Complex.measurable_ofReal.comp Real.measurable_log).neg
            exact ((hm1.mul hm2).mul hm3).norm.aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbdd x hx
        · exact hI12.const_mul (1/15120)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact hbdd x hx
    _ = (1 / 15120) * (1 / ((s.re + 4) * (s.re + 5))) := by rw [integral_const_mul, hval]
    _ = (1 / 15120) / ((s.re + 4) * (s.re + 5)) := by ring

private lemma norm_Ppoly''_le {z : ℂ} (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 17 / 10)
    (h3 : 1 ≤ z.im) (h4 : z.im ≤ 2) :
    ‖(30 * z ^ 4 + 180 * z ^ 3 - 204 * z ^ 2 - 414 * z + 5072) / 30240‖ ≤ 41 / 100 := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hz0 : (0:ℝ) ≤ ‖z‖ := norm_nonneg z
  have hz2 : ‖z‖ ^ 2 ≤ 689 / 100 := by rw [hsq]; nlinarith
  have hz : ‖z‖ ≤ 263 / 100 := by nlinarith
  have tri1 : ‖30 * z ^ 4 + 180 * z ^ 3 - 204 * z ^ 2 - 414 * z + 5072‖
      ≤ ‖30 * z ^ 4 + 180 * z ^ 3 - 204 * z ^ 2 - 414 * z‖ + ‖(5072:ℂ)‖ := norm_add_le _ _
  have tri2 : ‖30 * z ^ 4 + 180 * z ^ 3 - 204 * z ^ 2 - 414 * z‖
      ≤ ‖30 * z ^ 4 + 180 * z ^ 3 - 204 * z ^ 2‖ + ‖(414:ℂ) * z‖ := norm_sub_le _ _
  have tri3 : ‖30 * z ^ 4 + 180 * z ^ 3 - 204 * z ^ 2‖
      ≤ ‖30 * z ^ 4 + 180 * z ^ 3‖ + ‖(204:ℂ) * z ^ 2‖ := norm_sub_le _ _
  have tri4 : ‖30 * z ^ 4 + 180 * z ^ 3‖ ≤ ‖(30:ℂ) * z ^ 4‖ + ‖(180:ℂ) * z ^ 3‖ :=
    norm_add_le _ _
  have e1 : ‖(30:ℂ) * z ^ 4‖ = 30 * ‖z‖ ^ 4 := by rw [norm_mul, norm_pow]; norm_num
  have e2 : ‖(180:ℂ) * z ^ 3‖ = 180 * ‖z‖ ^ 3 := by rw [norm_mul, norm_pow]; norm_num
  have e3 : ‖(204:ℂ) * z ^ 2‖ = 204 * ‖z‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
  have e4 : ‖(414:ℂ) * z‖ = 414 * ‖z‖ := by rw [norm_mul]; norm_num
  have e5 : ‖(5072:ℂ)‖ = 5072 := by norm_num
  rw [e1, e2] at tri4
  rw [e3] at tri3
  rw [e4] at tri2
  rw [e5] at tri1
  have hmain : ‖30 * z ^ 4 + 180 * z ^ 3 - 204 * z ^ 2 - 414 * z + 5072‖ ≤
      30 * ‖z‖ ^ 4 + 180 * ‖z‖ ^ 3 + 204 * ‖z‖ ^ 2 + 414 * ‖z‖ + 5072 := by
    linarith
  have hz3 : ‖z‖ ^ 3 ≤ 181 / 10 := by nlinarith
  have hz4 : ‖z‖ ^ 4 ≤ 95 / 2 := by nlinarith
  calc ‖(30 * z ^ 4 + 180 * z ^ 3 - 204 * z ^ 2 - 414 * z + 5072) / 30240‖
      = ‖30 * z ^ 4 + 180 * z ^ 3 - 204 * z ^ 2 - 414 * z + 5072‖ / 30240 := by
        rw [norm_div]; norm_num
    _ ≤ (30 * ‖z‖ ^ 4 + 180 * ‖z‖ ^ 3 + 204 * ‖z‖ ^ 2 + 414 * ‖z‖ + 5072) / 30240 := by
        rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 30240)]
        linarith
    _ ≤ 41 / 100 := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 30240)]
        nlinarith




/-! ### Stage 4b: exact grid values of `P` and `P'` -/

private lemma Pg_top_0 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((1 / 2 : ℂ) + (((((0 : ℕ)) : ℂ) + 1 / 2) * (3 / 10)) + 2 * Complex.I)‖ ≤ ((11907:ℝ)/10000:ℝ) := by
  have hpt : ((1 / 2 : ℂ) + (((((0 : ℕ)) : ℂ) + 1 / 2) * (3 / 10)) + 2 * Complex.I) = (((13:ℝ)/20):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((13:ℝ)/20):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((965760036749:ℝ)/1935360000000):ℂ) + (((2905693681:ℝ)/2688000000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((965760036749:ℝ)/1935360000000):ℂ) + (((2905693681:ℝ)/2688000000):ℂ) * Complex.I‖ =
      Real.sqrt ((((965760036749:ℝ)/1935360000000):ℝ) ^ 2 + (((2905693681:ℝ)/2688000000):ℝ) ^ 2) := by
    rw [show ‖(((965760036749:ℝ)/1935360000000):ℂ) + (((2905693681:ℝ)/2688000000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((965760036749:ℝ)/1935360000000):ℂ) + (((2905693681:ℝ)/2688000000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((965760036749:ℝ)/1935360000000):ℝ) ^ 2 + (((2905693681:ℝ)/2688000000):ℝ) ^ 2 ≤ ((11907:ℝ)/10000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((965760036749:ℝ)/1935360000000):ℝ) ^ 2 + (((2905693681:ℝ)/2688000000):ℝ) ^ 2) ≤ Real.sqrt (((11907:ℝ)/10000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((11907:ℝ)/10000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_top_1 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((1 / 2 : ℂ) + (((((1 : ℕ)) : ℂ) + 1 / 2) * (3 / 10)) + 2 * Complex.I)‖ ≤ ((2703:ℝ)/2000:ℝ) := by
  have hpt : ((1 / 2 : ℂ) + (((((1 : ℕ)) : ℂ) + 1 / 2) * (3 / 10)) + 2 * Complex.I) = (((19:ℝ)/20):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((19:ℝ)/20):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((1317653008901:ℝ)/1935360000000):ℂ) + (((1344814207:ℝ)/1152000000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((1317653008901:ℝ)/1935360000000):ℂ) + (((1344814207:ℝ)/1152000000):ℂ) * Complex.I‖ =
      Real.sqrt ((((1317653008901:ℝ)/1935360000000):ℝ) ^ 2 + (((1344814207:ℝ)/1152000000):ℝ) ^ 2) := by
    rw [show ‖(((1317653008901:ℝ)/1935360000000):ℂ) + (((1344814207:ℝ)/1152000000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((1317653008901:ℝ)/1935360000000):ℂ) + (((1344814207:ℝ)/1152000000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((1317653008901:ℝ)/1935360000000):ℝ) ^ 2 + (((1344814207:ℝ)/1152000000):ℝ) ^ 2 ≤ ((2703:ℝ)/2000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((1317653008901:ℝ)/1935360000000):ℝ) ^ 2 + (((1344814207:ℝ)/1152000000):ℝ) ^ 2) ≤ Real.sqrt (((2703:ℝ)/2000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((2703:ℝ)/2000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_top_2 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((1 / 2 : ℂ) + (((((2 : ℕ)) : ℂ) + 1 / 2) * (3 / 10)) + 2 * Complex.I)‖ ≤ ((15207:ℝ)/10000:ℝ) := by
  have hpt : ((1 / 2 : ℂ) + (((((2 : ℕ)) : ℂ) + 1 / 2) * (3 / 10)) + 2 * Complex.I) = (((5:ℝ)/4):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((5:ℝ)/4):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((21610825:ℝ)/24772608):ℂ) + (((642839:ℝ)/516096):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((21610825:ℝ)/24772608):ℂ) + (((642839:ℝ)/516096):ℂ) * Complex.I‖ =
      Real.sqrt ((((21610825:ℝ)/24772608):ℝ) ^ 2 + (((642839:ℝ)/516096):ℝ) ^ 2) := by
    rw [show ‖(((21610825:ℝ)/24772608):ℂ) + (((642839:ℝ)/516096):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((21610825:ℝ)/24772608):ℂ) + (((642839:ℝ)/516096):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((21610825:ℝ)/24772608):ℝ) ^ 2 + (((642839:ℝ)/516096):ℝ) ^ 2 ≤ ((15207:ℝ)/10000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((21610825:ℝ)/24772608):ℝ) ^ 2 + (((642839:ℝ)/516096):ℝ) ^ 2) ≤ Real.sqrt (((15207:ℝ)/10000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((15207:ℝ)/10000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_top_3 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((1 / 2 : ℂ) + (((((3 : ℕ)) : ℂ) + 1 / 2) * (3 / 10)) + 2 * Complex.I)‖ ≤ ((1697:ℝ)/1000:ℝ) := by
  have hpt : ((1 / 2 : ℂ) + (((((3 : ℕ)) : ℂ) + 1 / 2) * (3 / 10)) + 2 * Complex.I) = (((31:ℝ)/20):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((31:ℝ)/20):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((2071319032061:ℝ)/1935360000000):ℂ) + (((3539923367:ℝ)/2688000000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((2071319032061:ℝ)/1935360000000):ℂ) + (((3539923367:ℝ)/2688000000):ℂ) * Complex.I‖ =
      Real.sqrt ((((2071319032061:ℝ)/1935360000000):ℝ) ^ 2 + (((3539923367:ℝ)/2688000000):ℝ) ^ 2) := by
    rw [show ‖(((2071319032061:ℝ)/1935360000000):ℂ) + (((3539923367:ℝ)/2688000000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((2071319032061:ℝ)/1935360000000):ℂ) + (((3539923367:ℝ)/2688000000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((2071319032061:ℝ)/1935360000000):ℝ) ^ 2 + (((3539923367:ℝ)/2688000000):ℝ) ^ 2 ≤ ((1697:ℝ)/1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((2071319032061:ℝ)/1935360000000):ℝ) ^ 2 + (((3539923367:ℝ)/2688000000):ℝ) ^ 2) ≤ Real.sqrt (((1697:ℝ)/1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((1697:ℝ)/1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_left_0 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((1 / 2 : ℂ) + (1 + ((((0 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ ((4237:ℝ)/5000:ℝ) := by
  have hpt : ((1 / 2 : ℂ) + (1 + ((((0 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I) = (((1:ℝ)/2):ℂ) + (((9:ℝ)/8):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((1:ℝ)/2):ℂ) + (((9:ℝ)/8):ℂ) * Complex.I) =
      (((184720397:ℝ)/293601280):ℂ) + (((5207617:ℝ)/9175040):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((184720397:ℝ)/293601280):ℂ) + (((5207617:ℝ)/9175040):ℂ) * Complex.I‖ =
      Real.sqrt ((((184720397:ℝ)/293601280):ℝ) ^ 2 + (((5207617:ℝ)/9175040):ℝ) ^ 2) := by
    rw [show ‖(((184720397:ℝ)/293601280):ℂ) + (((5207617:ℝ)/9175040):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((184720397:ℝ)/293601280):ℂ) + (((5207617:ℝ)/9175040):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((184720397:ℝ)/293601280):ℝ) ^ 2 + (((5207617:ℝ)/9175040):ℝ) ^ 2 ≤ ((4237:ℝ)/5000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((184720397:ℝ)/293601280):ℝ) ^ 2 + (((5207617:ℝ)/9175040):ℝ) ^ 2) ≤ Real.sqrt (((4237:ℝ)/5000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((4237:ℝ)/5000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_left_1 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((1 / 2 : ℂ) + (1 + ((((1 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ ((4533:ℝ)/5000:ℝ) := by
  have hpt : ((1 / 2 : ℂ) + (1 + ((((1 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I) = (((1:ℝ)/2):ℂ) + (((11:ℝ)/8):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((1:ℝ)/2):ℂ) + (((11:ℝ)/8):ℂ) * Complex.I) =
      (((4594634279:ℝ)/7927234560):ℂ) + (((57555707:ℝ)/82575360):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((4594634279:ℝ)/7927234560):ℂ) + (((57555707:ℝ)/82575360):ℂ) * Complex.I‖ =
      Real.sqrt ((((4594634279:ℝ)/7927234560):ℝ) ^ 2 + (((57555707:ℝ)/82575360):ℝ) ^ 2) := by
    rw [show ‖(((4594634279:ℝ)/7927234560):ℂ) + (((57555707:ℝ)/82575360):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((4594634279:ℝ)/7927234560):ℂ) + (((57555707:ℝ)/82575360):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((4594634279:ℝ)/7927234560):ℝ) ^ 2 + (((57555707:ℝ)/82575360):ℝ) ^ 2 ≤ ((4533:ℝ)/5000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((4594634279:ℝ)/7927234560):ℝ) ^ 2 + (((57555707:ℝ)/82575360):ℝ) ^ 2) ≤ Real.sqrt (((4533:ℝ)/5000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((4533:ℝ)/5000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_left_2 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((1 / 2 : ℂ) + (1 + ((((2 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ ((2447:ℝ)/2500:ℝ) := by
  have hpt : ((1 / 2 : ℂ) + (1 + ((((2 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I) = (((1:ℝ)/2):ℂ) + (((13:ℝ)/8):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((1:ℝ)/2):ℂ) + (((13:ℝ)/8):ℂ) * Complex.I) =
      (((824837611:ℝ)/1585446912):ℂ) + (((13692185:ℝ)/16515072):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((824837611:ℝ)/1585446912):ℂ) + (((13692185:ℝ)/16515072):ℂ) * Complex.I‖ =
      Real.sqrt ((((824837611:ℝ)/1585446912):ℝ) ^ 2 + (((13692185:ℝ)/16515072):ℝ) ^ 2) := by
    rw [show ‖(((824837611:ℝ)/1585446912):ℂ) + (((13692185:ℝ)/16515072):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((824837611:ℝ)/1585446912):ℂ) + (((13692185:ℝ)/16515072):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((824837611:ℝ)/1585446912):ℝ) ^ 2 + (((13692185:ℝ)/16515072):ℝ) ^ 2 ≤ ((2447:ℝ)/2500:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((824837611:ℝ)/1585446912):ℝ) ^ 2 + (((13692185:ℝ)/16515072):ℝ) ^ 2) ≤ Real.sqrt (((2447:ℝ)/2500:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((2447:ℝ)/2500:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_left_3 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((1 / 2 : ℂ) + (1 + ((((3 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ ((10651:ℝ)/10000:ℝ) := by
  have hpt : ((1 / 2 : ℂ) + (1 + ((((3 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I) = (((1:ℝ)/2):ℂ) + (((15:ℝ)/8):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((1:ℝ)/2):ℂ) + (((15:ℝ)/8):ℂ) * Complex.I) =
      (((79461835:ℝ)/176160768):ℂ) + (((5311585:ℝ)/5505024):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((79461835:ℝ)/176160768):ℂ) + (((5311585:ℝ)/5505024):ℂ) * Complex.I‖ =
      Real.sqrt ((((79461835:ℝ)/176160768):ℝ) ^ 2 + (((5311585:ℝ)/5505024):ℝ) ^ 2) := by
    rw [show ‖(((79461835:ℝ)/176160768):ℂ) + (((5311585:ℝ)/5505024):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((79461835:ℝ)/176160768):ℂ) + (((5311585:ℝ)/5505024):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((79461835:ℝ)/176160768):ℝ) ^ 2 + (((5311585:ℝ)/5505024):ℝ) ^ 2 ≤ ((10651:ℝ)/10000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((79461835:ℝ)/176160768):ℝ) ^ 2 + (((5311585:ℝ)/5505024):ℝ) ^ 2) ≤ Real.sqrt (((10651:ℝ)/10000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((10651:ℝ)/10000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_right_0 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((17 / 10 : ℂ) + (1 + ((((0 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ ((15491:ℝ)/10000:ℝ) := by
  have hpt : ((17 / 10 : ℂ) + (1 + ((((0 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I) = (((17:ℝ)/10):ℂ) + (((9:ℝ)/8):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((17:ℝ)/10):ℂ) + (((9:ℝ)/8):ℂ) * Complex.I) =
      (((18520905544031:ℝ)/13762560000000):ℂ) + (((2749594881:ℝ)/3584000000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((18520905544031:ℝ)/13762560000000):ℂ) + (((2749594881:ℝ)/3584000000):ℂ) * Complex.I‖ =
      Real.sqrt ((((18520905544031:ℝ)/13762560000000):ℝ) ^ 2 + (((2749594881:ℝ)/3584000000):ℝ) ^ 2) := by
    rw [show ‖(((18520905544031:ℝ)/13762560000000):ℂ) + (((2749594881:ℝ)/3584000000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((18520905544031:ℝ)/13762560000000):ℂ) + (((2749594881:ℝ)/3584000000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((18520905544031:ℝ)/13762560000000):ℝ) ^ 2 + (((2749594881:ℝ)/3584000000):ℝ) ^ 2 ≤ ((15491:ℝ)/10000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((18520905544031:ℝ)/13762560000000):ℝ) ^ 2 + (((2749594881:ℝ)/3584000000):ℝ) ^ 2) ≤ Real.sqrt (((15491:ℝ)/10000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((15491:ℝ)/10000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_right_1 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((17 / 10 : ℂ) + (1 + ((((1 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ ((16023:ℝ)/10000:ℝ) := by
  have hpt : ((17 / 10 : ℂ) + (1 + ((((1 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I) = (((17:ℝ)/10):ℂ) + (((11:ℝ)/8):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((17:ℝ)/10):ℂ) + (((11:ℝ)/8):ℂ) * Complex.I) =
      (((161210465981279:ℝ)/123863040000000):ℂ) + (((30141813691:ℝ)/32256000000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((161210465981279:ℝ)/123863040000000):ℂ) + (((30141813691:ℝ)/32256000000):ℂ) * Complex.I‖ =
      Real.sqrt ((((161210465981279:ℝ)/123863040000000):ℝ) ^ 2 + (((30141813691:ℝ)/32256000000):ℝ) ^ 2) := by
    rw [show ‖(((161210465981279:ℝ)/123863040000000):ℂ) + (((30141813691:ℝ)/32256000000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((161210465981279:ℝ)/123863040000000):ℂ) + (((30141813691:ℝ)/32256000000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((161210465981279:ℝ)/123863040000000):ℝ) ^ 2 + (((30141813691:ℝ)/32256000000):ℝ) ^ 2 ≤ ((16023:ℝ)/10000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((161210465981279:ℝ)/123863040000000):ℝ) ^ 2 + (((30141813691:ℝ)/32256000000):ℝ) ^ 2) ≤ Real.sqrt (((16023:ℝ)/10000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((16023:ℝ)/10000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_right_2 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((17 / 10 : ℂ) + (1 + ((((2 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ ((1667:ℝ)/1000:ℝ) := by
  have hpt : ((17 / 10 : ℂ) + (1 + ((((2 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I) = (((17:ℝ)/10):ℂ) + (((13:ℝ)/8):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((17:ℝ)/10):ℂ) + (((13:ℝ)/8):ℂ) * Complex.I) =
      (((155047197683279:ℝ)/123863040000000):ℂ) + (((35509355453:ℝ)/32256000000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((155047197683279:ℝ)/123863040000000):ℂ) + (((35509355453:ℝ)/32256000000):ℂ) * Complex.I‖ =
      Real.sqrt ((((155047197683279:ℝ)/123863040000000):ℝ) ^ 2 + (((35509355453:ℝ)/32256000000):ℝ) ^ 2) := by
    rw [show ‖(((155047197683279:ℝ)/123863040000000):ℂ) + (((35509355453:ℝ)/32256000000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((155047197683279:ℝ)/123863040000000):ℂ) + (((35509355453:ℝ)/32256000000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((155047197683279:ℝ)/123863040000000):ℝ) ^ 2 + (((35509355453:ℝ)/32256000000):ℝ) ^ 2 ≤ ((1667:ℝ)/1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((155047197683279:ℝ)/123863040000000):ℝ) ^ 2 + (((35509355453:ℝ)/32256000000):ℝ) ^ 2) ≤ Real.sqrt (((1667:ℝ)/1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((1667:ℝ)/1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pg_right_3 :
    ‖(fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((17 / 10 : ℂ) + (1 + ((((3 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ ((218:ℝ)/125:ℝ) := by
  have hpt : ((17 / 10 : ℂ) + (1 + ((((3 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I) = (((17:ℝ)/10):ℂ) + (((15:ℝ)/8):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (z ^ 6 + 9 * z ^ 5 - 17 * z ^ 4 - 69 * z ^ 3 + 2536 * z ^ 2 + 12660 * z + 15120) / 30240) ((((17:ℝ)/10):ℂ) + (((15:ℝ)/8):ℂ) * Complex.I) =
      (((16489872378031:ℝ)/13762560000000):ℂ) + (((908335627:ℝ)/716800000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((16489872378031:ℝ)/13762560000000):ℂ) + (((908335627:ℝ)/716800000):ℂ) * Complex.I‖ =
      Real.sqrt ((((16489872378031:ℝ)/13762560000000):ℝ) ^ 2 + (((908335627:ℝ)/716800000):ℝ) ^ 2) := by
    rw [show ‖(((16489872378031:ℝ)/13762560000000):ℂ) + (((908335627:ℝ)/716800000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((16489872378031:ℝ)/13762560000000):ℂ) + (((908335627:ℝ)/716800000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((16489872378031:ℝ)/13762560000000):ℝ) ^ 2 + (((908335627:ℝ)/716800000):ℝ) ^ 2 ≤ ((218:ℝ)/125:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((16489872378031:ℝ)/13762560000000):ℝ) ^ 2 + (((908335627:ℝ)/716800000):ℝ) ^ 2) ≤ Real.sqrt (((218:ℝ)/125:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = ((218:ℝ)/125:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_top_0 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((0 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (706 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((0 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((23:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((23:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((296803467043:ℝ)/516096000000):ℂ) + (((1197734803:ℝ)/3870720000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((296803467043:ℝ)/516096000000):ℂ) + (((1197734803:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt ((((296803467043:ℝ)/516096000000):ℝ) ^ 2 + (((1197734803:ℝ)/3870720000):ℝ) ^ 2) := by
    rw [show ‖(((296803467043:ℝ)/516096000000):ℂ) + (((1197734803:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((296803467043:ℝ)/516096000000):ℂ) + (((1197734803:ℝ)/3870720000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((296803467043:ℝ)/516096000000):ℝ) ^ 2 + (((1197734803:ℝ)/3870720000):ℝ) ^ 2 ≤ (706 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((296803467043:ℝ)/516096000000):ℝ) ^ 2 + (((1197734803:ℝ)/3870720000):ℝ) ^ 2) ≤ Real.sqrt ((706 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (706 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_top_1 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((1 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (706 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((1 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((29:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((29:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((102653628083:ℝ)/172032000000):ℂ) + (((1142106883:ℝ)/3870720000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((102653628083:ℝ)/172032000000):ℂ) + (((1142106883:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt ((((102653628083:ℝ)/172032000000):ℝ) ^ 2 + (((1142106883:ℝ)/3870720000):ℝ) ^ 2) := by
    rw [show ‖(((102653628083:ℝ)/172032000000):ℂ) + (((1142106883:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((102653628083:ℝ)/172032000000):ℂ) + (((1142106883:ℝ)/3870720000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((102653628083:ℝ)/172032000000):ℝ) ^ 2 + (((1142106883:ℝ)/3870720000):ℝ) ^ 2 ≤ (706 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((102653628083:ℝ)/172032000000):ℝ) ^ 2 + (((1142106883:ℝ)/3870720000):ℝ) ^ 2) ≤ Real.sqrt ((706 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (706 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_top_2 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((2 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (706 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((2 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((7:ℝ)/8):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((7:ℝ)/8):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((20335559:ℝ)/33030144):ℂ) + (((1739155:ℝ)/6193152):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((20335559:ℝ)/33030144):ℂ) + (((1739155:ℝ)/6193152):ℂ) * Complex.I‖ =
      Real.sqrt ((((20335559:ℝ)/33030144):ℝ) ^ 2 + (((1739155:ℝ)/6193152):ℝ) ^ 2) := by
    rw [show ‖(((20335559:ℝ)/33030144):ℂ) + (((1739155:ℝ)/6193152):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((20335559:ℝ)/33030144):ℂ) + (((1739155:ℝ)/6193152):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((20335559:ℝ)/33030144):ℝ) ^ 2 + (((1739155:ℝ)/6193152):ℝ) ^ 2 ≤ (706 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((20335559:ℝ)/33030144):ℝ) ^ 2 + (((1739155:ℝ)/6193152):ℝ) ^ 2) ≤ Real.sqrt ((706 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (706 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_top_3 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((3 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (706 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((3 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((41:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((41:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((326106851701:ℝ)/516096000000):ℂ) + (((1033760563:ℝ)/3870720000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((326106851701:ℝ)/516096000000):ℂ) + (((1033760563:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt ((((326106851701:ℝ)/516096000000):ℝ) ^ 2 + (((1033760563:ℝ)/3870720000):ℝ) ^ 2) := by
    rw [show ‖(((326106851701:ℝ)/516096000000):ℂ) + (((1033760563:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((326106851701:ℝ)/516096000000):ℂ) + (((1033760563:ℝ)/3870720000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((326106851701:ℝ)/516096000000):ℝ) ^ 2 + (((1033760563:ℝ)/3870720000):ℝ) ^ 2 ≤ (706 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((326106851701:ℝ)/516096000000):ℝ) ^ 2 + (((1033760563:ℝ)/3870720000):ℝ) ^ 2) ≤ Real.sqrt ((706 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (706 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_top_4 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((4 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (706 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((4 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((47:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((47:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((111007864969:ℝ)/172032000000):ℂ) + (((983997043:ℝ)/3870720000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((111007864969:ℝ)/172032000000):ℂ) + (((983997043:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt ((((111007864969:ℝ)/172032000000):ℝ) ^ 2 + (((983997043:ℝ)/3870720000):ℝ) ^ 2) := by
    rw [show ‖(((111007864969:ℝ)/172032000000):ℂ) + (((983997043:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((111007864969:ℝ)/172032000000):ℂ) + (((983997043:ℝ)/3870720000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((111007864969:ℝ)/172032000000):ℝ) ^ 2 + (((983997043:ℝ)/3870720000):ℝ) ^ 2 ≤ (706 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((111007864969:ℝ)/172032000000):ℝ) ^ 2 + (((983997043:ℝ)/3870720000):ℝ) ^ 2) ≤ Real.sqrt ((706 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (706 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_top_5 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((5 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (706 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((5 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((53:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((53:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((338480530193:ℝ)/516096000000):ℂ) + (((939298723:ℝ)/3870720000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((338480530193:ℝ)/516096000000):ℂ) + (((939298723:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt ((((338480530193:ℝ)/516096000000):ℝ) ^ 2 + (((939298723:ℝ)/3870720000):ℝ) ^ 2) := by
    rw [show ‖(((338480530193:ℝ)/516096000000):ℂ) + (((939298723:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((338480530193:ℝ)/516096000000):ℂ) + (((939298723:ℝ)/3870720000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((338480530193:ℝ)/516096000000):ℝ) ^ 2 + (((939298723:ℝ)/3870720000):ℝ) ^ 2 ≤ (706 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((338480530193:ℝ)/516096000000):ℝ) ^ 2 + (((939298723:ℝ)/3870720000):ℝ) ^ 2) ≤ Real.sqrt ((706 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (706 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_top_6 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((6 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (706 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((6 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((59:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((59:ℝ)/40):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((48925927057:ℝ)/73728000000):ℂ) + (((901376323:ℝ)/3870720000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((48925927057:ℝ)/73728000000):ℂ) + (((901376323:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt ((((48925927057:ℝ)/73728000000):ℝ) ^ 2 + (((901376323:ℝ)/3870720000):ℝ) ^ 2) := by
    rw [show ‖(((48925927057:ℝ)/73728000000):ℂ) + (((901376323:ℝ)/3870720000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((48925927057:ℝ)/73728000000):ℂ) + (((901376323:ℝ)/3870720000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((48925927057:ℝ)/73728000000):ℝ) ^ 2 + (((901376323:ℝ)/3870720000):ℝ) ^ 2 ≤ (706 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((48925927057:ℝ)/73728000000):ℝ) ^ 2 + (((901376323:ℝ)/3870720000):ℝ) ^ 2) ≤ Real.sqrt ((706 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (706 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_top_7 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((7 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (706 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (((((7 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((13:ℝ)/8):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((13:ℝ)/8):ℂ) + (((2:ℝ)/1):ℂ) * Complex.I) =
      (((12268369:ℝ)/18350080):ℂ) + (((6976271:ℝ)/30965760):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((12268369:ℝ)/18350080):ℂ) + (((6976271:ℝ)/30965760):ℂ) * Complex.I‖ =
      Real.sqrt ((((12268369:ℝ)/18350080):ℝ) ^ 2 + (((6976271:ℝ)/30965760):ℝ) ^ 2) := by
    rw [show ‖(((12268369:ℝ)/18350080):ℂ) + (((6976271:ℝ)/30965760):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((12268369:ℝ)/18350080):ℂ) + (((6976271:ℝ)/30965760):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((12268369:ℝ)/18350080):ℝ) ^ 2 + (((6976271:ℝ)/30965760):ℝ) ^ 2 ≤ (706 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((12268369:ℝ)/18350080):ℝ) ^ 2 + (((6976271:ℝ)/30965760):ℝ) ^ 2) ≤ Real.sqrt ((706 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (706 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_bot_0 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((0 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (682 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((0 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((23:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((23:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I) =
      (((269417883043:ℝ)/516096000000):ℂ) + (((1217194003:ℝ)/7741440000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((269417883043:ℝ)/516096000000):ℂ) + (((1217194003:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt ((((269417883043:ℝ)/516096000000):ℝ) ^ 2 + (((1217194003:ℝ)/7741440000):ℝ) ^ 2) := by
    rw [show ‖(((269417883043:ℝ)/516096000000):ℂ) + (((1217194003:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((269417883043:ℝ)/516096000000):ℂ) + (((1217194003:ℝ)/7741440000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((269417883043:ℝ)/516096000000):ℝ) ^ 2 + (((1217194003:ℝ)/7741440000):ℝ) ^ 2 ≤ (682 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((269417883043:ℝ)/516096000000):ℝ) ^ 2 + (((1217194003:ℝ)/7741440000):ℝ) ^ 2) ≤ Real.sqrt ((682 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (682 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_bot_1 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((1 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (682 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((1 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((29:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((29:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I) =
      (((31237657361:ℝ)/57344000000):ℂ) + (((1191287683:ℝ)/7741440000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((31237657361:ℝ)/57344000000):ℂ) + (((1191287683:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt ((((31237657361:ℝ)/57344000000):ℝ) ^ 2 + (((1191287683:ℝ)/7741440000):ℝ) ^ 2) := by
    rw [show ‖(((31237657361:ℝ)/57344000000):ℂ) + (((1191287683:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((31237657361:ℝ)/57344000000):ℂ) + (((1191287683:ℝ)/7741440000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((31237657361:ℝ)/57344000000):ℝ) ^ 2 + (((1191287683:ℝ)/7741440000):ℝ) ^ 2 ≤ (682 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((31237657361:ℝ)/57344000000):ℝ) ^ 2 + (((1191287683:ℝ)/7741440000):ℝ) ^ 2) ≤ Real.sqrt ((682 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (682 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_bot_2 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((2 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (682 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((2 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((7:ℝ)/8):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((7:ℝ)/8):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I) =
      (((93570403:ℝ)/165150720):ℂ) + (((9343583:ℝ)/61931520):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((93570403:ℝ)/165150720):ℂ) + (((9343583:ℝ)/61931520):ℂ) * Complex.I‖ =
      Real.sqrt ((((93570403:ℝ)/165150720):ℝ) ^ 2 + (((9343583:ℝ)/61931520):ℝ) ^ 2) := by
    rw [show ‖(((93570403:ℝ)/165150720):ℂ) + (((9343583:ℝ)/61931520):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((93570403:ℝ)/165150720):ℂ) + (((9343583:ℝ)/61931520):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((93570403:ℝ)/165150720):ℝ) ^ 2 + (((9343583:ℝ)/61931520):ℝ) ^ 2 ≤ (682 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((93570403:ℝ)/165150720):ℝ) ^ 2 + (((9343583:ℝ)/61931520):ℝ) ^ 2) ≤ Real.sqrt ((682 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (682 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_bot_3 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((3 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (682 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((3 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((41:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((41:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I) =
      (((303242579701:ℝ)/516096000000):ℂ) + (((1148605363:ℝ)/7741440000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((303242579701:ℝ)/516096000000):ℂ) + (((1148605363:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt ((((303242579701:ℝ)/516096000000):ℝ) ^ 2 + (((1148605363:ℝ)/7741440000):ℝ) ^ 2) := by
    rw [show ‖(((303242579701:ℝ)/516096000000):ℂ) + (((1148605363:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((303242579701:ℝ)/516096000000):ℂ) + (((1148605363:ℝ)/7741440000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((303242579701:ℝ)/516096000000):ℝ) ^ 2 + (((1148605363:ℝ)/7741440000):ℝ) ^ 2 ≤ (682 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((303242579701:ℝ)/516096000000):ℝ) ^ 2 + (((1148605363:ℝ)/7741440000):ℝ) ^ 2) ≤ Real.sqrt ((682 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (682 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_bot_4 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((4 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (682 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((4 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((47:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((47:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I) =
      (((104559272969:ℝ)/172032000000):ℂ) + (((1134784243:ℝ)/7741440000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((104559272969:ℝ)/172032000000):ℂ) + (((1134784243:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt ((((104559272969:ℝ)/172032000000):ℝ) ^ 2 + (((1134784243:ℝ)/7741440000):ℝ) ^ 2) := by
    rw [show ‖(((104559272969:ℝ)/172032000000):ℂ) + (((1134784243:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((104559272969:ℝ)/172032000000):ℂ) + (((1134784243:ℝ)/7741440000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((104559272969:ℝ)/172032000000):ℝ) ^ 2 + (((1134784243:ℝ)/7741440000):ℝ) ^ 2 ≤ (682 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((104559272969:ℝ)/172032000000):ℝ) ^ 2 + (((1134784243:ℝ)/7741440000):ℝ) ^ 2) ≤ Real.sqrt ((682 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (682 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_bot_5 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((5 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (682 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((5 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((53:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((53:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I) =
      (((323762626193:ℝ)/516096000000):ℂ) + (((1128101923:ℝ)/7741440000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((323762626193:ℝ)/516096000000):ℂ) + (((1128101923:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt ((((323762626193:ℝ)/516096000000):ℝ) ^ 2 + (((1128101923:ℝ)/7741440000):ℝ) ^ 2) := by
    rw [show ‖(((323762626193:ℝ)/516096000000):ℂ) + (((1128101923:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((323762626193:ℝ)/516096000000):ℂ) + (((1128101923:ℝ)/7741440000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((323762626193:ℝ)/516096000000):ℝ) ^ 2 + (((1128101923:ℝ)/7741440000):ℝ) ^ 2 ≤ (682 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((323762626193:ℝ)/516096000000):ℝ) ^ 2 + (((1128101923:ℝ)/7741440000):ℝ) ^ 2) ≤ Real.sqrt ((682 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (682 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_bot_6 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((6 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (682 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((6 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((59:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((59:ℝ)/40):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I) =
      (((47651863057:ℝ)/73728000000):ℂ) + (((1130269123:ℝ)/7741440000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((47651863057:ℝ)/73728000000):ℂ) + (((1130269123:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt ((((47651863057:ℝ)/73728000000):ℝ) ^ 2 + (((1130269123:ℝ)/7741440000):ℝ) ^ 2) := by
    rw [show ‖(((47651863057:ℝ)/73728000000):ℂ) + (((1130269123:ℝ)/7741440000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((47651863057:ℝ)/73728000000):ℂ) + (((1130269123:ℝ)/7741440000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((47651863057:ℝ)/73728000000):ℝ) ^ 2 + (((1130269123:ℝ)/7741440000):ℝ) ^ 2 ≤ (682 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((47651863057:ℝ)/73728000000):ℝ) ^ 2 + (((1130269123:ℝ)/7741440000):ℝ) ^ 2) ≤ Real.sqrt ((682 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (682 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_bot_7 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((7 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ))‖ ≤ (682 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((7 : ℕ) : ℝ) + 1 / 2) * (3 / 20) : ℝ) : ℂ) * (1 : ℂ)) = (((13:ℝ)/8):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((13:ℝ)/8):ℂ) + (((1:ℝ)/1):ℂ) * Complex.I) =
      (((36604019:ℝ)/55050240):ℂ) + (((9144719:ℝ)/61931520):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((36604019:ℝ)/55050240):ℂ) + (((9144719:ℝ)/61931520):ℂ) * Complex.I‖ =
      Real.sqrt ((((36604019:ℝ)/55050240):ℝ) ^ 2 + (((9144719:ℝ)/61931520):ℝ) ^ 2) := by
    rw [show ‖(((36604019:ℝ)/55050240):ℂ) + (((9144719:ℝ)/61931520):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((36604019:ℝ)/55050240):ℂ) + (((9144719:ℝ)/61931520):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((36604019:ℝ)/55050240):ℝ) ^ 2 + (((9144719:ℝ)/61931520):ℝ) ^ 2 ≤ (682 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((36604019:ℝ)/55050240):ℝ) ^ 2 + (((9144719:ℝ)/61931520):ℝ) ^ 2) ≤ Real.sqrt ((682 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (682 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_left_0 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((0 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (637 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((0 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((1:ℝ)/2):ℂ) + (((17:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1:ℝ)/2):ℂ) + (((17:ℝ)/16):ℂ) * Complex.I) =
      (((9393117:ℝ)/18350080):ℂ) + (((2676237427:ℝ)/15854469120):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((9393117:ℝ)/18350080):ℂ) + (((2676237427:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt ((((9393117:ℝ)/18350080):ℝ) ^ 2 + (((2676237427:ℝ)/15854469120):ℝ) ^ 2) := by
    rw [show ‖(((9393117:ℝ)/18350080):ℂ) + (((2676237427:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((9393117:ℝ)/18350080):ℂ) + (((2676237427:ℝ)/15854469120):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((9393117:ℝ)/18350080):ℝ) ^ 2 + (((2676237427:ℝ)/15854469120):ℝ) ^ 2 ≤ (637 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((9393117:ℝ)/18350080):ℝ) ^ 2 + (((2676237427:ℝ)/15854469120):ℝ) ^ 2) ≤ Real.sqrt ((637 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (637 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_left_1 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((1 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (637 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((1 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((1:ℝ)/2):ℂ) + (((19:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1:ℝ)/2):ℂ) + (((19:ℝ)/16):ℂ) * Complex.I) =
      (((9459053:ℝ)/18350080):ℂ) + (((2987277641:ℝ)/15854469120):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((9459053:ℝ)/18350080):ℂ) + (((2987277641:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt ((((9459053:ℝ)/18350080):ℝ) ^ 2 + (((2987277641:ℝ)/15854469120):ℝ) ^ 2) := by
    rw [show ‖(((9459053:ℝ)/18350080):ℂ) + (((2987277641:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((9459053:ℝ)/18350080):ℂ) + (((2987277641:ℝ)/15854469120):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((9459053:ℝ)/18350080):ℝ) ^ 2 + (((2987277641:ℝ)/15854469120):ℝ) ^ 2 ≤ (637 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((9459053:ℝ)/18350080):ℝ) ^ 2 + (((2987277641:ℝ)/15854469120):ℝ) ^ 2) ≤ Real.sqrt ((637 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (637 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_left_2 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((2 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (637 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((2 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((1:ℝ)/2):ℂ) + (((21:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1:ℝ)/2):ℂ) + (((21:ℝ)/16):ℂ) * Complex.I) =
      (((85851637:ℝ)/165150720):ℂ) + (((157038739:ℝ)/754974720):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((85851637:ℝ)/165150720):ℂ) + (((157038739:ℝ)/754974720):ℂ) * Complex.I‖ =
      Real.sqrt ((((85851637:ℝ)/165150720):ℝ) ^ 2 + (((157038739:ℝ)/754974720):ℝ) ^ 2) := by
    rw [show ‖(((85851637:ℝ)/165150720):ℂ) + (((157038739:ℝ)/754974720):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((85851637:ℝ)/165150720):ℂ) + (((157038739:ℝ)/754974720):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((85851637:ℝ)/165150720):ℝ) ^ 2 + (((157038739:ℝ)/754974720):ℝ) ^ 2 ≤ (637 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((85851637:ℝ)/165150720):ℝ) ^ 2 + (((157038739:ℝ)/754974720):ℝ) ^ 2) ≤ Real.sqrt ((637 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (637 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_left_3 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((3 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (637 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((3 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((1:ℝ)/2):ℂ) + (((23:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1:ℝ)/2):ℂ) + (((23:ℝ)/16):ℂ) * Complex.I) =
      (((28905911:ℝ)/55050240):ℂ) + (((3608195173:ℝ)/15854469120):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((28905911:ℝ)/55050240):ℂ) + (((3608195173:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt ((((28905911:ℝ)/55050240):ℝ) ^ 2 + (((3608195173:ℝ)/15854469120):ℝ) ^ 2) := by
    rw [show ‖(((28905911:ℝ)/55050240):ℂ) + (((3608195173:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((28905911:ℝ)/55050240):ℂ) + (((3608195173:ℝ)/15854469120):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((28905911:ℝ)/55050240):ℝ) ^ 2 + (((3608195173:ℝ)/15854469120):ℝ) ^ 2 ≤ (637 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((28905911:ℝ)/55050240):ℝ) ^ 2 + (((3608195173:ℝ)/15854469120):ℝ) ^ 2) ≤ Real.sqrt ((637 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (637 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_left_4 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((4 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (637 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((4 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((1:ℝ)/2):ℂ) + (((25:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1:ℝ)/2):ℂ) + (((25:ℝ)/16):ℂ) * Complex.I) =
      (((5850059:ℝ)/11010048):ℂ) + (((783778735:ℝ)/3170893824):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((5850059:ℝ)/11010048):ℂ) + (((783778735:ℝ)/3170893824):ℂ) * Complex.I‖ =
      Real.sqrt ((((5850059:ℝ)/11010048):ℝ) ^ 2 + (((783778735:ℝ)/3170893824):ℝ) ^ 2) := by
    rw [show ‖(((5850059:ℝ)/11010048):ℂ) + (((783778735:ℝ)/3170893824):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((5850059:ℝ)/11010048):ℂ) + (((783778735:ℝ)/3170893824):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((5850059:ℝ)/11010048):ℝ) ^ 2 + (((783778735:ℝ)/3170893824):ℝ) ^ 2 ≤ (637 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((5850059:ℝ)/11010048):ℝ) ^ 2 + (((783778735:ℝ)/3170893824):ℝ) ^ 2) ≤ Real.sqrt ((637 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (637 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_left_5 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((5 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (637 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((5 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((1:ℝ)/2):ℂ) + (((27:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1:ℝ)/2):ℂ) + (((27:ℝ)/16):ℂ) * Complex.I) =
      (((88974133:ℝ)/165150720):ℂ) + (((156685651:ℝ)/587202560):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((88974133:ℝ)/165150720):ℂ) + (((156685651:ℝ)/587202560):ℂ) * Complex.I‖ =
      Real.sqrt ((((88974133:ℝ)/165150720):ℝ) ^ 2 + (((156685651:ℝ)/587202560):ℝ) ^ 2) := by
    rw [show ‖(((88974133:ℝ)/165150720):ℂ) + (((156685651:ℝ)/587202560):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((88974133:ℝ)/165150720):ℂ) + (((156685651:ℝ)/587202560):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((88974133:ℝ)/165150720):ℝ) ^ 2 + (((156685651:ℝ)/587202560):ℝ) ^ 2 ≤ (637 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((88974133:ℝ)/165150720):ℝ) ^ 2 + (((156685651:ℝ)/587202560):ℝ) ^ 2) ≤ Real.sqrt ((637 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (637 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_left_6 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((6 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (637 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((6 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((1:ℝ)/2):ℂ) + (((29:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1:ℝ)/2):ℂ) + (((29:ℝ)/16):ℂ) * Complex.I) =
      (((30137479:ℝ)/55050240):ℂ) + (((4543799431:ℝ)/15854469120):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((30137479:ℝ)/55050240):ℂ) + (((4543799431:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt ((((30137479:ℝ)/55050240):ℝ) ^ 2 + (((4543799431:ℝ)/15854469120):ℝ) ^ 2) := by
    rw [show ‖(((30137479:ℝ)/55050240):ℂ) + (((4543799431:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((30137479:ℝ)/55050240):ℂ) + (((4543799431:ℝ)/15854469120):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((30137479:ℝ)/55050240):ℝ) ^ 2 + (((4543799431:ℝ)/15854469120):ℝ) ^ 2 ≤ (637 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((30137479:ℝ)/55050240):ℝ) ^ 2 + (((4543799431:ℝ)/15854469120):ℝ) ^ 2) ≤ Real.sqrt ((637 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (637 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_left_7 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((7 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (637 / 1000:ℝ) := by
  have hpt : ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((7 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((1:ℝ)/2):ℂ) + (((31:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1:ℝ)/2):ℂ) + (((31:ℝ)/16):ℂ) * Complex.I) =
      (((30697559:ℝ)/55050240):ℂ) + (((4859657309:ℝ)/15854469120):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((30697559:ℝ)/55050240):ℂ) + (((4859657309:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt ((((30697559:ℝ)/55050240):ℝ) ^ 2 + (((4859657309:ℝ)/15854469120):ℝ) ^ 2) := by
    rw [show ‖(((30697559:ℝ)/55050240):ℂ) + (((4859657309:ℝ)/15854469120):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((30697559:ℝ)/55050240):ℂ) + (((4859657309:ℝ)/15854469120):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((30697559:ℝ)/55050240):ℝ) ^ 2 + (((4859657309:ℝ)/15854469120):ℝ) ^ 2 ≤ (637 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((30697559:ℝ)/55050240):ℝ) ^ 2 + (((4859657309:ℝ)/15854469120):ℝ) ^ 2) ≤ Real.sqrt ((637 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (637 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_right_0 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((0 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (704 / 1000:ℝ) := by
  have hpt : ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((0 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((17:ℝ)/10):ℂ) + (((17:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17:ℝ)/10):ℂ) + (((17:ℝ)/16):ℂ) * Complex.I) =
      (((43402647221:ℝ)/64512000000):ℂ) + (((310332941351:ℝ)/1981808640000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((43402647221:ℝ)/64512000000):ℂ) + (((310332941351:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt ((((43402647221:ℝ)/64512000000):ℝ) ^ 2 + (((310332941351:ℝ)/1981808640000):ℝ) ^ 2) := by
    rw [show ‖(((43402647221:ℝ)/64512000000):ℂ) + (((310332941351:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((43402647221:ℝ)/64512000000):ℂ) + (((310332941351:ℝ)/1981808640000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((43402647221:ℝ)/64512000000):ℝ) ^ 2 + (((310332941351:ℝ)/1981808640000):ℝ) ^ 2 ≤ (704 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((43402647221:ℝ)/64512000000):ℝ) ^ 2 + (((310332941351:ℝ)/1981808640000):ℝ) ^ 2) ≤ Real.sqrt ((704 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (704 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_right_1 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((1 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (704 / 1000:ℝ) := by
  have hpt : ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((1 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((17:ℝ)/10):ℂ) + (((19:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17:ℝ)/10):ℂ) + (((19:ℝ)/16):ℂ) * Complex.I) =
      (((43236129221:ℝ)/64512000000):ℂ) + (((338171425957:ℝ)/1981808640000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((43236129221:ℝ)/64512000000):ℂ) + (((338171425957:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt ((((43236129221:ℝ)/64512000000):ℝ) ^ 2 + (((338171425957:ℝ)/1981808640000):ℝ) ^ 2) := by
    rw [show ‖(((43236129221:ℝ)/64512000000):ℂ) + (((338171425957:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((43236129221:ℝ)/64512000000):ℂ) + (((338171425957:ℝ)/1981808640000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((43236129221:ℝ)/64512000000):ℝ) ^ 2 + (((338171425957:ℝ)/1981808640000):ℝ) ^ 2 ≤ (704 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((43236129221:ℝ)/64512000000):ℝ) ^ 2 + (((338171425957:ℝ)/1981808640000):ℝ) ^ 2) ≤ Real.sqrt ((704 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (704 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_right_2 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((2 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (704 / 1000:ℝ) := by
  have hpt : ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((2 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((17:ℝ)/10):ℂ) + (((21:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17:ℝ)/10):ℂ) + (((21:ℝ)/16):ℂ) * Complex.I) =
      (((14363036407:ℝ)/21504000000):ℂ) + (((17295964103:ℝ)/94371840000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((14363036407:ℝ)/21504000000):ℂ) + (((17295964103:ℝ)/94371840000):ℂ) * Complex.I‖ =
      Real.sqrt ((((14363036407:ℝ)/21504000000):ℝ) ^ 2 + (((17295964103:ℝ)/94371840000):ℝ) ^ 2) := by
    rw [show ‖(((14363036407:ℝ)/21504000000):ℂ) + (((17295964103:ℝ)/94371840000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((14363036407:ℝ)/21504000000):ℂ) + (((17295964103:ℝ)/94371840000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((14363036407:ℝ)/21504000000):ℝ) ^ 2 + (((17295964103:ℝ)/94371840000):ℝ) ^ 2 ≤ (704 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((14363036407:ℝ)/21504000000):ℝ) ^ 2 + (((17295964103:ℝ)/94371840000):ℝ) ^ 2) ≤ Real.sqrt ((704 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (704 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_right_3 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((3 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (704 / 1000:ℝ) := by
  have hpt : ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((3 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((17:ℝ)/10):ℂ) + (((23:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17:ℝ)/10):ℂ) + (((23:ℝ)/16):ℂ) * Complex.I) =
      (((42973587221:ℝ)/64512000000):ℂ) + (((385220626769:ℝ)/1981808640000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((42973587221:ℝ)/64512000000):ℂ) + (((385220626769:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt ((((42973587221:ℝ)/64512000000):ℝ) ^ 2 + (((385220626769:ℝ)/1981808640000):ℝ) ^ 2) := by
    rw [show ‖(((42973587221:ℝ)/64512000000):ℂ) + (((385220626769:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((42973587221:ℝ)/64512000000):ℂ) + (((385220626769:ℝ)/1981808640000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((42973587221:ℝ)/64512000000):ℝ) ^ 2 + (((385220626769:ℝ)/1981808640000):ℝ) ^ 2 ≤ (704 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((42973587221:ℝ)/64512000000):ℝ) ^ 2 + (((385220626769:ℝ)/1981808640000):ℝ) ^ 2) ≤ Real.sqrt ((704 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (704 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_right_4 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((4 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (704 / 1000:ℝ) := by
  have hpt : ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((4 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((17:ℝ)/10):ℂ) + (((25:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17:ℝ)/10):ℂ) + (((25:ℝ)/16):ℂ) * Complex.I) =
      (((42902763221:ℝ)/64512000000):ℂ) + (((16158356503:ℝ)/79272345600):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((42902763221:ℝ)/64512000000):ℂ) + (((16158356503:ℝ)/79272345600):ℂ) * Complex.I‖ =
      Real.sqrt ((((42902763221:ℝ)/64512000000):ℝ) ^ 2 + (((16158356503:ℝ)/79272345600):ℝ) ^ 2) := by
    rw [show ‖(((42902763221:ℝ)/64512000000):ℂ) + (((16158356503:ℝ)/79272345600):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((42902763221:ℝ)/64512000000):ℂ) + (((16158356503:ℝ)/79272345600):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((42902763221:ℝ)/64512000000):ℝ) ^ 2 + (((16158356503:ℝ)/79272345600):ℝ) ^ 2 ≤ (704 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((42902763221:ℝ)/64512000000):ℝ) ^ 2 + (((16158356503:ℝ)/79272345600):ℝ) ^ 2) ≤ Real.sqrt ((704 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (704 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_right_5 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((5 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (704 / 1000:ℝ) := by
  have hpt : ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((5 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((17:ℝ)/10):ℂ) + (((27:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17:ℝ)/10):ℂ) + (((27:ℝ)/16):ℂ) * Complex.I) =
      (((14297012407:ℝ)/21504000000):ℂ) + (((15526592903:ℝ)/73400320000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((14297012407:ℝ)/21504000000):ℂ) + (((15526592903:ℝ)/73400320000):ℂ) * Complex.I‖ =
      Real.sqrt ((((14297012407:ℝ)/21504000000):ℝ) ^ 2 + (((15526592903:ℝ)/73400320000):ℝ) ^ 2) := by
    rw [show ‖(((14297012407:ℝ)/21504000000):ℂ) + (((15526592903:ℝ)/73400320000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((14297012407:ℝ)/21504000000):ℂ) + (((15526592903:ℝ)/73400320000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((14297012407:ℝ)/21504000000):ℝ) ^ 2 + (((15526592903:ℝ)/73400320000):ℝ) ^ 2 ≤ (704 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((14297012407:ℝ)/21504000000):ℝ) ^ 2 + (((15526592903:ℝ)/73400320000):ℝ) ^ 2) ≤ Real.sqrt ((704 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (704 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_right_6 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((6 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (704 / 1000:ℝ) := by
  have hpt : ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((6 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((17:ℝ)/10):ℂ) + (((29:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17:ℝ)/10):ℂ) + (((29:ℝ)/16):ℂ) * Complex.I) =
      (((42954009221:ℝ)/64512000000):ℂ) + (((430803818987:ℝ)/1981808640000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((42954009221:ℝ)/64512000000):ℂ) + (((430803818987:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt ((((42954009221:ℝ)/64512000000):ℝ) ^ 2 + (((430803818987:ℝ)/1981808640000):ℝ) ^ 2) := by
    rw [show ‖(((42954009221:ℝ)/64512000000):ℂ) + (((430803818987:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((42954009221:ℝ)/64512000000):ℂ) + (((430803818987:ℝ)/1981808640000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((42954009221:ℝ)/64512000000):ℝ) ^ 2 + (((430803818987:ℝ)/1981808640000):ℝ) ^ 2 ≤ (704 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((42954009221:ℝ)/64512000000):ℝ) ^ 2 + (((430803818987:ℝ)/1981808640000):ℝ) ^ 2) ≤ Real.sqrt ((704 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (704 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


private lemma Pd_right_7 :
    ‖(fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((7 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I))‖ ≤ (704 / 1000:ℝ) := by
  have hpt : ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (((((7 : ℕ) : ℝ) + 1 / 2) * (1 / 8) : ℝ) : ℂ) * (Complex.I)) = (((17:ℝ)/10):ℂ) + (((31:ℝ)/16):ℂ) * Complex.I := by
    push_cast
    apply Complex.ext <;> simp <;> norm_num
  rw [hpt]
  have hv : (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17:ℝ)/10):ℂ) + (((31:ℝ)/16):ℂ) * Complex.I) =
      (((43108479221:ℝ)/64512000000):ℂ) + (((438541689193:ℝ)/1981808640000):ℂ) * Complex.I := by
    simp only
    ring_nf
    simp only [Complex.I_sq]
    ring_nf
    apply Complex.ext <;> simp <;> norm_num
  rw [hv]
  have h1 : ‖(((43108479221:ℝ)/64512000000):ℂ) + (((438541689193:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt ((((43108479221:ℝ)/64512000000):ℝ) ^ 2 + (((438541689193:ℝ)/1981808640000):ℝ) ^ 2) := by
    rw [show ‖(((43108479221:ℝ)/64512000000):ℂ) + (((438541689193:ℝ)/1981808640000):ℂ) * Complex.I‖ =
      Real.sqrt (‖(((43108479221:ℝ)/64512000000):ℂ) + (((438541689193:ℝ)/1981808640000):ℂ) * Complex.I‖ ^ 2) from
      (Real.sqrt_sq (norm_nonneg _)).symm, Complex.sq_norm, Complex.normSq_apply]
    simp
    congr 1
    ring
  rw [h1]
  have h2 : (((43108479221:ℝ)/64512000000):ℝ) ^ 2 + (((438541689193:ℝ)/1981808640000):ℝ) ^ 2 ≤ (704 / 1000:ℝ) ^ 2 := by norm_num
  calc Real.sqrt ((((43108479221:ℝ)/64512000000):ℝ) ^ 2 + (((438541689193:ℝ)/1981808640000):ℝ) ^ 2) ≤ Real.sqrt ((704 / 1000:ℝ) ^ 2) :=
        Real.sqrt_le_sqrt h2
    _ = (704 / 1000:ℝ) := Real.sqrt_sq (by norm_num)


/-! ### Stage 4c: bounds on `Q6` and `Q6'` on the box -/

private lemma norm_Q6poly_le {z : ℂ} (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 17 / 10)
    (h3 : 1 ≤ z.im) (h4 : z.im ≤ 2) :
    ‖(z ^ 7 + 14 * z ^ 6 + 70 * z ^ 5 + 140 * z ^ 4 + 49 * z ^ 3 - 154 * z ^ 2 - 120 * z) / 2‖
      ≤ 8500 := by
  have e0 : ‖z - 1‖ ≤ 2119 / 1000 := by
    have hs : ‖z - 1‖ ^ 2 = (z.re + (-1 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z - 1‖ ^ 2 ≤ (2119 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e1 : ‖z‖ ≤ 2625 / 1000 := by
    have hs : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hb : ‖z‖ ^ 2 ≤ (2625 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e2 : ‖z + 1‖ ≤ 3361 / 1000 := by
    have hs : ‖z + 1‖ ^ 2 = (z.re + (1 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 1‖ ^ 2 ≤ (3361 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e3 : ‖z + 2‖ ≤ 4206 / 1000 := by
    have hs : ‖z + 2‖ ^ 2 = (z.re + (2 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 2‖ ^ 2 ≤ (4206 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e4 : ‖z + 3‖ ≤ 5108 / 1000 := by
    have hs : ‖z + 3‖ ^ 2 = (z.re + (3 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 3‖ ^ 2 ≤ (5108 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e5 : ‖z + 4‖ ≤ 6041 / 1000 := by
    have hs : ‖z + 4‖ ^ 2 = (z.re + (4 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 4‖ ^ 2 ≤ (6041 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e6 : ‖z + 5‖ ≤ 6993 / 1000 := by
    have hs : ‖z + 5‖ ^ 2 = (z.re + (5 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 5‖ ^ 2 ≤ (6993 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have hfac : (z ^ 7 + 14 * z ^ 6 + 70 * z ^ 5 + 140 * z ^ 4 + 49 * z ^ 3 - 154 * z ^ 2 -
      120 * z) / 2 = (z - 1) * z * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) / 2 := by ring
  rw [hfac]
  have hnorm : ‖(z - 1) * z * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) / 2‖ =
      ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖ * ‖z + 5‖ / 2 := by
    rw [norm_div]; simp only [norm_mul]; norm_num
  rw [hnorm]
  have hfin : ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖ * ‖z + 5‖ / 2 ≤
      (2119 / 1000) * (2625 / 1000) * (3361 / 1000) * (4206 / 1000) * (5108 / 1000) * (6041 / 1000) * (6993 / 1000) / 2 := by
    gcongr <;> (first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | norm_num)
  refine hfin.trans ?_
  norm_num

private lemma norm_Q6poly'_le {z : ℂ} (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 17 / 10)
    (h3 : 1 ≤ z.im) (h4 : z.im ≤ 2) :
    ‖(7 * z ^ 6 + 84 * z ^ 5 + 350 * z ^ 4 + 560 * z ^ 3 + 147 * z ^ 2 - 308 * z - 120) / 2‖
      ≤ 16100 := by
  have e0 : ‖z - 1‖ ≤ 2119 / 1000 := by
    have hs : ‖z - 1‖ ^ 2 = (z.re + (-1 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z - 1‖ ^ 2 ≤ (2119 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e1 : ‖z‖ ≤ 2625 / 1000 := by
    have hs : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hb : ‖z‖ ^ 2 ≤ (2625 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e2 : ‖z + 1‖ ≤ 3361 / 1000 := by
    have hs : ‖z + 1‖ ^ 2 = (z.re + (1 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 1‖ ^ 2 ≤ (3361 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e3 : ‖z + 2‖ ≤ 4206 / 1000 := by
    have hs : ‖z + 2‖ ^ 2 = (z.re + (2 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 2‖ ^ 2 ≤ (4206 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e4 : ‖z + 3‖ ≤ 5108 / 1000 := by
    have hs : ‖z + 3‖ ^ 2 = (z.re + (3 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 3‖ ^ 2 ≤ (5108 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e5 : ‖z + 4‖ ≤ 6041 / 1000 := by
    have hs : ‖z + 4‖ ^ 2 = (z.re + (4 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 4‖ ^ 2 ≤ (6041 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have e6 : ‖z + 5‖ ≤ 6993 / 1000 := by
    have hs : ‖z + 5‖ ^ 2 = (z.re + (5 : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hb : ‖z + 5‖ ^ 2 ≤ (6993 / 1000) ^ 2 := by rw [hs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb
  have hfac : (7 * z ^ 6 + 84 * z ^ 5 + 350 * z ^ 4 + 560 * z ^ 3 + 147 * z ^ 2 -
      308 * z - 120) = (z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) := by ring
  rw [hfac]
  have b0 : ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ ≤ (2625 / 1000) * (3361 / 1000) * (4206 / 1000) * (5108 / 1000) * (6041 / 1000) * (6993 / 1000) := by
    have hn : ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ = ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖ * ‖z + 5‖ := by simp only [norm_mul]
    rw [hn]
    gcongr <;> (first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | norm_num)
  have b1 : ‖(z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ ≤ (2119 / 1000) * (3361 / 1000) * (4206 / 1000) * (5108 / 1000) * (6041 / 1000) * (6993 / 1000) := by
    have hn : ‖(z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ = ‖z - 1‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖ * ‖z + 5‖ := by simp only [norm_mul]
    rw [hn]
    gcongr <;> (first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | norm_num)
  have b2 : ‖(z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ ≤ (2119 / 1000) * (2625 / 1000) * (4206 / 1000) * (5108 / 1000) * (6041 / 1000) * (6993 / 1000) := by
    have hn : ‖(z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ = ‖z - 1‖ * ‖z‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖ * ‖z + 5‖ := by simp only [norm_mul]
    rw [hn]
    gcongr <;> (first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | norm_num)
  have b3 : ‖(z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5)‖ ≤ (2119 / 1000) * (2625 / 1000) * (3361 / 1000) * (5108 / 1000) * (6041 / 1000) * (6993 / 1000) := by
    have hn : ‖(z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5)‖ = ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * ‖z + 3‖ * ‖z + 4‖ * ‖z + 5‖ := by simp only [norm_mul]
    rw [hn]
    gcongr <;> (first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | norm_num)
  have b4 : ‖(z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5)‖ ≤ (2119 / 1000) * (2625 / 1000) * (3361 / 1000) * (4206 / 1000) * (6041 / 1000) * (6993 / 1000) := by
    have hn : ‖(z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5)‖ = ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 4‖ * ‖z + 5‖ := by simp only [norm_mul]
    rw [hn]
    gcongr <;> (first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | norm_num)
  have b5 : ‖(z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5)‖ ≤ (2119 / 1000) * (2625 / 1000) * (3361 / 1000) * (4206 / 1000) * (5108 / 1000) * (6993 / 1000) := by
    have hn : ‖(z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5)‖ = ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 5‖ := by simp only [norm_mul]
    rw [hn]
    gcongr <;> (first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | norm_num)
  have b6 : ‖(z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 4)‖ ≤ (2119 / 1000) * (2625 / 1000) * (3361 / 1000) * (4206 / 1000) * (5108 / 1000) * (6041 / 1000) := by
    have hn : ‖(z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 4)‖ = ‖z - 1‖ * ‖z‖ * ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ * ‖z + 4‖ := by simp only [norm_mul]
    rw [hn]
    gcongr <;> (first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | norm_num)
  have t1 : ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 4)‖ ≤ ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5)‖ + ‖(z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 4)‖ := norm_add_le _ _
  have t2 : ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5)‖ ≤ ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5)‖ + ‖(z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5)‖ := norm_add_le _ _
  have t3 : ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5)‖ ≤ ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5)‖ + ‖(z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5)‖ := norm_add_le _ _
  have t4 : ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5)‖ ≤ ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ + ‖(z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5)‖ := norm_add_le _ _
  have t5 : ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ ≤ ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ + ‖(z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ := norm_add_le _ _
  have t6 : ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ ≤ ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ + ‖(z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5)‖ := norm_add_le _ _
  have hsum : ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 4)‖ ≤ (2625 / 1000) * (3361 / 1000) * (4206 / 1000) * (5108 / 1000) * (6041 / 1000) * (6993 / 1000) + (2119 / 1000) * (3361 / 1000) * (4206 / 1000) * (5108 / 1000) * (6041 / 1000) * (6993 / 1000) + (2119 / 1000) * (2625 / 1000) * (4206 / 1000) * (5108 / 1000) * (6041 / 1000) * (6993 / 1000) + (2119 / 1000) * (2625 / 1000) * (3361 / 1000) * (5108 / 1000) * (6041 / 1000) * (6993 / 1000) + (2119 / 1000) * (2625 / 1000) * (3361 / 1000) * (4206 / 1000) * (6041 / 1000) * (6993 / 1000) + (2119 / 1000) * (2625 / 1000) * (3361 / 1000) * (4206 / 1000) * (5108 / 1000) * (6993 / 1000) + (2119 / 1000) * (2625 / 1000) * (3361 / 1000) * (4206 / 1000) * (5108 / 1000) * (6041 / 1000) := by linarith
  have hnorm : ‖((z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 4)) / 2‖ = ‖(z) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 2) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 3) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 4) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 5) + (z - 1) * (z) * (z + 1) * (z + 2) * (z + 3) * (z + 4)‖ / 2 := by rw [norm_div]; norm_num
  rw [hnorm]
  refine (div_le_div_of_nonneg_right hsum (by norm_num)).trans ?_
  norm_num


/-! ### Stage 4d: the leaves -/

private lemma gridv_top_0 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((1 / 2 : ℂ) + ((((0 : ℕ)) : ℂ) + 1 / 2) * (3 / 10) + 2 * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (1 / 2 : ℂ) + ((((0 : ℕ)) : ℂ) + 1 / 2) * (3 / 10) + 2 * Complex.I with hsdef
  have hsre : s.re = (13:ℝ)/20 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (2:ℝ)/1 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (11907:ℝ)/10000 := Pg_top_0
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((13:ℝ)/20 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((13:ℝ)/20 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_top_1 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((1 / 2 : ℂ) + ((((1 : ℕ)) : ℂ) + 1 / 2) * (3 / 10) + 2 * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (1 / 2 : ℂ) + ((((1 : ℕ)) : ℂ) + 1 / 2) * (3 / 10) + 2 * Complex.I with hsdef
  have hsre : s.re = (19:ℝ)/20 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (2:ℝ)/1 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (2703:ℝ)/2000 := Pg_top_1
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((19:ℝ)/20 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((19:ℝ)/20 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_top_2 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((1 / 2 : ℂ) + ((((2 : ℕ)) : ℂ) + 1 / 2) * (3 / 10) + 2 * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (1 / 2 : ℂ) + ((((2 : ℕ)) : ℂ) + 1 / 2) * (3 / 10) + 2 * Complex.I with hsdef
  have hsre : s.re = (5:ℝ)/4 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (2:ℝ)/1 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (15207:ℝ)/10000 := Pg_top_2
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((5:ℝ)/4 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((5:ℝ)/4 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_top_3 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((1 / 2 : ℂ) + ((((3 : ℕ)) : ℂ) + 1 / 2) * (3 / 10) + 2 * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (1 / 2 : ℂ) + ((((3 : ℕ)) : ℂ) + 1 / 2) * (3 / 10) + 2 * Complex.I with hsdef
  have hsre : s.re = (31:ℝ)/20 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (2:ℝ)/1 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (1697:ℝ)/1000 := Pg_top_3
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((31:ℝ)/20 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((31:ℝ)/20 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_left_0 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((1 / 2 : ℂ) + (1 + ((((0 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (1 / 2 : ℂ) + (1 + ((((0 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I with hsdef
  have hsre : s.re = (1:ℝ)/2 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (9:ℝ)/8 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (4237:ℝ)/5000 := Pg_left_0
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((1:ℝ)/2 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((1:ℝ)/2 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_left_1 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((1 / 2 : ℂ) + (1 + ((((1 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (1 / 2 : ℂ) + (1 + ((((1 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I with hsdef
  have hsre : s.re = (1:ℝ)/2 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (11:ℝ)/8 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (4533:ℝ)/5000 := Pg_left_1
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((1:ℝ)/2 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((1:ℝ)/2 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_left_2 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((1 / 2 : ℂ) + (1 + ((((2 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (1 / 2 : ℂ) + (1 + ((((2 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I with hsdef
  have hsre : s.re = (1:ℝ)/2 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (13:ℝ)/8 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (2447:ℝ)/2500 := Pg_left_2
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((1:ℝ)/2 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((1:ℝ)/2 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_left_3 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((1 / 2 : ℂ) + (1 + ((((3 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (1 / 2 : ℂ) + (1 + ((((3 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I with hsdef
  have hsre : s.re = (1:ℝ)/2 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (15:ℝ)/8 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (10651:ℝ)/10000 := Pg_left_3
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((1:ℝ)/2 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((1:ℝ)/2 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_right_0 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((17 / 10 : ℂ) + (1 + ((((0 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (17 / 10 : ℂ) + (1 + ((((0 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I with hsdef
  have hsre : s.re = (17:ℝ)/10 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (9:ℝ)/8 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (15491:ℝ)/10000 := Pg_right_0
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((17:ℝ)/10 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((17:ℝ)/10 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_right_1 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((17 / 10 : ℂ) + (1 + ((((1 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (17 / 10 : ℂ) + (1 + ((((1 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I with hsdef
  have hsre : s.re = (17:ℝ)/10 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (11:ℝ)/8 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (16023:ℝ)/10000 := Pg_right_1
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((17:ℝ)/10 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((17:ℝ)/10 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_right_2 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((17 / 10 : ℂ) + (1 + ((((2 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (17 / 10 : ℂ) + (1 + ((((2 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I with hsdef
  have hsre : s.re = (17:ℝ)/10 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (13:ℝ)/8 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (1667:ℝ)/1000 := Pg_right_2
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((17:ℝ)/10 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((17:ℝ)/10 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]

private lemma gridv_right_3 :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 ((17 / 10 : ℂ) + (1 + ((((3 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I)‖ ≤ 2 := by
  set s : ℂ := (17 / 10 : ℂ) + (1 + ((((3 : ℕ)) : ℂ) + 1 / 2) * (1 / 4)) * Complex.I with hsdef
  have hsre : s.re = (17:ℝ)/10 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hsim : s.im = (15:ℝ)/8 := by
    rw [hsdef]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp at him
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  rw [LFunctionTrivChar₁_eq_EM6 hpos hs1, Ppoly_eq, Q6poly_eq]
  have hP : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ ≤ (218:ℝ)/125 := Pg_right_3
  have hQ : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by rw [hsre] <;> norm_num) (by rw [hsre] <;> norm_num)
      (by rw [hsim] <;> norm_num) (by rw [hsim] <;> norm_num)
  have hJ := norm_J6_le (s := s) hpos
  rw [hsre] at hJ
  have hmul : ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ 8500 * ((1 / 15120) / ((17:ℝ)/10 + 5)) := by
    rw [norm_mul]
    exact mul_le_mul hQ hJ (norm_nonneg _) (by norm_num)
  have hsplit : ‖(s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240 - (s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ ≤ ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + ‖(s ^ 7 + 14 * s ^ 6 + 70 * s ^ 5 + 140 * s ^ 4 + 49 * s ^ 3 - 154 * s ^ 2 - 120 * s) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6)‖ := norm_sub_le _ _
  have hnum : ‖((s ^ 6 + 9 * s ^ 5 - 17 * s ^ 4 - 69 * s ^ 3 + 2536 * s ^ 2 + 12660 * s + 15120) / 30240)‖ + 8500 * ((1 / 15120) / ((17:ℝ)/10 + 5)) ≤ 2 := by
    have h1 := hP
    nlinarith [h1, hQ]
  linarith [hsplit, hmul, hP, hnum]


/-- LEAF: S3-16-p2, grid values on the bottom side `Im w = 1`, at the four midpoints
`Re w = 1/2 + (k + 1/2) 3/10`; MEDIUM: four evaluations of `(s - 1) ζ(s)` by Euler Maclaurin.
mpmath at 30 digits gives `0.9006, 1.0657, 1.2438, 1.4341`, all below `2`. -/
theorem norm_box_bottom_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1
      (1 / 2 + ((k : ℂ) + 1 / 2) * (3 / 10) + I)‖ ≤ 2 := by
  let s : ℂ := 1 / 2 + ((k : ℂ) + 1 / 2) * (3 / 10) + I
  change ‖DirichletCharacter.LFunctionTrivChar₁ 1 s‖ ≤ 2
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsre : s.re = 13 / 20 + (k : ℝ) * (3 / 10) := by
    simp [s]
    ring
  have hsim : s.im = 1 := by simp [s]
  have hslo : 13 / 20 ≤ s.re := by rw [hsre]; linarith
  have hshi : s.re ≤ 31 / 20 := by rw [hsre]; linarith
  have hspos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp [hsim] at this
  have hsnorm : ‖s‖ ≤ 2 := by
    have hsq := Complex.sq_norm s
    rw [Complex.normSq_apply, hsim] at hsq
    nlinarith [sq_nonneg (s.re - 13 / 20), sq_nonneg (s.re - 31 / 20),
      mul_nonneg (sub_nonneg.mpr hslo) (sub_nonneg.mpr hshi), norm_nonneg s]
  have hsubnorm : ‖s - 1‖ ≤ 6 / 5 := by
    have hsq := Complex.sq_norm (s - 1)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, hsim] at hsq
    nlinarith [mul_nonneg (sub_nonneg.mpr hslo) (sub_nonneg.mpr hshi),
      norm_nonneg (s - 1)]
  have haddnorm : ‖s + 1‖ ≤ 14 / 5 := by
    have hsq := Complex.sq_norm (s + 1)
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, add_zero, hsim] at hsq
    nlinarith [mul_nonneg (sub_nonneg.mpr hslo) (sub_nonneg.mpr hshi),
      norm_nonneg (s + 1)]
  let J : ℂ := ∫ x in Set.Ioi (1 : ℝ),
    (((Int.fract x) ^ 2 - Int.fract x + 1 / 6 : ℝ) : ℂ) *
      (x : ℂ) ^ (-s - 2)
  have hJ : ‖J‖ ≤ (1 / 6) / (s.re + 1) := by
    have h := norm_weight_int_le
      (g := fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6)
      (by fun_prop) abs_B2_le
      (a := -s - 2) (by simp; linarith)
    convert h using 1
    congr 1
    simp
    ring
  have hJ' : ‖J‖ ≤ 10 / 99 := by
    apply hJ.trans
    apply (div_le_iff₀ (by linarith : 0 < s.re + 1)).mpr
    linarith
  have hformula : DirichletCharacter.LFunctionTrivChar₁ 1 s =
      (s + 1) / 2 + s * (s - 1) / 12 - (s - 1) * s * (s + 1) / 2 * J := by
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1]
    simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul]
    rw [riemannZeta_eq_EM2 hspos hs1]
    dsimp [J]
    field_simp [sub_ne_zero.mpr hs1]
    ring
  rw [hformula]
  calc
    ‖(s + 1) / 2 + s * (s - 1) / 12 - (s - 1) * s * (s + 1) / 2 * J‖
        ≤ ‖(s + 1) / 2 + s * (s - 1) / 12‖ +
          ‖(s - 1) * s * (s + 1) / 2 * J‖ := norm_sub_le _ _
    _ ≤ (‖(s + 1) / 2‖ + ‖s * (s - 1) / 12‖) +
          ‖(s - 1) * s * (s + 1) / 2 * J‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((14 / 5) / 2 + 2 * (6 / 5) / 12) +
          (6 / 5) * 2 * (14 / 5) / 2 * (10 / 99) := by
      simp only [norm_div, norm_mul, Complex.norm_ofNat]
      gcongr
    _ ≤ 2 := by norm_num


/-- LEAF: S3-16-p2, derivative bound on the bottom side `Im w = 1`, `1/2 ≤ Re w ≤ 17/10`;
MEDIUM: Euler Maclaurin for `ζ` and `ζ'`.  mpmath at 30 digits gives the maximum `0.6993` of
`‖g'‖`, below `1`. -/
theorem norm_deriv_box_bottom (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10) (h3 : w.im = 1) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  have hw1 : w ≠ 1 := by
    intro hh0
    rw [hh0] at h3
    norm_num at h3
  have hpos : 0 < w.re := by
    linarith
  rw [deriv_LFunctionTrivChar₁_eq hpos hw1]
  set A : ℂ := (7 * w ^ 6 + 84 * w ^ 5 + 350 * w ^ 4 + 560 * w ^ 3 + 147 * w ^ 2 - 308 * w - 120) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 6) with hA
  set B : ℂ := (w ^ 7 + 14 * w ^ 6 + 70 * w ^ 5 + 140 * w ^ 4 + 49 * w ^ 3 - 154 * w ^ 2 - 120 * w) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 6) * (-(Real.log x)) with hB
  have hPp : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ ≤ 713 / 1000 := by
    have hw : w = (((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)) := by
      apply Complex.ext <;> simp [h3] <;> ring
    rw [hw]
    have hb := norm_le_of_grid_of_deriv (g := fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) (by fun_prop) (((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) ((1 : ℂ)) (by simp)
      (6 / 5) (3 / 20) (by norm_num) 8 (by norm_num) (by norm_num) (682 / 1000) (41 / 100)
      (fun k hk => by
        interval_cases k
        · simpa only [] using Pd_bot_0
        · simpa only [] using Pd_bot_1
        · simpa only [] using Pd_bot_2
        · simpa only [] using Pd_bot_3
        · simpa only [] using Pd_bot_4
        · simpa only [] using Pd_bot_5
        · simpa only [] using Pd_bot_6
        · simpa only [] using Pd_bot_7)
      (fun t ht0 htL => by
        have hre3 : (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))).re = 1 / 2 + t := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im]
          ring
        have him3 : (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))).im = 1 := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im]
          ring
        have hd : deriv (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ))) = (30 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))) ^ 4 + 180 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))) ^ 3 - 204 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))) ^ 2 - 414 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))) + 5072) / 30240 := by
          rw [(hasDerivAt_Ppoly' ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))).deriv]
        rw [hd]
        refine norm_Ppoly''_le ?_ ?_ ?_ ?_
        · rw [hre3] <;> linarith
        · rw [hre3] <;> linarith
        · rw [him3] <;> linarith
        · rw [him3] <;> linarith)
      (w.re - 1 / 2) (by linarith) (by linarith)
    have hbb : ‖(6 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) ^ 5 + 45 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) ^ 4 - 68 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) ^ 3 - 207 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) ^ 2 +
        5072 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) + 12660) / 30240‖ ≤ 682 / 1000 + 41 / 100 * (3 / 20) / 2 := hb
    linarith [hbb]
  have hQ : ‖(w ^ 7 + 14 * w ^ 6 + 70 * w ^ 5 + 140 * w ^ 4 + 49 * w ^ 3 - 154 * w ^ 2 - 120 * w) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hQp : ‖(7 * w ^ 6 + 84 * w ^ 5 + 350 * w ^ 4 + 560 * w ^ 3 + 147 * w ^ 2 - 308 * w - 120) / 2‖ ≤ 16100 :=
    norm_Q6poly'_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hJ := norm_J6_le (s := w) hpos
  have hJ' := norm_J6'_le (s := w) (by linarith)
  have hJb : (1 / 15120) / (w.re + 5) ≤ (1 / 15120) / (11 / 2) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hJ'b : (1 / 15120) / ((w.re + 4) * (w.re + 5)) ≤
      (1 / 15120) / ((9 / 2) * (11 / 2)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have hm1 : ‖A‖ ≤ 16100 * ((1 / 15120) / (11 / 2)) := by
    rw [hA, norm_mul]
    exact mul_le_mul hQp (hJ.trans hJb) (norm_nonneg _) (by norm_num)
  have hm2 : ‖B‖ ≤ 8500 * ((1 / 15120) / ((9 / 2) * (11 / 2))) := by
    rw [hB, norm_mul]
    exact mul_le_mul hQ (hJ'.trans hJ'b) (norm_nonneg _) (by norm_num)
  have hsplit : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240 - (A + B)‖ ≤ ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) := by
    have h1 := norm_sub_le ((6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240) (A + B)
    have h2 := norm_add_le A B
    linarith
  have hnum : 16100 * ((1 / 15120) / (11 / 2)) +
      8500 * ((1 / 15120) / ((9 / 2) * (11 / 2))) ≤ 241 / 1000 := by norm_num
  have hstep : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) ≤
      713 / 1000 + (16100 * ((1 / 15120) / (11 / 2)) +
        8500 * ((1 / 15120) / ((9 / 2) * (11 / 2)))) := by
    linarith [hPp, hm1, hm2]
  calc ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240 - (A + B)‖ ≤ ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) := hsplit
    _ ≤ 713 / 1000 + (16100 * ((1 / 15120) / (11 / 2)) +
        8500 * ((1 / 15120) / ((9 / 2) * (11 / 2)))) := hstep
    _ ≤ 1 := by
        have h1 : (713 / 1000:ℝ) ≤ 737 / 1000 := by norm_num
        linarith [hnum]

/-- LEAF: S3-16-p2, grid values on the top side `Im w = 2`, at the four midpoints
`Re w = 1/2 + (k + 1/2) 3/10`; MEDIUM: four evaluations of `(s - 1) ζ(s)` by Euler Maclaurin.
mpmath at 30 digits gives `1.1914, 1.3588, 1.5384, 1.7292`, all below `2`. -/
theorem norm_box_top_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 (1 / 2 + ((k : ℂ) + 1 / 2) * (3 / 10) + 2 * I)‖ ≤ 2 := by
  interval_cases k
  · exact gridv_top_0
  · exact gridv_top_1
  · exact gridv_top_2
  · exact gridv_top_3

/-- LEAF: S3-16-p2, derivative bound on the top side `Im w = 2`, `1/2 ≤ Re w ≤ 17/10`;
MEDIUM: Euler Maclaurin for `ζ` and `ζ'`.  mpmath at 30 digits gives the maximum `0.7820` of
`‖g'‖`, below `1`. -/
theorem norm_deriv_box_top (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10) (h3 : w.im = 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  have hw1 : w ≠ 1 := by
    intro hh0
    rw [hh0] at h3
    norm_num at h3
  have hpos : 0 < w.re := by
    linarith
  rw [deriv_LFunctionTrivChar₁_eq hpos hw1]
  set A : ℂ := (7 * w ^ 6 + 84 * w ^ 5 + 350 * w ^ 4 + 560 * w ^ 3 + 147 * w ^ 2 - 308 * w - 120) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 6) with hA
  set B : ℂ := (w ^ 7 + 14 * w ^ 6 + 70 * w ^ 5 + 140 * w ^ 4 + 49 * w ^ 3 - 154 * w ^ 2 - 120 * w) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 6) * (-(Real.log x)) with hB
  have hPp : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ ≤ 737 / 1000 := by
    have hw : w = (((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)) := by
      apply Complex.ext <;> simp [h3] <;> ring
    rw [hw]
    have hb := norm_le_of_grid_of_deriv (g := fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) (by fun_prop) (((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) ((1 : ℂ)) (by simp)
      (6 / 5) (3 / 20) (by norm_num) 8 (by norm_num) (by norm_num) (706 / 1000) (41 / 100)
      (fun k hk => by
        interval_cases k
        · simpa only [] using Pd_top_0
        · simpa only [] using Pd_top_1
        · simpa only [] using Pd_top_2
        · simpa only [] using Pd_top_3
        · simpa only [] using Pd_top_4
        · simpa only [] using Pd_top_5
        · simpa only [] using Pd_top_6
        · simpa only [] using Pd_top_7)
      (fun t ht0 htL => by
        have hre3 : (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))).re = 1 / 2 + t := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im]
          ring
        have him3 : (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))).im = 2 := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im]
          ring
        have hd : deriv (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ))) = (30 * (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))) ^ 4 + 180 * (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))) ^ 3 - 204 * (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))) ^ 2 - 414 * (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))) + 5072) / 30240 := by
          rw [(hasDerivAt_Ppoly' ((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * ((1 : ℂ)))).deriv]
        rw [hd]
        refine norm_Ppoly''_le ?_ ?_ ?_ ?_
        · rw [hre3] <;> linarith
        · rw [hre3] <;> linarith
        · rw [him3] <;> linarith
        · rw [him3] <;> linarith)
      (w.re - 1 / 2) (by linarith) (by linarith)
    have hbb : ‖(6 * (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) ^ 5 + 45 * (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) ^ 4 - 68 * (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) ^ 3 - 207 * (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) ^ 2 +
        5072 * (((((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) + ((w.re - 1 / 2 : ℝ) : ℂ) * ((1 : ℂ)))) + 12660) / 30240‖ ≤ 706 / 1000 + 41 / 100 * (3 / 20) / 2 := hb
    linarith [hbb]
  have hQ : ‖(w ^ 7 + 14 * w ^ 6 + 70 * w ^ 5 + 140 * w ^ 4 + 49 * w ^ 3 - 154 * w ^ 2 - 120 * w) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hQp : ‖(7 * w ^ 6 + 84 * w ^ 5 + 350 * w ^ 4 + 560 * w ^ 3 + 147 * w ^ 2 - 308 * w - 120) / 2‖ ≤ 16100 :=
    norm_Q6poly'_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hJ := norm_J6_le (s := w) hpos
  have hJ' := norm_J6'_le (s := w) (by linarith)
  have hJb : (1 / 15120) / (w.re + 5) ≤ (1 / 15120) / (11 / 2) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hJ'b : (1 / 15120) / ((w.re + 4) * (w.re + 5)) ≤
      (1 / 15120) / ((9 / 2) * (11 / 2)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have hm1 : ‖A‖ ≤ 16100 * ((1 / 15120) / (11 / 2)) := by
    rw [hA, norm_mul]
    exact mul_le_mul hQp (hJ.trans hJb) (norm_nonneg _) (by norm_num)
  have hm2 : ‖B‖ ≤ 8500 * ((1 / 15120) / ((9 / 2) * (11 / 2))) := by
    rw [hB, norm_mul]
    exact mul_le_mul hQ (hJ'.trans hJ'b) (norm_nonneg _) (by norm_num)
  have hsplit : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240 - (A + B)‖ ≤ ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) := by
    have h1 := norm_sub_le ((6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240) (A + B)
    have h2 := norm_add_le A B
    linarith
  have hnum : 16100 * ((1 / 15120) / (11 / 2)) +
      8500 * ((1 / 15120) / ((9 / 2) * (11 / 2))) ≤ 241 / 1000 := by norm_num
  have hstep : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) ≤
      737 / 1000 + (16100 * ((1 / 15120) / (11 / 2)) +
        8500 * ((1 / 15120) / ((9 / 2) * (11 / 2)))) := by
    linarith [hPp, hm1, hm2]
  calc ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240 - (A + B)‖ ≤ ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) := hsplit
    _ ≤ 737 / 1000 + (16100 * ((1 / 15120) / (11 / 2)) +
        8500 * ((1 / 15120) / ((9 / 2) * (11 / 2)))) := hstep
    _ ≤ 1 := by
        have h1 : (737 / 1000:ℝ) ≤ 737 / 1000 := by norm_num
        linarith [hnum]

/-- LEAF: S3-16-p2, grid values on the left side `Re w = 1/2`, at the four midpoints
`Im w = 1 + (k + 1/2) / 4`; MEDIUM: four evaluations of `(s - 1) ζ(s)` by Euler Maclaurin.
mpmath at 30 digits gives `0.8482, 0.9073, 0.9793, 1.0646`, all below `2`. -/
theorem norm_box_left_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 (1 / 2 + (1 + ((k : ℂ) + 1 / 2) * (1 / 4)) * I)‖ ≤ 2 := by
  interval_cases k
  · exact gridv_left_0
  · exact gridv_left_1
  · exact gridv_left_2
  · exact gridv_left_3

/-- LEAF: S3-16-p2, derivative bound on the left side `Re w = 1/2`, `1 ≤ Im w ≤ 2`;
MEDIUM: Euler Maclaurin for `ζ` and `ζ'`.  mpmath at 30 digits gives the maximum `0.6509` of
`‖g'‖`, below `1`. -/
theorem norm_deriv_box_left (w : ℂ) (h1 : w.re = 1 / 2) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  have hw1 : w ≠ 1 := by
    intro hh0
    rw [hh0] at h1
    norm_num at h1
  have hpos : 0 < w.re := by
    rw [h1]
    norm_num
  rw [deriv_LFunctionTrivChar₁_eq hpos hw1]
  set A : ℂ := (7 * w ^ 6 + 84 * w ^ 5 + 350 * w ^ 4 + 560 * w ^ 3 + 147 * w ^ 2 - 308 * w - 120) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 6) with hA
  set B : ℂ := (w ^ 7 + 14 * w ^ 6 + 70 * w ^ 5 + 140 * w ^ 4 + 49 * w ^ 3 - 154 * w ^ 2 - 120 * w) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 6) * (-(Real.log x)) with hB
  have hPp : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ ≤ 663 / 1000 := by
    have hw : w = (((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I) := by
      apply Complex.ext <;> simp [h1] <;> ring
    rw [hw]
    have hb := norm_le_of_grid_of_deriv (g := fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) (by fun_prop) (((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) (Complex.I) (by simp)
      (1) (1 / 8) (by norm_num) 8 (by norm_num) (by norm_num) (637 / 1000) (41 / 100)
      (fun k hk => by
        interval_cases k
        · simpa only [] using Pd_left_0
        · simpa only [] using Pd_left_1
        · simpa only [] using Pd_left_2
        · simpa only [] using Pd_left_3
        · simpa only [] using Pd_left_4
        · simpa only [] using Pd_left_5
        · simpa only [] using Pd_left_6
        · simpa only [] using Pd_left_7)
      (fun t ht0 htL => by
        have hre3 : (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))).re = 1 / 2 := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im]
          ring
        have him3 : (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))).im = 1 + t := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im]
          ring
        have hd : deriv (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I)) = (30 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))) ^ 4 + 180 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))) ^ 3 - 204 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))) ^ 2 - 414 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))) + 5072) / 30240 := by
          rw [(hasDerivAt_Ppoly' ((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))).deriv]
        rw [hd]
        refine norm_Ppoly''_le ?_ ?_ ?_ ?_
        · rw [hre3] <;> linarith
        · rw [hre3] <;> linarith
        · rw [him3] <;> linarith
        · rw [him3] <;> linarith)
      (w.im - 1) (by linarith) (by linarith)
    have hbb : ‖(6 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) ^ 5 + 45 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) ^ 4 - 68 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) ^ 3 - 207 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) ^ 2 +
        5072 * (((((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) + 12660) / 30240‖ ≤ 637 / 1000 + 41 / 100 * (1 / 8) / 2 := hb
    linarith [hbb]
  have hQ : ‖(w ^ 7 + 14 * w ^ 6 + 70 * w ^ 5 + 140 * w ^ 4 + 49 * w ^ 3 - 154 * w ^ 2 - 120 * w) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hQp : ‖(7 * w ^ 6 + 84 * w ^ 5 + 350 * w ^ 4 + 560 * w ^ 3 + 147 * w ^ 2 - 308 * w - 120) / 2‖ ≤ 16100 :=
    norm_Q6poly'_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hJ := norm_J6_le (s := w) hpos
  have hJ' := norm_J6'_le (s := w) (by linarith)
  have hJb : (1 / 15120) / (w.re + 5) ≤ (1 / 15120) / (11 / 2) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hJ'b : (1 / 15120) / ((w.re + 4) * (w.re + 5)) ≤
      (1 / 15120) / ((9 / 2) * (11 / 2)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have hm1 : ‖A‖ ≤ 16100 * ((1 / 15120) / (11 / 2)) := by
    rw [hA, norm_mul]
    exact mul_le_mul hQp (hJ.trans hJb) (norm_nonneg _) (by norm_num)
  have hm2 : ‖B‖ ≤ 8500 * ((1 / 15120) / ((9 / 2) * (11 / 2))) := by
    rw [hB, norm_mul]
    exact mul_le_mul hQ (hJ'.trans hJ'b) (norm_nonneg _) (by norm_num)
  have hsplit : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240 - (A + B)‖ ≤ ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) := by
    have h1 := norm_sub_le ((6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240) (A + B)
    have h2 := norm_add_le A B
    linarith
  have hnum : 16100 * ((1 / 15120) / (11 / 2)) +
      8500 * ((1 / 15120) / ((9 / 2) * (11 / 2))) ≤ 241 / 1000 := by norm_num
  have hstep : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) ≤
      663 / 1000 + (16100 * ((1 / 15120) / (11 / 2)) +
        8500 * ((1 / 15120) / ((9 / 2) * (11 / 2)))) := by
    linarith [hPp, hm1, hm2]
  calc ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240 - (A + B)‖ ≤ ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) := hsplit
    _ ≤ 663 / 1000 + (16100 * ((1 / 15120) / (11 / 2)) +
        8500 * ((1 / 15120) / ((9 / 2) * (11 / 2)))) := hstep
    _ ≤ 1 := by
        have h1 : (663 / 1000:ℝ) ≤ 737 / 1000 := by norm_num
        linarith [hnum]

/-- LEAF: S3-16-p2, grid values on the right side `Re w = 17/10`, at the four midpoints
`Im w = 1 + (k + 1/2) / 4`; MEDIUM: four evaluations of `(s - 1) ζ(s)` by Euler Maclaurin.
mpmath at 30 digits gives `1.5592, 1.6199, 1.6934, 1.7801`, all below `2`. -/
theorem norm_box_right_grid (k : ℕ) (hk : k < 4) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 (17 / 10 + (1 + ((k : ℂ) + 1 / 2) * (1 / 4)) * I)‖ ≤ 2 := by
  interval_cases k
  · exact gridv_right_0
  · exact gridv_right_1
  · exact gridv_right_2
  · exact gridv_right_3

/-- LEAF: S3-16-p2, derivative bound on the right side `Re w = 17/10`, `1 ≤ Im w ≤ 2`;
MEDIUM: Euler Maclaurin for `ζ` and `ζ'`.  mpmath at 30 digits gives the maximum `0.7820` of
`‖g'‖`, below `1`. -/
theorem norm_deriv_box_right (w : ℂ) (h1 : w.re = 17 / 10) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  have hw1 : w ≠ 1 := by
    intro hh0
    rw [hh0] at h1
    norm_num at h1
  have hpos : 0 < w.re := by
    rw [h1]
    norm_num
  rw [deriv_LFunctionTrivChar₁_eq hpos hw1]
  set A : ℂ := (7 * w ^ 6 + 84 * w ^ 5 + 350 * w ^ 4 + 560 * w ^ 3 + 147 * w ^ 2 - 308 * w - 120) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 6) with hA
  set B : ℂ := (w ^ 7 + 14 * w ^ 6 + 70 * w ^ 5 + 140 * w ^ 4 + 49 * w ^ 3 - 154 * w ^ 2 - 120 * w) / 2 * ∫ x in Set.Ioi (1 : ℝ), (((Int.fract x ^ 6 - 3 * Int.fract x ^ 5 + 5 / 2 * Int.fract x ^ 4 - 1 / 2 * Int.fract x ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-w - 6) * (-(Real.log x)) with hB
  have hPp : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ ≤ 730 / 1000 := by
    have hw : w = (((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I) := by
      apply Complex.ext <;> simp [h1] <;> ring
    rw [hw]
    have hb := norm_le_of_grid_of_deriv (g := fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) (by fun_prop) (((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) (Complex.I) (by simp)
      (1) (1 / 8) (by norm_num) 8 (by norm_num) (by norm_num) (704 / 1000) (41 / 100)
      (fun k hk => by
        interval_cases k
        · simpa only [] using Pd_right_0
        · simpa only [] using Pd_right_1
        · simpa only [] using Pd_right_2
        · simpa only [] using Pd_right_3
        · simpa only [] using Pd_right_4
        · simpa only [] using Pd_right_5
        · simpa only [] using Pd_right_6
        · simpa only [] using Pd_right_7)
      (fun t ht0 htL => by
        have hre3 : (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))).re = 17 / 10 := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im]
          ring
        have him3 : (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))).im = 1 + t := by
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im]
          ring
        have hd : deriv (fun z : ℂ => (6 * z ^ 5 + 45 * z ^ 4 - 68 * z ^ 3 - 207 * z ^ 2 + 5072 * z + 12660) / 30240) ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I)) = (30 * (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))) ^ 4 + 180 * (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))) ^ 3 - 204 * (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))) ^ 2 - 414 * (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))) + 5072) / 30240 := by
          rw [(hasDerivAt_Ppoly' ((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + (t : ℂ) * (Complex.I))).deriv]
        rw [hd]
        refine norm_Ppoly''_le ?_ ?_ ?_ ?_
        · rw [hre3] <;> linarith
        · rw [hre3] <;> linarith
        · rw [him3] <;> linarith
        · rw [him3] <;> linarith)
      (w.im - 1) (by linarith) (by linarith)
    have hbb : ‖(6 * (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) ^ 5 + 45 * (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) ^ 4 - 68 * (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) ^ 3 - 207 * (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) ^ 2 +
        5072 * (((((17 / 10 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) + ((w.im - 1 : ℝ) : ℂ) * (Complex.I))) + 12660) / 30240‖ ≤ 704 / 1000 + 41 / 100 * (1 / 8) / 2 := hb
    linarith [hbb]
  have hQ : ‖(w ^ 7 + 14 * w ^ 6 + 70 * w ^ 5 + 140 * w ^ 4 + 49 * w ^ 3 - 154 * w ^ 2 - 120 * w) / 2‖ ≤ 8500 :=
    norm_Q6poly_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hQp : ‖(7 * w ^ 6 + 84 * w ^ 5 + 350 * w ^ 4 + 560 * w ^ 3 + 147 * w ^ 2 - 308 * w - 120) / 2‖ ≤ 16100 :=
    norm_Q6poly'_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hJ := norm_J6_le (s := w) hpos
  have hJ' := norm_J6'_le (s := w) (by linarith)
  have hJb : (1 / 15120) / (w.re + 5) ≤ (1 / 15120) / (11 / 2) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hJ'b : (1 / 15120) / ((w.re + 4) * (w.re + 5)) ≤
      (1 / 15120) / ((9 / 2) * (11 / 2)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have hm1 : ‖A‖ ≤ 16100 * ((1 / 15120) / (11 / 2)) := by
    rw [hA, norm_mul]
    exact mul_le_mul hQp (hJ.trans hJb) (norm_nonneg _) (by norm_num)
  have hm2 : ‖B‖ ≤ 8500 * ((1 / 15120) / ((9 / 2) * (11 / 2))) := by
    rw [hB, norm_mul]
    exact mul_le_mul hQ (hJ'.trans hJ'b) (norm_nonneg _) (by norm_num)
  have hsplit : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240 - (A + B)‖ ≤ ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) := by
    have h1 := norm_sub_le ((6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240) (A + B)
    have h2 := norm_add_le A B
    linarith
  have hnum : 16100 * ((1 / 15120) / (11 / 2)) +
      8500 * ((1 / 15120) / ((9 / 2) * (11 / 2))) ≤ 241 / 1000 := by norm_num
  have hstep : ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) ≤
      730 / 1000 + (16100 * ((1 / 15120) / (11 / 2)) +
        8500 * ((1 / 15120) / ((9 / 2) * (11 / 2)))) := by
    linarith [hPp, hm1, hm2]
  calc ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240 - (A + B)‖ ≤ ‖(6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660) / 30240‖ + (‖A‖ + ‖B‖) := hsplit
    _ ≤ 730 / 1000 + (16100 * ((1 / 15120) / (11 / 2)) +
        8500 * ((1 / 15120) / ((9 / 2) * (11 / 2)))) := hstep
    _ ≤ 1 := by
        have h1 : (730 / 1000:ℝ) ≤ 737 / 1000 := by norm_num
        linarith [hnum]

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


end BoxSidesTransplant

/-- LEAF: bottom side `Im w = 1`, `1/2 ≤ Re w ≤ 17/10`, of the upper box, a boundary piece of
the maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box, the input of Cauchy's
estimate for `border_principal_logDeriv_le_near_one`; MEDIUM: standard numerical reduction,
grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory of the
Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.5336`,
at `17/10 + i`. -/
theorem norm_box_bottom (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10) (h3 : w.im = 1) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  exact norm_box_bottom_of_leaves w h1 h2 h3


/-- LEAF: top side `Im w = 2`, `1/2 ≤ Re w ≤ 17/10`, of the upper box, a boundary piece of the
maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box; MEDIUM: standard numerical
reduction, grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory
of the Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.8286`,
at `17/10 + 2i`. -/
theorem norm_box_top (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10) (h3 : w.im = 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  exact norm_box_top_of_leaves w h1 h2 h3


/-- LEAF: left side `Re w = 1/2`, `1 ≤ Im w ≤ 2`, of the upper box, a boundary piece of the
maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box; MEDIUM: standard numerical
reduction, grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory
of the Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.1125`,
at `1/2 + 2i`. -/
theorem norm_box_left (w : ℂ) (h1 : w.re = 1 / 2) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  exact norm_box_left_of_leaves w h1 h3 h4


/-- LEAF: right side `Re w = 17/10`, `1 ≤ Im w ≤ 2`, of the upper box, a boundary piece of the
maximum modulus reduction of the size of `(s - 1) ζ(s)` on the box; MEDIUM: standard numerical
reduction, grid plus Lipschitz with the Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory
of the Riemann Zeta Function, display 2.1.5.  mpmath at 30 digits gives the maximum `1.8286`,
at `17/10 + 2i`. -/
theorem norm_box_right (w : ℂ) (h1 : w.re = 17 / 10) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  exact norm_box_right_of_leaves w h1 h3 h4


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
