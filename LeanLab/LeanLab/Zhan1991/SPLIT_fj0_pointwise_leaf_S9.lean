/-
Split of `fj0_pointwise_leaf_S9` into five leaves following the pointwise route:
the Perron formula for one dyadic block at `c = 1/2 + 1/log N` with the shift of the
`w`-integral to `Re w = 0` and the horizontal-side error bounded by the hybrid convexity
bound (two leaves, one for the coefficient `log n` and derivative `L'`, one for the
coefficient `1` and `L`), Cauchy-Schwarz in `v` against the weight `1 + |v|`, the weighted
`L^2` bound for the dyadic Perron kernel, and the elementary small dyadic block.
The assembly `fj0_pointwise_leaf_S9_split` is proved from the leaves with no `sorry`.
-/
import LeanLab.Zhan1991.SPLIT_fj0_moment_S9

namespace LeanLab.Zhan1991
open Finset Real MeasureTheory

noncomputable section

/-- The dyadic Perron kernel `K_x(v)` written as a parameter integral so that it is continuous
at `v = 0` (the removable value there is `log (2x) - log x = log 2`). -/
private lemma kernel_continuous_S9 (x : ℝ) (hx : 1 ≤ x) :
    Continuous (fun v : ℝ => (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hb1 : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have ha1 : 0 < ⌊2 * x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have ha' : ((⌊2 * x⌋₊ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ha1.ne'
  have hb' : ((⌊x⌋₊ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hb1.ne'
  have h1 : Continuous (fun p : ℝ × ℝ =>
      ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) *
        Complex.log ((⌊2 * x⌋₊ : ℕ) : ℂ)) := by
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl ha')
  have h2 : Continuous (fun p : ℝ × ℝ =>
      ((⌊x⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) *
        Complex.log ((⌊x⌋₊ : ℕ) : ℂ)) := by
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl hb')
  exact h1.sub h2


private lemma cpow_nat_eq_k7q2 (m : ℕ) (hm : 1 ≤ m) (y : ℝ) :
    ((m : ℂ) ^ (Complex.I * (y : ℂ))) = Complex.exp (Complex.I * ((y * Real.log m : ℝ) : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hm0, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  congr 1
  push_cast
  ring

/-- `I v ∫₀¹ m^{iuv} log m du = m^{iv} - 1`. -/
private lemma piece_k7q2 (m : ℕ) (hm : 1 ≤ m) (v : ℝ) :
    Complex.I * (v : ℂ) * (∫ u in (0 : ℝ)..1, ((m : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) *
      Complex.log (m : ℂ))) = (m : ℂ) ^ (Complex.I * (v : ℂ)) - 1 := by
  have hlog : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
  set c : ℂ := Complex.I * ((v * Real.log m : ℝ) : ℂ) with hc
  have hfun : (fun u : ℝ => (m : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (m : ℂ))
      = fun u : ℝ => Complex.exp (c * u) * ((Real.log m : ℝ) : ℂ) := by
    funext u
    rw [cpow_nat_eq_k7q2 m hm, hlog, hc]
    congr 2
    push_cast
    ring
  rw [hfun, intervalIntegral.integral_mul_const, cpow_nat_eq_k7q2 m hm v]
  by_cases h0 : c = 0
  · have h0' : (v * Real.log m : ℝ) = 0 := by
      have h0c : Complex.I * ((v * Real.log m : ℝ) : ℂ) = 0 := by rw [← hc]; exact h0
      have := (mul_eq_zero.mp h0c).resolve_left Complex.I_ne_zero
      exact_mod_cast this
    have : Complex.I * (((v * Real.log m : ℝ)) : ℂ) = 0 := by rw [h0']; simp
    rw [this, Complex.exp_zero, sub_self]
    have hv : (v : ℂ) * ((Real.log m : ℝ) : ℂ) = 0 := by exact_mod_cast h0'
    calc Complex.I * (v : ℂ) * ((∫ u in (0 : ℝ)..1, Complex.exp (c * u)) * ((Real.log m : ℝ) : ℂ))
        = Complex.I * ((v : ℂ) * ((Real.log m : ℝ) : ℂ)) * (∫ u in (0 : ℝ)..1, Complex.exp (c * u)) := by ring
      _ = 0 := by rw [hv]; simp
  · rw [integral_exp_mul_complex h0]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    rw [← hc]
    field_simp
    rw [hc]
    push_cast
    ring

private lemma kernel_eq_k7q2 (x : ℝ) (hx : 1 ≤ x) (v : ℝ) :
    Complex.I * (v : ℂ) * (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ))) =
      ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ (Complex.I * (v : ℂ)) - ((⌊x⌋₊ : ℕ) : ℂ) ^ (Complex.I * (v : ℂ)) := by
  have hb1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  have ha1 : 1 ≤ ⌊2 * x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hcont : ∀ m : ℕ, 1 ≤ m → IntervalIntegrable
      (fun u : ℝ => (m : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (m : ℂ))
      MeasureTheory.volume 0 1 := by
    intro m hm
    apply Continuous.intervalIntegrable
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl hm0)
  rw [intervalIntegral.integral_sub (hcont _ ha1) (hcont _ hb1), mul_sub, piece_k7q2 _ ha1, piece_k7q2 _ hb1]
  ring

private lemma norm_cpow_I_k7q2 (m : ℕ) (hm : 1 ≤ m) (v : ℝ) :
    ‖((m : ℂ) ^ (Complex.I * (v : ℂ)))‖ = 1 := by
  rw [cpow_nat_eq_k7q2 m hm, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma floor_le_three_k7q2 (x : ℝ) (hx : 1 ≤ x) : (⌊2 * x⌋₊ : ℝ) ≤ 3 * ⌊x⌋₊ := by
  have hb1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  have h1 : ⌊2 * x⌋₊ ≤ 2 * ⌊x⌋₊ + 1 := by
    have : (⌊2 * x⌋₊ : ℝ) < 2 * ⌊x⌋₊ + 2 := by
      have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * x)
      have := Nat.lt_floor_add_one x
      linarith
    exact_mod_cast (by exact_mod_cast this : ⌊2 * x⌋₊ < 2 * ⌊x⌋₊ + 2) |> Nat.lt_succ_iff.mp
  have : ⌊2 * x⌋₊ ≤ 3 * ⌊x⌋₊ := by omega
  exact_mod_cast this

/-- `|K(v)| ≤ 2` and `|v| |K(v)| ≤ 2`, so `|K(v)| (1 + |v|) ≤ 4`. -/
private lemma kernel_pointwise_bound_k7q2 (x : ℝ) (hx : 1 ≤ x) (v : ℝ) : ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))‖ * (1 + |v|) ≤ 4 := by
  have hb1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  have ha1 : 1 ≤ ⌊2 * x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  set a := ⌊2 * x⌋₊
  set b := ⌊x⌋₊
  have hab : (a : ℝ) ≤ 3 * b := floor_le_three_k7q2 x hx
  have hba : b ≤ a := Nat.floor_le_floor (by linarith)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have he := kernel_eq_k7q2 x hx v
  -- `|v| |K| ≤ 2`
  have h1 : |v| * ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))‖ ≤ 2 := by
    have := congrArg norm he
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
    rw [this]
    calc ‖(a : ℂ) ^ (Complex.I * (v : ℂ)) - (b : ℂ) ^ (Complex.I * (v : ℂ))‖
        ≤ ‖(a : ℂ) ^ (Complex.I * (v : ℂ))‖ + ‖(b : ℂ) ^ (Complex.I * (v : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_cpow_I_k7q2 a ha1, norm_cpow_I_k7q2 b hb1]; norm_num
  -- `|K| ≤ 2`
  have hd : Real.log a - Real.log b ≤ 2 := by
    rw [← Real.log_div hapos.ne' hbpos.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hapos hbpos)
    have : (a : ℝ) / b ≤ 3 := by rw [div_le_iff₀ hbpos]; linarith
    linarith
  have hd0 : 0 ≤ Real.log a - Real.log b := by
    have := Real.log_le_log hbpos (by exact_mod_cast hba : (b : ℝ) ≤ a)
    linarith
  have h2 : ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))‖ ≤ 2 := by
    by_cases hv : v = 0
    · subst hv
      simp only [mul_zero, Complex.ofReal_zero, Complex.cpow_zero, one_mul]
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, Complex.real_smul, Complex.ofReal_one, one_mul]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hapos.le, ← Complex.ofReal_natCast b,
        ← Complex.ofReal_log hbpos.le, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hd0]
      exact hd
    · have hvpos : 0 < |v| := abs_pos.mpr hv
      have := congrArg norm he
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
      rw [cpow_nat_eq_k7q2 a ha1, cpow_nat_eq_k7q2 b hb1] at this
      have hfac : Complex.exp (Complex.I * ((v * Real.log a : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((v * Real.log b : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((v * Real.log b : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((v * (Real.log a - Real.log b) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hfac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul] at this
      have hle := Real.norm_exp_I_mul_ofReal_sub_one_le (x := v * (Real.log a - Real.log b))
      rw [← this, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd0] at hle
      have : ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))‖ ≤ Real.log a - Real.log b := le_of_mul_le_mul_left hle hvpos
      linarith
  nlinarith [abs_nonneg v, norm_nonneg ((∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ))))]

/-- `∫_{(-N, N]} 1/(1+|v|) = 2 log (1 + N)` for `N ≥ 0`. -/
private lemma integral_inv_one_add_abs_k7q2 (N : ℝ) (hN : 0 ≤ N) :
    ∫ v in Set.Ioc (-N) N, 1 / (1 + |v|) = 2 * Real.log (1 + N) := by
  have hc : Continuous (fun v : ℝ => 1 / (1 + |v|)) :=
    Continuous.div continuous_const (by fun_prop) (fun v => by positivity)
  rw [← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hpos : ∫ v in (0 : ℝ)..N, 1 / (1 + |v|) = Real.log (1 + N) := by
    have h1 : ∫ v in (0 : ℝ)..N, 1 / (1 + |v|) = ∫ v in (0 : ℝ)..N, (1 + v)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hN] at hv
      simp [abs_of_nonneg hv.1]
    rw [h1, intervalIntegral.integral_comp_add_left (fun v => v⁻¹) 1, add_zero,
      integral_inv_of_pos one_pos (by linarith), div_one]
  have hneg : ∫ v in (-N)..0, 1 / (1 + |v|) = ∫ v in (0 : ℝ)..N, 1 / (1 + |v|) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := N) (fun v : ℝ => 1 / (1 + |v|))
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  rw [hneg, hpos]
  ring



/-- Differentiability of the floor-base dyadic kernel `dslope`. -/
private lemma floor_K_diff_k7q2 (x : ℝ) (hx : 1 ≤ x) :
    Differentiable ℂ (dslope (fun z : ℂ =>
      ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ z - ((⌊x⌋₊ : ℕ) : ℂ) ^ z) 0) := by
  have ha1 : 1 ≤ ⌊2 * x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hb1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  have hne1 : ((⌊2 * x⌋₊ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : ⌊2 * x⌋₊ ≠ 0)
  have hne2 : ((⌊x⌋₊ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : ⌊x⌋₊ ≠ 0)
  have hf : Differentiable ℂ (fun z : ℂ =>
      ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ z - ((⌊x⌋₊ : ℕ) : ℂ) ^ z) :=
    (differentiable_id.const_cpow (Or.inl hne1)).sub (differentiable_id.const_cpow (Or.inl hne2))
  have h := (Complex.differentiableOn_dslope
    (f := fun z : ℂ => ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ z - ((⌊x⌋₊ : ℕ) : ℂ) ^ z) (c := 0) (s := Set.univ)
    Filter.univ_mem).mpr hf.differentiableOn
  exact differentiableOn_univ.mp h

/-- Closed form of the floor-base kernel at a nonzero argument. -/
private lemma floor_K_eq_cpow_k7q2 (x : ℝ) (w : ℂ) (hw : w ≠ 0) :
    dslope (fun z : ℂ => ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ z - ((⌊x⌋₊ : ℕ) : ℂ) ^ z) 0 w
      = (((⌊2 * x⌋₊ : ℕ) : ℂ) ^ w - ((⌊x⌋₊ : ℕ) : ℂ) ^ w) / w := by
  rw [dslope_of_ne _ hw]
  simp [slope, div_eq_inv_mul]

/-- The defining parameter integral of the dyadic kernel equals the `dslope` of the
floor-base difference. -/
private lemma floor_K_eq_dslope_k7q2 (x : ℝ) (hx : 1 ≤ x) (v : ℝ) :
    (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))
      = dslope (fun z : ℂ => ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ z - ((⌊x⌋₊ : ℕ) : ℂ) ^ z) 0 ((v : ℂ) * Complex.I) := by
  have hb1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  have ha1 : 1 ≤ ⌊2 * x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  by_cases hv : v = 0
  · subst hv
    simp only [Complex.ofReal_zero, zero_mul]
    rw [dslope_same]
    have hA : HasDerivAt (fun z : ℂ => ((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ z)
        (Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ)) 0 := by
      have hne : ((⌊2 * (x)⌋₊ : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : ⌊2 * x⌋₊ ≠ 0)
      have h := (hasDerivAt_id (0 : ℂ)).const_cpow (c := ((⌊2 * (x)⌋₊ : ℕ) : ℂ)) (Or.inl hne)
      simpa using h
    have hB : HasDerivAt (fun z : ℂ => ((⌊(x)⌋₊ : ℕ) : ℂ) ^ z)
        (Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)) 0 := by
      have hne : ((⌊(x)⌋₊ : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : ⌊x⌋₊ ≠ 0)
      have h := (hasDerivAt_id (0 : ℂ)).const_cpow (c := ((⌊(x)⌋₊ : ℕ) : ℂ)) (Or.inl hne)
      simpa using h
    have hd : HasDerivAt (fun z : ℂ => ((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ z - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ z)
        (Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)) 0 := hA.sub hB
    rw [hd.deriv]
    have hfun : (fun u : ℝ => (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (0 : ℝ) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (0 : ℝ) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))
        = fun _ : ℝ => (Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)) := by
      funext u
      simp
    rw [hfun, intervalIntegral.integral_const]
    simp
  · have hw : ((v : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) Complex.I_ne_zero
    rw [floor_K_eq_cpow_k7q2 x ((v : ℂ) * Complex.I) hw]
    have he := kernel_eq_k7q2 x hx v
    rw [show Complex.I * (v : ℂ) = (v : ℂ) * Complex.I by ring] at he
    rw [eq_div_iff hw]
    calc (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))
          * ((v : ℂ) * Complex.I)
        = (v : ℂ) * Complex.I * (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ))) := by ring
      _ = ((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ ((v : ℂ) * Complex.I) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ ((v : ℂ) * Complex.I) := he

/-- Horizontal bound for the floor-base kernel. -/
private lemma floor_K_horiz_bound_k7q2 {x u τ : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u)
    (hτ : 0 < |τ|) :
    ‖dslope (fun z : ℂ => ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ z - ((⌊x⌋₊ : ℕ) : ℂ) ^ z) 0
        ((u : ℂ) + (τ : ℂ) * Complex.I)‖
      ≤ 2 * (2 * x) ^ u / |τ| := by
  have ha1 : 1 ≤ ⌊2 * x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hb1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  have hapos : (0 : ℝ) < (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast ha1
  have hbpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hb1
  let a : ℕ := ⌊2 * x⌋₊
  let b : ℕ := ⌊x⌋₊
  have haposA : (0 : ℝ) < (a : ℝ) := by dsimp [a]; exact_mod_cast ha1
  have hbposB : (0 : ℝ) < (b : ℝ) := by dsimp [b]; exact_mod_cast hb1
  have haR : (a : ℝ) ≤ 2 * x := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * x)
  have hbR : (b : ℝ) ≤ 2 * x := by
    have h1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
    linarith
  set w : ℂ := (u : ℂ) + (τ : ℂ) * Complex.I with hw
  have hτne : τ ≠ 0 := abs_pos.mp hτ
  have hw0 : w ≠ 0 := by
    intro h
    apply hτne
    have := congrArg Complex.im h
    simpa [hw] using this
  have hw' : ((u : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 := by simpa [hw] using hw0
  rw [floor_K_eq_cpow_k7q2 x ((u : ℂ) + (τ : ℂ) * Complex.I) hw']
  change ‖(((a : ℕ) : ℂ) ^ w - ((b : ℕ) : ℂ) ^ w) / w‖ ≤ 2 * (2 * x) ^ u / |τ|
  rw [norm_div]
  have hRe : w.re = u := by simp [hw]
  have hnormA : ‖(((a : ℕ) : ℂ) ^ w)‖ = (a : ℝ) ^ u := by
    have hcastA : (((a : ℕ) : ℂ)) = ((a : ℝ) : ℂ) := by norm_cast
    rw [hcastA, Complex.norm_cpow_eq_rpow_re_of_pos haposA w, hRe]
  have hnormB : ‖(((b : ℕ) : ℂ) ^ w)‖ = (b : ℝ) ^ u := by
    have hcastB : (((b : ℕ) : ℂ)) = ((b : ℝ) : ℂ) := by norm_cast
    rw [hcastB, Complex.norm_cpow_eq_rpow_re_of_pos hbposB w, hRe]
  have hAu : (a : ℝ) ^ u ≤ (2 * x) ^ u :=
    Real.rpow_le_rpow haposA.le haR hu
  have hBu : (b : ℝ) ^ u ≤ (2 * x) ^ u :=
    Real.rpow_le_rpow hbposB.le hbR hu
  have hnum : ‖(((a : ℕ) : ℂ) ^ w - ((b : ℕ) : ℂ) ^ w)‖ ≤ 2 * (2 * x) ^ u := by
    have h := norm_sub_le (((a : ℕ) : ℂ) ^ w) (((b : ℕ) : ℂ) ^ w)
    rw [hnormA, hnormB] at h
    linarith
  have hden : |τ| ≤ ‖w‖ := by
    have h := Complex.abs_im_le_norm w
    have him : w.im = τ := by simp [hw]
    rw [him] at h
    exact h
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [div_le_div_iff₀ hwpos hτ]
  calc ‖(((a : ℕ) : ℂ) ^ w - ((b : ℕ) : ℂ) ^ w)‖ * |τ|
      ≤ (2 * (2 * x) ^ u) * |τ| := mul_le_mul_of_nonneg_right hnum hτ.le
    _ ≤ (2 * (2 * x) ^ u) * ‖w‖ := mul_le_mul_of_nonneg_left hden (by positivity)

private lemma contour_shift_diff_floor_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {k : ℕ} (hk : k ≤ 1) {x t c T : ℝ} (hx : 1 ≤ x) (hc : 0 < c) (hT : 0 < T) :
    let G : ℂ → ℂ := fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
    let K : ℂ → ℂ := dslope (fun z : ℂ => ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ z - ((⌊x⌋₊ : ℕ) : ℂ) ^ z) 0
    let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + ((t : ℂ) * Complex.I)
    ‖((1 / (2 * π) : ℂ) * ∫ v in (-T)..T,
        G (s0 + ((c : ℂ) + (v : ℂ) * Complex.I)) * K ((c : ℂ) + (v : ℂ) * Complex.I))
      - ((1 / (2 * π) : ℂ) * ∫ v in (-T)..T,
        G (s0 + ((v : ℂ) * Complex.I)) * K ((v : ℂ) * Complex.I))‖
      ≤ (1 / (2 * π)) * (∫ u in (0 : ℝ)..c,
          (‖G (s0 + ((u : ℂ) + (T : ℂ) * Complex.I)) *
              K ((u : ℂ) + (T : ℂ) * Complex.I)‖
           + ‖G (s0 + ((u : ℂ) - (T : ℂ) * Complex.I)) *
              K ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := by
  intro G K s0
  have hL : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hGdiff : Differentiable ℂ G := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [G, pow_zero, one_mul, iteratedDeriv_zero]
      exact hL
    · simp only [G, pow_one, iteratedDeriv_one]
      exact hL.deriv.const_mul (-1)
  have hKdiff : Differentiable ℂ K := floor_K_diff_k7q2 x hx
  let F : ℂ → ℂ := fun w => G (s0 + w) * K w
  have hFdiff : Differentiable ℂ F := by
    dsimp [F]
    have hGcomp : Differentiable ℂ (fun w : ℂ => G (s0 + w)) :=
      hGdiff.comp (by fun_prop)
    exact hGcomp.mul hKdiff
  have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((0 : ℂ) - (T : ℂ) * Complex.I) ((c : ℂ) + (T : ℂ) * Complex.I)
    hFdiff.differentiableOn
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_im, Complex.mul_im,
    Complex.add_im, Complex.zero_re, Complex.zero_im] at hC
  simp only [mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_sub, zero_add,
    Complex.ofReal_zero, neg_zero] at hC
  set Hlo : ℂ := ∫ x : ℝ in (0 : ℝ)..c, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) with hHlo
  set Hhi : ℂ := ∫ x : ℝ in (0 : ℝ)..c, F ((x : ℂ) + (T : ℂ) * Complex.I) with hHhi
  set VcI : ℂ := ∫ y : ℝ in (-T)..T, F ((c : ℂ) + (y : ℂ) * Complex.I) with hVcI
  set V0I : ℂ := ∫ y : ℝ in (-T)..T, F ((y : ℂ) * Complex.I) with hV0I
  have hC' : Hlo - Hhi + Complex.I * (VcI - V0I) = 0 := by
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  have hrel : VcI - V0I = Complex.I * (Hlo - Hhi) := by
    have h2 : Complex.I * (VcI - V0I) = -(Hlo - Hhi) := by linear_combination hC'
    calc VcI - V0I
        = -(Complex.I) * (Complex.I * (VcI - V0I)) := by
            rw [← mul_assoc, neg_mul, Complex.I_mul_I]; ring
      _ = -(Complex.I) * (-(Hlo - Hhi)) := by rw [h2]
      _ = Complex.I * (Hlo - Hhi) := by ring
  have hHlo_eq : Hlo = ∫ x : ℝ in (0 : ℝ)..c, F ((x : ℂ) - (T : ℂ) * Complex.I) := by
    rw [hHlo]
    apply intervalIntegral.integral_congr
    intro x _
    have harg : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I = (x : ℂ) - (T : ℂ) * Complex.I := by
      push_cast
      ring
    exact congrArg F harg
  have hval_c : (∫ v : ℝ in (-T)..T,
      G (s0 + ((c : ℂ) + (v : ℂ) * Complex.I)) * K ((c : ℂ) + (v : ℂ) * Complex.I)) = VcI := rfl
  have hval_0 : (∫ v : ℝ in (-T)..T,
      G (s0 + ((v : ℂ) * Complex.I)) * K ((v : ℂ) * Complex.I)) = V0I := rfl
  have hrhs : (∫ u : ℝ in (0 : ℝ)..c,
        (‖G (s0 + ((u : ℂ) + (T : ℂ) * Complex.I)) *
            K ((u : ℂ) + (T : ℂ) * Complex.I)‖
         + ‖G (s0 + ((u : ℂ) - (T : ℂ) * Complex.I)) *
            K ((u : ℂ) - (T : ℂ) * Complex.I)‖))
      = (∫ u : ℝ in (0 : ℝ)..c,
        (‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖
         + ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := rfl
  have hFcont : Continuous F := hFdiff.continuous
  have hcontTop : Continuous (fun u : ℝ => ‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖) :=
    (hFcont.comp (Complex.continuous_ofReal.add continuous_const)).norm
  have hcontBot : Continuous (fun u : ℝ => ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖) :=
    (hFcont.comp (Complex.continuous_ofReal.sub continuous_const)).norm
  have hHhi_norm : ‖Hhi‖ ≤ ∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖ := by
    rw [hHhi]
    exact intervalIntegral.norm_integral_le_integral_norm (le_of_lt hc)
  have hHlo_norm : ‖Hlo‖ ≤ ∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖ := by
    rw [hHlo_eq]
    exact intervalIntegral.norm_integral_le_integral_norm (le_of_lt hc)
  have hnorm_rel : ‖VcI - V0I‖ ≤ ‖Hlo‖ + ‖Hhi‖ := by
    rw [hrel, norm_mul, Complex.norm_I, one_mul]
    exact norm_sub_le Hlo Hhi
  have hcoefnorm : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hRHSint : (∫ u : ℝ in (0 : ℝ)..c,
        (‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖
         + ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖))
      = (∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖)
        + (∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖) := by
    rw [intervalIntegral.integral_add (hcontTop.intervalIntegrable 0 c)
      (hcontBot.intervalIntegrable 0 c)]
  have hv_c : VcI = (∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I)) := rfl
  have hv_0 : V0I = (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I)) := rfl
  have hrelF : (∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
        - (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I))
      = Complex.I * (Hlo - Hhi) := by
    simpa only [hv_c, hv_0] using hrel
  have hgoalF : ‖(1 / (2 * π) : ℂ) * (∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
        - (1 / (2 * π) : ℂ) * (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I))‖
      ≤ (1 / (2 * π)) * (∫ u : ℝ in (0 : ℝ)..c,
          (‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖
           + ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := by
    calc ‖(1 / (2 * π) : ℂ) * (∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
          - (1 / (2 * π) : ℂ) * (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I))‖
        = ‖(1 / (2 * π) : ℂ) * ((∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
            - (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I)))‖ := by
            congr 1
            ring
      _ = ‖(1 / (2 * π) : ℂ)‖ * ‖(∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
            - (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I))‖ := norm_mul _ _
      _ ≤ (1 / (2 * π)) * (‖Hlo‖ + ‖Hhi‖) := by
          rw [hcoefnorm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hrelF, norm_mul, Complex.norm_I, one_mul]
          exact norm_sub_le Hlo Hhi
      _ ≤ (1 / (2 * π)) * ((∫ u : ℝ in (0 : ℝ)..c,
            ‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖)
          + (∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hHhi_norm, hHlo_norm]
      _ = (1 / (2 * π)) * (∫ u : ℝ in (0 : ℝ)..c,
          (‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖
           + ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := by rw [hRHSint]
  simpa only [F, ← hv_c, ← hv_0] using hgoalF


private lemma Gk_diff_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {k : ℕ} (hk : k ≤ 1) :
    Differentiable ℂ (fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z) := by
  have hL : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [pow_zero, one_mul, iteratedDeriv_zero]
    exact hL
  · simp only [pow_one, iteratedDeriv_one]
    exact hL.deriv.const_mul (-1)


private lemma term_factor_k7q2 {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) (w s0 : ℂ) :
    ((n : ℂ) ^ (-s0)) * ((((x / (n : ℝ) : ℝ) : ℂ)) ^ w)
      = ((x : ℝ) : ℂ) ^ w * ((n : ℂ) ^ (-(s0 + w))) := by
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcast : (((x / (n : ℝ) : ℝ) : ℂ)) = ((x : ℝ) : ℂ) / ((n : ℝ) : ℂ) := by
    push_cast
    ring
  have hdivc : ((((x / (n : ℝ) : ℝ) : ℂ)) ^ w) = ((x : ℝ) : ℂ) ^ w / (((n : ℝ) : ℂ) ^ w) := by
    rw [hcast]
    exact Complex.div_cpow_ofReal_nonneg hx.le hnposR.le w
  rw [hdivc]
  have hnC' : ((n : ℝ) : ℂ) = (n : ℂ) := by push_cast; rfl
  rw [hnC'] at *
  calc ((n : ℂ) ^ (-s0)) * (((x : ℝ) : ℂ) ^ w / (n : ℂ) ^ w)
      = ((x : ℝ) : ℂ) ^ w * (((n : ℂ) ^ (-s0)) * ((n : ℂ) ^ w)⁻¹) := by ring
    _ = ((x : ℝ) : ℂ) ^ w * (((n : ℂ) ^ (-s0)) * ((n : ℂ) ^ (-w))) := by
        rw [← Complex.cpow_neg (n : ℂ) w]
    _ = ((x : ℝ) : ℂ) ^ w * ((n : ℂ) ^ ((-s0) + (-w))) := by
        rw [← Complex.cpow_add (-s0) (-w) hnC]
    _ = ((x : ℝ) : ℂ) ^ w * ((n : ℂ) ^ (-(s0 + w))) := by congr 2; ring


private lemma G_eq_series_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {m : ℕ}
    (hm10 : m ≤ 10) {k : ℕ} (hk : k = if m = 1 then 1 else 0) {z : ℂ} (hz : 1 < z.re) :
    (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
      = ∑' n : ℕ, (aj m n * χ n) * (n : ℂ) ^ (-z) := by
  by_cases hm1 : m = 1
  · have hk1 : k = 1 := by rw [hk, if_pos hm1]
    subst hk1
    have hser := LFunction_deriv_series_x9v4 χ hz
    rw [show (-1 : ℂ) ^ 1 * iteratedDeriv 1 (DirichletCharacter.LFunction χ) z
        = -(deriv (DirichletCharacter.LFunction χ) z) by
          simp [iteratedDeriv_one]]
    rw [hser]
    apply tsum_congr
    intro n
    rw [show aj m n = ((Real.log (n : ℝ) : ℝ) : ℂ) by simp [aj, hm1]]
  · have hk0 : k = 0 := by rw [hk, if_neg hm1]
    subst hk0
    have hser := LFunction_series_x9v4 χ hz
    rw [show (-1 : ℂ) ^ 0 * iteratedDeriv 0 (DirichletCharacter.LFunction χ) z
        = DirichletCharacter.LFunction χ z by simp]
    rw [hser]
    apply tsum_congr
    intro n
    rw [show aj m n = (1 : ℂ) by simp [aj, if_neg hm1, if_pos hm10]]
    ring


private lemma y_rpow_c'_le_k7q2 {N : ℕ} {y : ℝ} (hN : 9 ≤ N) (hy1 : 1 / 2 ≤ y)
    (hyN : y ≤ (2 : ℝ) ^ 20 * (N : ℝ)) :
    y ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N))
      ≤ Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hNR : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := h2
      _ ≤ 2.7182818286 * 2.7182818286 :=
          mul_le_mul h1.le h1.le h1pos (by norm_num)
      _ ≤ 9 := by norm_num
  have hL2 : 2 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact le_trans hexp2 hNR
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hypos : 0 < y := by linarith
  have hpow_add : y ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N))
      = y ^ (1 / 2 : ℝ) * y ^ (1 / (2 * Real.log N)) := by
    rw [Real.rpow_add hypos]
  rw [hpow_add]
  have hylog : Real.log y ≤ 20 * Real.log 2 + Real.log (N : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 20 * (N : ℝ) := by positivity
    have h := Real.log_le_log hypos hyN
    rw [Real.log_mul (by positivity) (ne_of_gt hNpos), Real.log_pow] at h
    push_cast at h
    linarith
  have hexp_le : y ^ (1 / (2 * Real.log N)) ≤ Real.exp (1 / 2) * (2 : ℝ) ^ 10 := by
    rw [Real.rpow_def_of_pos hypos]
    have hdiv : Real.log y * (1 / (2 * Real.log (N : ℝ))) ≤ 10 * Real.log 2 + 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hylog (by positivity : 0 ≤ 1 / (2 * Real.log (N : ℝ)))
      have hcalc : (20 * Real.log 2 + Real.log (N : ℝ)) * (1 / (2 * Real.log (N : ℝ)))
          = 10 * Real.log 2 / Real.log (N : ℝ) + 1 / 2 := by
        field_simp [ne_of_gt hLpos]
        ring
      rw [hcalc] at hmul
      have hdiv_le : 10 * Real.log 2 / Real.log (N : ℝ) ≤ 10 * Real.log 2 := by
        rw [div_le_iff₀ hLpos]
        have h2 : 0 ≤ 10 * Real.log 2 :=
          mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
        nlinarith
      linarith
    calc Real.exp (Real.log y * (1 / (2 * Real.log (N : ℝ))))
        ≤ Real.exp (10 * Real.log 2 + 1 / 2) := Real.exp_le_exp.mpr hdiv
      _ = Real.exp (10 * Real.log 2) * Real.exp (1 / 2) := by rw [Real.exp_add]
      _ = (2 : ℝ) ^ 10 * Real.exp (1 / 2) := by
          congr 1
          have hlog : Real.log ((2 : ℝ) ^ 10) = 10 * Real.log 2 := by
            rw [Real.log_pow]; norm_num
          rw [← hlog, Real.exp_log (by positivity)]
      _ = Real.exp (1 / 2) * (2 : ℝ) ^ 10 := by ring
  have hyhalf : y ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ 10 * (N : ℝ) ^ (1 / 2 : ℝ) :=
    y_sqrt_le_x9v4 hy1 hyN
  calc y ^ (1 / 2 : ℝ) * y ^ (1 / (2 * Real.log N))
      ≤ ((2 : ℝ) ^ 10 * (N : ℝ) ^ (1 / 2 : ℝ)) * (Real.exp (1 / 2) * (2 : ℝ) ^ 10) :=
        mul_le_mul hyhalf hexp_le (Real.rpow_nonneg hypos.le _) (by positivity)
    _ = Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (2 : ℝ) ^ 20 = (2 : ℝ) ^ 10 * (2 : ℝ) ^ 10 by norm_num]
        ring


private lemma error_sum_bound_c'_k7q2 :
    ∃ Nerr : ℝ, 9 ≤ Nerr ∧ ∀ (N : ℕ) (k : ℕ), Nerr ≤ N → k ≤ 1 →
      ∀ y : ℝ, 1 / 2 ≤ y → y ≤ (2 : ℝ) ^ 20 * (N : ℝ) →
      (Summable fun n : ℕ => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (if y / (n : ℝ) = 1 then 1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
         else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
           min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))) ∧
      (∑' n : ℕ, (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (if y / (n : ℝ) = 1 then 1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
         else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
           min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))) ≤ 32 := by
  let Cfar : ℝ := 4 * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * 13000
  obtain ⟨X, hX1, hX⟩ := log_pow_small_x9v4 2 (1 / 2 : ℝ) (4 * Cfar) (by norm_num)
  refine ⟨max (max X 9) 9, le_max_right _ _, fun N k hN hk y hy1 hyN => ?_⟩
  have hN9R : (9 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hXle : X ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN9 : 9 ≤ N := by exact_mod_cast hN9R
  have hNpos : (0 : ℝ) < N := by linarith
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := h2
      _ ≤ 2.7182818286 * 2.7182818286 :=
          mul_le_mul h1.le h1.le h1pos (by norm_num)
      _ ≤ 9 := by norm_num
  have hL2 : 2 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact le_trans hexp2 hN9R
  have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hypos : 0 < y := by linarith
  set L : ℝ := Real.log (N : ℝ) with hL
  let cN : ℝ := (1 / 2 : ℝ) + 1 / (2 * Real.log N)
  have hcN_le : cN ≤ 1 := by
    dsimp [cN]
    have h2Lpos : 0 < 2 * Real.log (N : ℝ) := by linarith
    have hle : 1 / (2 * Real.log (N : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2Lpos]
      norm_num
      linarith
    linarith
  have hcN_nonneg : 0 ≤ cN := by
    dsimp [cN]; positivity
  let Berr : ℕ → ℝ := fun n =>
    if y / (n : ℝ) = 1 then 1 / 2 + cN / (N : ℝ)
    else 2 * (y / (n : ℝ)) ^ cN * min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))
  let err : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Berr n
  change (Summable err) ∧ (∑' n : ℕ, err n) ≤ 32
  have hzero_half : ((0 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
    simpa using (Real.zero_rpow (x := -(1 / 2 : ℝ)) (by norm_num))
  have herr_zero : err 0 = 0 := by
    have hlog0 : Real.log ((0 : ℕ) : ℝ) = 0 := by simp
    simp [err, hlog0, hzero_half]
  have hBerr_nonneg : ∀ n, 0 ≤ Berr n := by
    intro n
    by_cases h : y / (n : ℝ) = 1
    · simp only [Berr, if_pos h]
      have hnc : (0 : ℝ) ≤ cN / (N : ℝ) := div_nonneg hcN_nonneg hNpos.le
      linarith
    · simp only [Berr, if_neg h]
      refine mul_nonneg ?_ ?_
      · refine mul_nonneg (by norm_num) ?_
        exact Real.rpow_nonneg (div_nonneg hypos.le (Nat.cast_nonneg n)) _
      · exact le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg hNpos.le (abs_nonneg _)))
  have herr_near_le : ∀ n : ℕ, |(n : ℝ) - y| < 1 → err n ≤ 8 := by
    intro n hnear
    by_cases hn0 : n = 0
    · rw [hn0, herr_zero]
      norm_num
    · have hn1 : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hydivpos : 0 < y / (n : ℝ) := div_pos hypos hnpos
      have hydiv_le2 : y / (n : ℝ) ≤ 2 := by
        have hab := abs_lt.mp hnear
        have hylt : y < (n : ℝ) + 1 := by linarith [hab.1]
        rw [div_le_iff₀ hnpos]
        linarith
      have hpow_le : (y / (n : ℝ)) ^ cN ≤ 2 := by
        have h := Real.rpow_le_rpow hydivpos.le hydiv_le2 hcN_nonneg
        have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hcN_le
        calc (y / (n : ℝ)) ^ cN ≤ (2 : ℝ) ^ cN := h
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := h2
          _ = 2 := Real.rpow_one 2
      have hBle4 : Berr n ≤ 4 := by
        by_cases h : y / (n : ℝ) = 1
        · simp only [Berr, if_pos h]
          have hdiv : cN / (N : ℝ) ≤ 1 := by
            rw [div_le_one hNpos]
            have h9N : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN9
            linarith
          linarith
        · simp only [Berr, if_neg h]
          have hmin0 : 0 ≤ min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)) :=
            le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg hNpos.le (abs_nonneg _)))
          have hmin1 : min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)) ≤ 1 :=
            min_le_left _ _
          calc 2 * (y / (n : ℝ)) ^ cN * min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))
              ≤ 2 * 2 * 1 := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
                · exact hmin1
                · exact hmin0
                · norm_num
            _ = 4 := by norm_num
      have hcoeff := coeff_pow_le_two_x9v4 hn1 hk
      have hB0 := hBerr_nonneg n
      calc err n = ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ))) * Berr n := rfl
        _ ≤ 2 * 4 := mul_le_mul hcoeff hBle4 hB0 (by norm_num)
        _ = 8 := by norm_num
  let nearF : ℕ → ℝ := fun n => if |(n : ℝ) - y| < 1 then err n else 0
  let farF : ℕ → ℝ := fun n => if |(n : ℝ) - y| < 1 then 0 else err n
  have hsplit : ∀ n : ℕ, err n = nearF n + farF n := by
    intro n
    dsimp [nearF, farF]
    by_cases h : |(n : ℝ) - y| < 1
    · simp [h]
    · simp [h]
  have hy0 : 0 ≤ y := by linarith
  set V : ℕ := ⌊y⌋₊ with hV
  have hnear_supp : ∀ n ∉ ({V, V + 1} : Finset ℕ), nearF n = 0 := by
    intro n hn
    have hnot : ¬ |(n : ℝ) - y| < 1 := by
      intro hlt
      have hmem := near_eq_floor_or_succ_x9v4 hy0 hlt
      apply hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with h | h
      · left; exact h
      · right; exact h
    simp [nearF, hnot]
  have hnear_summ : Summable nearF :=
    summable_of_ne_finset_zero (s := ({V, V + 1} : Finset ℕ)) hnear_supp
  have hnear_bound : (∑' n : ℕ, nearF n) ≤ 16 := by
    rw [tsum_eq_sum hnear_supp]
    have hsum : ∑ n ∈ ({V, V + 1} : Finset ℕ), nearF n
        ≤ ∑ n ∈ ({V, V + 1} : Finset ℕ), (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hnear : |(n : ℝ) - y| < 1
      · dsimp [nearF]
        rw [if_pos hnear]
        exact herr_near_le n hnear
      · dsimp [nearF]
        rw [if_neg hnear]
        norm_num
    calc ∑ n ∈ ({V, V + 1} : Finset ℕ), nearF n
        ≤ ∑ n ∈ ({V, V + 1} : Finset ℕ), (8 : ℝ) := hsum
      _ = 16 := by
          have hcard : ({V, V + 1} : Finset ℕ).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp
          rw [Finset.sum_const, hcard]
          norm_num
  have hδ : 0 < 1 / (2 * Real.log N) := by positivity
  let hfun : ℕ → ℝ := fun n => if (1 : ℝ) ≤ |(n : ℝ) - y| then
      (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
        (((n : ℝ) + y) / |(n : ℝ) - y|) else 0
  obtain ⟨hhfun_summ_raw, hhfun_bound_raw⟩ := kernel_sum_le_x9v4 hy1 hδ hk
  have hhfun_summ : Summable hfun := by simpa [hfun] using hhfun_summ_raw
  have hhfun_bound : (∑' n : ℕ, hfun n)
      ≤ 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (16 * L ^ 2 + 8 * L + 4) := by
    have h := hhfun_bound_raw
    have hδeq : (4 : ℝ) / (1 / (2 * Real.log (N : ℝ))) ^ 2 + 4 / (1 / (2 * Real.log (N : ℝ))) + 4
        = 16 * L ^ 2 + 8 * L + 4 := by
      rw [← hL]
      field_simp [ne_of_gt hLpos]
      ring
    rw [hδeq] at h
    simpa [hfun, hL] using h
  have h2ypos : 0 < 2 * y := by linarith
  have hlog2y_le : Real.log (2 * y) ≤ L + 21 := by
    have hle : 2 * y ≤ (2 : ℝ) ^ 21 * (N : ℝ) := by
      have h1 : 2 * y ≤ 2 * ((2 : ℝ) ^ 20 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hyN (by norm_num)
      calc 2 * y ≤ 2 * ((2 : ℝ) ^ 20 * (N : ℝ)) := h1
        _ = (2 : ℝ) ^ 21 * (N : ℝ) := by ring
    have hlog := Real.log_le_log h2ypos hle
    rw [Real.log_mul (by positivity) (ne_of_gt hNpos), Real.log_pow] at hlog
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h21 : (21 : ℝ) * Real.log 2 ≤ 21 := by nlinarith
    have hNlog : Real.log (N : ℝ) = L := by rw [hL]
    push_cast at hlog
    linarith
  have hBk_le : 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (16 * L ^ 2 + 8 * L + 4)
      ≤ 13000 * (L + 1) ^ 2 := by
    have h1 : 1 + Real.log (2 * y) ≤ 23 * (L + 1) := by linarith
    have h10 : 0 ≤ 1 + Real.log (2 * y) := by
      have hpos : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
      linarith
    have h1sq : (1 + Real.log (2 * y)) ^ 2 ≤ (23 * (L + 1)) ^ 2 :=
      pow_le_pow_left₀ h10 h1 2
    have h1L : 0 ≤ L + 1 := by linarith
    have hS : 16 * L ^ 2 + 8 * L + 4 ≤ 25 * (L + 1) ^ 2 := by nlinarith [hL1]
    nlinarith [h1sq, hS, h1L]
  let Kfar : ℝ := 4 * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (-(1 / 2 : ℝ))
  have hKfar_nonneg : 0 ≤ Kfar := by
    dsimp [Kfar]; positivity
  have hfar_nonneg : ∀ n : ℕ, 0 ≤ farF n := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      dsimp [farF]
      by_cases h : |((0 : ℕ) : ℝ) - y| < 1
      · rw [if_pos h]
      · rw [if_neg h, herr_zero]
    · have hn1 : 1 ≤ n := by omega
      dsimp [farF]
      by_cases h : |(n : ℝ) - y| < 1
      · simp [h]
      · simp only [if_neg h]
        dsimp [err]
        exact mul_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (hBerr_nonneg n)
  have hcT : 1 / 2 + cN / (N : ℝ) ≤ 4 := by
    have hdiv : cN / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      have h9N : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN9
      linarith
    linarith
  have hfar_le : ∀ n : ℕ, farF n ≤ Kfar * hfun n := by
    intro n
    by_cases hnear : |(n : ℝ) - y| < 1
    · have hnotfar : ¬ (1 : ℝ) ≤ |(n : ℝ) - y| := by linarith
      dsimp [farF, hfun]
      rw [if_pos hnear, if_neg hnotfar]
      simp
    · have hfar : (1 : ℝ) ≤ |(n : ℝ) - y| := not_lt.mp hnear
      by_cases hn0 : n = 0
      · subst hn0
        have hf0 : farF 0 = 0 := by
          dsimp [farF]
          rw [if_neg hnear]
          exact herr_zero
        have hh0 : hfun 0 = 0 := by
          dsimp [hfun]
          rw [if_pos hfar]
          have hlog0 : Real.log ((0 : ℕ) : ℝ) = 0 := by simp
          have hpow0 : ((0 : ℕ) : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) = 0 := by
            have hne : -(1 + 1 / (2 * Real.log (N : ℝ))) ≠ 0 := by
              have : 0 < 1 + 1 / (2 * Real.log (N : ℝ)) := by positivity
              linarith
            simpa using (Real.zero_rpow (x := -(1 + 1 / (2 * Real.log N))) hne)
          rw [hpow0]
          rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
          · rw [hk0, hlog0]; simp
          · rw [hk1, hlog0]; simp
        rw [hf0, hh0, mul_zero]
      · have hn1 : 1 ≤ n := by omega
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hBle := Bterm_le_smooth_x9v4 (y := y) (T := (N : ℝ)) (c := cN) hypos hNpos hcT hn1
        have hBle' : Berr n ≤ 4 * (y / (n : ℝ)) ^ cN *
            (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)) := by
          simpa [Berr] using hBle
        have hcoeff0 : 0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k)
            (Real.rpow_nonneg hnpos.le _)
        have hstep1 : err n ≤ ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (4 * (y / (n : ℝ)) ^ cN *
              (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|))) := by
          dsimp [err]
          exact mul_le_mul_of_nonneg_left hBle' hcoeff0
        have hcoeff_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (y / (n : ℝ)) ^ cN
            = y ^ cN * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) := by
          have h := half_mul_div_rpow_x9v4 (y := y) (n := (n : ℝ)) (c := cN) hypos hnpos
          have hc_eq : (1 / 2 : ℝ) + cN = 1 + 1 / (2 * Real.log N) := by dsimp [cN]; ring
          have hpow_eq : (n : ℝ) ^ (-(1 / 2 + cN)) = (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) := by
            rw [hc_eq]
          rw [hpow_eq] at h
          exact h
        have hratio : ((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)
            ≤ (1 / (N : ℝ)) * (((n : ℝ) + y) / |(n : ℝ) - y|) := by
          have hdpos : (0 : ℝ) < |(n : ℝ) - y| := lt_of_lt_of_le zero_lt_one hfar
          have hnum0 : 0 ≤ (n : ℝ) + y := by
            have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          have hpos2 : 0 < (N : ℝ) * |(n : ℝ) - y| := mul_pos hNpos hdpos
          calc ((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)
              ≤ ((n : ℝ) + y) / ((N : ℝ) * |(n : ℝ) - y|) := by
                apply div_le_div_of_nonneg_left hnum0 hpos2
                linarith
            _ = (1 / (N : ℝ)) * (((n : ℝ) + y) / |(n : ℝ) - y|) := by
                field_simp [ne_of_gt hNpos]
        have hstep2 : ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (4 * (y / (n : ℝ)) ^ cN *
              (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)))
            = 4 * (Real.log (n : ℝ)) ^ k *
                (((n : ℝ) ^ (-(1 / 2 : ℝ)) * (y / (n : ℝ)) ^ cN)) *
                (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)) := by ring
        have hstep3 : ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (4 * (y / (n : ℝ)) ^ cN *
              (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)))
            ≤ (4 * y ^ cN / (N : ℝ)) *
              ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
                (((n : ℝ) + y) / |(n : ℝ) - y|)) := by
          rw [hstep2, hcoeff_eq]
          have hmid : 4 * (Real.log (n : ℝ)) ^ k *
                (y ^ cN * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N)))) *
                (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|))
              = (4 * (Real.log (n : ℝ)) ^ k * y ^ cN *
                (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N)))) *
                (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)) := by ring
          rw [hmid]
          have hfac0 : 0 ≤ 4 * (Real.log (n : ℝ)) ^ k * y ^ cN *
              (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) := by
            have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
            have hpow0 : 0 ≤ (Real.log (n : ℝ)) ^ k := pow_nonneg hlog0 k
            have hyc : 0 ≤ y ^ cN := Real.rpow_nonneg hypos.le _
            have hnpow0 : 0 ≤ (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) :=
              Real.rpow_nonneg hnpos.le _
            positivity
          have hmul := mul_le_mul_of_nonneg_left hratio hfac0
          calc (4 * (Real.log (n : ℝ)) ^ k * y ^ cN *
                (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N)))) *
                (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|))
              ≤ (4 * (Real.log (n : ℝ)) ^ k * y ^ cN *
                (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N)))) *
                ((1 / (N : ℝ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)) := hmul
            _ = (4 * y ^ cN / (N : ℝ)) *
                ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
                  (((n : ℝ) + y) / |(n : ℝ) - y|)) := by
                field_simp [ne_of_gt hNpos]
        have hyc_le : y ^ cN ≤ Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          simpa [cN] using y_rpow_c'_le_k7q2 (N := N) hN9 hy1 hyN
        have hKstep : 4 * y ^ cN / (N : ℝ) ≤ Kfar := by
          have h4 : 0 ≤ (4 : ℝ) / (N : ℝ) := by positivity
          calc 4 * y ^ cN / (N : ℝ) = (4 / (N : ℝ)) * y ^ cN := by ring
            _ ≤ (4 / (N : ℝ)) * (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hyc_le h4
            _ = Kfar := by
                dsimp [Kfar]
                have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                  have hNinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (N : ℝ)).symm
                  rw [div_eq_mul_inv, hNinv, ← Real.rpow_add hNpos]
                  congr 1; ring
                calc (4 / (N : ℝ)) * (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ))
                    = 4 * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by ring
                  _ = 4 * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hNhalf]
        have hfarF_eq : farF n = err n := by
          dsimp [farF]; rw [if_neg hnear]
        rw [hfarF_eq]
        calc err n ≤ (4 * y ^ cN / (N : ℝ)) *
              ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
                (((n : ℝ) + y) / |(n : ℝ) - y|)) := hstep1.trans hstep3
          _ ≤ Kfar * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
                (((n : ℝ) + y) / |(n : ℝ) - y|)) := by
              apply mul_le_mul_of_nonneg_right hKstep
              have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
              exact mul_nonneg (mul_nonneg (pow_nonneg hlog0 k)
                (Real.rpow_nonneg hnpos.le _)) (by positivity)
          _ = Kfar * hfun n := by
              dsimp [hfun]; rw [if_pos hfar]
  have hfar_summ : Summable farF :=
    Summable.of_nonneg_of_le hfar_nonneg hfar_le (hhfun_summ.mul_left Kfar)
  have hfar_bound : (∑' n : ℕ, farF n) ≤ Kfar * ((∑' n : ℕ, hfun n)) := by
    have hle := hfar_summ.tsum_le_tsum hfar_le (hhfun_summ.mul_left Kfar)
    have hts : (∑' n : ℕ, Kfar * hfun n) = Kfar * (∑' n : ℕ, hfun n) := tsum_mul_left
    rwa [hts] at hle
  have hCfar_pos : 0 < Cfar := by
    dsimp [Cfar]; positivity
  have hfar_le_one : Kfar * (∑' n : ℕ, hfun n) ≤ 1 := by
    calc Kfar * (∑' n : ℕ, hfun n)
        ≤ Kfar * (24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (16 * L ^ 2 + 8 * L + 4)) :=
          mul_le_mul_of_nonneg_left hhfun_bound hKfar_nonneg
      _ ≤ Kfar * (13000 * (L + 1) ^ 2) := mul_le_mul_of_nonneg_left hBk_le hKfar_nonneg
      _ = Cfar * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (L + 1) ^ 2 := by
          dsimp [Kfar, Cfar]; ring
      _ ≤ 4 * Cfar * L ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hsq : (L + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith [hLpos]
          have hposn : 0 ≤ Cfar * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_nonneg hCfar_pos.le (Real.rpow_nonneg hNpos.le _)
          have := mul_le_mul_of_nonneg_left hsq hposn
          nlinarith
      _ ≤ 1 := by
          have h := hX N hXle
          have hLlog : Real.log (N : ℝ) = L := by rw [hL]
          rw [hLlog] at h
          convert h using 1 <;> ring
  have hsumm_err : Summable err := by
    have hs := hnear_summ.add hfar_summ
    exact hs.congr (fun n => (hsplit n).symm)
  have htsum_eq : (∑' n : ℕ, err n) = (∑' n : ℕ, nearF n) + (∑' n : ℕ, farF n) := by
    rw [← hnear_summ.tsum_add hfar_summ]
    exact tsum_congr (fun n => hsplit n)
  refine ⟨hsumm_err, ?_⟩
  rw [htsum_eq]
  linarith [hnear_bound, hfar_bound, hfar_le_one]


private lemma hyp2_sizes_k7q2 (c1 c2 c3 : ℝ) :
    ∃ N1 : ℝ, 9 ≤ N1 ∧ ∀ (N : ℕ) (A lam : ℝ) (q : ℕ),
      N1 ≤ (N : ℝ) → Hyp2 c1 c2 c3 N A lam q →
      2 ≤ Real.log (N : ℝ) ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ |c1| ∧
      2 * (q : ℝ) ≤ (N : ℝ) ∧
      T0cut N A lam ≤ (N : ℝ) / 6 := by
  obtain ⟨X1, hX1exp, hX1⟩ :=
    exists_log_rpow_le_mul_rpow_x9v4 |c3| (3 / 5 : ℝ) (1 / (48 * Real.pi))
      (by norm_num) (by positivity)
  obtain ⟨X2, hX2exp, hX2⟩ :=
    exists_log_rpow_le_mul_rpow_x9v4 (c1 - 2 * c3) (1 / 5 : ℝ) (1 / (48 * Real.pi))
      (by norm_num) (by positivity)
  obtain ⟨X3, hX3exp, hX3⟩ :=
    exists_log_rpow_le_mul_rpow_x9v4 |c1| (2 / 3 : ℝ) (1 / 2 : ℝ)
      (by norm_num) (by norm_num)
  refine ⟨max (max (max X1 X2) X3) 9, le_max_right _ _, fun N A lam q hN hH => ?_⟩
  have hN9R : (9 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hX1le : X1 ≤ (N : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hX2le : X2 ≤ (N : ℝ) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hX3le : X3 ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN9 : 9 ≤ N := by exact_mod_cast hN9R
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := h2
      _ ≤ 2.7182818286 * 2.7182818286 :=
          mul_le_mul h1.le h1.le h1pos (by norm_num)
      _ ≤ 9 := by norm_num
  have hL2 : 2 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact le_trans hexp2 hN9R
  have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hAlow : (N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3 ≤ A := hH.1
  have hAup : A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hH.2.1
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hH.2.2.1
  have hqup : (q : ℝ) ≤ A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := hH.2.2.2.2.1
  have hlam : |lam| ≤ 1 / ((q : ℝ) * (A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1))) :=
    hH.2.2.2.2.2
  have hprodpos : 0 < (N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3 :=
    mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hLpos _)
  have hApos : 0 < A := lt_of_lt_of_le hprodpos hAlow
  have hAsq_low : A ^ 2 ≥ (N : ℝ) ^ (6 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3) := by
    have hsq := pow_le_pow_left₀ hprodpos.le hAlow 2
    have hsq_eq : ((N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3) ^ 2
        = (N : ℝ) ^ (6 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3) := by
      rw [mul_pow]
      have h1 : ((N : ℝ) ^ (3 / 5 : ℝ)) ^ 2 = (N : ℝ) ^ (6 / 5 : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
        norm_num
      have h2 : ((Real.log (N : ℝ)) ^ c3) ^ 2 = (Real.log (N : ℝ)) ^ (2 * c3) := by
        rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ c3) 2, ← Real.rpow_mul hLpos.le]
        congr 1; ring
      rw [h1, h2]
    rwa [hsq_eq] at hsq
  have hN_65_div : (N : ℝ) ^ (6 / 5 : ℝ) / (N : ℝ) = (N : ℝ) ^ (1 / 5 : ℝ) := by
    rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add hNpos]
    norm_num
  have hL_mul : (Real.log (N : ℝ)) ^ (2 * c3) * (Real.log (N : ℝ)) ^ (-c1)
      = (Real.log (N : ℝ)) ^ (2 * c3 - c1) := by
    rw [← Real.rpow_add hLpos]
    congr 1
  have htau_low : (N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1)
      ≤ A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := by
    calc (N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1)
        = ((N : ℝ) ^ (6 / 5 : ℝ) / (N : ℝ)) *
            ((Real.log (N : ℝ)) ^ (2 * c3) * (Real.log (N : ℝ)) ^ (-c1)) := by
            rw [hN_65_div, hL_mul]
      _ = (N : ℝ) ^ (6 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3) / (N : ℝ) *
            (Real.log (N : ℝ)) ^ (-c1) := by ring
      _ ≤ A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLpos.le _)
            exact div_le_div_of_nonneg_right hAsq_low hNpos.le
  have hA2div : A ^ 2 / (N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hA2_le : A ^ 2 ≤ (N : ℝ) ^ (4 / 3 : ℝ) := by
      calc A ^ 2 ≤ ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ hApos.le hAup 2
        _ = (N : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
            norm_num
    have hN_43_div : (N : ℝ) ^ (4 / 3 : ℝ) / (N : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
        ← Real.rpow_add hNpos]
      norm_num
    calc A ^ 2 / (N : ℝ) ≤ (N : ℝ) ^ (4 / 3 : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hA2_le hNpos.le
      _ = (N : ℝ) ^ (1 / 3 : ℝ) := hN_43_div
  have hq_le : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ |c1| := by
    have h1 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := by
      calc (q : ℝ) ≤ A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := hqup
        _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ (-c1) :=
            mul_le_mul_of_nonneg_right hA2div (Real.rpow_nonneg hLpos.le _)
    have h2 : (Real.log (N : ℝ)) ^ (-c1) ≤ (Real.log (N : ℝ)) ^ |c1| :=
      Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_abs c1)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hNpos.le _))
  have h2q : 2 * (q : ℝ) ≤ (N : ℝ) := by
    have hlog3 : (Real.log (N : ℝ)) ^ |c1| ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
      hX3 (N : ℝ) hX3le
    have hq_le2 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) :=
      hq_le.trans (mul_le_mul_of_nonneg_left hlog3 (Real.rpow_nonneg hNpos.le _))
    have hN_comb : 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)))
        = (N : ℝ) := by
      have h := Real.rpow_add hNpos (1 / 3 : ℝ) (2 / 3 : ℝ)
      have h13 : (1 / 3 : ℝ) + 2 / 3 = 1 := by norm_num
      rw [h13, Real.rpow_one] at h
      calc 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)))
          = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by ring
        _ = (N : ℝ) := h.symm
    calc 2 * (q : ℝ) ≤ 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ))) := by
          linarith
      _ = (N : ℝ) := hN_comb
  have hNA_le : (N : ℝ) / A ≤ (N : ℝ) / (48 * Real.pi) := by
    have h1 : (N : ℝ) / A ≤ (N : ℝ) / ((N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3) :=
      div_le_div_of_nonneg_left hNpos.le hprodpos hAlow
    have h2 : (N : ℝ) / ((N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3)
        = (N : ℝ) ^ (2 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ c3)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv]
      have hinvN : ((N : ℝ) ^ (3 / 5 : ℝ))⁻¹ = (N : ℝ) ^ (-(3 / 5 : ℝ)) :=
        (Real.rpow_neg hNpos.le (3 / 5 : ℝ)).symm
      rw [hinvN]
      have hN_1_35 : (N : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) = (N : ℝ) ^ (2 / 5 : ℝ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ))
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + (-(3 / 5 : ℝ))) := by rw [← Real.rpow_add hNpos]
          _ = (N : ℝ) ^ (2 / 5 : ℝ) := by norm_num
      calc (N : ℝ) * ((N : ℝ) ^ (-(3 / 5 : ℝ)) * ((Real.log (N : ℝ)) ^ c3)⁻¹)
          = ((N : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ))) * ((Real.log (N : ℝ)) ^ c3)⁻¹ := by ring
        _ = (N : ℝ) ^ (2 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ c3)⁻¹ := by rw [hN_1_35]
    have h3 : ((Real.log (N : ℝ)) ^ c3)⁻¹ = (Real.log (N : ℝ)) ^ (-c3) := (Real.rpow_neg hLpos.le c3).symm
    have h4 : (Real.log (N : ℝ)) ^ (-c3) ≤ (Real.log (N : ℝ)) ^ |c3| :=
      Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_abs c3)
    have h5 : (Real.log (N : ℝ)) ^ |c3| ≤ (1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ) :=
      hX1 (N : ℝ) hX1le
    have h6 : (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (-c3)
        ≤ (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (h4.trans h5) (Real.rpow_nonneg hNpos.le _)
    have h6b : (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ |c3|
        ≤ (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hNpos.le _)
    have h7 : (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ))
        = (N : ℝ) / (48 * Real.pi) := by
      have hN25_35 : (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        norm_num
      calc (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ))
          = (1 / (48 * Real.pi)) * ((N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ)) := by ring
        _ = (N : ℝ) / (48 * Real.pi) := by rw [hN25_35]; ring
    calc (N : ℝ) / A ≤ (N : ℝ) / ((N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3) := h1
      _ = (N : ℝ) ^ (2 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ c3)⁻¹ := h2
      _ = (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (-c3) := by rw [h3]
      _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ |c3| :=
          mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hNpos.le _)
      _ ≤ (N : ℝ) / (48 * Real.pi) := by
          calc (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ |c3|
              ≤ (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ)) := h6b
            _ = (N : ℝ) / (48 * Real.pi) := h7
  have hlamN_le : |lam| * (N : ℝ) ≤ (N : ℝ) / (48 * Real.pi) := by
    set tau : ℝ := A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1)
    have htau_pos : 0 < tau := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hNpos _)
      (Real.rpow_pos_of_pos hLpos _)) htau_low
    have hlam_bound : |lam| ≤ 1 / ((q : ℝ) * tau) := hlam
    have hqtau_ge : tau ≤ (q : ℝ) * tau := by
      have hq1' : (1 : ℝ) ≤ (q : ℝ) := hq1
      nlinarith [htau_pos]
    have hpos_qtau : 0 < (q : ℝ) * tau := mul_pos (by linarith) htau_pos
    have h1 : |lam| ≤ 1 / tau := by
      have hle : 1 / ((q : ℝ) * tau) ≤ 1 / tau :=
        div_le_div_of_nonneg_left zero_le_one htau_pos hqtau_ge
      exact hlam_bound.trans hle
    have htau_low_N : (N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1) ≤ tau :=
      htau_low
    have h2 : 1 / tau ≤ 1 / ((N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1)) := by
      apply div_le_div_of_nonneg_left zero_le_one
      · exact mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hLpos _)
      · exact htau_low_N
    have h3 : |lam| * (N : ℝ) ≤ (1 / ((N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1))) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (h1.trans h2) hNpos.le
    have h4 : (1 / ((N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1))) * (N : ℝ)
        = (N : ℝ) ^ (4 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := by
      rw [div_eq_mul_inv, mul_inv]
      have hinvN : ((N : ℝ) ^ (1 / 5 : ℝ))⁻¹ = (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
        (Real.rpow_neg hNpos.le (1 / 5 : ℝ)).symm
      have hN_1_15 : (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) = (N : ℝ) ^ (4 / 5 : ℝ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + (-(1 / 5 : ℝ))) := by rw [← Real.rpow_add hNpos]
          _ = (N : ℝ) ^ (4 / 5 : ℝ) := by norm_num
      calc (1 * (((N : ℝ) ^ (1 / 5 : ℝ))⁻¹ * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹)) * (N : ℝ)
          = ((N : ℝ) * ((N : ℝ) ^ (1 / 5 : ℝ))⁻¹) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := by ring
        _ = ((N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := by rw [hinvN]
        _ = (N : ℝ) ^ (4 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := by rw [hN_1_15]
    have h5 : ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ = (Real.log (N : ℝ)) ^ (-(2 * c3 - c1)) :=
      (Real.rpow_neg hLpos.le (2 * c3 - c1)).symm
    have hexp_le : (-(2 * c3 - c1)) ≤ c1 - 2 * c3 := by ring_nf; rfl
    have hexp_eq : (-(2 * c3 - c1)) = c1 - 2 * c3 := by ring
    have h6 : (Real.log (N : ℝ)) ^ (-(2 * c3 - c1)) ≤ (Real.log (N : ℝ)) ^ (c1 - 2 * c3) := by
      rw [hexp_eq]
    have hlog2 : (Real.log (N : ℝ)) ^ (c1 - 2 * c3) ≤ (1 / (48 * Real.pi)) * (N : ℝ) ^ (1 / 5 : ℝ) :=
      hX2 (N : ℝ) hX2le
    have h7 : (N : ℝ) ^ (4 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹
        ≤ (N : ℝ) ^ (4 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (1 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by rw [h5]; exact h6.trans hlog2) (Real.rpow_nonneg hNpos.le _)
    have h8 : (N : ℝ) ^ (4 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (1 / 5 : ℝ))
        = (N : ℝ) / (48 * Real.pi) := by
      have hN45_15 : (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        norm_num
      calc (N : ℝ) ^ (4 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (1 / 5 : ℝ))
          = (1 / (48 * Real.pi)) * ((N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) := by ring
        _ = (N : ℝ) / (48 * Real.pi) := by rw [hN45_15]; ring
    calc |lam| * (N : ℝ)
        ≤ (1 / ((N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1))) * (N : ℝ) := h3
      _ = (N : ℝ) ^ (4 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := h4
      _ ≤ (N : ℝ) / (48 * Real.pi) := h7.trans (le_of_eq h8)
  have hT0 : T0cut N A lam ≤ (N : ℝ) / 6 := by
    unfold T0cut
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsum : |lam| * (N : ℝ) + (N : ℝ) / A ≤ (N : ℝ) / (48 * Real.pi) + (N : ℝ) / (48 * Real.pi) :=
      add_le_add hlamN_le hNA_le
    calc 4 * π * (|lam| * (N : ℝ) + (N : ℝ) / A)
        ≤ 4 * π * ((N : ℝ) / (48 * Real.pi) + (N : ℝ) / (48 * Real.pi)) := by
          apply mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (N : ℝ) / 6 := by field_simp [ne_of_gt hpi]; ring
  exact ⟨hL2, hq_le, h2q, hT0⟩


private lemma horizontal_bound_floor_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {k : ℕ} (hk : k ≤ 1) {N : ℕ} {x t c A : ℝ}
    (hN : 9 ≤ N) (hx : 1 ≤ x) (hxN : x ≤ (2 : ℝ) ^ 19 * (N : ℝ))
    (ht : |t| ≤ (N : ℝ) / 2)
    (hc : c = 1 / 2 + 1 / (2 * Real.log N))
    (hL2 : 2 ≤ Real.log (N : ℝ))
    (hq1 : (1 : ℝ) ≤ (q : ℝ))
    (hq2 : 2 * (q : ℝ) ≤ (N : ℝ))
    (hq_le : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A)
    (K7 : ℝ) (hK7 : 0 ≤ K7)
    (hK7bound : ∀ (σ τ T : ℝ), 1 / 2 ≤ σ → σ ≤ 1 + 1 / Real.log ((q : ℝ) * T) →
      2 ≤ |τ| → |τ| ≤ T →
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (((σ : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I)‖
        ≤ K7 * (((q : ℝ) * T) ^ ((1 - σ) / 2 + 1 / 40)) )
    (hdecay : (2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40) *
       (Real.log N) ^ (A * (1 / 4 + 1 / 40)) * (N : ℝ) ^ (-(2 / 15 : ℝ)) ≤ 1) :
    let G : ℂ → ℂ := fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
    let K : ℂ → ℂ := dslope (fun z : ℂ => ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ z - ((⌊x⌋₊ : ℕ) : ℂ) ^ z) 0
    let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + ((t : ℂ) * Complex.I)
    (1 / (2 * π)) * (∫ u in (0 : ℝ)..c,
      (‖G (s0 + ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)‖
       + ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖)) ≤ 1 := by
  intro G K s0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc_le1 : c ≤ 1 := by
    rw [hc]
    have h2Lpos : 0 < 2 * Real.log (N : ℝ) := by linarith
    have hle : 1 / (2 * Real.log (N : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2Lpos]; norm_num; linarith
    linarith
  have hGdiff : Differentiable ℂ G := by
    dsimp [G]; exact Gk_diff_k7q2 χ hχ hk
  have hKcont : Continuous K := by
    dsimp [K]; exact (floor_K_diff_k7q2 x hx).continuous
  let D : ℝ := 4 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c
  have hDnonneg : 0 ≤ D := by
    dsimp [D]
    have h1 : 0 ≤ 4 * K7 / (N : ℝ) := div_nonneg (by positivity) hNpos.le
    have h2 : 0 ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) :=
      Real.rpow_nonneg (by positivity) _
    have h3 : 0 ≤ (2 * x) ^ c := Real.rpow_nonneg (by positivity) _
    positivity
  have hsingle : ∀ (u σs : ℝ), 0 ≤ u → u ≤ c → |σs| = (N : ℝ) →
      2 ≤ |t + σs| → |t + σs| ≤ 2 * (N : ℝ) →
      ‖G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I)) *
          K ((u : ℂ) + (σs : ℂ) * Complex.I)‖
        ≤ 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c := by
    intro u σs hu0 huc hσs hτ2 hτT
    set σr : ℝ := 1 / 2 + u with hσr
    set τ : ℝ := t + σs with hτ
    have hz_eq : s0 + ((u : ℂ) + (σs : ℂ) * Complex.I)
        = ((σr : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
      dsimp [s0, σr, τ]; push_cast; ring
    have hG_eq : G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I))
        = (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((σr : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) := by
      dsimp [G]; rw [hz_eq]
    have hσ1 : (1 / 2 : ℝ) ≤ σr := by dsimp [σr]; linarith
    have hlog_le : Real.log ((q : ℝ) * (2 * (N : ℝ))) ≤ 2 * Real.log (N : ℝ) := by
      have hprodpos : (0 : ℝ) < (q : ℝ) * (2 * (N : ℝ)) := by positivity
      have hqN : (q : ℝ) * (2 * (N : ℝ)) ≤ (N : ℝ) ^ 2 := by
        have h2qN : 2 * (q : ℝ) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hq2 hNpos.le
        nlinarith [h2qN]
      have hlog := Real.log_le_log hprodpos hqN
      have hN2log : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
        rw [Real.log_pow]; norm_num
      linarith
    have hσ2 : σr ≤ 1 + 1 / Real.log ((q : ℝ) * (2 * (N : ℝ))) := by
      have hprod1 : (1 : ℝ) < (q : ℝ) * (2 * (N : ℝ)) := by
        have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
        nlinarith [hq1, hN1]
      have hlogpos : 0 < Real.log ((q : ℝ) * (2 * (N : ℝ))) := Real.log_pos hprod1
      have hrec : 1 / (2 * Real.log (N : ℝ)) ≤ 1 / Real.log ((q : ℝ) * (2 * (N : ℝ))) :=
        one_div_le_one_div_of_le hlogpos hlog_le
      have hσr_ub : σr ≤ 1 / 2 + c := by dsimp [σr]; linarith
      rw [hc] at hσr_ub
      linarith
    have hLb := hK7bound σr τ (2 * (N : ℝ)) hσ1 hσ2 hτ2 hτT
    have hbase_pos : 0 < 2 * (q : ℝ) * (N : ℝ) := by positivity
    have hbase_ge1 : (1 : ℝ) ≤ 2 * (q : ℝ) * (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith [hq1, hN1]
    have hbase_eq : (q : ℝ) * (2 * (N : ℝ)) = 2 * (q : ℝ) * (N : ℝ) := by ring
    have hexp_eq : (1 - σr) / 2 + 1 / 40 = ((1 / 4 : ℝ) + 1 / 40) + (-(u / 2)) := by
      dsimp [σr]; ring
    have hpow_add_eq : ((q : ℝ) * (2 * (N : ℝ))) ^ ((1 - σr) / 2 + 1 / 40)
        = (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
            (2 * (q : ℝ) * (N : ℝ)) ^ (-(u / 2)) := by
      rw [hbase_eq, hexp_eq, Real.rpow_add hbase_pos]
    have hneg_le : (2 * (q : ℝ) * (N : ℝ)) ^ (-(u / 2)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hbase_ge1
      linarith
    have hpow_bound : ((q : ℝ) * (2 * (N : ℝ))) ^ ((1 - σr) / 2 + 1 / 40)
        ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) := by
      rw [hpow_add_eq]
      have hpow_nonneg : 0 ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) :=
        Real.rpow_nonneg hbase_pos.le _
      have hmul := mul_le_mul_of_nonneg_left hneg_le hpow_nonneg
      simpa using hmul
    have hLk_le : ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((σr : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I)‖
        ≤ K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) := by
      refine hLb.trans ?_
      apply mul_le_mul_of_nonneg_left hpow_bound hK7
    have hGnorm : ‖G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I))‖
        = ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((σr : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I)‖ := by
      rw [hG_eq, norm_mul]
      have : ‖(-1 : ℂ) ^ k‖ = 1 := by simp
      rw [this, one_mul]
    have hKnorm : ‖K ((u : ℂ) + (σs : ℂ) * Complex.I)‖ ≤ 2 * (2 * x) ^ u / (N : ℝ) := by
      dsimp [K]
      have hτpos : 0 < |σs| := by rw [hσs]; exact hNpos
      have hb := floor_K_horiz_bound_k7q2 (τ := σs) hx hu0 hτpos
      rw [hσs] at hb
      exact hb
    have hux_le : (2 * x) ^ u ≤ (2 * x) ^ c := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 * x)
      exact huc
    have hPow_nonneg : 0 ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) :=
      Real.rpow_nonneg hbase_pos.le _
    have hstep1 : ‖G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I)) *
          K ((u : ℂ) + (σs : ℂ) * Complex.I)‖
        ≤ (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (2 * (2 * x) ^ u / (N : ℝ)) := by
      rw [norm_mul, hGnorm]
      exact mul_le_mul hLk_le hKnorm (norm_nonneg _) (mul_nonneg hK7 hPow_nonneg)
    have hstep2 : (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
          (2 * (2 * x) ^ u / (N : ℝ))
        ≤ (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (2 * (2 * x) ^ c / (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK7 hPow_nonneg)
      apply div_le_div_of_nonneg_right _ hNpos.le
      exact mul_le_mul_of_nonneg_left hux_le (by norm_num)
    calc ‖G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I)) *
          K ((u : ℂ) + (σs : ℂ) * Complex.I)‖
        ≤ (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (2 * (2 * x) ^ u / (N : ℝ)) := hstep1
      _ ≤ (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (2 * (2 * x) ^ c / (N : ℝ)) := hstep2
      _ = 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c := by ring
  let f : ℝ → ℝ := fun u =>
      ‖G (s0 + ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)‖
       + ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖
  change (1 / (2 * π)) * (∫ u in (0 : ℝ)..c, f u) ≤ 1
  have hfcont : Continuous f := by
    dsimp [f]
    have hcont1 : Continuous (fun u : ℝ =>
        ‖G (s0 + ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)‖) := by
      apply Continuous.norm
      apply Continuous.mul
      · exact hGdiff.continuous.comp (by fun_prop)
      · exact hKcont.comp (by fun_prop)
    have hcont2 : Continuous (fun u : ℝ =>
        ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖) := by
      apply Continuous.norm
      apply Continuous.mul
      · exact hGdiff.continuous.comp (by fun_prop)
      · exact hKcont.comp (by fun_prop)
    exact hcont1.add hcont2
  have hstrict : ∀ u ∈ Set.Icc (0 : ℝ) c, f u ≤ D := by
    intro u hu
    rcases hu with ⟨hu0, huc⟩
    have ht' := abs_le.mp ht
    have hNhalf : (2 : ℝ) ≤ (N : ℝ) / 2 := by
      have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      linarith
    have htop2 : 2 ≤ |t + (N : ℝ)| := by
      have hpos : 0 ≤ t + (N : ℝ) := by linarith [ht'.1]
      rw [abs_of_nonneg hpos]
      linarith [ht'.1]
    have htopT : |t + (N : ℝ)| ≤ 2 * (N : ℝ) := by
      have hpos : 0 ≤ t + (N : ℝ) := by linarith [ht'.1]
      rw [abs_of_nonneg hpos]
      linarith [ht'.2]
    have hbot2 : 2 ≤ |t + (-(N : ℝ))| := by
      have heq : t + (-(N : ℝ)) = t - (N : ℝ) := by ring
      rw [heq, abs_of_nonpos (by linarith [ht'.2])]
      linarith [ht'.2]
    have hbotT : |t + (-(N : ℝ))| ≤ 2 * (N : ℝ) := by
      have heq : t + (-(N : ℝ)) = t - (N : ℝ) := by ring
      rw [heq, abs_of_nonpos (by linarith [ht'.2])]
      linarith [ht'.1]
    have htop := hsingle u (N : ℝ) hu0 huc (by rw [abs_of_pos hNpos]) htop2 htopT
    have hbot := hsingle u (-(N : ℝ)) hu0 huc (by rw [abs_neg, abs_of_pos hNpos]) hbot2 hbotT
    have hbot' : ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖
        ≤ 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c := by
      have heq1 : s0 + ((u : ℂ) + ((-(N : ℝ) : ℝ) : ℂ) * Complex.I)
          = s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      have heq2 : (u : ℂ) + ((-(N : ℝ) : ℝ) : ℂ) * Complex.I
          = (u : ℂ) - ((N : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq1, heq2] at hbot
      exact hbot
    have hadd := add_le_add htop hbot'
    have hDeq : 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
        (2 * x) ^ c + 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
        (2 * x) ^ c = D := by
      dsimp [D]; ring
    calc f u = ‖G (s0 + ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)‖
        + ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖ := rfl
      _ ≤ 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
            (2 * x) ^ c +
          2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
            (2 * x) ^ c := hadd
      _ = D := hDeq
  have hint_f : IntervalIntegrable f volume (0 : ℝ) c := hfcont.intervalIntegrable 0 c
  have hint_D : IntervalIntegrable (fun _ : ℝ => D) volume (0 : ℝ) c := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (le_of_lt hcpos) hint_f hint_D hstrict
  have hconst_int : (∫ u in (0 : ℝ)..c, D) = D * c := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul, mul_comm]
  have hD_bound : (1 / (2 * π)) * D ≤ 1 := by
    have hx2le : 2 * x ≤ (2 : ℝ) ^ 20 * (N : ℝ) := by
      have : 2 * x ≤ 2 * ((2 : ℝ) ^ 19 * (N : ℝ)) := mul_le_mul_of_nonneg_left hxN (by norm_num)
      calc 2 * x ≤ 2 * ((2 : ℝ) ^ 19 * (N : ℝ)) := this
        _ = (2 : ℝ) ^ 20 * (N : ℝ) := by ring
    have h2x1 : (1 / 2 : ℝ) ≤ 2 * x := by linarith
    have h2xpow : (2 * x) ^ c ≤ Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hc]
      exact y_rpow_c'_le_k7q2 hN h2x1 hx2le
    have hp_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) + 1 / 40 := by norm_num
    have hbase_le : 2 * (q : ℝ) * (N : ℝ) ≤
        2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 2)
      have h2 := mul_le_mul_of_nonneg_right h hNpos.le
      calc 2 * (q : ℝ) * (N : ℝ) = (2 * (q : ℝ)) * (N : ℝ) := by ring
        _ ≤ (2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A)) * (N : ℝ) := h2
        _ = 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ) := by ring
    have hpow_q_le : (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)
        ≤ (2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ)) ^
            ((1 / 4 : ℝ) + 1 / 40) :=
      Real.rpow_le_rpow (by positivity) hbase_le hp_nonneg
    have hsplit : (2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ)) ^
          ((1 / 4 : ℝ) + 1 / 40)
        = (2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
            (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
            (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) := by
      have hN13_nonneg : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
      have hLA_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ A := Real.rpow_nonneg hLpos.le _
      rw [show 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ)
          = 2 * (((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ)) by ring]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      rw [Real.mul_rpow (mul_nonneg hN13_nonneg hLA_nonneg) hNpos.le]
      rw [Real.mul_rpow hN13_nonneg hLA_nonneg]
      rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul hLpos.le]
      ring
    have hD_eq : (1 / (2 * π)) * D = (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
        (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c := by
      dsimp [D]
      field_simp [ne_of_gt hNpos, ne_of_gt Real.pi_pos]
      ring
    have hA1_nonneg : 0 ≤ (2 * K7 / Real.pi) * (1 / (N : ℝ)) := by
      apply mul_nonneg
      · exact div_nonneg (mul_nonneg (by norm_num) hK7) Real.pi_pos.le
      · positivity
    have hPow_nonneg : 0 ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) :=
      Real.rpow_nonneg (by positivity) _
    have hPowMax_nonneg : 0 ≤
        (2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
          (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
          (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
          (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) := by positivity
    have h2xpow_nonneg : 0 ≤ (2 * x) ^ c := Real.rpow_nonneg (by positivity) _
    have hbound : (1 / (2 * π)) * D
        ≤ (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
            ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
              (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
              (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [hD_eq]
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ hA1_nonneg
        exact hpow_q_le.trans (le_of_eq hsplit)
      · exact h2xpow
      · exact h2xpow_nonneg
      · exact mul_nonneg hA1_nonneg hPowMax_nonneg
    have hNcomb : (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
          (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
          (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
          (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ))
        = (Real.exp (1 / 2) * (2 : ℝ) ^ 20) *
            (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
            ((N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
    have hNpower : (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
          (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)
        = (N : ℝ) ^ (-(2 / 15 : ℝ)) := by
      rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      norm_num
    calc (1 / (2 * π)) * D
        ≤ (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
            ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
              (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
              (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ)) := hbound
      _ = (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
            ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
              (Real.exp (1 / 2) * (2 : ℝ) ^ 20) *
              (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
              ((N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
                (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) * (N : ℝ) ^ (1 / 2 : ℝ))) := by
            have hreorder :
                (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
                    ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
                      (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
                      (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
                      (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
                    (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ))
                  = (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
                      ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
                        ((N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
                          (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
                          (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
                          (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ)))) := by ring
            rw [hreorder, hNcomb]
            ring
      _ = ((2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
              (2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
            ((N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by
            field_simp [ne_of_gt hNpos]
      _ = ((2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
              (2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) * (N : ℝ) ^ (-(2 / 15 : ℝ)) := by
            rw [hNpower]
      _ ≤ 1 := hdecay
  calc (1 / (2 * π)) * (∫ u in (0 : ℝ)..c, f u)
      ≤ (1 / (2 * π)) * (∫ u in (0 : ℝ)..c, D) := by
          apply mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 / (2 * π)) * (D * c) := by rw [hconst_int]
    _ ≤ (1 / (2 * π)) * D := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [hDnonneg, hc_le1, hcpos]
    _ ≤ 1 := hD_bound


private lemma perron_J_tsum_floor_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {m : ℕ} (hm10 : m ≤ 10) {k : ℕ}
    (hk : k = if m = 1 then 1 else 0)
    {xa xb t c T : ℝ} (ha : 0 < xa) (hb : 0 < xb) (hc : 1 / 2 < c) (hT : 0 < T) :
    let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let J : ℝ → ℂ := fun y => (1 / (2 * π) : ℂ) *
      ∫ v in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (v : ℂ) * Complex.I) /
        ((c : ℂ) + (v : ℂ) * Complex.I)
    (Summable fun n : ℕ => (aj m n * χ n) * (n : ℂ) ^ (-s0) *
        (J ((xa) / (n : ℝ)) - J (xb / (n : ℝ)))) ∧
    ((∑' n : ℕ, (aj m n * χ n) * (n : ℂ) ^ (-s0) *
        (J ((xa) / (n : ℝ)) - J (xb / (n : ℝ))))
      = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T,
          ((-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ)
              (s0 + ((c : ℂ) + (v : ℂ) * Complex.I))) *
          dslope (fun z : ℂ => ((xa : ℝ) : ℂ) ^ z - (xb : ℂ) ^ z) 0
            ((c : ℂ) + (v : ℂ) * Complex.I))) := by
  intro s0 J
  let b : ℕ → ℂ := fun n => aj m n * χ n
  let wf : ℝ → ℂ := fun v => (c : ℂ) + (v : ℂ) * Complex.I
  let G : ℂ → ℂ := fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
  let K : ℂ → ℂ := dslope (fun z : ℂ => ((xa : ℝ) : ℂ) ^ z - (xb : ℂ) ^ z) 0
  let Ffun : ℕ → ℝ → ℂ := fun n v => if n = 0 then 0 else
    b n * (n : ℂ) ^ (-s0) *
      (((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v) -
       ((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v))
  have hw_ne : ∀ v : ℝ, wf v ≠ 0 := by
    intro v h
    have := congrArg Complex.re h
    simp [wf] at this
    linarith
  have hwf_cont : Continuous wf := by dsimp [wf]; fun_prop
  have hcont_pow : ∀ (a : ℝ), 0 < a →
      Continuous (fun v : ℝ => ((a : ℝ) : ℂ) ^ (wf v) / wf v) := by
    intro a ha
    have hbase : Continuous (fun z : ℂ => ((a : ℝ) : ℂ) ^ z) :=
      continuous_iff_continuousAt.mpr
        (fun z => continuousAt_const_cpow (by exact_mod_cast ne_of_gt ha))
    exact (hbase.comp hwf_cont).div hwf_cont (fun v => hw_ne v)
  have hterm : ∀ n : ℕ, b n * (n : ℂ) ^ (-s0) *
        (J ((xa) / (n : ℝ)) - J (xb / (n : ℝ)))
      = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, Ffun n v) := by
    intro n
    by_cases hn0 : n = 0
    · subst n
      have h2x0 : (xa) / (((0 : ℕ)) : ℝ) = 0 := by simp
      have hx0 : xb / (((0 : ℕ)) : ℝ) = 0 := by simp
      rw [h2x0, hx0]
      simp [Ffun]
    · have hn1 : 1 ≤ n := by omega
      have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h2xpos : 0 < (xa) / (n : ℝ) := div_pos ha hnposR
      have hxxpos : 0 < xb / (n : ℝ) := div_pos hb hnposR
      let f1 : ℝ → ℂ := fun v => ((((xa) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v
      let f2 : ℝ → ℂ := fun v => ((((xb) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v
      have hJ1 : J ((xa) / (n : ℝ)) = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, f1 v) := rfl
      have hJ2 : J (xb / (n : ℝ)) = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, f2 v) := rfl
      have hcont1 : Continuous f1 := hcont_pow ((xa) / (n : ℝ)) h2xpos
      have hcont2 : Continuous f2 := hcont_pow (xb / (n : ℝ)) hxxpos
      have hint1 : IntervalIntegrable f1 volume (-T) T := hcont1.intervalIntegrable _ _
      have hint2 : IntervalIntegrable f2 volume (-T) T := hcont2.intervalIntegrable _ _
      have hcongr : (∫ v in (-T)..T, Ffun n v)
          = ∫ v in (-T)..T, b n * (n : ℂ) ^ (-s0) * (f1 v - f2 v) := by
        apply intervalIntegral.integral_congr
        intro v _
        dsimp [Ffun]
        rw [if_neg hn0]
      have hlin : (∫ v in (-T)..T, Ffun n v)
          = b n * (n : ℂ) ^ (-s0) *
              ((∫ v in (-T)..T, f1 v) - (∫ v in (-T)..T, f2 v)) := by
        rw [hcongr, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_sub hint1 hint2]
      rw [hJ1, hJ2]
      calc b n * (n : ℂ) ^ (-s0) *
            ((1 / (2 * π) : ℂ) * (∫ v in (-T)..T, f1 v) -
             (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, f2 v))
          = (1 / (2 * π) : ℂ) * (b n * (n : ℂ) ^ (-s0) *
              ((∫ v in (-T)..T, f1 v) - (∫ v in (-T)..T, f2 v))) := by ring
        _ = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, Ffun n v) := by rw [← hlin]
  have hterm_sum : ∀ n : ℕ, b n * (n : ℂ) ^ (-s0) *
        (J ((xa) / (n : ℝ)) - J (xb / (n : ℝ)))
      = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, Ffun n v) := hterm
  have hF_cont : ∀ n : ℕ, Continuous (Ffun n) := by
    intro n
    by_cases hn0 : n = 0
    · have hzero : Ffun n = fun _ => 0 := by
        funext v
        simp [Ffun, hn0]
      rw [hzero]
      exact continuous_const
    · have hn1 : 1 ≤ n := by omega
      have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1 : Continuous (fun v : ℝ => ((((xa) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v) :=
        hcont_pow ((xa) / (n : ℝ)) (div_pos ha hnposR)
      have h2 : Continuous (fun v : ℝ => ((((xb) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v) :=
        hcont_pow (xb / (n : ℝ)) (div_pos hb hnposR)
      let f1 : ℝ → ℂ := fun v => ((((xa) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v
      let f2 : ℝ → ℂ := fun v => ((((xb) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v
      have h1' : Continuous f1 := h1
      have h2' : Continuous f2 := h2
      have hFn : Ffun n = fun v : ℝ =>
          (b n * (n : ℂ) ^ (-s0)) * (f1 v - f2 v) := by
        funext v
        dsimp [Ffun, f1, f2]
        rw [if_neg hn0]
      rw [hFn]
      have hc : Continuous (fun _ : ℝ => b n * (n : ℂ) ^ (-s0)) := continuous_const
      exact hc.mul (h1'.sub h2')
  let δ : ℝ := c - 1 / 2
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hk1 : k ≤ 1 := by
    rw [hk]
    split_ifs <;> norm_num
  let Kc : ℝ := ((xa) ^ c + xb ^ c) / c
  have hKc_nonneg : 0 ≤ Kc := by
    dsimp [Kc]
    apply div_nonneg
    · exact add_nonneg (Real.rpow_nonneg ha.le c) (Real.rpow_nonneg hb.le c)
    · linarith
  let Cfun : ℕ → ℝ := fun n => Kc * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)))
  have hC_summ : Summable Cfun := by
    have hs : Summable (fun n : ℕ => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ))) :=
      summable_log_coeff_x9v4 hδpos hk1
    exact hs.mul_left Kc
  have hC_zero : Cfun 0 = 0 := by
    dsimp [Cfun]
    have hδ1 : 1 + δ ≠ 0 := by dsimp [δ]; linarith
    have hne : -(1 + δ) ≠ 0 := by linarith
    have hz : (((0 : ℕ) : ℝ)) ^ (-(1 + δ)) = 0 := by
      simpa using Real.zero_rpow (x := -(1 + δ)) hne
    have hlog0 : Real.log (((0 : ℕ) : ℝ)) = 0 := by simp
    rw [hlog0, hz]
    ring
  have hF_bound : ∀ (n : ℕ) (v : ℝ), ‖Ffun n v‖ ≤ Cfun n := by
    intro n v
    by_cases hn0 : n = 0
    · subst n
      have hF0 : Ffun 0 v = 0 := by simp [Ffun]
      rw [hF0, norm_zero, hC_zero]
    · have hn1 : 1 ≤ n := by omega
      have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hten : Ffun n v = b n * (n : ℂ) ^ (-s0) *
          (((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v) -
           ((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)) := by
        dsimp [Ffun]
        rw [if_neg hn0]
      have h2xpos : 0 < (xa) / (n : ℝ) := div_pos ha hnposR
      have hxxpos : 0 < xb / (n : ℝ) := div_pos hb hnposR
      have hf1_norm : ‖((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
          ≤ ((xa) / (n : ℝ)) ^ c / c := by
        have hnorm_num : ‖((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))‖ =
            ((xa) / (n : ℝ)) ^ c := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos h2xpos (wf v)]
          congr 1
          dsimp [wf]
          simp
        have hnorm_den : c ≤ ‖wf v‖ := by
          have hre : (wf v).re = c := by dsimp [wf]; simp
          have := Complex.re_le_norm (wf v)
          linarith
        calc ‖((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
            = ‖((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))‖ / ‖wf v‖ := norm_div _ _
          _ = ((xa) / (n : ℝ)) ^ c / ‖wf v‖ := by rw [hnorm_num]
          _ ≤ ((xa) / (n : ℝ)) ^ c / c :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg h2xpos.le c) (by linarith) hnorm_den
      have hf2_norm : ‖((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
          ≤ (xb / (n : ℝ)) ^ c / c := by
        have hnorm_num : ‖((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))‖ =
            (xb / (n : ℝ)) ^ c := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hxxpos (wf v)]
          congr 1
          dsimp [wf]
          simp
        have hnorm_den : c ≤ ‖wf v‖ := by
          have hre : (wf v).re = c := by dsimp [wf]; simp
          have := Complex.re_le_norm (wf v)
          linarith
        calc ‖((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
            = ‖((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))‖ / ‖wf v‖ := norm_div _ _
          _ = (xb / (n : ℝ)) ^ c / ‖wf v‖ := by rw [hnorm_num]
          _ ≤ (xb / (n : ℝ)) ^ c / c :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hxxpos.le c) (by linarith) hnorm_den
      have hcoeff : ‖b n‖ ≤ (Real.log (n : ℝ)) ^ k := by
        have hc0 := coeff_norm_le_x9v4 (m := m) χ hm10 hn1
        rw [← hk] at hc0
        exact hc0
      have hns : ‖(n : ℂ) ^ (-s0)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hncast : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
        rw [hncast, Complex.norm_cpow_eq_rpow_re_of_pos hnposR (-s0)]
        congr 1
        dsimp [s0]
        simp
      have hsubnorm : ‖((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v) -
            ((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
          ≤ ((xa) / (n : ℝ)) ^ c / c + (xb / (n : ℝ)) ^ c / c :=
        (norm_sub_le _ _).trans (add_le_add hf1_norm hf2_norm)
      have hcoeff0 : 0 ≤ (Real.log (n : ℝ)) ^ k :=
        pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k
      have hns0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hnposR.le _
      have hstep : ‖Ffun n v‖ ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (((xa) / (n : ℝ)) ^ c / c + (xb / (n : ℝ)) ^ c / c) := by
        rw [hten, norm_mul, norm_mul, hns]
        apply mul_le_mul
        · exact mul_le_mul hcoeff (le_refl _) hns0 hcoeff0
        · exact hsubnorm
        · exact norm_nonneg _
        · exact mul_nonneg hcoeff0 hns0
      have hhalf1 := half_mul_div_rpow_x9v4 (y := xa) (n := (n : ℝ)) (c := c)
        ha hnposR
      have hhalf2 := half_mul_div_rpow_x9v4 (y := xb) (n := (n : ℝ)) (c := c) hb hnposR
      have hexp_eq : (1 / 2 : ℝ) + c = 1 + δ := by dsimp [δ]; ring
      rw [hexp_eq] at hhalf1 hhalf2
      have hcombine : (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (((xa) / (n : ℝ)) ^ c / c + (xb / (n : ℝ)) ^ c / c)
          = Cfun n := by
        calc (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (((xa) / (n : ℝ)) ^ c / c + (xb / (n : ℝ)) ^ c / c)
            = (Real.log (n : ℝ)) ^ k *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((xa) / (n : ℝ)) ^ c) / c +
              (Real.log (n : ℝ)) ^ k *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (xb / (n : ℝ)) ^ c) / c := by ring
          _ = (Real.log (n : ℝ)) ^ k * ((xa) ^ c * (n : ℝ) ^ (-(1 + δ))) / c +
              (Real.log (n : ℝ)) ^ k * (xb ^ c * (n : ℝ) ^ (-(1 + δ))) / c := by
                rw [hhalf1, hhalf2]
          _ = Kc * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ))) := by
                dsimp [Kc]; ring
      exact hstep.trans (le_of_eq hcombine)
  have hpoint_summ : ∀ v : ℝ, Summable (fun n : ℕ => Ffun n v) := by
    intro v
    exact Summable.of_norm_bounded hC_summ (fun n => hF_bound n v)
  have hhas : HasSum (fun n : ℕ => ∫ v in (-T)..T, Ffun n v)
      (∫ v in (-T)..T, ∑' n : ℕ, Ffun n v) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ => Cfun n) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (hF_cont n).aestronglyMeasurable
    · intro n
      filter_upwards with v hv
      exact hF_bound n v
    · filter_upwards with v hv
      exact hC_summ
    · exact intervalIntegrable_const
    · filter_upwards with v hv
      exact (hpoint_summ v).hasSum
  have htsum_int : (∑' n : ℕ, ∫ v in (-T)..T, Ffun n v)
      = ∫ v in (-T)..T, ∑' n : ℕ, Ffun n v := hhas.tsum_eq
  have hsum_point : ∀ v : ℝ, (∑' n : ℕ, Ffun n v) = G (s0 + wf v) * K (wf v) := by
    intro v
    have hw : wf v ≠ 0 := hw_ne v
    have hre : (s0 + wf v).re = 1 / 2 + c := by
      dsimp [s0, wf]
      simp
    have hRe_gt : 1 < (s0 + wf v).re := by rw [hre]; linarith
    have hGser : G (s0 + wf v) = ∑' n : ℕ, b n * (n : ℂ) ^ (-(s0 + wf v)) := by
      have h := G_eq_series_k7q2 χ hm10 hk hRe_gt
      simpa [G, b] using h
    have hK_eq : K (wf v) = (((xa : ℝ) : ℂ) ^ (wf v) - (xb : ℂ) ^ (wf v)) / wf v := by
      dsimp [K]
      rw [dslope_of_ne _ hw]
      simp [slope, div_eq_inv_mul]
    have hzero_ex : -(s0 + wf v) ≠ 0 := by
      intro h
      have h1 : (-(s0 + wf v)).re = 0 := by rw [h]; simp
      have h2 : (-(s0 + wf v)).re = -(1 / 2 + c) := by
        rw [Complex.neg_re, hre]
      linarith
    have hpt : ∀ n : ℕ, Ffun n v =
        ((((xa : ℝ) : ℂ) ^ (wf v) - (xb : ℂ) ^ (wf v)) / wf v) *
          (b n * (n : ℂ) ^ (-(s0 + wf v))) := by
      intro n
      by_cases hn0 : n = 0
      · subst n
        dsimp [Ffun]
        have hz : ((0 : ℕ) : ℂ) ^ (-(s0 + wf v)) = 0 := by
          simpa using (Complex.zero_cpow (x := -(s0 + wf v)) hzero_ex)
        rw [hz]
        ring
      · have hn1 : 1 ≤ n := by omega
        have hA := term_factor_k7q2 (x := xa) ha hn1 (wf v) s0
        have hB := term_factor_k7q2 (x := xb) hb hn1 (wf v) s0
        dsimp [Ffun]
        rw [if_neg hn0]
        have hA' : (n : ℂ) ^ (-s0) * ((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))
            = ((xa : ℝ) : ℂ) ^ (wf v) * (n : ℂ) ^ (-(s0 + wf v)) := hA
        have hB' : (n : ℂ) ^ (-s0) * ((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))
            = ((xb : ℝ) : ℂ) ^ (wf v) * (n : ℂ) ^ (-(s0 + wf v)) := hB
        calc b n * (n : ℂ) ^ (-s0) *
              (((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v) -
               ((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v))
            = b n * ((n : ℂ) ^ (-s0) * ((((xa) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))) / wf v -
              b n * ((n : ℂ) ^ (-s0) * ((((xb) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))) / wf v := by ring
          _ = b n * (((xa : ℝ) : ℂ) ^ (wf v) * (n : ℂ) ^ (-(s0 + wf v))) / wf v -
              b n * (((xb : ℝ) : ℂ) ^ (wf v) * (n : ℂ) ^ (-(s0 + wf v))) / wf v := by
                rw [hA', hB']
          _ = ((((xa : ℝ) : ℂ) ^ (wf v) - (xb : ℂ) ^ (wf v)) / wf v) *
                (b n * (n : ℂ) ^ (-(s0 + wf v))) := by ring
    calc (∑' n : ℕ, Ffun n v)
        = ∑' n : ℕ, ((((xa : ℝ) : ℂ) ^ (wf v) - (xb : ℂ) ^ (wf v)) / wf v) *
            (b n * (n : ℂ) ^ (-(s0 + wf v))) := by
          apply tsum_congr
          intro n
          exact hpt n
      _ = ((((xa : ℝ) : ℂ) ^ (wf v) - (xb : ℂ) ^ (wf v)) / wf v) *
            (∑' n : ℕ, b n * (n : ℂ) ^ (-(s0 + wf v))) := by
          rw [tsum_mul_left]
      _ = K (wf v) * G (s0 + wf v) := by
          rw [← hGser, hK_eq]
      _ = G (s0 + wf v) * K (wf v) := by ring
  have hLHS_eq : (∑' n : ℕ, b n * (n : ℂ) ^ (-s0) *
        (J ((xa) / (n : ℝ)) - J (xb / (n : ℝ))))
      = (1 / (2 * π) : ℂ) * (∑' n : ℕ, ∫ v in (-T)..T, Ffun n v) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    exact hterm n
  have hJ_summ : Summable (fun n : ℕ => b n * (n : ℂ) ^ (-s0) *
        (J ((xa) / (n : ℝ)) - J (xb / (n : ℝ)))) := by
    have hint_norm_le : ∀ n : ℕ, ‖∫ v in (-T)..T, Ffun n v‖ ≤ Cfun n * |T - (-T)| := by
      intro n
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => hF_bound n v)
    have hint_summ : Summable (fun n : ℕ => ∫ v in (-T)..T, Ffun n v) := by
      refine Summable.of_norm_bounded (g := fun n => Cfun n * |T - (-T)|) ?_ hint_norm_le
      have h := hC_summ.mul_left |T - (-T)|
      simpa [mul_comm] using h
    have hs := hint_summ.mul_left (1 / (2 * π) : ℂ)
    exact hs.congr (fun n => (hterm n).symm)
  refine ⟨hJ_summ, ?_⟩
  rw [hLHS_eq, htsum_int]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  exact hsum_point v


/-- For a nonnegative real `r` and an integer `n`, the floor endpoint gives the same
integer indicator as the real endpoint. -/
private lemma Hind_floor_div_eq_k7q2 (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (if (1 : ℝ) ≤ (⌊r⌋₊ : ℝ) / (n : ℝ) then (1 : ℂ) else 0)
      = (if (1 : ℝ) ≤ r / (n : ℝ) then (1 : ℂ) else 0) := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hle : (1 : ℝ) ≤ (⌊r⌋₊ : ℝ) / (n : ℝ) ↔ (1 : ℝ) ≤ r / (n : ℝ) := by
      rw [le_div_iff₀ hnpos, le_div_iff₀ hnpos]
      constructor
      · intro h
        have h1 : (n : ℝ) ≤ (⌊r⌋₊ : ℝ) := by simpa using h
        have h2 : (n : ℝ) ≤ r := le_trans h1 (Nat.floor_le hr)
        simpa using h2
      · intro h
        have h1 : (n : ℝ) ≤ r := by simpa using h
        have h2nat : n ≤ ⌊r⌋₊ := (Nat.le_floor_iff' hn).mpr h1
        have h2 : (n : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast h2nat
        simpa using h2
    by_cases h : (1 : ℝ) ≤ (⌊r⌋₊ : ℝ) / (n : ℝ)
    · have h' : (1 : ℝ) ≤ r / (n : ℝ) := hle.mp h
      simp [h, h']
    · have h' : ¬ (1 : ℝ) ≤ r / (n : ℝ) := fun hh => h (hle.mpr hh)
      simp [h, h']

/-! Common quantitative Perron-shift bound for both the `log n` and constant coefficient
dyadic blocks with the floor-base kernel. -/
set_option maxHeartbeats 1200000 in
private theorem perron_shift_common_k7q2 :
    ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20)
        (χ : DirichletCharacter ℂ q) (t : ℝ),
        N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 →
        χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → 1 ≤ Nv j →
        ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖
          ≤ 65 * (1 + ‖∫ v in Set.Ioc (-(N : ℝ)) N,
              (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
              iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
                (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖) := by
  intro c1 c2 c3
  obtain ⟨N1, hN1ge, hsize⟩ := hyp2_sizes_k7q2 c1 c2 c3
  obtain ⟨Nerr, hNerr9, herr⟩ := error_sum_bound_c'_k7q2
  have h7 : Lemma7 := zhan_lemma7_leaf
  unfold Lemma7 at h7
  obtain ⟨Kraw, hKraw⟩ := h7 (1 / 40) (by norm_num)
  let K7 : ℝ := max Kraw 1
  have hK7_nonneg : 0 ≤ K7 := by
    dsimp [K7]
    have := le_max_right Kraw 1
    linarith
  have hK7_pos : 0 < K7 := by
    dsimp [K7]
    have := le_max_right Kraw 1
    linarith
  have hK7_raw_le : Kraw ≤ K7 := le_max_left _ _
  let Cst : ℝ := (2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
    (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40)
  have hCst_pos : 0 < Cst := by
    dsimp [Cst]
    have h1 : 0 < 2 * K7 / Real.pi :=
      div_pos (mul_pos (by norm_num) hK7_pos) Real.pi_pos
    have he : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have h2 : 0 < (2 : ℝ) ^ 20 := by positivity
    have h3 : 0 < (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  obtain ⟨Xhor, hXhor_exp, hXhor⟩ :=
    exists_log_rpow_le_mul_rpow_x9v4 (|c1| * ((1 / 4 : ℝ) + 1 / 40)) (2 / 15 : ℝ)
      (1 / Cst) (by norm_num) (by positivity)
  let N0 : ℝ := max (max (max N1 Nerr) Xhor) 9
  refine ⟨65, N0, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hC hj hχ ht hxge
  have hN9R : (9 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hN1le : N1 ≤ (N : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hNerrle : Nerr ≤ (N : ℝ) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hXhorle : Xhor ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN9 : 9 ≤ N := by exact_mod_cast hN9R
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨hL2, hq_le, h2q, hT0⟩ := hsize N A lam q hN1le hH
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hH.2.2.1
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hLnonneg : 0 ≤ Real.log (N : ℝ) := by linarith
  let k : ℕ := if j.val = 0 then 1 else 0
  have hk_le : k ≤ 1 := by
    dsimp [k]
    split_ifs <;> norm_num
  have hk_m : k = if j.val + 1 = 1 then 1 else 0 := by
    dsimp [k]
    by_cases h0 : j.val = 0
    · have h1 : j.val + 1 = 1 := by omega
      simp [h0, h1]
    · have h1 : j.val + 1 ≠ 1 := by omega
      simp [h0, h1]
  have hm10 : j.val + 1 ≤ 10 := by omega
  have hxpos : 0 < Nv j := by linarith
  have hx1 : (1 / 2 : ℝ) ≤ Nv j := by linarith
  have hx2 : Nv j ≤ (2 : ℝ) ^ 19 * (N : ℝ) := Nv_le_pt_x9v4 hC j
  let A1n : ℕ := ⌊2 * (Nv j)⌋₊
  let A2n : ℕ := ⌊(Nv j)⌋₊
  let A1 : ℝ := (A1n : ℝ)
  let A2 : ℝ := (A2n : ℝ)
  have hA1_ge2 : (2 : ℝ) ≤ A1 := by
    have hge : (2 : ℝ) ≤ 2 * (Nv j) := by linarith
    have hnat : 2 ≤ ⌊2 * (Nv j)⌋₊ := (Nat.le_floor_iff' (by norm_num)).mpr (by simpa using hge)
    dsimp [A1, A1n]
    exact_mod_cast hnat
  have hA2_ge1 : (1 : ℝ) ≤ A2 := by
    have hnat : 1 ≤ ⌊(Nv j)⌋₊ := (Nat.le_floor_iff' (by norm_num)).mpr (by simpa using hxge)
    dsimp [A2, A2n]
    exact_mod_cast hnat
  have hA1_pos : (0 : ℝ) < A1 := by linarith
  have hA2_pos : (0 : ℝ) < A2 := by linarith
  let cc : ℝ := (1 / 2 : ℝ) + 1 / (2 * Real.log N)
  have hcc_pos : 0 < cc := by
    dsimp [cc]
    have h1 : 0 < 1 / (2 * Real.log (N : ℝ)) := by positivity
    linarith
  have hcc_half : (1 / 2 : ℝ) < cc := by
    dsimp [cc]
    have h1 : 0 < 1 / (2 * Real.log (N : ℝ)) := by positivity
    linarith
  have hdecay : (2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
        (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40) *
        (Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
        (N : ℝ) ^ (-(2 / 15 : ℝ)) ≤ 1 := by
    have hlog := hXhor (N : ℝ) hXhorle
    have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-(2 / 15 : ℝ)) := Real.rpow_nonneg hNpos.le _
    have hmul := mul_le_mul_of_nonneg_right hlog hNpow_nonneg
    have hcombine : (N : ℝ) ^ (2 / 15 : ℝ) * (N : ℝ) ^ (-(2 / 15 : ℝ)) = 1 := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hstep : (Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
          (N : ℝ) ^ (-(2 / 15 : ℝ)) ≤ 1 / Cst := by
      calc (Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
            (N : ℝ) ^ (-(2 / 15 : ℝ))
          ≤ ((1 / Cst) * (N : ℝ) ^ (2 / 15 : ℝ)) * (N : ℝ) ^ (-(2 / 15 : ℝ)) := hmul
        _ = (1 / Cst) * ((N : ℝ) ^ (2 / 15 : ℝ) * (N : ℝ) ^ (-(2 / 15 : ℝ))) := by ring
        _ = 1 / Cst := by rw [hcombine, mul_one]
    calc (2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
            (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40) *
            (Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
            (N : ℝ) ^ (-(2 / 15 : ℝ))
        = Cst * ((Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
            (N : ℝ) ^ (-(2 / 15 : ℝ))) := by
            dsimp [Cst]; ring
      _ ≤ Cst * (1 / Cst) := mul_le_mul_of_nonneg_left hstep hCst_pos.le
      _ = 1 := by field_simp [ne_of_gt hCst_pos]
  have hK7bound : ∀ (σ τ T : ℝ), (1 / 2 : ℝ) ≤ σ →
      σ ≤ 1 + 1 / Real.log ((q : ℝ) * T) → 2 ≤ |τ| → |τ| ≤ T →
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((σ : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I)‖
        ≤ K7 * (((q : ℝ) * T) ^ ((1 - σ) / 2 + 1 / 40)) := by
    intro σ τ T hσ1 hσ2 hτ2 hτT
    have hTpos : 0 < T := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_trans hτ2 hτT)
    have h := hKraw q χ σ τ T k hk_le hσ1 hσ2 hτ2 hτT
    have hpow_nonneg : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + 1 / 40) :=
      Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg q) hTpos.le) _
    exact h.trans (mul_le_mul_of_nonneg_right hK7_raw_le hpow_nonneg)
  have ht_half : |t| ≤ (N : ℝ) / 2 := by
    have h3 : 3 * T0cut N A lam ≤ (N : ℝ) / 2 := by linarith
    exact ht.trans h3
  have hhoriz := horizontal_bound_floor_k7q2 (q := q) χ hχ hk_le (N := N) (x := Nv j) (t := t)
    (c := cc) (A := |c1|) hN9 hxge hx2 ht_half rfl hL2 hq1 h2q hq_le K7 hK7_nonneg hK7bound hdecay
  have hcontour := contour_shift_diff_floor_k7q2 (q := q) χ hχ (k := k) hk_le (x := Nv j)
    (t := t) (c := cc) (T := (N : ℝ)) hxge hcc_pos hNpos
  let Gf : ℂ → ℂ := fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
  let Kf : ℂ → ℂ := fun w => dslope (fun z : ℂ => ((A1n : ℕ) : ℂ) ^ z - ((A2n : ℕ) : ℂ) ^ z) 0 w
  let sf : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let Vc : ℂ := (1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ),
    Gf (sf + ((cc : ℂ) + (v : ℂ) * Complex.I)) * Kf ((cc : ℂ) + (v : ℂ) * Complex.I))
  let V0 : ℂ := (1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ),
    Gf (sf + ((v : ℂ) * Complex.I)) * Kf ((v : ℂ) * Complex.I))
  have hraw : ‖((1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ),
        Gf (sf + ((cc : ℂ) + (v : ℂ) * Complex.I)) * Kf ((cc : ℂ) + (v : ℂ) * Complex.I))
      - (1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ),
        Gf (sf + ((v : ℂ) * Complex.I)) * Kf ((v : ℂ) * Complex.I)))‖ ≤ 1 := by
    have h := hcontour.trans hhoriz
    simpa [Gf, Kf, sf, A1n, A2n] using h
  have hVdiff : ‖Vc - V0‖ ≤ 1 := by
    simpa [Vc, V0] using hraw
  let b : ℕ → ℂ := fun n => aj (j.val + 1) n * χ n
  let J : ℝ → ℂ := fun y => (1 / (2 * π) : ℂ) *
    ∫ v in (-(N : ℝ))..(N : ℝ), (y : ℂ) ^ ((cc : ℂ) + (v : ℂ) * Complex.I) /
      ((cc : ℂ) + (v : ℂ) * Complex.I)
  let Hind : ℝ → ℂ := fun y => if (1 : ℝ) ≤ y then (1 : ℂ) else 0
  let Jterm : ℕ → ℂ := fun n => b n * (n : ℂ) ^ (-sf) *
    (J (A1 / (n : ℝ)) - J (A2 / (n : ℝ)))
  let Rterm : ℕ → ℂ := fun n => b n * (n : ℂ) ^ (-sf) *
    ((Hind (A1 / (n : ℝ)) - J (A1 / (n : ℝ))) -
     (Hind (A2 / (n : ℝ)) - J (A2 / (n : ℝ))))
  have hper := perron_J_tsum_floor_k7q2 (q := q) χ hχ hm10 hk_m (xa := A1) (xb := A2)
    (t := t) (c := cc) (T := (N : ℝ)) hA1_pos hA2_pos hcc_half hNpos
  dsimp only at hper
  obtain ⟨hJ_summ_raw, hJ_eq_raw⟩ := hper
  have hJ_summ : Summable Jterm := by
    simpa [Jterm, b, J, sf, A1, A2] using hJ_summ_raw
  have hJ_eq : (∑' n : ℕ, Jterm n) = Vc := by
    have h := hJ_eq_raw
    simpa [Vc, Gf, Kf, sf, J, b, Jterm, A1, A2, A1n, A2n] using h
  let TInt : ℂ := ∫ v in Set.Ioc (-(N : ℝ)) N,
    (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
    iteratedDeriv k (DirichletCharacter.LFunction χ)
      (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)
  have hV0_eq_T : V0 = (1 / (2 * π) : ℂ) * ((-1 : ℂ) ^ k * TInt) := by
    dsimp [V0, Gf, Kf, sf, TInt]
    rw [intervalIntegral.integral_of_le (by linarith : -(N : ℝ) ≤ (N : ℝ))]
    congr 1
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v _
    beta_reduce
    have harg : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (v : ℂ) * Complex.I
        = ((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hKrel : dslope (fun z : ℂ => ((A1n : ℕ) : ℂ) ^ z - ((A2n : ℕ) : ℂ) ^ z) 0 ((v : ℂ) * Complex.I)
        = (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) := by
      dsimp [A1n, A2n]
      exact (floor_K_eq_dslope_k7q2 (Nv j) hxge v).symm
    rw [harg, hKrel]
    ac_rfl
  have hcoef : ‖(1 / (2 * π) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_gt_three]
  have hV0_norm : ‖V0‖ ≤ ‖TInt‖ := by
    rw [hV0_eq_T, norm_mul, norm_mul]
    have hneg : ‖(-1 : ℂ) ^ k‖ = 1 := by simp
    rw [hneg, one_mul]
    calc ‖(1 / (2 * π) : ℂ)‖ * ‖TInt‖ ≤ 1 * ‖TInt‖ :=
          mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ = ‖TInt‖ := one_mul _
  have hVc : ‖Vc‖ ≤ ‖TInt‖ + 1 := by
    have hEq : Vc = V0 + (Vc - V0) := by ring
    calc ‖Vc‖ = ‖V0 + (Vc - V0)‖ := congrArg norm hEq
      _ ≤ ‖V0‖ + ‖Vc - V0‖ := norm_add_le _ _
      _ ≤ ‖TInt‖ + 1 := add_le_add hV0_norm hVdiff
  have hA1_le : A1 ≤ (2 : ℝ) ^ 20 * (N : ℝ) := by
    have h2xle : 2 * Nv j ≤ (2 : ℝ) ^ 20 * (N : ℝ) := by
      have hb : (2 : ℝ) ^ 20 = 2 * (2 : ℝ) ^ 19 := by norm_num
      rw [hb]
      nlinarith [hx2]
    have hle := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * (Nv j))
    dsimp [A1, A1n]
    exact_mod_cast (le_trans hle h2xle)
  have hA2_le : A2 ≤ (2 : ℝ) ^ 20 * (N : ℝ) := by
    have hxle20 : Nv j ≤ (2 : ℝ) ^ 20 * (N : ℝ) := by
      have hb : (2 : ℝ) ^ 20 = 2 * (2 : ℝ) ^ 19 := by norm_num
      rw [hb]
      nlinarith [hx2, hNpos]
    have hle := Nat.floor_le (by linarith : (0 : ℝ) ≤ (Nv j))
    dsimp [A2, A2n]
    exact_mod_cast (le_trans hle hxle20)
  obtain ⟨hsum2_raw, hbound2_raw⟩ := herr N k hNerrle hk_le A1 (by linarith [hA1_ge2]) hA1_le
  obtain ⟨hsumx_raw, hboundx_raw⟩ := herr N k hNerrle hk_le A2 (by linarith [hA2_ge1]) hA2_le
  let e2 : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    (if A1 / (n : ℝ) = 1 then 1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
     else 2 * (A1 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
       min 1 (1 / ((N : ℝ) * |Real.log (A1 / (n : ℝ))|)))
  let ex : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    (if A2 / (n : ℝ) = 1 then 1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
     else 2 * (A2 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
       min 1 (1 / ((N : ℝ) * |Real.log (A2 / (n : ℝ))|)))
  have hsum2 : Summable e2 := by simpa only [e2] using hsum2_raw
  have hsumx : Summable ex := by simpa only [ex] using hsumx_raw
  have hbound2 : (∑' n : ℕ, e2 n) ≤ 32 := by simpa only [e2] using hbound2_raw
  have hboundx : (∑' n : ℕ, ex n) ≤ 32 := by simpa only [ex] using hboundx_raw
  have hR_bound : ∀ n : ℕ, ‖Rterm n‖ ≤ e2 n + ex n := by
    intro n
    by_cases hn0 : n = 0
    · subst n
      have hR0 : Rterm 0 = 0 := by
        dsimp [Rterm, Hind]
        norm_num
      have he20 : e2 0 = 0 := by
        have hz : (((0 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
          simpa using Real.zero_rpow (x := -(1 / 2 : ℝ)) (by norm_num)
        have hlog0 : Real.log (((0 : ℕ)) : ℝ) = 0 := by simp
        dsimp [e2]
        rw [hlog0, hz]
        ring
      have hex0 : ex 0 = 0 := by
        have hz : (((0 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
          simpa using Real.zero_rpow (x := -(1 / 2 : ℝ)) (by norm_num)
        have hlog0 : Real.log (((0 : ℕ)) : ℝ) = 0 := by simp
        dsimp [ex]
        rw [hlog0, hz]
        ring
      rw [hR0, he20, hex0, norm_zero]
      norm_num
    · have hn1 : 1 ≤ n := by omega
      have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hbnd2 : ‖Hind (A1 / (n : ℝ)) - J (A1 / (n : ℝ))‖ ≤
          (if A1 / (n : ℝ) = 1 then
            1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
           else 2 * (A1 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
             min 1 (1 / ((N : ℝ) * |Real.log (A1 / (n : ℝ))|))) := by
        have h := perron_single_leaf_pt_x9v4 cc (N : ℝ) (A1 / (n : ℝ))
          hcc_pos hNpos (div_pos (by linarith) hnposR)
        simpa [Hind, J, cc] using h
      have hbndx : ‖Hind (A2 / (n : ℝ)) - J (A2 / (n : ℝ))‖ ≤
          (if A2 / (n : ℝ) = 1 then
            1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
           else 2 * (A2 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
             min 1 (1 / ((N : ℝ) * |Real.log (A2 / (n : ℝ))|))) := by
        have h := perron_single_leaf_pt_x9v4 cc (N : ℝ) (A2 / (n : ℝ))
          hcc_pos hNpos (div_pos (by linarith [hA2_ge1]) hnposR)
        simpa [Hind, J, cc] using h
      have hcoeff : ‖b n‖ ≤ (Real.log (n : ℝ)) ^ k := by
        have hc0 := coeff_norm_le_x9v4 (m := j.val + 1) χ hm10 hn1
        rw [← hk_m] at hc0
        exact hc0
      have hns : ‖(n : ℂ) ^ (-sf)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hncast : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
        rw [hncast, Complex.norm_cpow_eq_rpow_re_of_pos hnposR (-sf)]
        congr 1
        dsimp [sf]
        simp
      have hcoeff0 : 0 ≤ (Real.log (n : ℝ)) ^ k :=
        pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k
      have hns0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hnposR.le _
      have hsub : ‖(Hind (A1 / (n : ℝ)) - J (A1 / (n : ℝ))) -
            (Hind (A2 / (n : ℝ)) - J (A2 / (n : ℝ)))‖
          ≤ ((if A1 / (n : ℝ) = 1 then
              1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
             else 2 * (A1 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
               min 1 (1 / ((N : ℝ) * |Real.log (A1 / (n : ℝ))|))) +
             (if A2 / (n : ℝ) = 1 then
              1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
             else 2 * (A2 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
               min 1 (1 / ((N : ℝ) * |Real.log (A2 / (n : ℝ))|)))) :=
        (norm_sub_le _ _).trans (add_le_add hbnd2 hbndx)
      have hR_norm : ‖Rterm n‖ = ‖b n‖ * ‖(n : ℂ) ^ (-sf)‖ *
          ‖(Hind (A1 / (n : ℝ)) - J (A1 / (n : ℝ))) -
            (Hind (A2 / (n : ℝ)) - J (A2 / (n : ℝ)))‖ := by
        dsimp [Rterm]
        rw [norm_mul, norm_mul]
      rw [hR_norm, hns]
      have htmp : ‖b n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ‖(Hind (A1 / (n : ℝ)) - J (A1 / (n : ℝ))) -
              (Hind (A2 / (n : ℝ)) - J (A2 / (n : ℝ)))‖
          ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((if A1 / (n : ℝ) = 1 then
              1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
             else 2 * (A1 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
               min 1 (1 / ((N : ℝ) * |Real.log (A1 / (n : ℝ))|))) +
             (if A2 / (n : ℝ) = 1 then
              1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
             else 2 * (A2 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
               min 1 (1 / ((N : ℝ) * |Real.log (A2 / (n : ℝ))|)))) := by
        apply mul_le_mul
        · exact mul_le_mul hcoeff (le_refl _) hns0 hcoeff0
        · exact hsub
        · exact norm_nonneg _
        · exact mul_nonneg hcoeff0 hns0
      calc ‖b n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ‖(Hind (A1 / (n : ℝ)) - J (A1 / (n : ℝ))) -
              (Hind (A2 / (n : ℝ)) - J (A2 / (n : ℝ)))‖
          ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((if A1 / (n : ℝ) = 1 then
              1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
             else 2 * (A1 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
               min 1 (1 / ((N : ℝ) * |Real.log (A1 / (n : ℝ))|))) +
             (if A2 / (n : ℝ) = 1 then
              1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
             else 2 * (A2 / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
               min 1 (1 / ((N : ℝ) * |Real.log (A2 / (n : ℝ))|)))) := htmp
        _ = e2 n + ex n := by dsimp [e2, ex]; ring
  have hR_summ : Summable Rterm := by
    refine Summable.of_norm_bounded (g := fun n => e2 n + ex n) ?_ hR_bound
    exact hsum2.add hsumx
  have hR_tsum_bound : ‖∑' n : ℕ, Rterm n‖ ≤ 64 := by
    have h1 := norm_tsum_le_tsum_norm hR_summ.norm
    have h2 := hR_summ.norm.tsum_le_tsum hR_bound (hsum2.add hsumx)
    have h3 : (∑' n : ℕ, (e2 n + ex n)) = (∑' n : ℕ, e2 n) + (∑' n : ℕ, ex n) :=
      hsum2.tsum_add hsumx
    have h4 : (∑' n : ℕ, e2 n) + (∑' n : ℕ, ex n) ≤ 64 := by linarith
    calc ‖∑' n : ℕ, Rterm n‖ ≤ ∑' n : ℕ, ‖Rterm n‖ := h1
      _ ≤ ∑' n : ℕ, (e2 n + ex n) := h2
      _ = (∑' n : ℕ, e2 n) + (∑' n : ℕ, ex n) := h3
      _ ≤ 64 := h4

  have hfj_eq_tsum := fj_eq_tsum_Hdiff_x9v4 (j.val + 1) (Nv j) hxpos.le χ sf
  have hfj_split : fj (j.val + 1) (Nv j) χ sf = ∑' n : ℕ, (Jterm n + Rterm n) := by
    rw [hfj_eq_tsum]
    apply tsum_congr
    intro n
    have hH1 : (if (1 : ℝ) ≤ A1 / (n : ℝ) then (1 : ℂ) else 0) =
        (if (1 : ℝ) ≤ (2 * (Nv j)) / (n : ℝ) then (1 : ℂ) else 0) := by
      dsimp [A1, A1n]
      exact Hind_floor_div_eq_k7q2 (2 * (Nv j)) (by linarith) n
    have hH2 : (if (1 : ℝ) ≤ A2 / (n : ℝ) then (1 : ℂ) else 0) =
        (if (1 : ℝ) ≤ (Nv j) / (n : ℝ) then (1 : ℂ) else 0) := by
      dsimp [A2, A2n]
      exact Hind_floor_div_eq_k7q2 (Nv j) hxpos.le n
    dsimp [Jterm, Rterm, b, Hind]
    rw [hH1, hH2]
    ring
  have hfj_eq : fj (j.val + 1) (Nv j) χ sf = Vc + (∑' n : ℕ, Rterm n) := by
    rw [hfj_split, hJ_summ.tsum_add hR_summ, hJ_eq]
  have hfj_norm : ‖fj (j.val + 1) (Nv j) χ sf‖ ≤ ‖TInt‖ + 65 := by
    calc ‖fj (j.val + 1) (Nv j) χ sf‖ = ‖Vc + ∑' n : ℕ, Rterm n‖ := by rw [hfj_eq]
      _ ≤ ‖Vc‖ + ‖∑' n : ℕ, Rterm n‖ := norm_add_le _ _
      _ ≤ (‖TInt‖ + 1) + 64 := add_le_add hVc hR_tsum_bound
      _ = ‖TInt‖ + 65 := by ring
  have hfinal : ‖fj (j.val + 1) (Nv j) χ sf‖ ≤ 65 * (1 + ‖TInt‖) := by
    have h0 : 0 ≤ ‖TInt‖ := norm_nonneg _
    nlinarith [hfj_norm, h0]
  simpa [TInt, sf, k] using hfinal

/-- LEAF: Perron's formula for the dyadic block `f_1` with coefficient `log n`, at
`c = 1/2 + 1/log N`, then the shift of the `w`-integral to `Re w = 0` truncated at
`Im w = ±N`, the horizontal sides bounded by the hybrid convexity bound, leaving the
explicit kernel integral against `L'`. -/
theorem fj0_perron_shift_log_leaf_S9 : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → j.val = 0 →
      χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → 1 ≤ Nv j →
      ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖
        ≤ K * (1 + ‖∫ v in Set.Ioc (-(N : ℝ)) N,
            (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
            iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
              (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖) := by
  intro c1 c2 c3
  obtain ⟨_, N0, hK⟩ := perron_shift_common_k7q2 c1 c2 c3
  refine ⟨65, N0, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hC hj hj0 hχ ht hx
  exact hK N A lam q Nv j χ t hN hH hC hj hχ ht hx

/-- LEAF: Perron's formula for the dyadic block `f_j` with coefficient `1` (`1 ≤ j.val < 10`),
at `c = 1/2 + 1/log N`, then the shift of the `w`-integral to `Re w = 0` truncated at
`Im w = ±N`, the horizontal sides bounded by the hybrid convexity bound, leaving the
explicit kernel integral against `L`. -/
theorem fj0_perron_shift_const_leaf_S9 : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → 1 ≤ j.val →
      χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → 1 ≤ Nv j →
      ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖
        ≤ K * (1 + ‖∫ v in Set.Ioc (-(N : ℝ)) N,
            (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
            iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
              (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖) := by
  intro c1 c2 c3
  obtain ⟨_, N0, hK⟩ := perron_shift_common_k7q2 c1 c2 c3
  refine ⟨65, N0, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hC hj hjpos hχ ht hx
  exact hK N A lam q Nv j χ t hN hH hC hj hχ ht hx

/-- LEAF: Cauchy-Schwarz in `v` against the weight `1 + |v|`: for continuous complex functions
`F` and `G` on the bounded interval, `‖∫ F G‖² ≤ (∫ ‖F‖² (1+|v|)) (∫ ‖G‖² / (1+|v|))`. -/
theorem fj0_cauchy_schwarz_leaf_S9 (N : ℝ) (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ^ 2
      ≤ (∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|))
        * (∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|)) := by
  have hw : ∀ v : ℝ, (1 + |v|) ≠ 0 := fun v => by positivity
  have hwp : ∀ v : ℝ, 0 < 1 + |v| := fun v => by positivity
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Set.Ioc (-N) N) := fun f hf =>
    (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have cA : Continuous (fun v => ‖F v‖ ^ 2 * (1 + |v|)) := by fun_prop
  have cM : Continuous (fun v => ‖F v‖ * ‖G v‖) := by fun_prop
  have cB : Continuous (fun v => ‖G v‖ ^ 2 / (1 + |v|)) :=
    Continuous.div (by fun_prop) (by fun_prop) hw
  set A := ∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|) with hA
  set B := ∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|) with hB
  set M := ∫ v in Set.Ioc (-N) N, ‖F v‖ * ‖G v‖ with hM
  have hquad : ∀ x : ℝ, 0 ≤ A * (x * x) + (-2 * M) * x + B := by
    intro x
    have hc : Continuous (fun v => (x * ‖F v‖ * (1 + |v|) - ‖G v‖) ^ 2 / (1 + |v|)) :=
      Continuous.div (by fun_prop) (by fun_prop) hw
    have h0 : 0 ≤ ∫ v in Set.Ioc (-N) N, (x * ‖F v‖ * (1 + |v|) - ‖G v‖) ^ 2 / (1 + |v|) :=
      setIntegral_nonneg measurableSet_Ioc (fun v _ => div_nonneg (sq_nonneg _) (hwp v).le)
    have hfun : (fun v => (x * ‖F v‖ * (1 + |v|) - ‖G v‖) ^ 2 / (1 + |v|)) =
        fun v => ((x * x) * (‖F v‖ ^ 2 * (1 + |v|)) + (-2 * x) * (‖F v‖ * ‖G v‖))
          + ‖G v‖ ^ 2 / (1 + |v|) := by
      funext v
      field_simp [hw v]
      ring
    rw [hfun, integral_add, integral_add, integral_const_mul, integral_const_mul] at h0
    · linarith
    · exact (hint _ cA).const_mul _
    · exact (hint _ cM).const_mul _
    · exact ((hint _ cA).const_mul _).add ((hint _ cM).const_mul _)
    · exact hint _ cB
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc (fun v _ => by positivity)
  have hnorm : ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ≤ M := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul]
    rfl
  have h1 : ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith

/-- LEAF: weighted `L²` bound for the dyadic Perron kernel: for `1 ≤ x` and `N ≥ 2`,
`∫_{-N}^{N} |K_x(v)|² (1+|v|) dv ≤ C log N`, because `|K_x(v)| ≤ log 4` uniformly and
`|K_x(v)| ≤ 2/|v|` for large `|v|`. -/
theorem fj0_kernel_l2_leaf_S9 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x : ℝ), 2 ≤ N → 1 ≤ x →
      ∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|) ≤ C * Real.log N := by
  refine ⟨64, by norm_num, ?_⟩
  intro N x hN hx
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let Kx : ℝ → ℂ := fun v => (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))
  change ∫ v in Set.Ioc (-(N : ℝ)) N, ‖Kx v‖ ^ 2 * (1 + |v|) ≤ 64 * Real.log N
  have hKc : Continuous Kx := kernel_continuous_S9 x hx
  have hf : IntegrableOn (fun v => ‖Kx v‖ ^ 2 * (1 + |v|)) (Set.Ioc (-(N : ℝ)) N) :=
    ((by fun_prop : Continuous (fun v => ‖Kx v‖ ^ 2 * (1 + |v|))).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hgc : Continuous (fun v : ℝ => 16 * (1 / (1 + |v|))) :=
    continuous_const.mul (Continuous.div continuous_const (by fun_prop) (fun v => by positivity))
  have hg : IntegrableOn (fun v : ℝ => 16 * (1 / (1 + |v|))) (Set.Ioc (-(N : ℝ)) N) :=
    (hgc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ v ∈ Set.Ioc (-(N : ℝ)) N, ‖Kx v‖ ^ 2 * (1 + |v|) ≤ 16 * (1 / (1 + |v|)) := by
    intro v _
    have hw : 0 < 1 + |v| := by positivity
    have hb : ‖Kx v‖ * (1 + |v|) ≤ 4 := kernel_pointwise_bound_k7q2 x hx v
    have hK0 : 0 ≤ ‖Kx v‖ * (1 + |v|) := by positivity
    have hsq : (‖Kx v‖ * (1 + |v|)) ^ 2 ≤ 16 := by nlinarith
    rw [mul_one_div, le_div_iff₀ hw]
    nlinarith
  refine (setIntegral_mono_on hf hg measurableSet_Ioc hpt).trans ?_
  rw [integral_const_mul, integral_inv_one_add_abs_k7q2 (N : ℝ) (by linarith)]
  have h1 : 1 + (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h2 : Real.log (1 + N) ≤ 2 * Real.log N := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [show ((N : ℝ) ^ (2 : ℝ)) = (N : ℝ) ^ (2 : ℕ) by norm_cast]
    exact h1
  nlinarith

/-- LEAF: small dyadic block, `1/2 ≤ x < 1`: then `dyad x = {1}`, so `fj` is `0` when
`j = 0` (coefficient `log 1 = 0`) and `1` when `1 ≤ j < 10` (coefficient `1`), giving
`‖fj‖² ≤ 1`. -/
theorem fj0_small_x_leaf_S9 (j : ℕ) (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (hj : j < 10) (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x < 1) :
    ‖fj (j + 1) x χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤ 1 := by
  have hdyad : dyad x = {1} := by
    ext n
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    have hfl : ⌊2 * x⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith : (0 : ℝ) ≤ 2 * x)]
      constructor
      · push_cast; linarith
      · push_cast; linarith
    rw [hfl]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx⟩
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, le_rfl⟩, by simpa using hx2⟩
  have hpow1 : ((1 : ℕ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) = 1 := by simp
  simp only [fj, hdyad, Finset.sum_singleton, hpow1, mul_one]
  by_cases hj0 : j = 0
  · subst j
    simp [aj]
  · have hne : j + 1 ≠ 1 := by omega
    have hle : j + 1 ≤ 10 := by omega
    have haj : aj (j + 1) 1 = 1 := by
      simp only [aj, if_neg hne, if_pos hle]
    rw [haj, one_mul]
    simp only [Nat.cast_one, map_one, norm_one, one_pow]
    norm_num

/-- Elementary algebra: a pointwise bound `‖fj‖ ≤ Kp (1 + ‖I‖)` with `‖I‖² ≤ C L J`
squares into the target bound with constant `2 Km² max C 1 + 1`. -/
private lemma fj0_sq_bound_S9 (x Kp Km C L J : ℝ) (_hx : 0 ≤ x)
    (hKp0 : 0 ≤ Kp) (hKpKm : Kp ≤ Km) (_hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hJ0 : 0 ≤ J)
    (hx2 : x ^ 2 ≤ C * L * J) :
    (Kp * (1 + x)) ^ 2 ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
  have hstep1 : (Kp * (1 + x)) ^ 2 ≤ Kp ^ 2 * (2 + 2 * x ^ 2) := by
    have h1 : (1 + x) ^ 2 ≤ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Kp)
    calc (Kp * (1 + x)) ^ 2 = Kp ^ 2 * (1 + x) ^ 2 := by ring
      _ ≤ Kp ^ 2 * (2 + 2 * x ^ 2) := this
  have hstep2 : Kp ^ 2 * (2 + 2 * x ^ 2) ≤ Km ^ 2 * (2 + 2 * C * L * J) := by
    have hKp2 : Kp ^ 2 ≤ Km ^ 2 := by
      have := mul_le_mul hKpKm hKpKm hKp0 (le_trans hKp0 hKpKm)
      nlinarith
    have hx22 : 2 + 2 * x ^ 2 ≤ 2 + 2 * C * L * J := by linarith
    exact mul_le_mul hKp2 hx22 (by positivity) (sq_nonneg Km)
  have hstep3 : Km ^ 2 * (2 + 2 * C * L * J) ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
    have hC1 : C ≤ max C 1 := le_max_left _ _
    have h1le : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    have hLJ0 : 0 ≤ L * J := mul_nonneg hL0 hJ0
    have hca : C * (L * J) ≤ max C 1 * (L * J) := mul_le_mul_of_nonneg_right hC1 hLJ0
    have h1 : (1 : ℝ) ≤ max C 1 * (L * J + 1) := by
      have hprod : 0 ≤ (max C 1 - 1) * (L * J) := mul_nonneg (sub_nonneg.mpr h1le) hLJ0
      nlinarith
    have hmid : 2 + 2 * C * L * J ≤ 2 * (max C 1 * (L * J + 1)) := by nlinarith
    have hKm2 : 0 ≤ Km ^ 2 := sq_nonneg Km
    calc Km ^ 2 * (2 + 2 * C * L * J) ≤ Km ^ 2 * (2 * (max C 1 * (L * J + 1))) :=
          mul_le_mul_of_nonneg_left hmid hKm2
      _ = (2 * Km ^ 2 * max C 1) * (L * J + 1) := by ring
      _ ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- Assembly of `fj0_pointwise_leaf_S9` from the five leaves: the small dyadic block is
elementary, and the main block uses the Perron-shift bound, Cauchy-Schwarz in `v`, and the
weighted kernel `L²` bound. -/
theorem fj0_pointwise_leaf_S9_split : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ, ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20) (χ : DirichletCharacter ℂ q) (t : ℝ), N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤ K * (Real.log N * (∫ v in Set.Ioc (-(N : ℝ)) N, ‖iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ) (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) + 1) := by
  intro c1 c2 c3
  obtain ⟨Kl, Nl, hl⟩ := fj0_perron_shift_log_leaf_S9 c1 c2 c3
  obtain ⟨Kc, Nc, hc⟩ := fj0_perron_shift_const_leaf_S9 c1 c2 c3
  obtain ⟨C, hC0, hker⟩ := fj0_kernel_l2_leaf_S9
  set Km : ℝ := max (max Kl Kc) 0 with hKmdef
  have hKm0 : 0 ≤ Km := le_max_right _ _
  have hKlKm : Kl ≤ Km := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKcKm : Kc ≤ Km := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨2 * Km ^ 2 * max C 1 + 1, max (max Nl Nc) 3, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hCond hj hχ ht
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hNl : Nl ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNc : Nc ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  set G : ℝ → ℂ := fun v : ℝ =>
      iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
        (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I) with hGdef
  set J : ℝ := ∫ v in Set.Ioc (-(N : ℝ)) N, ‖G v‖ ^ 2 / (1 + |v|) with hJdef
  have hJ0 : 0 ≤ J := by
    rw [hJdef]
    exact MeasureTheory.integral_nonneg (fun v => by positivity)
  have hGcont : Continuous G := by
    rw [hGdef]
    have hd := DirichletCharacter.differentiable_LFunction hχ
    have hcont : Continuous (iteratedDeriv (if j.val = 0 then 1 else 0)
        (DirichletCharacter.LFunction χ)) :=
      (hd.contDiff (n := ⊤)).continuous_iteratedDeriv _ (by simp)
    exact hcont.comp (by fun_prop)
  by_cases hx : 1 ≤ Nv j
  · have hKcont : Continuous (fun v : ℝ => (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))) := kernel_continuous_S9 (Nv j) hx
    set I : ℂ := ∫ v in Set.Ioc (-(N : ℝ)) N, (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) * G v with hIdef
    have hI2 : ‖I‖ ^ 2 ≤ C * L * J := by
      have hCS := fj0_cauchy_schwarz_leaf_S9 (N : ℝ)
        (fun v : ℝ => (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))) G hKcont hGcont
      have hKbound :
          (∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|)) ≤ C * L := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by linarith
        have hkn := hker N (Nv j) (by exact_mod_cast hN2) hx
        simpa [hLdef] using hkn
      have h1 : ‖I‖ ^ 2 ≤
          (∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|)) * J := by
        simpa [I, J] using hCS
      exact le_trans h1 (mul_le_mul_of_nonneg_right hKbound hJ0)
    have hmain : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤
        (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
      by_cases hj0 : j.val = 0
      · have hb := hl N A lam q Nv j χ t hNl hH hCond hj hj0 hχ ht hx
        have heq :
            (∫ v in Set.Ioc (-(N : ℝ)) N,
              (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
              iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
                (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)) = I := by
          simp [I, G]
        have hb' : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ≤
            max Kl 0 * (1 + ‖I‖) := by
          have hX0 : 0 ≤ 1 + ‖I‖ := by positivity
          rw [heq] at hb
          exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
        have hsq : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤
            (max Kl 0 * (1 + ‖I‖)) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
        exact le_trans hsq (fj0_sq_bound_S9 ‖I‖ (max Kl 0) Km C L J
          (norm_nonneg _) (le_max_right _ _) (max_le hKlKm hKm0) hC0 hL0 hJ0 hI2)
      · have hjpos : 1 ≤ j.val := by omega
        have hb := hc N A lam q Nv j χ t hNc hH hCond hj hjpos hχ ht hx
        have heq :
            (∫ v in Set.Ioc (-(N : ℝ)) N,
              (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
              iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
                (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)) = I := by
          simp [I, G]
        have hb' : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ≤
            max Kc 0 * (1 + ‖I‖) := by
          have hX0 : 0 ≤ 1 + ‖I‖ := by positivity
          rw [heq] at hb
          exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
        have hsq : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤
            (max Kc 0 * (1 + ‖I‖)) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
        exact le_trans hsq (fj0_sq_bound_S9 ‖I‖ (max Kc 0) Km C L J
          (norm_nonneg _) (le_max_right _ _) (max_le hKcKm hKm0) hC0 hL0 hJ0 hI2)
    simpa [hLdef, hJdef, hGdef] using hmain
  · have hxlt : Nv j < 1 := lt_of_not_ge hx
    have hhalf : (1 / 2 : ℝ) ≤ Nv j := hCond.1 j
    have hsmall := fj0_small_x_leaf_S9 j.val (Nv j) q χ t hj hhalf hxlt
    have hJ1 : (0 : ℝ) ≤ L * J := mul_nonneg hL0 hJ0
    have hK1 : (1 : ℝ) ≤ 2 * Km ^ 2 * max C 1 + 1 := by
      have hnonneg : (0 : ℝ) ≤ 2 * Km ^ 2 * max C 1 := by positivity
      linarith
    have hR : (1 : ℝ) ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
      have hb1 : (1 : ℝ) ≤ L * J + 1 := by linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by gcongr
    refine le_trans hsmall ?_
    simpa [hLdef, hJdef, hGdef] using hR

end

end LeanLab.Zhan1991
