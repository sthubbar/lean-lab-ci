/-
OPUS-HBZH, VERBATIM COPY. Proof of `fj0_kernel_l2_leaf_S9` of
`SPLIT_fj0_pointwise_leaf_S9.lean`. The statement uses only Mathlib, and the target's import
closure runs through `SPLIT_theorem2_1122.lean` and is not built on this machine, so this file
imports only Mathlib and copies the statement character for character.
Route: for a natural `m ≥ 1`, `I v ∫₀¹ m^{iuv} log m du = m^{iv} - 1`, so the kernel satisfies
`I v K(v) = a^{iv} - b^{iv}` with `a = ⌊2x⌋`, `b = ⌊x⌋`; hence `|K| ≤ 2/|v|` and
`|K| ≤ log a - log b ≤ a/b - 1 ≤ 2`, so `|K|² (1+|v|) ≤ 16/(1+|v|)`, whose integral over
`(-N, N]` is `2 log (1+N) ≤ 4 log N`. AI wrote this code.
-/
import Mathlib

namespace LeanLab.Zhan1991.HBZHCopy
open Finset Real MeasureTheory

noncomputable section

/-- The kernel, as in the target statement. -/
private def Kx (x v : ℝ) : ℂ :=
  (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))

private lemma cpow_nat_eq (m : ℕ) (hm : 1 ≤ m) (y : ℝ) :
    ((m : ℂ) ^ (Complex.I * (y : ℂ))) = Complex.exp (Complex.I * ((y * Real.log m : ℝ) : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Complex.cpow_def_of_ne_zero hm0, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  congr 1
  push_cast
  ring

/-- `I v ∫₀¹ m^{iuv} log m du = m^{iv} - 1`. -/
private lemma piece (m : ℕ) (hm : 1 ≤ m) (v : ℝ) :
    Complex.I * (v : ℂ) * (∫ u in (0 : ℝ)..1, ((m : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) *
      Complex.log (m : ℂ))) = (m : ℂ) ^ (Complex.I * (v : ℂ)) - 1 := by
  have hlog : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
  set c : ℂ := Complex.I * ((v * Real.log m : ℝ) : ℂ) with hc
  have hfun : (fun u : ℝ => (m : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (m : ℂ))
      = fun u : ℝ => Complex.exp (c * u) * ((Real.log m : ℝ) : ℂ) := by
    funext u
    rw [cpow_nat_eq m hm, hlog, hc]
    congr 2
    push_cast
    ring
  rw [hfun, intervalIntegral.integral_mul_const, cpow_nat_eq m hm v]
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

private lemma kernel_eq (x : ℝ) (hx : 1 ≤ x) (v : ℝ) :
    Complex.I * (v : ℂ) * Kx x v =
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
  unfold Kx
  rw [intervalIntegral.integral_sub (hcont _ ha1) (hcont _ hb1), mul_sub, piece _ ha1, piece _ hb1]
  ring

private lemma norm_cpow_I (m : ℕ) (hm : 1 ≤ m) (v : ℝ) :
    ‖((m : ℂ) ^ (Complex.I * (v : ℂ)))‖ = 1 := by
  rw [cpow_nat_eq m hm, mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma floor_le_three (x : ℝ) (hx : 1 ≤ x) : (⌊2 * x⌋₊ : ℝ) ≤ 3 * ⌊x⌋₊ := by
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
private lemma kernel_bound (x : ℝ) (hx : 1 ≤ x) (v : ℝ) : ‖Kx x v‖ * (1 + |v|) ≤ 4 := by
  have hb1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  have ha1 : 1 ≤ ⌊2 * x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  set a := ⌊2 * x⌋₊
  set b := ⌊x⌋₊
  have hab : (a : ℝ) ≤ 3 * b := floor_le_three x hx
  have hba : b ≤ a := Nat.floor_le_floor (by linarith)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have he := kernel_eq x hx v
  -- `|v| |K| ≤ 2`
  have h1 : |v| * ‖Kx x v‖ ≤ 2 := by
    have := congrArg norm he
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
    rw [this]
    calc ‖(a : ℂ) ^ (Complex.I * (v : ℂ)) - (b : ℂ) ^ (Complex.I * (v : ℂ))‖
        ≤ ‖(a : ℂ) ^ (Complex.I * (v : ℂ))‖ + ‖(b : ℂ) ^ (Complex.I * (v : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_cpow_I a ha1, norm_cpow_I b hb1]; norm_num
  -- `|K| ≤ 2`
  have hd : Real.log a - Real.log b ≤ 2 := by
    rw [← Real.log_div hapos.ne' hbpos.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hapos hbpos)
    have : (a : ℝ) / b ≤ 3 := by rw [div_le_iff₀ hbpos]; linarith
    linarith
  have hd0 : 0 ≤ Real.log a - Real.log b := by
    have := Real.log_le_log hbpos (by exact_mod_cast hba : (b : ℝ) ≤ a)
    linarith
  have h2 : ‖Kx x v‖ ≤ 2 := by
    by_cases hv : v = 0
    · subst hv
      unfold Kx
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
      rw [cpow_nat_eq a ha1, cpow_nat_eq b hb1] at this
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
      have : ‖Kx x v‖ ≤ Real.log a - Real.log b := le_of_mul_le_mul_left hle hvpos
      linarith
  nlinarith [abs_nonneg v, norm_nonneg (Kx x v)]

private lemma kernel_continuous (x : ℝ) (hx : 1 ≤ x) : Continuous (fun v : ℝ => Kx x v) := by
  unfold Kx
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

/-- `∫_{(-N, N]} 1/(1+|v|) = 2 log (1 + N)` for `N ≥ 0`. -/
private lemma integral_inv_one_add_abs (N : ℝ) (hN : 0 ≤ N) :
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

theorem fj0_kernel_l2_leaf_S9 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x : ℝ), 2 ≤ N → 1 ≤ x →
      ∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|) ≤ C * Real.log N := by
  refine ⟨64, by norm_num, ?_⟩
  intro N x hN hx
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  change ∫ v in Set.Ioc (-(N : ℝ)) N, ‖Kx x v‖ ^ 2 * (1 + |v|) ≤ 64 * Real.log N
  have hKc := kernel_continuous x hx
  have hf : IntegrableOn (fun v => ‖Kx x v‖ ^ 2 * (1 + |v|)) (Set.Ioc (-(N : ℝ)) N) :=
    ((by fun_prop : Continuous (fun v => ‖Kx x v‖ ^ 2 * (1 + |v|))).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hgc : Continuous (fun v : ℝ => 16 * (1 / (1 + |v|))) :=
    continuous_const.mul (Continuous.div continuous_const (by fun_prop) (fun v => by positivity))
  have hg : IntegrableOn (fun v : ℝ => 16 * (1 / (1 + |v|))) (Set.Ioc (-(N : ℝ)) N) :=
    (hgc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ v ∈ Set.Ioc (-(N : ℝ)) N, ‖Kx x v‖ ^ 2 * (1 + |v|) ≤ 16 * (1 / (1 + |v|)) := by
    intro v _
    have hw : 0 < 1 + |v| := by positivity
    have hb := kernel_bound x hx v
    have hK0 : 0 ≤ ‖Kx x v‖ * (1 + |v|) := by positivity
    have hsq : (‖Kx x v‖ * (1 + |v|)) ^ 2 ≤ 16 := by nlinarith
    rw [mul_one_div, le_div_iff₀ hw]
    nlinarith
  refine (setIntegral_mono_on hf hg measurableSet_Ioc hpt).trans ?_
  rw [integral_const_mul, integral_inv_one_add_abs (N : ℝ) (by linarith)]
  have h1 : 1 + (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h2 : Real.log (1 + N) ≤ 2 * Real.log N := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [show ((N : ℝ) ^ (2 : ℝ)) = (N : ℝ) ^ (2 : ℕ) by norm_cast]
    exact h1
  nlinarith

end

end LeanLab.Zhan1991.HBZHCopy

#print axioms LeanLab.Zhan1991.HBZHCopy.fj0_kernel_l2_leaf_S9
