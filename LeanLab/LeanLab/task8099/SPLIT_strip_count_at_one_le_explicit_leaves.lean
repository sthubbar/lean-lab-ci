import LeanLab.PNTPort.StrongPNT.Rectangle
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib

/-!
# Leaves of the two border steps of `HelfgottMajor/SPLIT_strip_count_at_one_le_explicit`

The rectangle argument principle for `strip_count_at_one_le_explicit` needs two facts on the
border of the box `[-1/4, 5/4] x [-3/2, 3/2]`: the logarithmic derivative of the `L`-function
is at most `0.5 log q + 11.7` there, and the `L`-function has no zero there.  Both are split
into the principal character case, where the pole-removed `LFunctionTrivChar₁` is used, and
the nonprincipal case.

These four case statements are the open input.  The parent file proves its two border
theorems from them by the case split on `chi = 1`, so the parent file itself carries no
`sorry`.  Paper step: H. A. Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4,
Section 4.6, the explicit height-one zero count of a primitive character.

AI wrote this Lean code.  Binary Goldbach is open.
-/
namespace LeanLab.task8099.SplitStripCount

open Complex Filter Topology MeasureTheory

/-- A rational upper bound for a fourth root, checked by raising it to the fourth power. -/
private theorem rpow_quarter_le_of_pow_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (h : x ≤ r ^ 4) : x ^ (1 / 4 : ℝ) ≤ r := by
  have h' := Real.rpow_le_rpow hx h (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine h'.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

/-- A lower bound for one real Euler-factor logarithmic derivative at `-1/4`. -/
private theorem log_div_quarter_sub_one_gt {x r A L : ℝ} (hx : 1 < x) (hr : 1 < r)
    (hroot : x ^ (1 / 4 : ℝ) ≤ r) (hA : 0 < A) (hlog : L ≤ Real.log x)
    (hnum : A * (r - 1) < L) : A < Real.log x / (x ^ (1 / 4 : ℝ) - 1) := by
  have hx' : (1 : ℝ) < x ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hx (by norm_num : (0 : ℝ) < 1 / 4)
  have hden : 0 < x ^ (1 / 4 : ℝ) - 1 := sub_pos.mpr hx'
  rw [lt_div_iff₀ hden]
  calc
    A * (x ^ (1 / 4 : ℝ) - 1) ≤ A * (r - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hroot 1) hA.le
    _ < L := hnum
    _ ≤ Real.log x := hlog


private theorem rpow_quarter_ge_of_pow_ge {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (h : r ^ 4 ≤ x) : r ≤ x ^ (1 / 4 : ℝ) := by
  have h' := Real.rpow_le_rpow (x := r ^ 4) (y := x) (z := (1 / 4 : ℝ)) (pow_nonneg hr 4) h (by norm_num)
  refine le_of_eq_of_le ?_ h'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

private theorem log_five_le : Real.log 5 ≤ 161 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  calc (5 : ℝ) ≤ ∑ i ∈ Finset.range 11, (161 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
    _ ≤ Real.exp (161 / 100) := Real.sum_le_exp_of_nonneg (by norm_num) _

private theorem log_seven_le : Real.log 7 ≤ 195 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  calc (7 : ℝ) ≤ ∑ i ∈ Finset.range 11, (195 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
    _ ≤ Real.exp (195 / 100) := Real.sum_le_exp_of_nonneg (by norm_num) _

private theorem log_eight_le : Real.log 8 ≤ 208 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  calc (8 : ℝ) ≤ ∑ i ∈ Finset.range 11, (208 / 100 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
    _ ≤ Real.exp (208 / 100) := Real.sum_le_exp_of_nonneg (by norm_num) _

private theorem log_eight_ge : (2 : ℝ) ≤ Real.log 8 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- Summability of `log n / n^(5/4)` by the majorant `8 / n^(9/8)`. -/
private theorem summable_log_five_quarter :
    Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ (5 / 4 : ℝ)) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(9 / 8 : ℝ))) := by
    have h := (Real.summable_nat_rpow_inv (p := (9 / 8 : ℝ))).mpr (by norm_num)
    refine h.congr (fun n => ?_)
    rw [eq_comm, Real.rpow_neg (Nat.cast_nonneg n)]
  have hmaj : Summable (fun n : ℕ => 8 * (n : ℝ) ^ (-(9 / 8 : ℝ))) := hbase.mul_left 8
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmaj
  · rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
      positivity
  · rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
      have hlog : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        have h1 := Real.log_le_rpow_div (le_of_lt hn) (by norm_num : (0 : ℝ) < 1 / 8)
        have h2 : (n : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by ring
        rwa [h2] at h1
      have h3 : (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ) := by
        rw [← Real.rpow_add hn]
        norm_num
      rw [h3]
      have hp1 : (0 : ℝ) < (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hn _
      have hp2 : (0 : ℝ) < (n : ℝ) ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos hn _
      have h5 : 8 * (n : ℝ) ^ (1 / 8 : ℝ) / ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ))
          = 8 * (n : ℝ) ^ (-(9 / 8 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hn)]
        field_simp
      calc Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ))
          ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) / ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ)) :=
            div_le_div_of_nonneg_right hlog (le_of_lt (mul_pos hp1 hp2))
        _ = 8 * (n : ℝ) ^ (-(9 / 8 : ℝ)) := h5

/-- Derivative of `log x · x^(-5/4)` on the positive axis. -/
private theorem hasDerivAt_log_mul_rpow_five_quarter (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y * y ^ (-(5 / 4 : ℝ)))
      (x ^ (-(9 / 4 : ℝ)) * (1 - (5 / 4) * Real.log x)) x := by
  have hL : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hP : HasDerivAt (fun y : ℝ => y ^ (-(5 / 4 : ℝ)))
      ((-(5 / 4 : ℝ)) * x ^ ((-(5 / 4 : ℝ)) - 1)) x :=
    Real.hasDerivAt_rpow_const (p := (-(5 / 4 : ℝ))) (Or.inl hx.ne')
  have h := hL.mul hP
  have eexp : ((-(5 / 4 : ℝ)) - 1) = -(9 / 4 : ℝ) := by norm_num
  have e1 : x⁻¹ * x ^ (-(5 / 4) : ℝ) = x ^ (-(9 / 4) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    norm_num
  rw [eexp] at h
  convert h using 1
  rw [e1]
  ring

/-- `log x / x^(5/4)` is antitone on `[10, ∞)`. -/
private theorem antitoneOn_log_five_quarter :
    AntitoneOn (fun x : ℝ => Real.log x / x ^ (5 / 4 : ℝ)) (Set.Ici 10) := by
  have hlog10 : (4 / 5 : ℝ) ≤ Real.log 10 := by
    have h8 := log_eight_ge
    have hle : Real.log 8 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hanti : AntitoneOn (fun x : ℝ => Real.log x * x ^ (-(5 / 4 : ℝ))) (Set.Ici 10) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 10) ?_ ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · refine Real.continuousOn_log.mono ?_
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hy10 : (10 : ℝ) ≤ y := hy
        linarith
      · exact ContinuousOn.rpow_const continuousOn_id
          (fun y hy => Or.inl (by have hy10 : (10 : ℝ) ≤ y := hy; linarith))
    · intro y hy
      have hy10 : (10 : ℝ) < y := by
        rw [interior_Ici] at hy
        exact hy
      exact ((hasDerivAt_log_mul_rpow_five_quarter y (by linarith)).differentiableAt).differentiableWithinAt
    · intro y hy
      have hy10 : (10 : ℝ) < y := by
        rw [interior_Ici] at hy
        exact hy
      have hlogy : (4 / 5 : ℝ) ≤ Real.log y :=
        le_trans hlog10 (Real.log_le_log (by norm_num) (le_of_lt hy10))
      have hpos : (0 : ℝ) < y := by linarith
      have hp : (0 : ℝ) < y ^ (-(9 / 4 : ℝ)) := Real.rpow_pos_of_pos hpos _
      rw [(hasDerivAt_log_mul_rpow_five_quarter y hpos).deriv]
      have hcoef : 1 - (5 / 4) * Real.log y ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) hcoef
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := by
    have : (10 : ℝ) ≤ x := hx
    linarith
  have hy0 : (0 : ℝ) < y := by
    have : (10 : ℝ) ≤ y := hy
    linarith
  show Real.log y / y ^ (5 / 4 : ℝ) ≤ Real.log x / x ^ (5 / 4 : ℝ)
  simp only [div_eq_mul_inv]
  rw [← Real.rpow_neg (le_of_lt hx0), ← Real.rpow_neg (le_of_lt hy0)]
  exact hanti hx hy hxy

private theorem nonneg_log_five_quarter {t : ℝ} (ht : t ∈ Set.Ioi (10 : ℝ)) :
    0 ≤ Real.log t / t ^ (5 / 4 : ℝ) := by
  have ht10 : (10 : ℝ) < t := ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hl8 : (0 : ℝ) < Real.log 8 := by linarith [log_eight_ge]
  have hl : (0 : ℝ) < Real.log t := lt_of_lt_of_le hl8
    (Real.log_le_log (by norm_num) (show (8 : ℝ) ≤ t by linarith))
  positivity

private theorem integrableOn_log_five_quarter :
    IntegrableOn (fun x : ℝ => Real.log x / x ^ (5 / 4 : ℝ)) (Set.Ioi 10) := by
  have hsum10 : Summable (fun n : ℕ =>
      Real.log ((n + 10 : ℕ) : ℝ) / (((n + 10 : ℕ)) : ℝ) ^ (5 / 4 : ℝ)) :=
    (summable_nat_add_iff 10).mpr summable_log_five_quarter
  exact _root_.AntitoneOn.integrableOn_Ioi_of_summable_comp_add antitoneOn_log_five_quarter
    hsum10 (fun t ht => nonneg_log_five_quarter (t := t) ht)

/-- The improper integral above ten is below `14.19`. -/
private theorem integral_Ioi_log_five_quarter_le :
    ∫ x in Set.Ioi (10 : ℝ), Real.log x / x ^ (5 / 4 : ℝ) ≤ 1419 / 100 := by
  have hA : ∀ x ∈ Set.Ici (10 : ℝ),
      HasDerivAt (fun y : ℝ => -(4 * Real.log y + 16) * y ^ (-(1 / 4 : ℝ)))
        (Real.log x / x ^ (5 / 4 : ℝ)) x := by
    intro x hx
    have hx10 : (10 : ℝ) ≤ x := hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hL : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x := Real.hasDerivAt_log hx0.ne'
    have hP : HasDerivAt (fun y : ℝ => y ^ (-(1 / 4 : ℝ)))
        ((-(1 / 4 : ℝ)) * x ^ ((-(1 / 4 : ℝ)) - 1)) x :=
      Real.hasDerivAt_rpow_const (p := (-(1 / 4 : ℝ))) (Or.inl hx0.ne')
    have h2L : HasDerivAt (fun y : ℝ => 4 * Real.log y + 16) (4 * x⁻¹) x :=
      (hL.const_mul 4).add_const 16
    have h := h2L.neg.mul hP
    have eexp : ((-(1 / 4 : ℝ)) - 1) = -(5 / 4 : ℝ) := by norm_num
    have e1 : x⁻¹ * x ^ (-(1 / 4) : ℝ) = x ^ (-(5 / 4) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]
      norm_num
    rw [eexp] at h
    convert h using 1
    rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hx0), ← e1]
    simp only [Pi.neg_apply]
    ring
  have htend : Tendsto (fun y : ℝ => -(4 * Real.log y + 16) * y ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (r := (1 / 4 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun y : ℝ => y ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hev : (fun y : ℝ => -(4 * Real.log y + 16) * y ^ (-(1 / 4) : ℝ))
        =ᶠ[atTop] fun y => (-4) * (Real.log y / y ^ (1 / 4 : ℝ)) - 16 * y ^ (-(1 / 4) : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [Real.rpow_neg (le_of_lt hy)]
      field_simp
      ring
    rw [Filter.tendsto_congr' hev]
    simpa using (h1.const_mul (-4)).sub (h2.const_mul 16)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hA integrableOn_log_five_quarter htend
  rw [hval]
  have e10 : (10 : ℝ) ^ (-(1 / 4) : ℝ) = ((10 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
  rw [e10]
  have hroot : (16 / 9 : ℝ) ≤ (10 : ℝ) ^ (1 / 4 : ℝ) := by
    apply rpow_quarter_ge_of_pow_ge <;> norm_num
  have hlog10 : Real.log 10 ≤ 2303148 / 1000000 := by
    have hmul : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [hmul]
    linarith [Real.log_two_lt_d9, log_five_le]
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [show (0 : ℝ) - (-(4 * Real.log 10 + 16) * ((10 : ℝ) ^ (1 / 4 : ℝ))⁻¹)
      = (4 * Real.log 10 + 16) / (10 : ℝ) ^ (1 / 4 : ℝ) by
    field_simp
    ring]
  rw [div_le_iff₀ hpos]
  nlinarith

/-- A single finite term in the logarithm head, bounded by a lower fourth root. -/
private theorem log_term_five_quarter_le {n r A L : ℝ} (hn : 1 < n) (hr : 0 < r)
    (hroot : r ≤ n ^ (1 / 4 : ℝ)) (hA : 0 < A) (hlog : Real.log n ≤ L)
    (hbound : L ≤ A * (n * r)) : Real.log n / n ^ (5 / 4 : ℝ) ≤ A := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hpow : (0 : ℝ) < n ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hden : (0 : ℝ) < n * n ^ (1 / 4 : ℝ) := mul_pos hn0 hpow
  have heq : n ^ (5 / 4 : ℝ) = n * n ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  rw [heq, div_le_iff₀ hden]
  calc Real.log n ≤ L := hlog
    _ ≤ A * (n * r) := hbound
    _ ≤ A * (n * n ^ (1 / 4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      exact mul_le_mul_of_nonneg_left hroot hn0.le

/-- The first eleven terms of the logarithm series are below `1.81`. -/
private theorem log_head_eleven_le :
    ∑ n ∈ Finset.range 11, Real.log n / (n : ℝ) ^ (5 / 4 : ℝ) ≤ 19 / 10 := by
  have h2 := log_term_five_quarter_le (n := 2) (r := 7 / 6) (A := 3 / 10) (L := 7 / 10)
    (by norm_num) (by norm_num) (by apply rpow_quarter_ge_of_pow_ge <;> norm_num)
    (by norm_num) (by linarith [Real.log_two_lt_d9]) (by norm_num)
  have h3 := log_term_five_quarter_le (n := 3) (r := 131 / 100) (A := 28 / 100) (L := 11 / 10)
    (by norm_num) (by norm_num) (by apply rpow_quarter_ge_of_pow_ge <;> norm_num)
    (by norm_num) (by linarith [Real.log_three_lt_d9]) (by norm_num)
  have h4 := log_term_five_quarter_le (n := 4) (r := 7 / 5) (A := 25 / 100) (L := 14 / 10)
    (by norm_num) (by norm_num) (by apply rpow_quarter_ge_of_pow_ge <;> norm_num)
    (by norm_num) (by
      have h : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [h]
      linarith [Real.log_two_lt_d9]) (by norm_num)
  have h5 := log_term_five_quarter_le (n := 5) (r := 149 / 100) (A := 22 / 100) (L := 161 / 100)
    (by norm_num) (by norm_num) (by apply rpow_quarter_ge_of_pow_ge <;> norm_num)
    (by norm_num) log_five_le (by norm_num)
  have h6 := log_term_five_quarter_le (n := 6) (r := 3 / 2) (A := 20 / 100) (L := 18 / 10)
    (by norm_num) (by norm_num) (by apply rpow_quarter_ge_of_pow_ge <;> norm_num)
    (by norm_num) (by
      have h : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      rw [h]
      linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]) (by norm_num)
  have h7 := log_term_five_quarter_le (n := 7) (r := 8 / 5) (A := 18 / 100) (L := 195 / 100)
    (by norm_num) (by norm_num) (by apply rpow_quarter_ge_of_pow_ge <;> norm_num)
    (by norm_num) log_seven_le (by norm_num)
  have h8 := log_term_five_quarter_le (n := 8) (r := 8 / 5) (A := 17 / 100) (L := 208 / 100)
    (by norm_num) (by norm_num) (by apply rpow_quarter_ge_of_pow_ge <;> norm_num)
    (by norm_num) log_eight_le (by norm_num)
  have h9 := log_term_five_quarter_le (n := 9) (r := 173 / 100) (A := 15 / 100) (L := 22 / 10)
    (by norm_num) (by norm_num) (by apply rpow_quarter_ge_of_pow_ge <;> norm_num)
    (by norm_num) (by
      have h : Real.log 9 = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [h]
      linarith [Real.log_three_lt_d9]) (by norm_num)
  have h10 := log_term_five_quarter_le (n := 10) (r := 16 / 9) (A := 14 / 100)
    (L := 2303148 / 1000000) (by norm_num) (by norm_num)
    (by apply rpow_quarter_ge_of_pow_ge <;> norm_num) (by norm_num) (by
      have h : Real.log 10 = Real.log 2 + Real.log 5 := by
        rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      rw [h]
      linarith [Real.log_two_lt_d9, log_five_le]) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Real.log_zero, Real.log_one, zero_div]
  norm_num only [Nat.cast_ofNat]
  linarith

/-- The whole logarithm series at `5/4` is below sixteen. -/
private theorem log_tsum_five_quarter_le :
    ∑' n : ℕ, Real.log n / (n : ℝ) ^ (5 / 4 : ℝ) ≤ 17 := by
  have htail : (∑' n : ℕ, Real.log (n + 11 : ℕ) / ((n + 11 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) ≤
      ∫ x in Set.Ioi (10 : ℝ), Real.log x / x ^ (5 / 4 : ℝ) := by
    have hanti := _root_.AntitoneOn.tsum_comp_add_le_integral 10 antitoneOn_log_five_quarter
      integrableOn_log_five_quarter (fun t ht => nonneg_log_five_quarter (t := t) ht)
    simpa [Nat.add_assoc] using hanti
  have hsplit := summable_log_five_quarter.sum_add_tsum_nat_add 11
  have hhead := log_head_eleven_le
  have hint := integral_Ioi_log_five_quarter_le
  linarith

/-- Convert a real Dirichlet series to its real power sum at `5/4`. -/
private theorem LSeries_one_five_quarter :
    LSeries (1 : ℕ → ℂ) (((5 / 4 : ℝ) : ℂ)) =
      Complex.ofReal (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) := by
  rw [Complex.ofReal_tsum]
  unfold LSeries
  congr 1
  ext n
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
  · simp only [LSeries.term_of_ne_zero hn, Complex.ofReal_div]
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_cast

/-- Convert the derivative Dirichlet series to its real logarithm power sum at `5/4`. -/
private theorem LSeries_logMul_one_five_quarter :
    LSeries (LSeries.logMul (1 : ℕ → ℂ)) (((5 / 4 : ℝ) : ℂ)) =
      Complex.ofReal (∑' n : ℕ, Real.log n / (n : ℝ) ^ (5 / 4 : ℝ)) := by
  have hcongr : LSeries (LSeries.logMul (1 : ℕ → ℂ)) (((5 / 4 : ℝ) : ℂ)) =
      LSeries (fun n : ℕ => ((Real.log n : ℝ) : ℂ)) (((5 / 4 : ℝ) : ℂ)) := by
    apply LSeries_congr
    intro n hn
    simp only [LSeries.logMul, Pi.one_apply, mul_one]
    exact (Complex.natCast_log (n := n)).symm
  rw [hcongr, Complex.ofReal_tsum]
  unfold LSeries
  congr 1
  ext n
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
  · simp only [LSeries.term_of_ne_zero hn, Complex.ofReal_div]
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_cast

/-- Zeta at `5/4` has norm at least four, by the integral comparison. -/
private theorem norm_zeta_five_quarter_ge_four :
    4 ≤ ‖riemannZeta (((5 / 4 : ℝ) : ℂ))‖ := by
  have hre : 1 < (((5 / 4 : ℝ) : ℂ)).re := by norm_num
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(5 / 4 : ℝ))) (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx1 : ((1 : ℕ) : ℝ) ≤ x := Set.mem_Ici.mp hx
    have hx1' : (1 : ℝ) ≤ x := by simpa only [Nat.cast_one] using hx1
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx1') hxy (by norm_num)
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) := by
    have h := (Real.summable_nat_rpow_inv (p := (5 / 4 : ℝ))).mpr (by norm_num)
    refine h.congr (fun n => ?_)
    rw [eq_comm, Real.rpow_neg (Nat.cast_nonneg n)]
  have hnn : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ t ^ (-(5 / 4 : ℝ)) := by
    intro t ht
    have ht1 : ((1 : ℕ) : ℝ) < t := Set.mem_Ioi.mp ht
    have ht1' : (1 : ℝ) < t := by simpa only [Nat.cast_one] using ht1
    exact Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one ht1'.le)) _
  have hlow := _root_.AntitoneOn.integral_le_tsum_comp_add 1 hanti hsum hnn
  have hint : (∫ t in Set.Ioi ((1 : ℕ) : ℝ), t ^ (-(5 / 4 : ℝ))) = 4 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  rw [hint] at hlow
  have hshift : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
    have hs := hsum.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0),
      inv_zero, zero_add, Real.rpow_neg (Nat.cast_nonneg _), one_div] at hs
    simp only [one_div, Real.rpow_neg (Nat.cast_nonneg _)]
    exact hs.symm
  rw [← hshift] at hlow
  rw [← LSeries_one_eq_riemannZeta hre, LSeries_one_five_quarter,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun n => div_nonneg zero_le_one
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)))]
  exact hlow

/-- The derivative of zeta at `5/4` has norm below sixteen. -/
private theorem norm_deriv_zeta_five_quarter_le :
    ‖deriv riemannZeta (((5 / 4 : ℝ) : ℂ))‖ ≤ 17 := by
  have hre : 1 < (((5 / 4 : ℝ) : ℂ)).re := by norm_num
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (((5 / 4 : ℝ) : ℂ)) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre
  have hEq : LSeries (1 : ℕ → ℂ) =ᶠ[𝓝 (((5 / 4 : ℝ) : ℂ))] riemannZeta := by
    filter_upwards [hU] with z hz using LSeries_one_eq_riemannZeta hz
  have hderiv : deriv riemannZeta (((5 / 4 : ℝ) : ℂ)) =
      -LSeries (LSeries.logMul (1 : ℕ → ℂ)) (((5 / 4 : ℝ) : ℂ)) := by
    rw [← hEq.deriv_eq]
    apply LSeries_deriv
    rw [LSeries.abscissaOfAbsConv_one]
    change (1 : EReal) < ((5 / 4 : ℝ) : EReal)
    exact_mod_cast (show (1 : ℝ) < 5 / 4 by norm_num)
  have hlognonneg : 0 ≤ ∑' n : ℕ, Real.log n / (n : ℝ) ^ (5 / 4 : ℝ) := by
    apply tsum_nonneg
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [hderiv, LSeries_logMul_one_five_quarter, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hlognonneg]
  exact log_tsum_five_quarter_le

/-- The logarithmic derivative of zeta at `5/4` has norm at most four. -/
private theorem norm_logDeriv_zeta_five_quarter_le_four :
    ‖logDeriv riemannZeta (((5 / 4 : ℝ) : ℂ))‖ ≤ 17 / 4 := by
  have hz : 0 < ‖riemannZeta (((5 / 4 : ℝ) : ℂ))‖ := by linarith [norm_zeta_five_quarter_ge_four]
  rw [logDeriv_apply, norm_div, div_le_iff₀ hz]
  have hd := norm_deriv_zeta_five_quarter_le
  have hz4 := norm_zeta_five_quarter_ge_four
  nlinarith

/-- The digamma value at `3/4`, from duplication and reflection. -/
private theorem digamma_three_quarter :
    Complex.digamma (3 / 4 : ℂ) =
      -3 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) + (Real.pi : ℂ) / 2 := by
  have hcot : Complex.cot ((Real.pi : ℂ) / 4) = 1 := by
    rw [Complex.cot_eq_cos_div_sin]
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    field_simp
  have hdup := Complex.digamma_two_mul (s := (1 / 4 : ℂ)) (by
    intro m h
    have hr := congrArg Complex.re h
    simp at hr
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    norm_num at hr
    linarith)
  have href := Complex.digamma_one_sub (s := (1 / 4 : ℂ)) (by
    intro n h
    have hr := congrArg Complex.re h
    simp at hr
    have hn : (4 * (n : ℝ)) = 1 := by linarith
    have hn' : 4 * n = 1 := by exact_mod_cast hn
    omega)
  norm_num at hdup href
  rw [show (Real.pi : ℂ) * (1 / 4) = (Real.pi : ℂ) / 4 by ring, hcot, mul_one] at href
  rw [Complex.digamma_one_half] at hdup
  field_simp at hdup
  have hq : (1 / 4 : ℂ).digamma = (3 / 4 : ℂ).digamma - (Real.pi : ℂ) := by
    rw [eq_sub_iff_add_eq]
    exact href.symm
  rw [hq] at hdup
  ring_nf at hdup
  calc
    (3 / 4 : ℂ).digamma =
        (Complex.log 2 * 2 + (3 / 4 : ℂ).digamma * 2 - (Real.pi : ℂ)) / 2 -
          Complex.log 2 + (Real.pi : ℂ) / 2 := by ring
    _ = (-(Complex.log 2 * 4) - (Real.eulerMascheroniConstant : ℂ) * 2) / 2 -
          Complex.log 2 + (Real.pi : ℂ) / 2 :=
      congrArg (fun z : ℂ => z / 2 - Complex.log 2 + (Real.pi : ℂ) / 2) hdup.symm
    _ = -3 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ) + (Real.pi : ℂ) / 2 := by
      ring

/-- The digamma value at `-1/4`, from the recurrence. -/
private theorem digamma_neg_quarter :
    Complex.digamma ((-1 / 4 : ℂ)) =
      4 - (Real.eulerMascheroniConstant : ℂ) + (Real.pi : ℂ) / 2 - 3 * Complex.log 2 := by
  have hrec := Complex.digamma_apply_add_one (s := (-1 / 4 : ℂ)) (by
    intro m h
    have hr := congrArg Complex.re h
    simp at hr
    have hn : (4 * (m : ℝ)) = 1 := by linarith
    have hn' : 4 * m = 1 := by exact_mod_cast hn
    omega)
  rw [show (-1 / 4 : ℂ) + 1 = (3 / 4 : ℂ) by ring] at hrec
  rw [show ((-1 / 4 : ℂ))⁻¹ = -4 by norm_num] at hrec
  rw [digamma_three_quarter] at hrec
  linear_combination -hrec

/-- Zeta does not vanish at `-1/4`: the functional equation reflects it to `5/4`. -/
private theorem zeta_neg_quarter_ne_zero : riemannZeta ((-1 / 4 : ℂ)) ≠ 0 := by
  intro hz
  have hfe := riemannZeta_one_sub (s := ((-1 / 4 : ℂ))) (by
    intro n h
    have hr := congrArg Complex.re h
    simp at hr
    have hn : (4 * (n : ℝ)) = 1 := by linarith
    have hn' : 4 * n = 1 := by exact_mod_cast hn
    omega) (by norm_num)
  have h5 : riemannZeta ((5 / 4 : ℂ)) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  rw [hz, mul_zero] at hfe
  norm_num at hfe
  change riemannZeta ((5 / 4 : ℂ)) = 0 at hfe
  exact h5 hfe

/-- A real fourth root as a complex power at `-1/4`. -/
private theorem cpow_neg_quarter (p : ℕ) :
    (p : ℂ) ^ (-((-1 / 4 : ℂ))) = (((p : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  rw [show -((-1 / 4 : ℂ)) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_natCast]
  exact (Complex.ofReal_cpow (Nat.cast_nonneg p) (1 / 4)).symm

/-- The derivative of `z ↦ b ^ (-z)` for a positive real base. -/
private theorem hasDerivAt_cpow_neg_real {b : ℝ} (hb : 0 < b) (w : ℂ) :
    HasDerivAt (fun z : ℂ => ((b : ℝ) : ℂ) ^ (-z))
      (-(Real.log b : ℂ) * ((b : ℝ) : ℂ) ^ (-w)) w := by
  have hbC : ((b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have heq : ∀ z : ℂ, Complex.exp (Complex.log ((b : ℝ) : ℂ) * (-z)) =
      ((b : ℝ) : ℂ) ^ (-z) := by
    intro z
    rw [Complex.cpow_def_of_ne_zero hbC]
  have hinner : HasDerivAt (fun z : ℂ => Complex.log ((b : ℝ) : ℂ) * (-z))
      (Complex.log ((b : ℝ) : ℂ) * (-1)) w := by
    simpa using (hasDerivAt_id w).neg.const_mul (Complex.log ((b : ℝ) : ℂ))
  have hexp := hinner.cexp
  rw [show (fun z : ℂ => Complex.exp (Complex.log ((b : ℝ) : ℂ) * (-z)))
      = fun z : ℂ => ((b : ℝ) : ℂ) ^ (-z) from funext heq] at hexp
  refine hexp.congr_deriv ?_
  rw [← heq w, ← Complex.ofReal_log hb.le]
  ring

/-- One Euler-factor logarithmic derivative at `-1/4`, written as a real number. -/
private theorem logDeriv_euler_neg_quarter (p : ℕ) (hp : 1 < p) :
    logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) (-1 / 4 : ℂ) =
      (((-(Real.log p * (p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) ^ (1 / 4 : ℝ) - 1)) : ℝ) : ℂ)) := by
  have hd := (hasDerivAt_cpow_neg_real (b := (p : ℝ)) (by exact_mod_cast (Nat.zero_lt_of_lt hp))
    (-1 / 4 : ℂ)).const_sub 1
  simp only [Complex.ofReal_natCast] at hd ⊢
  rw [logDeriv_apply, hd.deriv, cpow_neg_quarter]
  push_cast
  rw [show (1 : ℂ) - (((p : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
    -((((p : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) - 1) by ring, div_neg]
  ring

/-- The product formula for the pole-removed principal character at `-1/4`. -/
private theorem logDeriv_trivChar_neg_quarter (q : ℕ) [NeZero q] :
    logDeriv (DirichletCharacter.LFunctionTrivChar₁ q) ((-1 / 4 : ℂ)) =
      1 / ((-1 / 4 : ℂ) - 1) +
        (∑ p ∈ q.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z))
          ((-1 / 4 : ℂ))) +
        logDeriv riemannZeta ((-1 / 4 : ℂ)) := by
  let u : ℂ := (-1 / 4 : ℂ)
  have hu1 : u ≠ 1 := by norm_num [u]
  have hsub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hz : riemannZeta u ≠ 0 := by simpa [u] using zeta_neg_quarter_ne_zero
  have hP : (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-u))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hx : (1 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
      simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hp1
        (by norm_num : (0 : ℝ) < 1 / 4)
    rw [cpow_neg_quarter]
    exact sub_ne_zero.mpr (by exact_mod_cast hx.ne'.symm)
  have hprod : (fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) =
      ∏ p ∈ q.primeFactors, (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) := by
    funext z
    rw [Finset.prod_apply]
  have hdP : DifferentiableAt ℂ (fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) u := by
    rw [hprod]
    apply DifferentiableAt.finsetProd
    intro p hp
    exact ((hasDerivAt_cpow_neg_real (b := (p : ℝ))
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) u).const_sub 1).differentiableAt
  have hdz : DifferentiableAt ℂ riemannZeta u := differentiableAt_riemannZeta hu1
  have hfun : DirichletCharacter.LFunctionTrivChar₁ q =ᶠ[nhds u]
      (fun z : ℂ => (z - 1) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds hu1] with z hz
    simp only [Pi.mul_apply]
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz]
    ring
  have hid : logDeriv (fun z : ℂ => z - 1) u = 1 / (u - 1) := by
    simp [logDeriv_apply]
  calc
    logDeriv (DirichletCharacter.LFunctionTrivChar₁ q) u =
        logDeriv ((fun z : ℂ => (z - 1) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z)))
          * riemannZeta) u := (logDeriv_congr_nhds hfun).eq_of_nhds
    _ = logDeriv (fun z : ℂ => (z - 1) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) u +
        logDeriv riemannZeta u :=
      logDeriv_mul (f := fun z : ℂ => (z - 1) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z)))
        (g := riemannZeta) u (mul_ne_zero hsub hP) hz
        ((differentiableAt_id.sub_const 1).mul hdP) hdz
    _ = 1 / (u - 1) +
        (∑ p ∈ q.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) u) +
        logDeriv riemannZeta u := by
      change logDeriv ((fun z : ℂ => z - 1) *
        (fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z)))) u + logDeriv riemannZeta u = _
      rw [logDeriv_mul (f := fun z : ℂ => z - 1)
        (g := fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z)))
        u hsub hP (differentiableAt_id.sub_const 1) hdP]
      rw [hprod, logDeriv_prod (fun p hp => by
          have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
          have hx : (1 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
            simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hp1
              (by norm_num : (0 : ℝ) < 1 / 4)
          rw [cpow_neg_quarter]
          exact sub_ne_zero.mpr (by exact_mod_cast hx.ne'.symm)) (fun p hp => by
          exact ((hasDerivAt_cpow_neg_real (b := (p : ℝ))
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) u).const_sub 1).differentiableAt),
        hid]

/-- The real part of the zeta logarithmic derivative at `-1/4` is below `3.3`. -/
private theorem logDeriv_zeta_neg_quarter_re_lt :
    (logDeriv riemannZeta ((-1 / 4 : ℂ))).re < 35 / 10 := by
  have hsint : ∀ n : ℤ, ((-1 / 4 : ℂ)) ≠ n := by
    intro n h
    have hr := congrArg Complex.re h
    simp at hr
    have hn : (4 * (n : ℝ)) = -1 := by linarith
    have hn' : 4 * n = -1 := by exact_mod_cast hn
    omega
  have hfe := logDeriv_riemannZeta_one_sub (s := ((-1 / 4 : ℂ))) hsint
    zeta_neg_quarter_ne_zero
  have hs5 : 1 - ((-1 / 4 : ℂ)) = ((5 / 4 : ℂ)) := by norm_num
  rw [hs5, digamma_neg_quarter] at hfe
  have hre := congrArg Complex.re hfe
  have hlog : (Complex.log (2 * (Real.pi : ℂ))).re = Real.log (2 * Real.pi) := by
    rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact Complex.log_ofReal_re _
  have htan : Complex.tan ((Real.pi : ℂ) * ((-1 / 4 : ℂ)) / 2) =
      ((Real.tan (-Real.pi / 8) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * ((-1 / 4 : ℂ)) / 2 =
      ((-Real.pi / 8 : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_tan _).symm
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re] at hre
  rw [hlog, htan] at hre
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre
  have h5 : -(logDeriv riemannZeta (5 / 4 : ℂ)).re ≤ 17 / 4 := by
    have h5' := (neg_le_abs (logDeriv riemannZeta (((5 / 4 : ℝ) : ℂ))).re).trans
      ((Complex.abs_re_le_norm _).trans norm_logDeriv_zeta_five_quarter_le_four)
    convert h5' using 1 <;> norm_num
  have hlog2pi : Real.log (2 * Real.pi) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [he]
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1, Real.pi_lt_d2]
  have ht : 0 < Real.tan (Real.pi / 8) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have hlog2 : (Complex.log 2).re = Real.log 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.log_ofReal_re]
  have htanre : (Complex.tan (-(Real.pi : ℂ) / 8)).re = Real.tan (-Real.pi / 8) := by
    rw [show (-(Real.pi : ℂ)) / 8 = (Real.pi : ℂ) * (-1 / 4 : ℂ) / 2 by ring, htan]
    simp only [← Complex.ofReal_tan, Complex.ofReal_re]
  rw [hlog2, htanre, show -Real.pi / 8 = -(Real.pi / 8) by ring, Real.tan_neg] at hre
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hg := Real.eulerMascheroniConstant_lt_two_thirds
  have hl := Real.log_two_lt_d9
  have ht0 : Real.pi / 2 * -Real.tan (Real.pi / 8) ≤ 0 := by nlinarith [Real.pi_pos, ht]
  rw [hre]
  norm_num at *
  nlinarith only [h5, hlog2pi, ht0, hpi, hg, hl]

/-- A lower bound for the magnitude of one Euler-factor contribution. -/
private theorem euler_re_neg_quarter_lt {p : ℕ} {r A L : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hroot : (p : ℝ) ^ (1 / 4 : ℝ) ≤ r) (hA : 0 < A) (hlog : L ≤ Real.log p)
    (hnum : A * (r - 1) < L) :
    (logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) ((-1 / 4 : ℂ))).re < -A := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hbase := log_div_quarter_sub_one_gt hpR hr hroot hA hlog hnum
  have hx : (1 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hpR
      (by norm_num : (0 : ℝ) < 1 / 4)
  have hden : 0 < (p : ℝ) ^ (1 / 4 : ℝ) - 1 := sub_pos.mpr hx
  have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpR.le
  have hmul : Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 4 : ℝ) - 1) ≤
      Real.log (p : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) / ((p : ℝ) ^ (1 / 4 : ℝ) - 1) := by
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith
  rw [logDeriv_euler_neg_quarter p (by omega)]
  simp only [Complex.ofReal_re]
  linarith

/-- The elementary ratio estimate used for the finite logarithm lower bounds. -/
private theorem log_add_one_sub_ratio_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y + (1 - y / x) ≤ Real.log x := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', inv_div] at h
  linarith

/-- An upper logarithm bound from comparison with a power. -/
private theorem log_lt_mul_log_of_lt_pow {x b : ℝ} (n : ℕ) (hx : 0 < x) (h : x < b ^ n) :
    Real.log x < (n : ℝ) * Real.log b := by
  rw [← Real.log_pow]
  exact Real.log_lt_log hx h

/-- The gamma factor does not vanish on the positive real half-plane. -/
private theorem gammaFactor_ne_zero_of_re_pos_np {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hχ.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)

/-- The completed `L`-function is the ordinary one times its gamma factor. -/
private theorem completed_eq_L_mul_gf_np {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (h : s ≠ 0 ∨ q ≠ 1) (hΓ : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DirichletCharacter.completedLFunction χ s =
      χ.LFunction s * DirichletCharacter.gammaFactor χ s := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s h, div_mul_cancel₀ _ hΓ]

/-- A primitive character at a modulus other than one is nontrivial. -/
private theorem ne_one_of_primitive_np {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 := by
  intro h
  apply hq
  rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hχ
  exact hχ.symm

/-- The root number of a primitive character is nonzero. -/
private theorem rootNumber_ne_zero_np {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : DirichletCharacter.rootNumber χ ≠ 0 := by
  rcases eq_or_ne q 1 with rfl | hq
  · rw [DirichletCharacter.rootNumber_modOne]
    exact one_ne_zero
  have hne := ne_one_of_primitive_np hχ hq
  intro hroot
  have h := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [hroot, mul_zero, zero_mul] at h
  have h2 : DirichletCharacter.completedLFunction χ (2 : ℂ) = 0 := by
    convert h using 2 <;> ring
  have hΓ := gammaFactor_ne_zero_of_re_pos_np χ (s := (2 : ℂ)) (by norm_num)
  rw [completed_eq_L_mul_gf_np χ (Or.inr hq) hΓ] at h2
  exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
    (by norm_num)) hΓ h2

/-- The gamma factor is nonzero at `-1/4` for either parity. -/
private theorem gammaFactor_neg_quarter_ne_zero_np {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DirichletCharacter.gammaFactor χ (-1 / 4 : ℂ) ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def, Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have hr := congrArg Complex.re hn
    norm_num at hr
    have hnR : (8 : ℝ) * (n : ℝ) = 1 := by
      norm_num at hr ⊢
      linarith
    have hnN : 8 * n = 1 := by exact_mod_cast hnR
    omega
  · rw [ho.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)

/-- The gamma factor is differentiable wherever it is nonzero. -/
private theorem gf_diff_of_ne_np {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
  rcases χ.even_or_odd with he | ho
  · have e : DirichletCharacter.gammaFactor χ = fun s => ((Complex.Gammaℝ s)⁻¹)⁻¹ := by
      funext s
      rw [he.gammaFactor_def, inv_inv]
    rw [he.gammaFactor_def] at h
    rw [e]
    exact (Complex.differentiable_Gammaℝ_inv s).inv (inv_ne_zero h)
  · have e : DirichletCharacter.gammaFactor χ = fun s => ((Complex.Gammaℝ (s + 1))⁻¹)⁻¹ := by
      funext s
      rw [ho.gammaFactor_def, inv_inv]
    rw [ho.gammaFactor_def] at h
    rw [e]
    have hd : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gammaℝ (s + 1))⁻¹) s :=
      DifferentiableAt.comp (g := fun s : ℂ => (Complex.Gammaℝ s)⁻¹) s
        (Complex.differentiable_Gammaℝ_inv _) (differentiableAt_id.add_const 1)
    exact hd.inv (inv_ne_zero h)

/-- The logarithmic derivative of Deligne's real gamma factor. -/
private theorem logDeriv_Gammaℝ_np {s : ℂ} (hs : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv Complex.Gammaℝ s =
      -(Complex.log (Real.pi : ℂ)) / 2 + Complex.digamma (s / 2) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hP : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) s := by
    have h1 : HasDerivAt (fun s : ℂ => -s / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const (2 : ℂ)
    exact h1.const_cpow (Or.inl hpi)
  have hPne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  have hh : DifferentiableAt ℂ (fun s : ℂ => s / 2) s := differentiableAt_id.div_const 2
  have hGd : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma _ hs
  have hGne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hs
  have e : Complex.Gammaℝ =
      (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) * (Complex.Gamma ∘ fun s : ℂ => s / 2) := by
    funext s
    simp [Complex.Gammaℝ_def]
  have hdh : deriv (fun s : ℂ => s / 2) s = 1 / 2 := by
    have h : HasDerivAt (fun s : ℂ => s / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℂ)
    exact h.deriv
  rw [e, logDeriv_mul (f := fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
    (g := Complex.Gamma ∘ fun s : ℂ => s / 2) s hPne hGne hP.differentiableAt
    (hGd.comp s hh), logDeriv_comp (f := Complex.Gamma) (g := fun s : ℂ => s / 2) hGd hh,
    hdh, logDeriv_apply, hP.deriv, ← Complex.digamma_def]
  field_simp

/-- The gamma-factor logarithmic derivative, uniformly in the character's parity. -/
private theorem logDeriv_gammaFactor_parity_np {q : ℕ} {χ : DirichletCharacter ℂ q} (κ : ℕ)
    (hκ : (χ.Even ∧ κ = 0) ∨ (χ.Odd ∧ κ = 1)) (w : ℂ)
    (hw : ∀ m : ℕ, (w + (κ : ℂ)) / 2 ≠ -(m : ℂ)) :
    logDeriv (DirichletCharacter.gammaFactor χ) w =
      -(Complex.log (Real.pi : ℂ)) / 2 + Complex.digamma ((w + (κ : ℂ)) / 2) / 2 := by
  rcases hκ with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hf : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ :=
      funext h.gammaFactor_def
    rw [hf]
    simp only [Nat.cast_zero, Complex.ofReal_zero, add_zero] at hw ⊢
    exact logDeriv_Gammaℝ_np hw
  · have hf : DirichletCharacter.gammaFactor χ = fun s => Complex.Gammaℝ (s + 1) :=
      funext h.gammaFactor_def
    rw [hf, logDeriv_apply, deriv_comp_add_const, ← logDeriv_apply]
    push_cast at hw ⊢
    exact logDeriv_Gammaℝ_np hw


/-- The primitive-character functional equation in logarithmic-derivative form at `-1/4`. -/
private theorem logDeriv_fe_neg_quarter_np {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    deriv χ.LFunction (-1 / 4 : ℂ) / χ.LFunction (-1 / 4 : ℂ) =
      -(Real.log q : ℂ) - logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (5 / 4 : ℂ)
        - logDeriv (DirichletCharacter.gammaFactor χ) (-1 / 4 : ℂ)
        - logDeriv (χ⁻¹).LFunction (5 / 4 : ℂ) := by
  set s0 : ℂ := -1 / 4 with hs0
  have h1s : 1 - s0 = 5 / 4 := by rw [hs0]; norm_num
  have hre0 : s0.re = -1 / 4 := by simp [hs0]
  have hs0ne : s0 ≠ 0 := by
    intro e
    rw [e] at hre0
    norm_num at hre0
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  set A : ℂ → ℂ := fun s =>
    DirichletCharacter.rootNumber χ * (q : ℂ) ^ ((1 - s) - 1 / 2) with hA
  set ref : ℂ → ℂ := fun s => 1 - s with href
  set B : ℂ → ℂ := DirichletCharacter.gammaFactor χ⁻¹ ∘ ref with hB
  set Cc : ℂ → ℂ := (χ⁻¹).LFunction ∘ ref with hCc
  have hev : χ.LFunction =ᶠ[nhds s0]
      A * B * Cc / DirichletCharacter.gammaFactor χ := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show s0.re < 0 by rw [hre0]; norm_num)] with s hs
    have hs : s.re < 0 := hs
    have hsne : s ≠ 0 := by
      intro e
      rw [e] at hs
      simp at hs
    have hr1 : 0 < (1 - s).re := by simp; linarith
    have h1ne : 1 - s ≠ 0 := by
      intro e
      rw [e] at hr1
      simp at hr1
    have hfe := hχ.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hsne), hfe,
      completed_eq_L_mul_gf_np χ⁻¹ (Or.inl h1ne) (gammaFactor_ne_zero_of_re_pos_np χ⁻¹ hr1)]
    simp only [Pi.mul_apply, Pi.div_apply, hA, hB, hCc, href, Function.comp_apply]
    ring
  have hr1 : 0 < (1 - s0).re := by
    rw [Complex.sub_re, Complex.one_re, hre0]
    norm_num
  have hrefd : DifferentiableAt ℂ ref s0 := (differentiableAt_const _).sub differentiableAt_id
  have hderef : deriv ref s0 = -1 := by
    have hd : HasDerivAt ref (-1) s0 := by
      simpa using (hasDerivAt_id s0).const_sub (1 : ℂ)
    exact hd.deriv
  have hgfi := gammaFactor_ne_zero_of_re_pos_np χ⁻¹ hr1
  have hgfid : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ⁻¹) (ref s0) :=
    gf_diff_of_ne_np χ⁻¹ hgfi
  have hL1 : (1 - s0) ≠ 1 := by
    intro e
    apply hs0ne
    linear_combination -e
  have hLi : (χ⁻¹).LFunction (ref s0) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inr hL1)
      (by show 1 ≤ (1 - s0).re; rw [Complex.sub_re, Complex.one_re, hre0]; norm_num)
  have hLid : DifferentiableAt ℂ (χ⁻¹).LFunction (ref s0) :=
    DirichletCharacter.differentiableAt_LFunction χ⁻¹ _ (Or.inl hL1)
  have hgf0 := gammaFactor_neg_quarter_ne_zero_np χ
  have hgf0d := gf_diff_of_ne_np χ hgf0
  have hAne : A s0 ≠ 0 := mul_ne_zero (rootNumber_ne_zero_np hχ)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
  have hAd : HasDerivAt A (DirichletCharacter.rootNumber χ *
      ((q : ℂ) ^ ((1 - s0) - 1 / 2) * Complex.log q * (-1))) s0 := by
    have h1 : HasDerivAt (fun s : ℂ => (1 - s) - 1 / 2) (-1) s0 := by
      simpa using ((hasDerivAt_id s0).const_sub (1 : ℂ)).sub_const (1 / 2 : ℂ)
    exact (h1.const_cpow (Or.inl hq0)).const_mul _
  have hBne : B s0 ≠ 0 := hgfi
  have hCne : Cc s0 ≠ 0 := hLi
  have hBd : DifferentiableAt ℂ B s0 := hgfid.comp s0 hrefd
  have hCd : DifferentiableAt ℂ Cc s0 := hLid.comp s0 hrefd
  have hlogA : logDeriv A s0 = -(Real.log q : ℂ) := by
    rw [logDeriv_apply, hAd.deriv, Complex.natCast_log]
    simp only [hA]
    have hc : (q : ℂ) ^ ((1 - s0) - 1 / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
    rw [div_eq_iff (mul_ne_zero (rootNumber_ne_zero_np hχ) hc)]
    ring
  rw [← logDeriv_apply, (logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_div (f := A * B * Cc) (g := DirichletCharacter.gammaFactor χ) s0
      (mul_ne_zero (mul_ne_zero hAne hBne) hCne) hgf0
      ((hAd.differentiableAt.mul hBd).mul hCd) hgf0d,
    logDeriv_mul (f := A * B) (g := Cc) s0 (mul_ne_zero hAne hBne) hCne
      (hAd.differentiableAt.mul hBd) hCd,
    logDeriv_mul (f := A) (g := B) s0 hAne hBne hAd.differentiableAt hBd, hlogA,
    hB, hCc, logDeriv_comp hgfid hrefd, logDeriv_comp hLid hrefd, hderef]
  simp only [href, h1s]
  ring


/-- Convert the von Mangoldt series at `5/4` to its real power sum. -/
private theorem LSeries_vonMangoldt_five_quarter_np :
    LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (((5 / 4 : ℝ) : ℂ)) =
      Complex.ofReal (∑' n : ℕ,
        (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) := by
  rw [Complex.ofReal_tsum]
  unfold LSeries
  congr 1
  ext n
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
  · simp only [LSeries.term_of_ne_zero hn, Complex.ofReal_div]
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_cast

/-- The absolute von Mangoldt series at `5/4` is its nonnegative real sum. -/
private theorem tsum_norm_vonMangoldt_five_quarter_np :
    (∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
      (((5 / 4 : ℝ) : ℂ)) n‖) =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ) := by
  apply tsum_congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_re]

/-- The absolute von Mangoldt sum is the norm of zeta's logarithmic derivative. -/
private theorem tsum_norm_vonMangoldt_eq_norm_logDeriv_zeta_np :
    (∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
      (((5 / 4 : ℝ) : ℂ)) n‖) = ‖logDeriv riemannZeta (((5 / 4 : ℝ) : ℂ))‖ := by
  have hre : 1 < (((5 / 4 : ℝ) : ℂ)).re := by norm_num
  have hnonneg : 0 ≤ ∑' n : ℕ,
      (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ) := by
    apply tsum_nonneg
    intro n
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [logDeriv_apply, ← norm_neg, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre,
    LSeries_vonMangoldt_five_quarter_np, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hnonneg]
  exact tsum_norm_vonMangoldt_five_quarter_np

/-- Every character's logarithmic derivative at `5/4` is bounded by the zeta bound. -/
private theorem norm_logDeriv_L_five_quarter_le_np {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : ‖logDeriv χ.LFunction (5 / 4 : ℂ)‖ ≤ 17 / 4 := by
  have hre : 1 < (5 / 4 : ℂ).re := by norm_num
  have hsum : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
      (5 / 4 : ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have hsumN : Summable fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 : ℂ) n‖ :=
    summable_norm_iff.mpr hsum
  have hconv : -deriv χ.LFunction (5 / 4 : ℂ) / χ.LFunction (5 / 4 : ℂ) =
      LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 : ℂ) := by
    have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
    rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
    convert h.symm using 3
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have hpt : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        (5 / 4 : ℂ) n‖ ≤
      ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 : ℂ) n‖ := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs with hn
    · exact le_rfl
    · gcongr
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
  have hsum2 : Summable fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        (5 / 4 : ℂ) n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsumN
  rw [logDeriv_apply, ← norm_neg, ← neg_div, hconv, LSeries]
  calc
    ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        (5 / 4 : ℂ) n‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
          (5 / 4 : ℂ) n‖ := norm_tsum_le_tsum_norm hsum2
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
          (5 / 4 : ℂ) n‖ := hsum2.tsum_le_tsum hpt hsumN
    _ = ‖logDeriv riemannZeta (((5 / 4 : ℝ) : ℂ))‖ := by
      convert tsum_norm_vonMangoldt_eq_norm_logDeriv_zeta_np using 1 <;> norm_num
    _ ≤ 17 / 4 := norm_logDeriv_zeta_five_quarter_le_four


/-- Lower bound for the reflected logarithmic derivative, with the exact fixed gamma constant. -/
private theorem logDeriv_neg_quarter_lower_of_parity_np {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (κ : ℕ)
    (hκ : (χ.Even ∧ κ = 0) ∨ (χ.Odd ∧ κ = 1))
    (hκi : (χ⁻¹.Even ∧ κ = 0) ∨ (χ⁻¹.Odd ∧ κ = 1))
    (hw0 : ∀ m : ℕ, ((-1 / 4 : ℂ) + (κ : ℂ)) / 2 ≠ -(m : ℂ))
    (hw1 : ∀ m : ℕ, ((5 / 4 : ℂ) + (κ : ℂ)) / 2 ≠ -(m : ℂ)) :
    Real.log q - (‖Complex.log (Real.pi : ℂ)‖ +
      (‖Complex.digamma (((-1 / 4 : ℂ) + (κ : ℂ)) / 2)‖ +
        ‖Complex.digamma (((5 / 4 : ℂ) + (κ : ℂ)) / 2)‖) / 2 + 17 / 4) ≤
      ‖logDeriv χ.LFunction (-1 / 4 : ℂ)‖ := by
  have hfe := logDeriv_fe_neg_quarter_np hχ
  rw [← logDeriv_apply] at hfe
  have hg0 := logDeriv_gammaFactor_parity_np κ hκ (-1 / 4 : ℂ) hw0
  have hg1 := logDeriv_gammaFactor_parity_np κ hκi (5 / 4 : ℂ) hw1
  have hre := congrArg Complex.re hfe
  simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re] at hre
  have hnorm (w : ℂ) :
      ‖-(Complex.log (Real.pi : ℂ)) / 2 + Complex.digamma ((w + (κ : ℂ)) / 2) / 2‖ ≤
        (‖Complex.log (Real.pi : ℂ)‖ + ‖Complex.digamma ((w + (κ : ℂ)) / 2)‖) / 2 := by
    calc
      _ ≤ ‖-(Complex.log (Real.pi : ℂ)) / 2‖ +
          ‖Complex.digamma ((w + (κ : ℂ)) / 2) / 2‖ := norm_add_le _ _
      _ = (‖Complex.log (Real.pi : ℂ)‖ + ‖Complex.digamma ((w + (κ : ℂ)) / 2)‖) / 2 := by
        rw [norm_div, norm_div, norm_neg, Complex.norm_ofNat]
        ring
  have hg0n : ‖logDeriv (DirichletCharacter.gammaFactor χ) (-1 / 4 : ℂ)‖ ≤
      (‖Complex.log (Real.pi : ℂ)‖ +
        ‖Complex.digamma (((-1 / 4 : ℂ) + (κ : ℂ)) / 2)‖) / 2 := by
    rw [hg0]
    exact hnorm _
  have hg1n : ‖logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (5 / 4 : ℂ)‖ ≤
      (‖Complex.log (Real.pi : ℂ)‖ +
        ‖Complex.digamma (((5 / 4 : ℂ) + (κ : ℂ)) / 2)‖) / 2 := by
    rw [hg1]
    exact hnorm _
  have htail := norm_logDeriv_L_five_quarter_le_np χ⁻¹
  have hmain := (neg_le_abs (logDeriv χ.LFunction (-1 / 4 : ℂ)).re).trans
    (Complex.abs_re_le_norm _)
  have hg0re := (neg_le_abs (logDeriv (DirichletCharacter.gammaFactor χ) (-1 / 4 : ℂ)).re).trans
    (Complex.abs_re_le_norm _)
  have hg1re := (neg_le_abs (logDeriv (DirichletCharacter.gammaFactor χ⁻¹) (5 / 4 : ℂ)).re).trans
    (Complex.abs_re_le_norm _)
  have htailre := (neg_le_abs (logDeriv (χ⁻¹).LFunction (5 / 4 : ℂ)).re).trans
    (Complex.abs_re_le_norm _)
  linarith

/-- The nonprincipal border bound is false as stated. -/
private theorem not_border_norm_logDeriv_le_nonprincipal :
    ¬ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 →
      ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
        ‖logDeriv (DirichletCharacter.LFunction χ) u‖ ≤ 0.5 * Real.log q + 11.7 := by
  intro h
  have main : ∀ (K₀ K₁ : ℝ),
      K₀ = (‖Complex.log (Real.pi : ℂ)‖ +
        (‖Complex.digamma (((-1 / 4 : ℂ) + (0 : ℂ)) / 2)‖ +
          ‖Complex.digamma (((5 / 4 : ℂ) + (0 : ℂ)) / 2)‖) / 2 + 17 / 4) →
      K₁ = (‖Complex.log (Real.pi : ℂ)‖ +
        (‖Complex.digamma (((-1 / 4 : ℂ) + (1 : ℂ)) / 2)‖ +
          ‖Complex.digamma (((5 / 4 : ℂ) + (1 : ℂ)) / 2)‖) / 2 + 17 / 4) → False := by
    intro K₀ K₁ hK₀ hK₁
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes
      (max 3 (Nat.ceil (Real.exp (2 * (max K₀ K₁ + 11.7) + 1))))
    have hp3 : 3 ≤ p := le_trans (le_max_left _ _) hpN
    have hceil : Real.exp (2 * (max K₀ K₁ + 11.7) + 1) ≤ (p : ℝ) := by
      have hN' : Nat.ceil (Real.exp (2 * (max K₀ K₁ + 11.7) + 1)) ≤ p :=
        le_trans (le_max_right _ _) hpN
      exact (Nat.le_ceil _).trans (by exact_mod_cast hN')
    have hlog : 2 * (max K₀ K₁ + 11.7) + 1 ≤ Real.log p := by
      have hl := Real.log_le_log (Real.exp_pos (2 * (max K₀ K₁ + 11.7) + 1)) hceil
      rw [Real.log_exp] at hl
      exact hl
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Fact (2 < p) := ⟨by omega⟩
    obtain ⟨χ, hχa⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (R := ℂ) (n := p) (a := (-1 : ZMod p)) ZMod.neg_one_ne_one
    have hχ1 : χ ≠ 1 := by
      intro ht
      apply hχa
      rw [ht]
      exact MulChar.one_apply (isUnit_neg_one (α := ZMod p))
    have hcond : χ.conductor ≠ 1 := by
      intro hc
      exact hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc)
    have hprim : χ.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def]
      rcases (Nat.dvd_prime hp).mp (DirichletCharacter.conductor_dvd_level χ) with hc | hc
      · exact absurd hc hcond
      · exact hc
    have hb := h p χ hprim hχ1 ((-1 / 4 : ℂ)) (by
      norm_num [RectangleBorder, Complex.mem_reProdIm, Set.uIcc_of_le])
    rcases χ.even_or_odd with he | ho
    · have hei : χ⁻¹.Even := by
        change χ⁻¹ (-1) = 1
        rw [MulChar.inv_apply_eq_inv', he]
        simp
      have hw0 : ∀ m : ℕ, ((-1 / 4 : ℂ) + (0 : ℂ)) / 2 ≠ -(m : ℂ) := by
        intro m hm
        have hr := congrArg Complex.re hm
        simp at hr
        have hn0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        norm_num at hr
        have hnR : (8 : ℝ) * (m : ℝ) = 1 := by linarith
        have hnN : 8 * m = 1 := by exact_mod_cast hnR
        omega
      have hw1 : ∀ m : ℕ, ((5 / 4 : ℂ) + (0 : ℂ)) / 2 ≠ -(m : ℂ) := by
        intro m hm
        have hr := congrArg Complex.re hm
        simp at hr
        have hn0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        norm_num at hr
        linarith
      have hl := logDeriv_neg_quarter_lower_of_parity_np hprim 0
        (Or.inl ⟨he, rfl⟩) (Or.inl ⟨hei, rfl⟩)
        (by simpa only [Nat.cast_zero] using hw0) (by simpa only [Nat.cast_zero] using hw1)
      norm_num only [Nat.cast_zero] at hl
      have hstrict : 2 * (K₀ + 11.7) + 1 ≤ Real.log p := by
        have hm : K₀ ≤ max K₀ K₁ := le_max_left _ _
        linarith
      rw [hK₀] at hstrict
      norm_num only [Nat.cast_zero] at hstrict hl
      linarith
    · have hoi : χ⁻¹.Odd := by
        change χ⁻¹ (-1) = -1
        rw [MulChar.inv_apply_eq_inv', ho]
        simp
      have hw0 : ∀ m : ℕ, ((-1 / 4 : ℂ) + (1 : ℂ)) / 2 ≠ -(m : ℂ) := by
        intro m hm
        have hr := congrArg Complex.re hm
        simp at hr
        have hn0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        norm_num at hr
        linarith
      have hw1 : ∀ m : ℕ, ((5 / 4 : ℂ) + (1 : ℂ)) / 2 ≠ -(m : ℂ) := by
        intro m hm
        have hr := congrArg Complex.re hm
        simp at hr
        have hn0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        norm_num at hr
        linarith
      have hl := logDeriv_neg_quarter_lower_of_parity_np hprim 1
        (Or.inr ⟨ho, rfl⟩) (Or.inr ⟨hoi, rfl⟩)
        (by simpa only [Nat.cast_one] using hw0) (by simpa only [Nat.cast_one] using hw1)
      norm_num only [Nat.cast_one] at hl
      have hstrict : 2 * (K₁ + 11.7) + 1 ≤ Real.log p := by
        have hm : K₁ ≤ max K₀ K₁ := le_max_right _ _
        linarith
      rw [hK₁] at hstrict
      norm_num only [Nat.cast_one] at hstrict hl
      linarith
  exact main
    (‖Complex.log (Real.pi : ℂ)‖ +
      (‖Complex.digamma (((-1 / 4 : ℂ) + (0 : ℂ)) / 2)‖ +
        ‖Complex.digamma (((5 / 4 : ℂ) + (0 : ℂ)) / 2)‖) / 2 + 17 / 4)
    (‖Complex.log (Real.pi : ℂ)‖ +
      (‖Complex.digamma (((-1 / 4 : ℂ) + (1 : ℂ)) / 2)‖ +
        ‖Complex.digamma (((5 / 4 : ℂ) + (1 : ℂ)) / 2)‖) / 2 + 17 / 4)
    rfl rfl


/-- The explicit principal counterexample at `q = 9699690` and `u = -1/4`. -/
private theorem principal_counterexample :
    21 < ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ 9699690) ((-1 / 4 : ℂ))‖ ∧
      Real.log (9699690 : ℝ) < 182 / 10 := by
  have hpf : (9699690 : ℕ).primeFactors = {2, 3, 5, 7, 11, 13, 17, 19} := by
    decide +kernel
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), h4]
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 9 by norm_num, Real.log_mul (by norm_num) (by norm_num), h9]
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog5 : 2 * Real.log 2 + 1 / 5 ≤ Real.log 5 := by
    have h := log_add_one_sub_ratio_le (x := (5 : ℝ)) (y := (4 : ℝ)) (by norm_num) (by norm_num)
    rw [h4] at h
    norm_num at h ⊢
    exact h
  have hlog7 : Real.log 2 + Real.log 3 + 1 / 7 ≤ Real.log 7 := by
    have h := log_add_one_sub_ratio_le (x := (7 : ℝ)) (y := (6 : ℝ)) (by norm_num) (by norm_num)
    rw [h6] at h
    norm_num at h ⊢
    linarith
  have hlog11 : 2 * Real.log 3 + 2 / 11 ≤ Real.log 11 := by
    have h := log_add_one_sub_ratio_le (x := (11 : ℝ)) (y := (9 : ℝ)) (by norm_num) (by norm_num)
    rw [h9] at h
    norm_num at h ⊢
    linarith
  have hlog13 : 2 * Real.log 2 + Real.log 3 + 1 / 13 ≤ Real.log 13 := by
    have h := log_add_one_sub_ratio_le (x := (13 : ℝ)) (y := (12 : ℝ)) (by norm_num) (by norm_num)
    rw [h12] at h
    norm_num at h ⊢
    linarith
  have hlog17 : 4 * Real.log 2 + 1 / 17 ≤ Real.log 17 := by
    have h := log_add_one_sub_ratio_le (x := (17 : ℝ)) (y := (16 : ℝ)) (by norm_num) (by norm_num)
    rw [h16] at h
    norm_num at h ⊢
    linarith
  have hlog19 : Real.log 2 + 2 * Real.log 3 + 1 / 19 ≤ Real.log 19 := by
    have h := log_add_one_sub_ratio_le (x := (19 : ℝ)) (y := (18 : ℝ)) (by norm_num) (by norm_num)
    rw [h18] at h
    norm_num at h ⊢
    linarith
  have h2 := euler_re_neg_quarter_lt (p := 2) (r := 6 / 5) (A := 346 / 100) (L := Real.log 2)
    (by norm_num) (by norm_num) (by apply rpow_quarter_le_of_pow_le <;> norm_num)
    (by norm_num) le_rfl (by nlinarith [Real.log_two_gt_d9])
  have h3 := euler_re_neg_quarter_lt (p := 3) (r := 4 / 3) (A := 329 / 100) (L := Real.log 3)
    (by norm_num) (by norm_num) (by apply rpow_quarter_le_of_pow_le <;> norm_num)
    (by norm_num) le_rfl (by nlinarith [Real.log_three_gt_d9])
  have h5 := euler_re_neg_quarter_lt (p := 5) (r := 3 / 2) (A := 317 / 100)
    (L := 2 * Real.log 2 + 1 / 5) (by norm_num) (by norm_num)
    (by apply rpow_quarter_le_of_pow_le <;> norm_num) (by norm_num) hlog5
    (by nlinarith [Real.log_two_gt_d9])
  have h7 := euler_re_neg_quarter_lt (p := 7) (r := 5 / 3) (A := 29 / 10)
    (L := Real.log 2 + Real.log 3 + 1 / 7) (by norm_num) (by norm_num)
    (by apply rpow_quarter_le_of_pow_le <;> norm_num) (by norm_num) hlog7
    (by nlinarith [Real.log_two_gt_d9, Real.log_three_gt_d9])
  have h11 := euler_re_neg_quarter_lt (p := 11) (r := 37 / 20) (A := 279 / 100)
    (L := 2 * Real.log 3 + 2 / 11) (by norm_num) (by norm_num)
    (by apply rpow_quarter_le_of_pow_le <;> norm_num) (by norm_num) hlog11
    (by nlinarith [Real.log_three_gt_d9])
  have h13 := euler_re_neg_quarter_lt (p := 13) (r := 19 / 10) (A := 284 / 100)
    (L := 2 * Real.log 2 + Real.log 3 + 1 / 13) (by norm_num) (by norm_num)
    (by apply rpow_quarter_le_of_pow_le <;> norm_num) (by norm_num) hlog13
    (by nlinarith [Real.log_two_gt_d9, Real.log_three_gt_d9])
  have h17 := euler_re_neg_quarter_lt (p := 17) (r := 41 / 20) (A := 269 / 100)
    (L := 4 * Real.log 2 + 1 / 17) (by norm_num) (by norm_num)
    (by apply rpow_quarter_le_of_pow_le <;> norm_num) (by norm_num) hlog17
    (by nlinarith [Real.log_two_gt_d9])
  have h19 := euler_re_neg_quarter_lt (p := 19) (r := 21 / 10) (A := 267 / 100)
    (L := Real.log 2 + 2 * Real.log 3 + 1 / 19) (by norm_num) (by norm_num)
    (by apply rpow_quarter_le_of_pow_le <;> norm_num) (by norm_num) hlog19
    (by nlinarith [Real.log_two_gt_d9, Real.log_three_gt_d9])
  have hprod := logDeriv_trivChar_neg_quarter 9699690
  simp [hpf] at hprod
  have hz := logDeriv_zeta_neg_quarter_re_lt
  norm_num only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] at hz
  constructor
  · have hneg : (logDeriv (DirichletCharacter.LFunctionTrivChar₁ 9699690)
      ((-1 / 4 : ℂ))).re < -21 := by
      rw [hprod]
      norm_num [Complex.div_re, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im]
      norm_num only [Complex.ofReal_ofNat] at h2 h3 h5 h7 h11 h13 h17 h19 hz
      linarith
    exact lt_of_lt_of_le (show (21 : ℝ) < -(logDeriv (DirichletCharacter.LFunctionTrivChar₁ 9699690)
      ((-1 / 4 : ℂ))).re by linarith)
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  · have hlogq : Real.log (9699690 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 +
        Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
      rw [show (9699690 : ℝ) = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 by norm_num]
      repeat' rw [Real.log_mul (by norm_num) (by norm_num)]
    have h2u : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have h3u : Real.log 3 < 11 / 10 := by linarith [Real.log_three_lt_d9]
    have h5u : Real.log 5 < 3 * Real.log 2 := log_lt_mul_log_of_lt_pow 3 (by norm_num) (by norm_num)
    have h7u : Real.log 7 < 3 * Real.log 2 := log_lt_mul_log_of_lt_pow 3 (by norm_num) (by norm_num)
    have h11u : Real.log 11 < 4 * Real.log 2 := log_lt_mul_log_of_lt_pow 4 (by norm_num) (by norm_num)
    have h13u : Real.log 13 < 4 * Real.log 2 := log_lt_mul_log_of_lt_pow 4 (by norm_num) (by norm_num)
    have h17u : Real.log 17 < 3 * Real.log 3 := log_lt_mul_log_of_lt_pow 3 (by norm_num) (by norm_num)
    have h19u : Real.log 19 < 3 * Real.log 3 := log_lt_mul_log_of_lt_pow 3 (by norm_num) (by norm_num)
    rw [hlogq]
    linarith

/-- The principal border bound is false as stated. -/
private theorem not_border_norm_logDeriv_le_principal :
    ¬ ∀ (q : ℕ) [NeZero q],
      ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
        ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ q) u‖ ≤ 0.5 * Real.log q + 11.7 := by
  intro h
  letI : NeZero 9699690 := ⟨by norm_num⟩
  have hb := h 9699690 ((-1 / 4 : ℂ)) (by
    norm_num [RectangleBorder, Complex.mem_reProdIm, Set.uIcc_of_le])
  have hc := principal_counterexample
  have hrhs : 0.5 * Real.log (↑9699690 : ℝ) + 11.7 < 21 := by linarith [hc.2]
  exact (not_le_of_gt hc.1) (lt_of_le_of_lt hb hrhs).le

/-- LEAF: principal character case of the border bound.  On the border of the box
`[-1/4, 5/4] x [-3/2, 3/2]` the logarithmic derivative of the pole-removed trivial character
`L`-function `LFunctionTrivChar₁ q` is at most `0.5 log q + 11.7`.  This is the count-free
pointwise analytic input of the rectangle argument principle, on a fixed contour. -/
theorem border_norm_logDeriv_le_principal (q : ℕ) [NeZero q] :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ q) u‖ ≤ 0.5 * Real.log q + 11.7 := by
  sorry

/-- LEAF: nonprincipal character case of the border bound.  On the border of the box
`[-1/4, 5/4] x [-3/2, 3/2]` the logarithmic derivative of `L χ`, for a primitive character
`χ` that is not trivial, is at most `0.5 log q + 11.7`.  The right edge is a Dirichlet series
bound; the other three edges need the functional equation and the convexity of `L χ`. -/
theorem border_norm_logDeriv_le_nonprincipal (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      ‖logDeriv (DirichletCharacter.LFunction χ) u‖ ≤ 0.5 * Real.log q + 11.7 := by
  sorry

/-- LEAF: principal character case of the zero-free border.  The border of the box
`[-1/4, 5/4] x [-3/2, 3/2]` carries no zero of the pole-removed trivial character
`L`-function `LFunctionTrivChar₁ q`. -/
theorem border_zero_free_principal (q : ℕ) [NeZero q] :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      DirichletCharacter.LFunctionTrivChar₁ q u ≠ 0 := by
  sorry

/-- LEAF: nonprincipal character case of the zero-free border.  The border of the box
`[-1/4, 5/4] x [-3/2, 3/2]` carries no zero of `L χ` for a primitive character `χ` that is
not trivial.  This is a zero-free region at height `3/2` for every modulus `q`, explicit in
the conductor. -/
theorem border_zero_free_nonprincipal (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      DirichletCharacter.LFunction χ u ≠ 0 := by
  sorry

end LeanLab.task8099.SplitStripCount
