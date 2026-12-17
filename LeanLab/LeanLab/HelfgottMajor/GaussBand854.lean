import LeanLab.HelfgottMajor.BookT143All

/-!
The concavity and finite evaluations below control the saddle exponent from
Helfgott, Major arcs for Goldbach’s problem, display 3.2, page 10.
Source https://arxiv.org/abs/1305.2897.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussBand854

open Real Set BookE BookL1523

private theorem E_secant {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ x ∈ Ioo a b, (E (Rt b) - E (Rt a)) / (Rt b - Rt a) =
      (1 - x ^ 2) ^ 3 / (8 * (1 + x ^ 2) ^ 2) := by
  have hden (x : ℝ) (hx : x ∈ Icc a b) : 0 < 1 - x ^ 2 := by
    have hx0 := ha.trans_le hx.1
    have hx1 := hx.2.trans_lt hb
    nlinarith
  obtain ⟨x, hx, hslope⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    Ft (fun x => (1 + 6 * x ^ 2 + x ^ 4) / (2 * (1 + x ^ 2) ^ 2)) hab
    (fun x _ => (hasDerivAt_Ft x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_Ft x)
    Rt (fun x => 4 * (1 + 6 * x ^ 2 + x ^ 4) / (1 - x ^ 2) ^ 3)
    (fun x hx => (hasDerivAt_Rt (hden x hx).ne').continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_Rt (hden x (Ioo_subset_Icc_self hx)).ne')
  have hxden := hden x (Ioo_subset_Icc_self hx)
  have hfactor :
      (1 + 6 * x ^ 2 + x ^ 4) / (2 * (1 + x ^ 2) ^ 2) =
        ((1 - x ^ 2) ^ 3 / (8 * (1 + x ^ 2) ^ 2)) *
          (4 * (1 + 6 * x ^ 2 + x ^ 4) / (1 - x ^ 2) ^ 3) := by
    field_simp
    ring
  have hderiv : 4 * (1 + 6 * x ^ 2 + x ^ 4) / (1 - x ^ 2) ^ 3 ≠ 0 := by positivity
  have hR := Rt_strictMono
    (show a ∈ Ico (0 : ℝ) 1 from ⟨ha.le, hab.trans hb⟩)
    (show b ∈ Ico (0 : ℝ) 1 from ⟨(ha.trans hab).le, hb⟩) hab
  refine ⟨x, hx, ?_⟩
  rw [E_Rt ha (hab.trans hb), E_Rt (ha.trans hab) hb, div_eq_iff (sub_pos.mpr hR).ne']
  rw [hfactor, ← mul_assoc] at hslope
  exact (mul_right_cancel₀ hderiv hslope).symm.trans (mul_comm _ _)

/-- The saddle exponent is concave at every positive ratio. -/
theorem E_concave : ConcaveOn ℝ (Ioi 0) E := by
  refine concaveOn_iff_slope_anti_adjacent.mpr ⟨convex_Ioi 0, ?_⟩
  intro a b c ha _ hab hbc
  obtain ⟨ta, hta, rfl⟩ := Rt_surj ha
  obtain ⟨tb, htb, rfl⟩ := Rt_surj (ha.trans hab)
  obtain ⟨tc, htc, rfl⟩ := Rt_surj (ha.trans (hab.trans hbc))
  have hab' := (Rt_strictMono.lt_iff_lt ⟨hta.1.le, hta.2⟩ ⟨htb.1.le, htb.2⟩).mp hab
  have hbc' := (Rt_strictMono.lt_iff_lt ⟨htb.1.le, htb.2⟩ ⟨htc.1.le, htc.2⟩).mp hbc
  obtain ⟨x, hx, hxsec⟩ := E_secant hta.1 hab' htb.2
  obtain ⟨y, hy, hysec⟩ := E_secant htb.1 hbc' htc.2
  rw [hxsec, hysec]
  have hx0 : 0 < x := hta.1.trans hx.1
  have hy0 : 0 < y := htb.1.trans hy.1
  have hy1 : y < 1 := hy.2.trans htc.2
  have hsquares : x ^ 2 ≤ y ^ 2 :=
    pow_le_pow_left₀ hx0.le (hx.2.trans hy.1).le 2
  have hnum : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hden : 0 < 8 * (1 + x ^ 2) ^ 2 := by positivity
  calc
    _ ≤ (1 - y ^ 2) ^ 3 / (8 * (1 + x ^ 2) ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) hden
      gcongr
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hnum (by linarith) 3) hden.le


private theorem E_ge_of_rational_bounds {r b sL sU xL uU : ℝ} (hr : 0 < r)
    (hsL : sL ^ 2 ≤ 1 + r ^ 2) (hsU₀ : 0 ≤ sU) (hsU : 1 + r ^ 2 ≤ sU ^ 2)
    (hx₀ : 0 ≤ xL) (hx₁ : xL < 1) (hx : xL ^ 2 ≤ (sL - 1) / 2)
    (hu₀ : 0 ≤ uU) (hu : (1 + sU) / 2 ≤ uU ^ 2)
    (hb : b ≤ 3.14159265358979323846 / 8 -
      P17 ((1 - xL) / (1 + xL)) / 2 - (uU - 1) / r) :
    b ≤ E r := by
  have hE := E_lower hr le_rfl le_rfl hsL hsU₀ hsU hx hu₀ hu
  have ha := arctan_ge_of_lt_one hx₀ hx₁
  linarith [pi_gt_d20]

private theorem E_at_thirteen_tenths : 0.14285 ≤ E 1.3 := by
  apply E_ge_of_rational_bounds (sL := 1.640121946) (sU := 1.640121947)
    (xL := 0.565739315) (uU := 1.148939065) <;> norm_num [P17]

private theorem E_at_crossover : 0.15986 ≤ E (1598 / 1065) := by
  apply E_ge_of_rational_bounds (sL := 1.803166290) (sU := 1.803166291)
    (xL := 0.633705882) (uU := 1.183884769) <;> norm_num [P17]

private theorem E_at_seventeen_tenths : 0.17556 ≤ E 1.7 := by
  apply E_ge_of_rational_bounds (sL := 1.972308292) (sU := 1.972308293)
    (xL := 0.697247550) (uU := 1.219079221) <;> norm_num [P17]

private theorem affine_le_E_on_Icc {a b r m c : ℝ} (ha : 0 < a) (hab : a < b)
    (hl : a ≤ r) (hu : r ≤ b) (hEa : m * a + c ≤ E a) (hEb : m * b + c ≤ E b) :
    m * r + c ≤ E r := by
  have hd : 0 < b - a := sub_pos.mpr hab
  let x := (b - r) / (b - a)
  let y := (r - a) / (b - a)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hu) hd.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hsum : x + y = 1 := by dsimp [x, y]; field_simp; ring
  have harg : x * a + y * b = r := by dsimp [x, y]; field_simp; ring
  have hc := E_concave.2 (show a ∈ Ioi 0 from ha) (show b ∈ Ioi 0 from ha.trans hab)
    hx hy hsum
  simp only [smul_eq_mul, harg] at hc
  calc
    m * r + c = x * (m * a + c) + y * (m * b + c) := by
      linear_combination -m * harg - c * hsum
    _ ≤ x * E a + y * E b :=
      add_le_add (mul_le_mul_of_nonneg_left hEa hx) (mul_le_mul_of_nonneg_left hEb hy)
    _ ≤ E r := hc

private theorem exp_sum_ge_of_one_four {x y : ℝ} (h : 0 ≤ x + 4 * y) :
    1.64 ≤ exp x + exp y := by
  have hxy : 1 ≤ exp x * exp y ^ 4 := by
    rw [← exp_nat_mul, ← exp_add]
    exact one_le_exp_iff.mpr (by simpa using h)
  have hpoly : 3125 * exp x * exp y ^ 4 ≤ 256 * (exp x + exp y) ^ 5 := by
    suffices 0 ≤ 256 * (exp x + exp y) ^ 5 - 3125 * exp x * exp y ^ 4 by linarith
    rw [show 256 * (exp x + exp y) ^ 5 - 3125 * exp x * exp y ^ 4 =
      (4 * exp x - exp y) ^ 2 *
        (16 * exp x ^ 3 + 88 * exp x ^ 2 * exp y + 203 * exp x * exp y ^ 2 +
          256 * exp y ^ 3) by ring]
    positivity
  by_contra! hlt
  have hpow := pow_lt_pow_left₀ hlt (by positivity : 0 ≤ exp x + exp y) (by decide : 5 ≠ 0)
  nlinarith only [hpoly, hpow, hxy]

private theorem exp_sum_ge_of_three_one {x y : ℝ} (h : 0 ≤ 3 * x + y) :
    1.74 ≤ exp x + exp y := by
  have hxy : 1 ≤ exp x ^ 3 * exp y := by
    rw [← exp_nat_mul, ← exp_add]
    exact one_le_exp_iff.mpr (by simpa using h)
  have hpoly : 256 * exp x ^ 3 * exp y ≤ 27 * (exp x + exp y) ^ 4 := by
    suffices 0 ≤ 27 * (exp x + exp y) ^ 4 - 256 * exp x ^ 3 * exp y by linarith
    rw [show 27 * (exp x + exp y) ^ 4 - 256 * exp x ^ 3 * exp y =
      (exp x - 3 * exp y) ^ 2 * (27 * exp x ^ 2 + 14 * exp x * exp y + 3 * exp y ^ 2) by ring]
    positivity
  by_contra! hlt
  have hpow := pow_lt_pow_left₀ hlt (by positivity : 0 ≤ exp x + exp y) (by decide : 4 ≠ 0)
  nlinarith only [hpoly, hpow, hxy]

/-- The book prefactor at critical strip arguments fits the two exponential branches. -/
theorem book_saddle_envelope (r t : ℝ) (hr : 0 < r) (ht : 100 ≤ t) (htr : 157 ≤ r * t) :
    (2.65 * min 1 (sqrt r / 2)) * exp (-E r * t) ≤
      exp (-0.1598 * t) + exp (-0.1065 * r * t) := by
  have ht₀ : 0 ≤ t := by linarith
  have hbound : 2.65 * min 1 (sqrt r / 2) ≤
      exp ((E r - 0.1598) * t) + exp ((E r - 0.1065 * r) * t) := by
    have hcoef {b : ℝ} (h₀ : 0 ≤ b) (hrb : r ≤ b ^ 2) :
        2.65 * min 1 (sqrt r / 2) ≤ 2.65 * (b / 2) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        (div_le_div_of_nonneg_right (sqrt_le_iff.mpr ⟨h₀, hrb⟩) (by norm_num))) (by norm_num)
    by_cases hlo : r ≤ 1.3
    · have hE := lemma_15_23 (show r ∈ Ioi (0 : ℝ) from hr)
        (by norm_num : (1.3 : ℝ) ∈ Ioi 0) hlo
      have hnorm : 0.10988 ≤ E r / r := by
        refine ((le_div_iff₀ (by norm_num : (0 : ℝ) < 1.3)).mpr ?_).trans hE
        linarith [E_at_thirteen_tenths]
      have hgap := (le_div_iff₀ hr).mp hnorm
      have hrate : 0.53 ≤ (E r - 0.1065 * r) * t := by
        nlinarith only [htr, mul_le_mul_of_nonneg_right hgap ht₀]
      have he := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.53 by norm_num) 3
      norm_num [Finset.sum_range_succ] at he
      have hcoef' := hcoef (b := 1.15) (by norm_num) (by nlinarith only [hlo])
      linarith [exp_pos ((E r - 0.1598) * t), exp_le_exp.mpr hrate]
    by_cases hcross : r ≤ 1598 / 1065
    · have hline : (4 / 5 * 0.1065) * r + 0.1598 / 5 ≤ E r :=
        affine_le_E_on_Icc (by norm_num) (by norm_num) (lt_of_not_ge hlo).le hcross
          (by linarith [E_at_thirteen_tenths]) (by linarith [E_at_crossover])
      have hwt : 0 ≤ (E r - 0.1598) * t + 4 * ((E r - 0.1065 * r) * t) := by
        nlinarith only [mul_le_mul_of_nonneg_right hline ht₀]
      have hstd := exp_sum_ge_of_one_four hwt
      have hcoef' := hcoef (b := 1.23) (by norm_num) (by linarith only [hcross])
      linarith
    by_cases hmid : r ≤ 1.7
    · have hline : (0.1065 / 4) * r + 3 / 4 * 0.1598 ≤ E r :=
        affine_le_E_on_Icc (by norm_num) (by norm_num) (lt_of_not_ge hcross).le hmid
          (by linarith [E_at_crossover]) (by linarith [E_at_seventeen_tenths])
      have hwt : 0 ≤ 3 * ((E r - 0.1598) * t) + (E r - 0.1065 * r) * t := by
        nlinarith only [mul_le_mul_of_nonneg_right hline ht₀]
      have hstd := exp_sum_ge_of_three_one hwt
      have hcoef' := hcoef (b := 1.31) (by norm_num) (by linarith only [hmid])
      linarith
    · have hE : 0.17556 ≤ E r := E_at_seventeen_tenths.trans
        (BookT143All.E_mono (by norm_num : (1.7 : ℝ) ∈ Ioi 0) hr (lt_of_not_ge hmid).le)
      have hgap : 0.01576 ≤ E r - 0.1598 := by linarith
      have hrate : 1.576 ≤ (E r - 0.1598) * t := by
        nlinarith only [ht, mul_le_mul_of_nonneg_right hgap ht₀]
      have he := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.576 by norm_num) 3
      norm_num [Finset.sum_range_succ] at he
      have hcoef' := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (sqrt r / 2))
        (by norm_num : (0 : ℝ) ≤ 2.65)
      linarith [exp_pos ((E r - 0.1065 * r) * t), exp_le_exp.mpr hrate]
  refine (mul_le_mul_of_nonneg_right hbound (exp_nonneg _)).trans_eq ?_
  rw [add_mul, ← exp_add, ← exp_add]
  congr 1 <;> congr 1 <;> ring

end LeanLab.HelfgottMajor.GaussBand854
