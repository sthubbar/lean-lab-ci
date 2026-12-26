/-
Split of `leaf_section4Block_mean_value_negative_large` in
LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value.
The sealed statement stays exactly as it is and this file never uses it.

The claim is the mean value of display 4.1 for the concrete tapered block, at the
negative height, over the wide exponent range, with the full height interval

  J(x, eps) = (exp (log x ^ (1/3)), x ^ (0.45 - 2 * eps / 3)).

The split cuts that height interval at the geometric midpoint

  T(x, eps) = x ^ ((0.45 - 2 * eps / 3) / 2),

which is the one place where the two halves of the contour are numerically
separated: down there the phase varies slowly against the block length, up there
fast. Each leaf is one integral over one half of J, and each is strictly easier
than the sealed leaf because an integral over a proper subinterval is bounded by
the same shape with one pair of constants less to cover. The assembly adds the
two halves by the interval additivity identity and pays for it by adding the two
constants in absolute value. The identity holds for every real split point, so
the assembly does not need to know whether the midpoint lies inside J, and it
does not need `0 < eps`: a reversed or empty half contributes a nonpositive
integral.

Every leaf is OPEN. The family that vanishes identically meets every hypothesis
and every conclusion, so no leaf is vacuous; the block is a concrete product of
two divisor-bounded factors, so the hypotheses are met by nonzero families too.
-/
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_negative_large_lower_t
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value

namespace LeanLab.BHP1997.Decomp528a
open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- LEAF 1 of 2. The mean value at the negative height over the lower half of the
height interval, from the left endpoint `exp (log x ^ (1/3))` up to the geometric
midpoint `x ^ ((0.45 - 2 * eps / 3) / 2)`. Same block, same exponent bound, same
divisor hypotheses and the same shape of conclusion as the sealed leaf; the only
change is that the integral runs over half of the range. This is the slowly
varying half of the phase. Non-vacuous: an upper bound on a norm integral, met by
the family that vanishes identically. -/
theorem leaf_section4Block_mean_value_negative_large_lower_t
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
            (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..
                (x ^ ((0.45 - 2 * ε / 3) / 2)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  exact _root_.LeanLab.BHP1997.Decomp528a.leaf_section4Block_mean_value_negative_large_lower_t_split h4 B hB

/-- Helper (tag x4m9): the integrand of the block mean value for `χ⁻¹` and the positive
height is continuous in the height variable. Same argument as
`section4Block_summand_continuous`, stated here so that the proof of leaf 2 can use it
above its position in this file. -/
private theorem section4Block_summand_continuous_upper_x4m9 (s : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ k ∈ s, k ≠ 0) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous fun t : ℝ =>
      ‖∑ k ∈ s, c k * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ := by
  refine Continuous.norm (continuous_finsetSum _ ?_)
  intro k hk
  have hk0 : (k : ℂ) ≠ 0 := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hc k hk
    exact_mod_cast hk'
  have hbase : Continuous fun z : ℂ => (k : ℂ) ^ z := continuous_const_cpow' hk0
  have hhalf : Continuous fun t : ℝ => Thm4.half t := by
    unfold Thm4.half
    fun_prop
  have hden : Continuous fun t : ℝ => (k : ℂ) ^ Thm4.half t := hbase.comp hhalf
  have hne : ∀ t : ℝ, (k : ℂ) ^ Thm4.half t ≠ 0 := fun t =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl hk0)
  exact continuous_const.div hden hne

/-- Helper (tag x4m9): complex conjugation turns the negative-height Dirichlet polynomial
for `χ` into the positive-height Dirichlet polynomial for `χ⁻¹` without changing the
norm, since the coefficients `c k` are real and every index `k` in
`(⌊x / 2⌋₊, ⌊2 * x⌋₊]` is positive. -/
private theorem norm_sum_half_neg_upper_x4m9 (x : ℝ) (c : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (c k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ =
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (c k : ℂ) * (χ⁻¹) (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ := by
  have : NeZero q := ⟨by omega⟩
  rw [← Complex.norm_conj]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkarg : ((k : ℂ)).arg ≠ Real.pi := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast,
      Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg k)]
    exact Real.pi_pos.ne
  have hcpow : (starRingEnd ℂ) ((k : ℂ) ^ Thm4.half (-t)) = (k : ℂ) ^ Thm4.half t := by
    have h1 := Complex.conj_cpow (k : ℂ) (Thm4.half t) hkarg
    rw [map_natCast] at h1
    have h2 : (starRingEnd ℂ) (Thm4.half t) = Thm4.half (-t) := by
      simp [Thm4.half, map_ofNat]
    rw [h2] at h1
    exact h1.symm
  rw [map_div₀, map_mul, Complex.conj_ofReal, hcpow]
  congr 2
  exact MulChar.star_apply' χ (k : ZMod q)

/-- Helper (tag x4m9): for `log x ≥ 1000` and `ε < 1/20` the lower endpoint
`exp (log x ^ (1/3))` lies below the geometric midpoint `x ^ ((0.45 - 2 ε / 3) / 2)`.
Since `(log x) ^ (1/3) ≤ log x / 5` and `(0.45 - 2 ε / 3) / 2 ≥ 1/5`. -/
private theorem exp_log_rpow_le_geometric_mid_upper_x4m9 (x ε : ℝ) (hx0 : 0 < x)
    (hL1000 : 1000 ≤ Real.log x) (hε : ε < 1 / 20) :
    Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ ((0.45 - 2 * ε / 3) / 2) := by
  set L : ℝ := Real.log x with hL
  have hL0 : 0 ≤ L := by rw [hL]; linarith
  have hα : (1 : ℝ) / 5 ≤ (0.45 - 2 * ε / 3) / 2 := by linarith
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  have h13 : (10 : ℝ) ≤ L ^ (1 / 3 : ℝ) := by
    have h1 : (1000 : ℝ) ^ (1 / 3 : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by rw [hL]; exact hL1000) (by norm_num)
    have h2 : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
      rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, ← Real.rpow_natCast (10 : ℝ) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    linarith
  have hcube : (L ^ (1 / 3 : ℝ)) ^ 3 = L := by
    rw [← Real.rpow_natCast (L ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hL0,
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hpos := Real.rpow_nonneg hL0 (1 / 3 : ℝ)
  have hc2 : (25 : ℝ) ≤ (L ^ (1 / 3 : ℝ)) ^ 2 := by nlinarith [h13, hpos]
  have hmul : 5 * L ^ (1 / 3 : ℝ) ≤ (L ^ (1 / 3 : ℝ)) ^ 3 := by
    have h := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ (L ^ (1 / 3 : ℝ)) ^ 2 - 5)
    nlinarith only [h, hpos, hc2]
  have hkey : L ^ (1 / 3 : ℝ) ≤ L * (1 / 5) := by linarith only [hmul, hcube]
  have hLα : L * (1 / 5) ≤ L * ((0.45 - 2 * ε / 3) / 2) :=
    mul_le_mul_of_nonneg_left hα hL0
  linarith [hkey, hLα]

set_option maxHeartbeats 4000000 in
set_option Elab.async false in
/-- LEAF 2 of 2. The mean value at the negative height over the upper half of the
height interval, from the geometric midpoint `x ^ ((0.45 - 2 * eps / 3) / 2)` up
to the right endpoint `x ^ (0.45 - 2 * eps / 3)`. As leaf 1, over the other half;
this is the rapidly varying half of the phase, so it is a separate integral and it
is not implied by leaf 1. Non-vacuous: an upper bound on a norm integral, met by
the family that vanishes identically. -/
theorem leaf_section4Block_mean_value_negative_large_upper_t
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
            (∫ t in (x ^ ((0.45 - 2 * ε / 3) / 2))..
                (x ^ (0.45 - 2 * ε / 3)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨η, hη, H⟩ := leaf_section4Block_mean_value_positive_large h4 B hB
  refine ⟨min η (1 / 20), lt_min hη (by norm_num), ?_⟩
  intro ε hε hεη m n hm hn hreg a b ha hb A hA
  have hεη' : ε < η := hεη.trans_le (min_le_left _ _)
  obtain ⟨C, X, hCX⟩ := H ε hε hεη' m n hm hn hreg a b ha hb A hA
  refine ⟨C, max X (Real.exp 1000), ?_⟩
  intro x hx q hq hqlog χ
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hxbig : Real.exp 1000 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := (Real.exp_pos 1000).trans_le hxbig
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hxbig
  have hL1000 : 1000 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1000) hxbig
    rwa [Real.log_exp] at h
  have hε20 : ε < 1 / 20 := hεη.trans_le (min_le_right _ _)
  have hT0leT1 : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤
      x ^ ((0.45 - 2 * ε / 3) / 2) :=
    exp_log_rpow_le_geometric_mid_upper_x4m9 x ε hx0 hL1000 hε20
  have hT1leT2 : x ^ ((0.45 - 2 * ε / 3) / 2) ≤ x ^ (0.45 - 2 * ε / 3) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hε])
  let f : ℝ → ℝ := fun t : ℝ =>
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (section4Block ε m n a b x k : ℂ) * (χ⁻¹) (k : ZMod q) /
        (k : ℂ) ^ Thm4.half t‖
  have hcongr : (∫ t in (x ^ ((0.45 - 2 * ε / 3) / 2))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t)‖) =
      ∫ t in (x ^ ((0.45 - 2 * ε / 3) / 2))..(x ^ (0.45 - 2 * ε / 3)), f t := by
    refine intervalIntegral.integral_congr ?_
    intro t _
    exact norm_sum_half_neg_upper_x4m9 x (section4Block ε m n a b x) hq χ t
  have hcont : Continuous f :=
    section4Block_summand_continuous_upper_x4m9 (Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊)
      (fun k : ℕ => (section4Block ε m n a b x k : ℂ))
      (fun k hk => by
        have hk1 := (Finset.mem_Ioc.mp hk).1
        omega) q χ⁻¹
  have hint : IntervalIntegrable f MeasureTheory.volume
      (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (0.45 - 2 * ε / 3)) :=
    hcont.intervalIntegrable _ _
  have hmono : (∫ t in (x ^ ((0.45 - 2 * ε / 3) / 2))..(x ^ (0.45 - 2 * ε / 3)), f t)
      ≤ (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)), f t) :=
    intervalIntegral.integral_mono_interval (f := f) (μ := MeasureTheory.volume)
      (a := x ^ ((0.45 - 2 * ε / 3) / 2)) (b := x ^ (0.45 - 2 * ε / 3))
      (c := Real.exp (Real.log x ^ (1 / 3 : ℝ))) (d := x ^ (0.45 - 2 * ε / 3))
      hT0leT1 hT1leT2 le_rfl
      (by filter_upwards with t
          exact norm_nonneg _) hint
  exact hcongr.trans_le (hmono.trans (hCX x hxX q hq hqlog χ⁻¹))

/-- The integrand of the block mean value is continuous in the height variable.
Every index of the block is a positive integer, so the base of the complex power
`(k : ℂ) ^ Thm4.half (-t)` is nonzero, and `Thm4.half (-t) = 1/2 - t * I` never
vanishes, so the power is continuous in `t`; the index set is finite. This is what
lets the height interval be cut in two. -/
private theorem section4Block_summand_continuous (s : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ k ∈ s, k ≠ 0) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous fun t : ℝ =>
      ‖∑ k ∈ s, c k * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ := by
  refine Continuous.norm (continuous_finset_sum _ ?_)
  intro k hk
  have hk0 : (k : ℂ) ≠ 0 := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hc k hk
    exact_mod_cast hk'
  have hbase : Continuous fun z : ℂ => (k : ℂ) ^ z := continuous_const_cpow' hk0
  have hhalf : Continuous fun t : ℝ => Thm4.half (-t) := by
    unfold Thm4.half
    fun_prop
  have hden : Continuous fun t : ℝ => (k : ℂ) ^ Thm4.half (-t) := hbase.comp hhalf
  have hne : ∀ t : ℝ, (k : ℂ) ^ Thm4.half (-t) ≠ 0 := fun t =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl hk0)
  exact continuous_const.div hden hne

/-- The assembly, with nothing open. The same statement as the sealed leaf, proved
from the two halves above and never from the sealed leaf. The threshold is the
minimum of the two leaf thresholds, the height interval is cut at the geometric
midpoint and the two halves are added by interval additivity, and the one constant
of the claim is the sum of the absolute values of the two leaf constants. The
split point is not required to lie inside the height interval and no positivity of
`eps` beyond the claim's own is used. -/
theorem leaf_section4Block_mean_value_negative_large_split
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 → ∀ a b : ℝ → ℕ → ℝ, (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) → (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) → ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)), ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨η₁, hη₁, H₁⟩ := leaf_section4Block_mean_value_negative_large_lower_t h4 B hB
  obtain ⟨η₂, hη₂, H₂⟩ := leaf_section4Block_mean_value_negative_large_upper_t h4 B hB
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro ε hε hεη m n hm0 hn0 hgrp a b ha hb A hA
  obtain ⟨C₁, X₁, h1⟩ :=
    H₁ ε hε (hεη.trans_le (min_le_left _ _)) m n hm0 hn0 hgrp a b ha hb A hA
  obtain ⟨C₂, X₂, h2⟩ :=
    H₂ ε hε (hεη.trans_le (min_le_right _ _)) m n hm0 hn0 hgrp a b ha hb A hA
  refine ⟨|C₁| + |C₂|, max (max X₁ X₂) 1, ?_⟩
  intro x hx q hq hlog χ
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxX : max X₁ X₂ ≤ x := le_trans (le_max_left _ _) hx
  have hb1 := h1 x (le_trans (le_max_left _ _) hxX) q hq hlog χ
  have hb2 := h2 x (le_trans (le_max_right _ _) hxX) q hq hlog χ
  have hK : 0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hint : ∀ u v : ℝ, IntervalIntegrable
      (fun t : ℝ => ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half (-t)‖) MeasureTheory.volume u v := by
    intro u v
    refine Continuous.intervalIntegrable
      (section4Block_summand_continuous _ _ (fun k hk => ?_) q χ) u v
    have hk1 : ⌊x / 2⌋₊ < k := (Finset.mem_Ioc.mp hk).1
    omega
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ ((0.45 - 2 * ε / 3) / 2)))
    (hint (x ^ ((0.45 - 2 * ε / 3) / 2)) (x ^ (0.45 - 2 * ε / 3)))
  calc (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t)‖)
      = (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ ((0.45 - 2 * ε / 3) / 2)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half (-t)‖)
        + (∫ t in (x ^ ((0.45 - 2 * ε / 3) / 2))..(x ^ (0.45 - 2 * ε / 3)),
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
            (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half (-t)‖) := hadd.symm
    _ ≤ C₁ * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
          C₂ * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
        refine add_le_add ?_ ?_
        · simpa only [mul_assoc] using hb1
        · simpa only [mul_assoc] using hb2
    _ = (C₁ + C₂) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := (add_mul _ _ _).symm
    _ ≤ (|C₁| + |C₂|) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        exact add_le_add (le_abs_self _) (le_abs_self _)
    _ = (|C₁| + |C₂|) * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := (mul_assoc _ _ _).symm

end LeanLab.BHP1997.Decomp528a
