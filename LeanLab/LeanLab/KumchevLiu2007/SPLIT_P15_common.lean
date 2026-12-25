/-
Job P15, shared analytic core for `SPLIT_P15_siegel_walfisz.lean` and
`SPLIT_P15_huxley.lean`. Kumchev and Liu 2007, arXiv 0801.0130, P0088, page 15.

This file has no open step. It holds the part of Huxley's short interval argument
that is pure real and complex analysis, with no zeta or L function in it:

* `p15_zero_term_bound`: one term of the explicit formula differenced over `[a, b]`,
  `|b^ρ/ρ - a^ρ/ρ| ≤ (b - a) a^(β - 1)`.
* `p15_zero_sum_bound`: a weighted finite family of points `ρ` with a total count, a
  density bound `N(σ) ≤ D x^((1 - κ)(1 - σ))` on `1/2 ≤ σ ≤ 1` and a zero free strip
  `β ≤ 1 - η` has `Σ w(ρ) x^(β - 1) ≤ N₀ x^(-1/2) + 2 (log x + 1) D x^(-κη)`.
  The Stieltjes integral of the textbook proof is replaced by `⌈log x⌉` slices in `σ`.
* `p15_numerics`: the choice `T = X^(5/12 - ε/2) (log X)^(5B + 2)` and the size
  comparisons it needs, among them that `exp(-εc (log X)^(1/6))` beats every power of
  `log X`.
* `p15_short_interval_abstract`: the three together. If for every `2 ≤ T ≤ X/4` with
  `Q ≤ T` a quantity `S` equals a zero sum over such a family up to `Ce X log² X / T`, then
  `|S| ≤ C X^(7/12 + ε/2) (log X)^(-5B)`.

AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.KumchevLiu2007.P15

open Real
open scoped BigOperators

/-- One term of the differenced explicit formula. For `0 < a ≤ b`, `ρ ≠ 0` and
`Re ρ ≤ 1`: `|b^ρ/ρ - a^ρ/ρ| ≤ (b - a) a^(Re ρ - 1)`, the mean value inequality for
`t ↦ t^ρ/ρ`, whose derivative `t^(ρ - 1)` has norm `t^(Re ρ - 1) ≤ a^(Re ρ - 1)`. -/
theorem p15_zero_term_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ : ℂ} (hρ : ρ ≠ 0)
    (hre : ρ.re ≤ 1) :
    ‖(b : ℂ) ^ ρ / ρ - (a : ℂ) ^ ρ / ρ‖ ≤ (b - a) * a ^ (ρ.re - 1) := by
  have hder : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ ρ / ρ)
      ((t : ℂ) ^ (ρ - 1)) (Set.Icc a b) t := by
    intro t ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    have h := hasDerivAt_ofReal_cpow_const' (r := ρ - 1) ht0 (by
      intro h
      apply hρ
      linear_combination h)
    simp only [sub_add_cancel] at h
    exact h.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc a b, ‖(t : ℂ) ^ (ρ - 1)‖ ≤ a ^ (ρ.re - 1) := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  linarith [h]

/-- `exp (1/2) ≤ 2`. -/
theorem p15_exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : 0 < Real.exp (1 / 2) := Real.exp_pos _
  by_contra hcon
  push Not at hcon
  nlinarith

/-- The zero sum of Huxley's argument, with slices in place of the Stieltjes integral.
A finite family `Z` with nonnegative weights `w`, total weight at most `N0`, every
point in `Re ρ ≤ 1 - η`, and the density bound
`Σ_{σ ≤ Re ρ} w(ρ) ≤ D x^((1 - κ)(1 - σ))` for `1/2 ≤ σ ≤ 1` satisfies
`Σ w(ρ) x^(Re ρ - 1) ≤ N0 x^(-1/2) + 2 (log x + 1) D x^(-κη)`. -/
theorem p15_zero_sum_bound (Z : Finset ℂ) (w : ℂ → ℝ) (hw : ∀ ρ ∈ Z, 0 ≤ w ρ)
    (x η κ D N0 : ℝ) (hx : Real.exp 1 ≤ x) (hη : 0 < η) (hκ0 : 0 ≤ κ)
    (hstrip : ∀ ρ ∈ Z, ρ.re ≤ 1 - η)
    (htot : ∑ ρ ∈ Z, w ρ ≤ N0)
    (hdens : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), w ρ ≤ D * x ^ ((1 - κ) * (1 - σ))) :
    ∑ ρ ∈ Z, w ρ * x ^ (ρ.re - 1) ≤
      N0 * x ^ (-(1 / 2) : ℝ) + 2 * (Real.log x + 1) * D * x ^ (-(κ * η)) := by
  classical
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hL1 : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
  set K : ℕ := ⌈Real.log x⌉₊ with hK
  have hKL : Real.log x ≤ K := Nat.le_ceil _
  have hKU : (K : ℝ) ≤ Real.log x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hK0 : (0 : ℝ) < K := by linarith
  have hD : 0 ≤ D := by
    have h := hdens 1 (by norm_num) le_rfl
    have h0 : 0 ≤ ∑ ρ ∈ Z.filter (fun ρ => (1 : ℝ) ≤ ρ.re), w ρ :=
      Finset.sum_nonneg (fun ρ hρ => hw ρ (Finset.mem_filter.mp hρ).1)
    simpa using h0.trans h
  have hxκ : 0 ≤ x ^ (-(κ * η)) := Real.rpow_nonneg hx0.le _
  let σj : ℕ → ℝ := fun j => 1 / 2 + j / (2 * K)
  have hsmall : x ^ (1 / (2 * (K : ℝ))) ≤ 2 := by
    rw [Real.rpow_def_of_pos hx0]
    have h : Real.log x * (1 / (2 * K)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    exact (Real.exp_le_exp.mpr h).trans p15_exp_half_le_two
  -- one slice
  have hslice : ∀ j ∈ Finset.range K,
      ∑ ρ ∈ Z, (if σj j ≤ ρ.re ∧ ρ.re < σj j + 1 / (2 * K)
        then w ρ * x ^ (ρ.re - 1) else 0) ≤ 2 * D * x ^ (-(κ * η)) := by
    intro j hj
    have hjK : (j : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.mp hj
    have hσ1 : 1 / 2 ≤ σj j := by
      have h : 0 ≤ (j : ℝ) / (2 * K) := by positivity
      simp only [σj]
      linarith
    have hσ2 : σj j + 1 / (2 * K) ≤ 1 := by
      have h : ((j : ℝ) + 1) / (2 * K) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have e : σj j + 1 / (2 * K) = 1 / 2 + ((j : ℝ) + 1) / (2 * K) := by
        simp only [σj]
        ring
      rw [e]
      linarith
    have hσ3 : σj j ≤ 1 := by
      have h : (0 : ℝ) ≤ 1 / (2 * K) := by positivity
      linarith
    have hpos : 0 ≤ x ^ (-((1 - κ) * (1 - σj j))) := Real.rpow_nonneg hx0.le _
    calc
      _ ≤ ∑ ρ ∈ Z, (if σj j ≤ ρ.re then
            w ρ * (2 * x ^ (-(κ * η)) * x ^ (-((1 - κ) * (1 - σj j)))) else 0) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        by_cases hc : σj j ≤ ρ.re ∧ ρ.re < σj j + 1 / (2 * K)
        · rw [if_pos hc, if_pos hc.1]
          apply mul_le_mul_of_nonneg_left _ (hw ρ hρ)
          have hβ := hstrip ρ hρ
          have e1 : x ^ (ρ.re - 1) =
              x ^ (-(κ * (1 - ρ.re))) * x ^ (-((1 - κ) * (1 - ρ.re))) := by
            rw [← Real.rpow_add hx0]
            congr 1
            ring
          have b1 : x ^ (-(κ * (1 - ρ.re))) ≤ x ^ (-(κ * η)) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
          have b2 : x ^ (-((1 - κ) * (1 - ρ.re))) ≤
              2 * x ^ (-((1 - κ) * (1 - σj j))) := by
            have h : x ^ (-((1 - κ) * (1 - ρ.re))) ≤
                x ^ (-((1 - κ) * (1 - σj j)) + 1 / (2 * (K : ℝ))) := by
              apply Real.rpow_le_rpow_of_exponent_le hx1
              have h1 : (1 - κ) * (ρ.re - σj j) ≤ 1 * (1 / (2 * (K : ℝ))) :=
                mul_le_mul (by linarith) (by linarith [hc.2]) (by linarith [hc.1])
                  (by norm_num)
              nlinarith
            rw [Real.rpow_add hx0] at h
            calc
              _ ≤ x ^ (-((1 - κ) * (1 - σj j))) * x ^ (1 / (2 * (K : ℝ))) := h
              _ ≤ x ^ (-((1 - κ) * (1 - σj j))) * 2 :=
                mul_le_mul_of_nonneg_left hsmall hpos
              _ = _ := by ring
          rw [e1]
          calc
            _ ≤ x ^ (-(κ * η)) * (2 * x ^ (-((1 - κ) * (1 - σj j)))) :=
              mul_le_mul b1 b2 (Real.rpow_nonneg hx0.le _) hxκ
            _ = _ := by ring
        · rw [if_neg hc]
          split_ifs
          · exact mul_nonneg (hw ρ hρ) (by positivity)
          · exact le_rfl
      _ = (∑ ρ ∈ Z.filter (fun ρ => σj j ≤ ρ.re), w ρ) *
            (2 * x ^ (-(κ * η)) * x ^ (-((1 - κ) * (1 - σj j)))) := by
        rw [Finset.sum_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ρ _
        split_ifs <;> simp
      _ ≤ (D * x ^ ((1 - κ) * (1 - σj j))) *
            (2 * x ^ (-(κ * η)) * x ^ (-((1 - κ) * (1 - σj j)))) :=
        mul_le_mul_of_nonneg_right (hdens (σj j) hσ1 hσ3) (by positivity)
      _ = 2 * D * x ^ (-(κ * η)) *
            (x ^ ((1 - κ) * (1 - σj j)) * x ^ (-((1 - κ) * (1 - σj j)))) := by ring
      _ = 2 * D * x ^ (-(κ * η)) := by
        rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, mul_one]
  -- each point is in the low part or in one slice
  have hpoint : ∀ ρ ∈ Z, w ρ * x ^ (ρ.re - 1) ≤
      (if ρ.re < 1 / 2 then w ρ * x ^ (-(1 / 2) : ℝ) else 0) +
      ∑ j ∈ Finset.range K, (if σj j ≤ ρ.re ∧ ρ.re < σj j + 1 / (2 * K)
        then w ρ * x ^ (ρ.re - 1) else 0) := by
    intro ρ hρ
    have hwρ := hw ρ hρ
    have hterm : 0 ≤ w ρ * x ^ (ρ.re - 1) := mul_nonneg hwρ (Real.rpow_nonneg hx0.le _)
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range K,
        (if σj j ≤ ρ.re ∧ ρ.re < σj j + 1 / (2 * K) then w ρ * x ^ (ρ.re - 1) else 0) :=
      Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact hterm; exact le_rfl])
    by_cases hlow : ρ.re < 1 / 2
    · rw [if_pos hlow]
      have h : x ^ (ρ.re - 1) ≤ x ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith [mul_le_mul_of_nonneg_left h hwρ]
    · rw [if_neg hlow, zero_add]
      push Not at hlow
      have hβ1 : ρ.re < 1 := by linarith [hstrip ρ hρ]
      set y : ℝ := (ρ.re - 1 / 2) * (2 * K) with hy
      have hy0 : 0 ≤ y := mul_nonneg (by linarith) (by positivity)
      have hyK : y < K := by
        rw [hy]
        nlinarith
      set j0 : ℕ := ⌊y⌋₊ with hj0
      have hj0K : j0 < K := by
        have h : (j0 : ℝ) ≤ y := Nat.floor_le hy0
        exact_mod_cast lt_of_le_of_lt h hyK
      have h2K : (0 : ℝ) < 2 * K := by positivity
      have hc : σj j0 ≤ ρ.re ∧ ρ.re < σj j0 + 1 / (2 * K) := by
        have hfl : (j0 : ℝ) ≤ y := Nat.floor_le hy0
        have hlt : y < (j0 : ℝ) + 1 := Nat.lt_floor_add_one y
        have e : ρ.re = 1 / 2 + y / (2 * K) := by
          rw [hy]
          field_simp
          ring
        constructor
        · simp only [σj]
          rw [e]
          have : (j0 : ℝ) / (2 * K) ≤ y / (2 * K) := div_le_div_of_nonneg_right hfl h2K.le
          linarith
        · have e2 : σj j0 + 1 / (2 * K) = 1 / 2 + ((j0 : ℝ) + 1) / (2 * K) := by
            simp only [σj]
            ring
          rw [e2, e]
          have : y / (2 * K) < ((j0 : ℝ) + 1) / (2 * K) := div_lt_div_of_pos_right hlt h2K
          linarith
      have hsingle := Finset.single_le_sum
        (f := fun j => if σj j ≤ ρ.re ∧ ρ.re < σj j + 1 / (2 * K)
          then w ρ * x ^ (ρ.re - 1) else 0)
        (fun j _ => by split_ifs <;> [exact hterm; exact le_rfl])
        (Finset.mem_range.mpr hj0K)
      simp only [if_pos hc] at hsingle
      exact hsingle
  calc
    _ ≤ ∑ ρ ∈ Z, ((if ρ.re < 1 / 2 then w ρ * x ^ (-(1 / 2) : ℝ) else 0) +
          ∑ j ∈ Finset.range K, (if σj j ≤ ρ.re ∧ ρ.re < σj j + 1 / (2 * K)
            then w ρ * x ^ (ρ.re - 1) else 0)) := Finset.sum_le_sum hpoint
    _ = (∑ ρ ∈ Z, (if ρ.re < 1 / 2 then w ρ * x ^ (-(1 / 2) : ℝ) else 0)) +
          ∑ j ∈ Finset.range K, ∑ ρ ∈ Z,
            (if σj j ≤ ρ.re ∧ ρ.re < σj j + 1 / (2 * K)
              then w ρ * x ^ (ρ.re - 1) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ N0 * x ^ (-(1 / 2) : ℝ) + ∑ _j ∈ Finset.range K, 2 * D * x ^ (-(κ * η)) := by
      apply add_le_add
      · have hxh : 0 ≤ x ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
        calc
          _ ≤ ∑ ρ ∈ Z, w ρ * x ^ (-(1 / 2) : ℝ) := by
            apply Finset.sum_le_sum
            intro ρ hρ
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hw ρ hρ) hxh
          _ = (∑ ρ ∈ Z, w ρ) * x ^ (-(1 / 2) : ℝ) := by rw [Finset.sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right htot hxh
      · exact Finset.sum_le_sum hslice
    _ = N0 * x ^ (-(1 / 2) : ℝ) + K * (2 * D * x ^ (-(κ * η))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      have h : (K : ℝ) * (2 * D * x ^ (-(κ * η))) ≤
          (Real.log x + 1) * (2 * D * x ^ (-(κ * η))) :=
        mul_le_mul_of_nonneg_right hKU (by positivity)
      linarith

/-- For `δ > 0`, a constant times a power of `log X` is eventually below `X ^ δ`. -/
theorem p15_eventually_logpow_le (δ A c : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X in Filter.atTop, c * Real.log X ^ A ≤ X ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop A hδ).bound
    (show (0 : ℝ) < 1 / (|c| + 1) by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hX
  have h0 : c * Real.log X ^ A ≤ (|c| + 1) * Real.log X ^ A :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (Real.rpow_nonneg hL _)
  calc _ ≤ (|c| + 1) * Real.log X ^ A := h0
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * X ^ δ) := by gcongr
    _ = X ^ δ := by field_simp

/-- The stretched exponential `exp (b (log X)^(1/6))` eventually beats every power of
`log X`. -/
theorem p15_eventually_stretched (s b : ℝ) (hb : 0 < b) :
    ∀ᶠ X : ℝ in Filter.atTop,
      2 * Real.log X ^ s ≤ Real.exp (b * Real.log X ^ (1 / 6 : ℝ)) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (6 * s) hb).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlim : Filter.Tendsto (fun X : ℝ => Real.log X ^ (1 / 6 : ℝ)) Filter.atTop
      Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually h, Filter.eventually_gt_atTop (1 : ℝ)] with X hX hX1
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hp : (Real.log X ^ (1 / 6 : ℝ)) ^ (6 * s) = Real.log X ^ s := by
    rw [← Real.rpow_mul hL.le]
    congr 1
    ring
  have hX' : ‖(Real.log X ^ (1 / 6 : ℝ)) ^ (6 * s)‖ ≤
      1 / 2 * ‖Real.exp (b * Real.log X ^ (1 / 6 : ℝ))‖ := hX
  rw [hp, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hX'
  linarith

/-- The parameter choice of Huxley's argument for the window `X^(7/12 + ε/2)`: with
`T = X^(5/12 - ε/2) (log X)^(5B + 2)` and `P = (log X)^(-5B)`, eventually
`2 ≤ T`, `4T ≤ X`, `(log X)^B T ≤ X`, `((log X)^B T)^(12/5) ≤ X^(1 - ε)`,
`X log² X / T ≤ X^(7/12 + ε/2) P`, `T log X · X^(-1/2) ≤ P`, and
`(log X + 1)(log X)^A X^(-εc (log X)^(-5/6)) ≤ P`. -/
theorem p15_numerics (B ε A c : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε1 : ε ≤ 11 / 36)
    (hc : 0 < c) :
    ∀ᶠ X : ℝ in Filter.atTop,
      Real.exp 1 ≤ X ∧
      2 ≤ X ^ (5 / 12 - ε / 2) * Real.log X ^ (5 * B + 2) ∧
      4 * (X ^ (5 / 12 - ε / 2) * Real.log X ^ (5 * B + 2)) ≤ X ∧
      Real.log X ^ B * (X ^ (5 / 12 - ε / 2) * Real.log X ^ (5 * B + 2)) ≤ X ∧
      (Real.log X ^ B * (X ^ (5 / 12 - ε / 2) * Real.log X ^ (5 * B + 2))) ^ (12 / 5 : ℝ) ≤
        X ^ (1 - ε) ∧
      X * Real.log X ^ 2 / (X ^ (5 / 12 - ε / 2) * Real.log X ^ (5 * B + 2)) ≤
        X ^ (7 / 12 + ε / 2) * (Real.log X ^ B) ^ (-5 : ℤ) ∧
      X ^ (5 / 12 - ε / 2) * Real.log X ^ (5 * B + 2) * Real.log X * X ^ (-(1 / 2) : ℝ) ≤
        (Real.log X ^ B) ^ (-5 : ℤ) ∧
      (Real.log X + 1) * Real.log X ^ A *
          X ^ (-(ε * (c * Real.log X ^ (-(5 / 6) : ℝ)))) ≤
        (Real.log X ^ B) ^ (-5 : ℤ) := by
  have e1 := p15_eventually_logpow_le (7 / 12 + ε / 2) (5 * B + 2) 4 (by linarith)
  have e2 := p15_eventually_logpow_le (ε / 12) (6 * B + 2) 1 (by linarith)
  have e3 := p15_eventually_logpow_le (1 / 12 + ε / 2) (10 * B + 3) 1 (by linarith)
  have e4 := p15_eventually_stretched (A + 1 + 5 * B) (ε * c) (by positivity)
  have e5 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ X ^ (5 / 12 - ε / 2) :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 5 / 12 - ε / 2)).eventually_ge_atTop 2
  filter_upwards [e1, e2, e3, e4, e5, Filter.eventually_ge_atTop (Real.exp 1)] with
    X h1 h2 h3 h4 h5 hX
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hX
  have hL1 : 1 ≤ Real.log X := by rwa [Real.le_log_iff_exp_le hX0]
  rw [one_mul] at h2 h3
  set L := Real.log X with hLdef
  have hL : 0 < L := by linarith
  have hP : (L ^ B) ^ (-5 : ℤ) = L ^ (-(5 * B)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hLp : ∀ s : ℝ, 0 < L ^ s := fun s => Real.rpow_pos_of_pos hL s
  have hXp : ∀ s : ℝ, 0 < X ^ s := fun s => Real.rpow_pos_of_pos hX0 s
  have hLone : ∀ s : ℝ, 0 ≤ s → 1 ≤ L ^ s := fun s hs => Real.one_le_rpow hL1 hs
  set T := X ^ (5 / 12 - ε / 2) * L ^ (5 * B + 2) with hT
  have hT0 : 0 < T := mul_pos (hXp _) (hLp _)
  have hbase : L ^ B * T ≤ X ^ (5 / 12 * (1 - ε)) := by
    have hLL : L ^ B * L ^ (5 * B + 2) = L ^ (6 * B + 2) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
    calc L ^ B * T = X ^ (5 / 12 - ε / 2) * (L ^ B * L ^ (5 * B + 2)) := by
          rw [hT]
          ring
      _ = X ^ (5 / 12 - ε / 2) * L ^ (6 * B + 2) := by rw [hLL]
      _ ≤ X ^ (5 / 12 - ε / 2) * X ^ (ε / 12) := mul_le_mul_of_nonneg_left h2 (hXp _).le
      _ = X ^ (5 / 12 * (1 - ε)) := by
          rw [← Real.rpow_add hX0]
          congr 1
          ring
  refine ⟨hX, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (2 : ℝ) ≤ X ^ (5 / 12 - ε / 2) := h5
      _ ≤ T := le_mul_of_one_le_right (hXp _).le (hLone _ (by positivity))
  · calc 4 * T = X ^ (5 / 12 - ε / 2) * (4 * L ^ (5 * B + 2)) := by
          rw [hT]
          ring
      _ ≤ X ^ (5 / 12 - ε / 2) * X ^ (7 / 12 + ε / 2) :=
          mul_le_mul_of_nonneg_left h1 (hXp _).le
      _ = X := by
          rw [← Real.rpow_add hX0,
            show (5 / 12 - ε / 2 + (7 / 12 + ε / 2) : ℝ) = 1 by ring, Real.rpow_one]
  · calc L ^ B * T ≤ X ^ (5 / 12 * (1 - ε)) := hbase
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  · calc (L ^ B * T) ^ (12 / 5 : ℝ) ≤ (X ^ (5 / 12 * (1 - ε))) ^ (12 / 5 : ℝ) :=
          Real.rpow_le_rpow (mul_pos (hLp _) hT0).le hbase (by norm_num)
      _ = X ^ (1 - ε) := by
          rw [← Real.rpow_mul hX0.le]
          congr 1
          ring
  · rw [div_le_iff₀ hT0, hP]
    have h : X ^ (7 / 12 + ε / 2) * L ^ (-(5 * B)) * T = X * L ^ 2 := by
      rw [hT]
      calc _ = (X ^ (7 / 12 + ε / 2) * X ^ (5 / 12 - ε / 2)) *
            (L ^ (-(5 * B)) * L ^ (5 * B + 2)) := by ring
        _ = X * L ^ 2 := by
          rw [← Real.rpow_add hX0, ← Real.rpow_add hL,
            show (7 / 12 + ε / 2 + (5 / 12 - ε / 2) : ℝ) = 1 by ring,
            show (-(5 * B) + (5 * B + 2) : ℝ) = ((2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_one, Real.rpow_natCast]
    rw [h]
  · rw [hP]
    have hk : T * L * X ^ (-(1 / 2) : ℝ) * L ^ (5 * B) ≤ 1 := by
      have hLL : L ^ (5 * B + 2) * L * L ^ (5 * B) = L ^ (10 * B + 3) := by
        rw [← Real.rpow_add_one hL.ne', ← Real.rpow_add hL]
        congr 1
        ring
      calc T * L * X ^ (-(1 / 2) : ℝ) * L ^ (5 * B) =
            X ^ (5 / 12 - ε / 2) * X ^ (-(1 / 2) : ℝ) *
              (L ^ (5 * B + 2) * L * L ^ (5 * B)) := by
            rw [hT]
            ring
        _ = X ^ (5 / 12 - ε / 2) * X ^ (-(1 / 2) : ℝ) * L ^ (10 * B + 3) := by rw [hLL]
        _ ≤ X ^ (5 / 12 - ε / 2) * X ^ (-(1 / 2) : ℝ) * X ^ (1 / 12 + ε / 2) :=
            mul_le_mul_of_nonneg_left h3 (mul_pos (hXp _) (hXp _)).le
        _ = 1 := by
            rw [← Real.rpow_add hX0, ← Real.rpow_add hX0,
              show (5 / 12 - ε / 2 + -(1 / 2) + (1 / 12 + ε / 2) : ℝ) = 0 by ring,
              Real.rpow_zero]
    rw [Real.rpow_neg hL.le, ← one_div, le_div_iff₀ (hLp _)]
    exact hk
  · rw [hP]
    have hexp : X ^ (-(ε * (c * L ^ (-(5 / 6) : ℝ)))) =
        Real.exp (-(ε * c * L ^ (1 / 6 : ℝ))) := by
      rw [Real.rpow_def_of_pos hX0]
      congr 1
      have h : L * L ^ (-(5 / 6) : ℝ) = L ^ (1 / 6 : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hL]
        norm_num
      linear_combination (-(ε * c)) * h
    rw [hexp, Real.exp_neg]
    have hE := Real.exp_pos (ε * c * L ^ (1 / 6 : ℝ))
    rw [← div_eq_mul_inv, div_le_iff₀ hE]
    calc (L + 1) * L ^ A ≤ 2 * L * L ^ A :=
          mul_le_mul_of_nonneg_right (by linarith) (hLp _).le
      _ = L ^ (-(5 * B)) * (2 * L ^ (A + 1 + 5 * B)) := by
          have h : L ^ (-(5 * B)) * L ^ (A + 1 + 5 * B) = L * L ^ A := by
            rw [← Real.rpow_add hL, show (-(5 * B) + (A + 1 + 5 * B) : ℝ) = 1 + A by ring,
              Real.rpow_add hL, Real.rpow_one]
          linear_combination (-2 : ℝ) * h
      _ ≤ L ^ (-(5 * B)) * Real.exp (ε * c * L ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (hLp _).le

/-- Huxley's short interval argument with the number theory removed.

Fix `B > 0`, `0 < ε ≤ 11/36` and constants `Ce, Cc, Cd, A, c`. There are `C` and `X0`
such that for `X ≥ X0`, a modulus size `1 ≤ Q ≤ (log X)^B`, a complex number `S` and
reals `X/2 ≤ a ≤ b` with `b - a ≤ 2 X^(7/12 + ε/2)`: if for every `2 ≤ T ≤ X/4` there
is a finite family `Z` of points with multiplicities `w` such that

* every `ρ ∈ Z` has `0 < Re ρ ≤ 1 - c (log X)^(-5/6)`, the zero free region,
* `Σ w ≤ Cc T log(QT)`, the zero count,
* `Σ_{σ ≤ Re ρ} w ≤ Cd (QT)^((12/5)(1 - σ)) log(QT)^A` for `1/2 ≤ σ ≤ 1`, the zero
  density estimate with Huxley's exponent,
* `|S + Σ w(ρ)(b^ρ - a^ρ)/ρ| ≤ Ce X log² X / T`, the truncated explicit formula
  differenced over `[a, b]`,

then `|S| ≤ C X^(7/12 + ε/2) (log X)^(-5B)`. -/
theorem p15_short_interval_abstract (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) (Ce Cc Cd A c : ℝ) (hCe : 0 ≤ Ce) (hCc : 0 ≤ Cc) (hCd : 0 ≤ Cd)
    (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C X0 : ℝ, 0 < C ∧ 3 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ Q : ℝ, 1 ≤ Q →
      Q ≤ Real.log X ^ B →
      ∀ (S : ℂ) (a b : ℝ), X / 2 ≤ a → a ≤ b → b - a ≤ 2 * X ^ (7 / 12 + ε / 2) →
      (∀ T : ℝ, 2 ≤ T → 4 * T ≤ X → Q ≤ T → ∃ (Z : Finset ℂ) (w : ℂ → ℕ),
        (∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 - c * Real.log X ^ (-(5 / 6) : ℝ)) ∧
        (∑ ρ ∈ Z, (w ρ : ℝ)) ≤ Cc * T * Real.log (Q * T) ∧
        (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
          (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (w ρ : ℝ)) ≤
            Cd * (Q * T) ^ (12 / 5 * (1 - σ)) * Real.log (Q * T) ^ A) ∧
        ‖S + ∑ ρ ∈ Z, (w ρ : ℂ) * ((b : ℂ) ^ ρ / ρ - (a : ℂ) ^ ρ / ρ)‖ ≤
          Ce * (X * Real.log X ^ 2 / T)) →
      ‖S‖ ≤ C * X ^ (7 / 12 + ε / 2) * (Real.log X ^ B) ^ (-5 : ℤ) := by
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 (p15_numerics B ε A c hB hε hε1 hc)
  refine ⟨Ce + 4 * Cc + 8 * Cd + 1, max 3 X1, by positivity, le_max_left _ _, ?_⟩
  intro X hX Q hQ1 hQ S a b ha hab hba hdata
  obtain ⟨hXe, hT2, hTX, hLBT, hdensb, hexpl, hcount, hstr⟩ :=
    hX1 X ((le_max_right _ _).trans hX)
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hL1 : 1 ≤ Real.log X := by rwa [Real.le_log_iff_exp_le hX0]
  set L := Real.log X with hLdef
  have hL0 : 0 < L := by linarith
  set T := X ^ (5 / 12 - ε / 2) * L ^ (5 * B + 2) with hT
  set P := (L ^ B) ^ (-5 : ℤ) with hPdef
  set Y := X ^ (7 / 12 + ε / 2) with hY
  have hP0 : 0 < P := zpow_pos (Real.rpow_pos_of_pos hL0 _) _
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hQT : Q ≤ T := by
    have hXone : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hXe
    calc Q ≤ L ^ B := hQ
      _ ≤ L ^ (5 * B + 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = 1 * L ^ (5 * B + 2) := (one_mul _).symm
      _ ≤ X ^ (5 / 12 - ε / 2) * L ^ (5 * B + 2) :=
          mul_le_mul_of_nonneg_right (Real.one_le_rpow hXone (by linarith))
            (Real.rpow_nonneg hL0.le _)
  obtain ⟨Z, w, hstrip, htot, hdens, hS⟩ := hdata T hT2 hTX hQT
  set η := c * L ^ (-(5 / 6) : ℝ) with hη
  have hη0 : 0 < η := mul_pos hc (Real.rpow_pos_of_pos hL0 _)
  have ha0 : 0 < a := by linarith
  have hT0 : 0 < T := by linarith
  have hQTle : Q * T ≤ L ^ B * T := mul_le_mul_of_nonneg_right hQ hT0.le
  have hQT2 : 2 ≤ Q * T := by
    calc (2 : ℝ) ≤ T := hT2
      _ = 1 * T := (one_mul T).symm
      _ ≤ Q * T := mul_le_mul_of_nonneg_right hQ1 hT0.le
  have hlogQT0 : 0 ≤ Real.log (Q * T) := Real.log_nonneg (by linarith)
  have hlogQT : Real.log (Q * T) ≤ L :=
    Real.log_le_log (by linarith) (hQTle.trans hLBT)
  have hLA : 0 ≤ L ^ A := Real.rpow_nonneg hL0.le _
  -- the zero sum
  have hzs : ∑ ρ ∈ Z, (w ρ : ℝ) * X ^ (ρ.re - 1) ≤
      Cc * T * L * X ^ (-(1 / 2) : ℝ) + 2 * (L + 1) * (Cd * L ^ A) * X ^ (-(ε * η)) := by
    refine p15_zero_sum_bound Z (fun ρ => (w ρ : ℝ)) (fun ρ _ => Nat.cast_nonneg _) X η ε
      (Cd * L ^ A) (Cc * T * L) hXe hη0 hε.le (fun ρ hρ => (hstrip ρ hρ).2)
      (htot.trans (mul_le_mul_of_nonneg_left hlogQT (mul_nonneg hCc hT0.le))) ?_
    intro σ hσ1 hσ2
    refine (hdens σ hσ1 hσ2).trans ?_
    have h1 : (Q * T) ^ (12 / 5 * (1 - σ)) ≤ X ^ ((1 - ε) * (1 - σ)) := by
      rw [Real.rpow_mul (by linarith), Real.rpow_mul hX0.le]
      apply Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) _ (by linarith)
      exact (Real.rpow_le_rpow (by linarith) hQTle (by norm_num)).trans hdensb
    have h2 : Real.log (Q * T) ^ A ≤ L ^ A := Real.rpow_le_rpow hlogQT0 hlogQT hA
    have hX' : 0 ≤ X ^ ((1 - ε) * (1 - σ)) := Real.rpow_nonneg hX0.le _
    calc Cd * (Q * T) ^ (12 / 5 * (1 - σ)) * Real.log (Q * T) ^ A
        ≤ Cd * X ^ ((1 - ε) * (1 - σ)) * L ^ A :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hCd) h2
            (Real.rpow_nonneg hlogQT0 _) (mul_nonneg hCd hX')
      _ = Cd * L ^ A * X ^ ((1 - ε) * (1 - σ)) := by ring
  -- each zero term
  have hterm : ∀ ρ ∈ Z, ‖(w ρ : ℂ) * ((b : ℂ) ^ ρ / ρ - (a : ℂ) ^ ρ / ρ)‖ ≤
      (b - a) * 2 * ((w ρ : ℝ) * X ^ (ρ.re - 1)) := by
    intro ρ hρ
    obtain ⟨hρ0, hρ1⟩ := hstrip ρ hρ
    have hne : ρ ≠ 0 := by
      intro h
      rw [h] at hρ0
      simp at hρ0
    have hre1 : ρ.re ≤ 1 := by linarith
    have h1 := p15_zero_term_bound ha0 hab hne hre1
    have hXr : 0 ≤ X ^ (ρ.re - 1) := Real.rpow_nonneg hX0.le _
    have h2 : a ^ (ρ.re - 1) ≤ 2 * X ^ (ρ.re - 1) := by
      have h3 : a ^ (ρ.re - 1) ≤ (X / 2) ^ (ρ.re - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) ha (by linarith)
      have h4 : (X / 2) ^ (ρ.re - 1) = X ^ (ρ.re - 1) * (2 : ℝ) ^ (1 - ρ.re) := by
        rw [Real.div_rpow hX0.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num)]
        congr 2
        ring
      have h5 : (2 : ℝ) ^ (1 - ρ.re) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - ρ.re) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      rw [h4] at h3
      refine h3.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h5 hXr
    rw [norm_mul, Complex.norm_natCast]
    calc (w ρ : ℝ) * ‖(b : ℂ) ^ ρ / ρ - (a : ℂ) ^ ρ / ρ‖
        ≤ (w ρ : ℝ) * ((b - a) * (2 * X ^ (ρ.re - 1))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab))
      _ = _ := by ring
  have hsum : ‖∑ ρ ∈ Z, (w ρ : ℂ) * ((b : ℂ) ^ ρ / ρ - (a : ℂ) ^ ρ / ρ)‖ ≤
      (b - a) * 2 * ∑ ρ ∈ Z, (w ρ : ℝ) * X ^ (ρ.re - 1) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hSn : ‖S‖ ≤ Ce * (X * L ^ 2 / T) +
      (b - a) * 2 * ∑ ρ ∈ Z, (w ρ : ℝ) * X ^ (ρ.re - 1) := by
    have h := norm_sub_le (S + ∑ ρ ∈ Z, (w ρ : ℂ) * ((b : ℂ) ^ ρ / ρ - (a : ℂ) ^ ρ / ρ))
      (∑ ρ ∈ Z, (w ρ : ℂ) * ((b : ℂ) ^ ρ / ρ - (a : ℂ) ^ ρ / ρ))
    rw [add_sub_cancel_right] at h
    linarith
  have hz1 : Cc * T * L * X ^ (-(1 / 2) : ℝ) ≤ Cc * P := by
    calc _ = Cc * (T * L * X ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ Cc * P := mul_le_mul_of_nonneg_left hcount hCc
  have hz2 : 2 * (L + 1) * (Cd * L ^ A) * X ^ (-(ε * η)) ≤ 2 * Cd * P := by
    calc _ = 2 * Cd * ((L + 1) * L ^ A * X ^ (-(ε * η))) := by ring
      _ ≤ 2 * Cd * P := mul_le_mul_of_nonneg_left hstr (by positivity)
  have hzs' : ∑ ρ ∈ Z, (w ρ : ℝ) * X ^ (ρ.re - 1) ≤ (Cc + 2 * Cd) * P := by linarith
  have hzs0 : 0 ≤ ∑ ρ ∈ Z, (w ρ : ℝ) * X ^ (ρ.re - 1) :=
    Finset.sum_nonneg (fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hX0.le _))
  calc ‖S‖ ≤ Ce * (Y * P) + (2 * Y) * 2 * ((Cc + 2 * Cd) * P) := by
        refine hSn.trans (add_le_add (mul_le_mul_of_nonneg_left hexpl hCe) ?_)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hba (by norm_num)) hzs' hzs0
          (by positivity)
    _ = (Ce + 4 * Cc + 8 * Cd) * (Y * P) := by ring
    _ ≤ (Ce + 4 * Cc + 8 * Cd + 1) * (Y * P) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_pos hY0 hP0).le
    _ = (Ce + 4 * Cc + 8 * Cd + 1) * Y * P := by ring

/-- A finite set of naturals described by `u ≤ m < v` is `Finset.Ico ⌈u⌉₊ ⌈v⌉₊`. -/
theorem p15_window_eq_Ico (S : Finset ℕ) (u v : ℝ)
    (h : ∀ m : ℕ, m ∈ S ↔ u ≤ (m : ℝ) ∧ (m : ℝ) < v) : S = Finset.Ico ⌈u⌉₊ ⌈v⌉₊ := by
  ext m
  rw [h m, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

/-- `ψ(k) = Σ_{m < k + 1} Λ(m)` at a natural number `k`. -/
theorem p15_psi_natCast (k : ℕ) :
    Chebyshev.psi (k : ℝ) = ∑ m ∈ Finset.range (k + 1), ArithmeticFunction.vonMangoldt m := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp

#print axioms p15_zero_term_bound
#print axioms p15_zero_sum_bound
#print axioms p15_numerics
#print axioms p15_short_interval_abstract
#print axioms p15_window_eq_Ico
#print axioms p15_psi_natCast

end LeanLab.KumchevLiu2007.P15
