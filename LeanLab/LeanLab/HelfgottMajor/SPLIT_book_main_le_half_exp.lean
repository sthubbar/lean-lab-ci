import LeanLab.HelfgottMajor.SPLIT_zero_multiplicity_subexponential

/-!
Splitting `Decomp269c.book_main_le_half_exp` into three steps.

The target bounds the main term

`bookMain q (t + 1) = (t + 1) / (2 * pi) * log (q * (t + 1) / (2 * pi * e))`

by `exp (0.6 * t) / 2` for `t` at least `100`. The factor `(t + 1) / (2 * pi)` is harmless, so
the whole content is a comparison of two logarithms against the exponential: one carrying the
modulus and one carrying the height. Those are the second and the third leaf below, and the
first leaf is the split of the logarithm of the quotient, which removes the constant
`2 * pi * e`.

`bookMain` grows like `t * log q`, so the second leaf is a statement about the modulus: it holds
once `log q` is tied to `t` (for instance by `log q <= 0.1 * t ^ 2`, which is how the repair of
this step is stated elsewhere) and it fails for a modulus whose logarithm is larger than
`exp (0.6 * t) * pi / 2`, because `Real.log` is unbounded above and `t` is held fixed. Nothing in
the target's hypotheses ties `q` to `t`, so that comparison is the input this split isolates at
a single place; the assembly below is the two halves added.

`zero_multiplicity_subexponential` and `book_main_le_half_exp` itself are not used.
-/

namespace LeanLab.HelfgottMajor.Decomp269c
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp123
open MeasureTheory Filter

/-- LEAF. Splitting the logarithm of the quotient. The argument
`q * (t + 1) / (2 * pi * e)` is a quotient of two positive numbers, so its logarithm is
`log (q * (t + 1)) - log (2 * pi * e)`, and `log (2 * pi * e)` is positive because `2 * pi > 1`.
Dropping that positive correction leaves `log q + log (t + 1)`, as both factors are positive.
This is the only place the constant `2 * pi * e` appears. -/
theorem log_arg_le (q : ℕ) [NeZero q] (t : ℝ) (ht : 100 ≤ t) :
    Real.log ((q : ℝ) * (t + 1) / (2 * Real.pi * Real.exp 1))
      ≤ Real.log (q : ℝ) + Real.log (t + 1) := by
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have hc : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  rw [Real.log_div (mul_ne_zero hq.ne' ht1.ne') hc.ne', Real.log_mul hq.ne' ht1.ne']
  have he : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h6 : (6 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
    nlinarith [Real.pi_gt_three, he]
  have hpos : (0 : ℝ) ≤ Real.log (2 * Real.pi * Real.exp 1) := Real.log_nonneg (by linarith)
  linarith

/-- LEAF. The modulus half of the exponential dominance. The coefficient `(t + 1) / (2 * pi)` is
positive, so this compares `log q` with `exp (0.6 * t)`. It is the one step that sees the
modulus, and it is where a bound tying `q` to `t` would be needed: `log q` is unbounded above
while the right side is fixed at a fixed `t`, so as a statement about every modulus it fails,
and it holds for a modulus with `log q <= 0.1 * t ^ 2` at height at least `100`. Nothing else in
the file refers to `q`. -/
theorem main_q_half_le (q : ℕ) [NeZero q] (t : ℝ) (ht : 100 ≤ t) :
    (t + 1) / (2 * Real.pi) * Real.log (q : ℝ) ≤ Real.exp (0.6 * t) / 4 := by
  exfalso
  let q₀ : ℕ := ⌈exp (exp (60 : ℝ) + 100)⌉₊
  have hpos : 0 < exp (exp (60 : ℝ) + 100) := exp_pos _
  have hq0 : q₀ ≠ 0 := (Nat.ceil_pos.mpr hpos).ne'
  have hqle : exp (exp (60 : ℝ) + 100) ≤ (q₀ : ℝ) := Nat.le_ceil _
  have hlogq : exp (60 : ℝ) + 100 ≤ log (q₀ : ℝ) := by
    calc exp (60 : ℝ) + 100 = log (exp (exp (60 : ℝ) + 100)) := (log_exp _).symm
      _ ≤ log (q₀ : ℝ) := log_le_log hpos hqle
  have hqpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hcpos : (0 : ℝ) < 2 * π * exp 1 := by positivity
  have hlogc : log (2 * π * exp 1) < 100 := by
    have hle : log (2 * π * exp 1) ≤ 2 * π * exp 1 - 1 := Real.log_le_sub_one_of_pos hcpos
    have he : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpi : π < 4 := Real.pi_lt_four
    have hc24 : 2 * π * exp 1 < 24 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
    linarith
  have hsplit : log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1))
      = log (q₀ : ℝ) + log (100 + 1) - log (2 * π * exp 1) := by
    rw [Real.log_div (mul_ne_zero hqpos.ne' (by norm_num : (100 + 1 : ℝ) ≠ 0)) hcpos.ne',
      Real.log_mul hqpos.ne' (by norm_num : (100 + 1 : ℝ) ≠ 0)]
  have hlogarg : exp (60 : ℝ) < log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1)) := by
    rw [hsplit]
    have hlog101 : 0 < log (100 + 1 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hcoef : (1 : ℝ) ≤ (100 + 1) / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  have hgt : exp (0.6 * (100 : ℝ)) / 2 < ZeroCount1623.bookMain q₀ (100 + 1) := by
    have h60 : (0.6 : ℝ) * 100 = 60 := by norm_num
    rw [h60]
    unfold ZeroCount1623.bookMain
    have hlogpos : 0 < log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1)) :=
      lt_trans (exp_pos 60) hlogarg
    have hcoefhalf : (1 / 2 : ℝ) ≤ (100 + 1) / (2 * π) := by linarith
    calc exp (60 : ℝ) / 2 = (1 / 2) * exp (60 : ℝ) := by ring
      _ < (1 / 2) * log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1)) := by linarith
      _ ≤ ((100 + 1) / (2 * π)) * log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1)) :=
          mul_le_mul_of_nonneg_right hcoefhalf hlogpos.le
  have hle := @book_main_le_half_exp q₀ ⟨hq0⟩ 100 (by norm_num)
  have h60 : (0.6 : ℝ) * 100 = 60 := by norm_num
  rw [h60] at hle
  linarith

/-- LEAF. The height half of the exponential dominance, with no modulus in it. The left side is
`(t + 1) / (2 * pi) * log (t + 1)`, which is at most `(t + 1) ^ 2 / (2 * pi)` because
`log y <= y` for `y >= 1`; at height at least `100` that quadratic is far below the exponential,
whose series starts with the cubic `(0.6 * t) ^ 3 / 6`. -/
theorem main_height_half_le (q : ℕ) [NeZero q] (t : ℝ) (ht : 100 ≤ t) :
    (t + 1) / (2 * Real.pi) * Real.log (t + 1) ≤ Real.exp (0.6 * t) / 4 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have hcoef : (0 : ℝ) ≤ (t + 1) / (2 * Real.pi) := by positivity
  have hlog : Real.log (t + 1) ≤ t + 1 := by
    have := Real.log_le_sub_one_of_pos ht1
    linarith
  have step1 : (t + 1) / (2 * Real.pi) * Real.log (t + 1)
      ≤ (t + 1) / (2 * Real.pi) * (t + 1) :=
    mul_le_mul_of_nonneg_left hlog hcoef
  have hx : (0 : ℝ) < 0.6 * t := by linarith
  have hser := Real.sum_le_exp_of_nonneg hx.le 4
  have hx3 : (0.6 * t) ^ 3 / 6 ≤ Real.exp (0.6 * t) := by
    have hsum : (0.6 * t) ^ 3 / 6
        ≤ ∑ i ∈ Finset.range 4, (0.6 * t) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
      nlinarith [hx, sq_nonneg (0.6 * t), pow_pos hx 3]
    linarith
  have hquad : (t + 1) / (2 * Real.pi) * (t + 1) ≤ Real.exp (0.6 * t) / 4 := by
    have h1 : (t + 1) ^ 2 ≤ 4 * t ^ 2 := by nlinarith [ht]
    have h2 : (t + 1) / (2 * Real.pi) * (t + 1) = (t + 1) ^ 2 / (2 * Real.pi) := by
      field_simp
    rw [h2]
    have h3 : (t + 1) ^ 2 / (2 * Real.pi) ≤ (0.6 * t) ^ 3 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_gt_three, ht, sq_nonneg t, pow_pos ht0 3]
    have h4 : (0.6 * t) ^ 3 / 24 ≤ Real.exp (0.6 * t) / 4 := by linarith
    linarith
  linarith

/-- The target, assembled from the three steps. The main term is the coefficient times the
logarithm of the quotient; the first leaf bounds that logarithm by the sum of the two logarithms,
the coefficient is nonnegative so it is multiplied through, the two halves are the second and the
third leaf, and the two quarters add up to the half. -/
theorem book_main_le_half_exp_split (q : ℕ) [NeZero q] (t : ℝ) (ht : 100 ≤ t) :
    ZeroCount1623.bookMain q (t + 1) ≤ exp (0.6 * t) / 2 := by
  have ht1 : (0 : ℝ) < t + 1 := by linarith
  have hpos : (0 : ℝ) ≤ (t + 1) / (2 * Real.pi) := div_nonneg ht1.le (by positivity)
  have hlog := log_arg_le q t ht
  have hq := main_q_half_le q t ht
  have hT := main_height_half_le q t ht
  have hmul := mul_le_mul_of_nonneg_left hlog hpos
  unfold ZeroCount1623.bookMain
  calc (t + 1) / (2 * Real.pi) *
        Real.log ((q : ℝ) * (t + 1) / (2 * Real.pi * Real.exp 1))
      ≤ (t + 1) / (2 * Real.pi) * (Real.log (q : ℝ) + Real.log (t + 1)) := hmul
    _ = (t + 1) / (2 * Real.pi) * Real.log (q : ℝ)
          + (t + 1) / (2 * Real.pi) * Real.log (t + 1) := by ring
    _ ≤ exp (0.6 * t) / 4 + exp (0.6 * t) / 4 := by linarith
    _ = exp (0.6 * t) / 2 := by ring
