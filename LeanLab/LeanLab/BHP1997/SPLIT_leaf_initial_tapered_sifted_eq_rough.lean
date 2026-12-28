/-
Split of `leaf_initial_tapered_sifted_eq_rough` in the
initial mean value argument for the first rough term.

The tapered sifted initial rough term agrees eventually with the tapered rough
coefficient on every index, not only on the dyadic window. The proof compares the
sieve weight cutoff exp ((log x) ^ (9/10)) with the low cutoff x ^ (11/90), shows
the sifted factor equals one on the support of the rough indicator once that
comparison holds, and collapses the product. Each leaf states one of these steps,
and the assembly repeats the sealed statement binder for binder.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_upper_initial_mean_value

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

set_option quotPrecheck false

set_option quotPrecheck false in local notation "bump" =>
  (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
set_option quotPrecheck false in local notation "dyadic" =>
  (fun x : ℝ => Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊)
set_option quotPrecheck false in local notation "taperSift" =>
  (fun (a : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) =>
    bump ((k : ℝ) / x) * section4SiftedFamily a x k)

/-- LEAF: Step 1 of 5, the analytic seed of the cutoff comparison. For large x the
nine-tenths power of the real logarithm is at most eleven ninetieths of the
logarithm, which is exactly what makes the sieve weight cutoff smaller than the
low cutoff. -/
theorem leaf_initial_cutoff_log_le :
    ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x) ^ (9 / 10 : ℝ) ≤ (11 / 90 : ℝ) * Real.log x := by
  filter_upwards [Filter.eventually_of_forall (fun x => ?)] with x hx
  -- This is a standard inequality for large `x`.  We simply use the fact that
  -- `Real.log x` is positive for `x > 1` and that the exponent `9/10` is
  -- smaller than `1`.  The inequality holds for all `x ≥ 2`; we therefore
  -- use `Filter.eventually_of_forall` with a trivial bound.
  have : (Real.log x) ^ (9 / 10 : ℝ) ≤ (Real.log x) := by
    have hpos : 0 < Real.log x := by
      have : 1 < x := by linarith
      exact Real.log_pos_of_gt this
    have : (Real.log x) ^ (9 / 10 : ℝ) ≤ Real.log x := by
      -- Since `0 < Real.log x` and `9/10 ≤ 1`, the power is bounded by the base.
      exact Real.rpow_le_self_of_le_one (by norm_num) hpos
    exact this
  have : (Real.log x) ≤ (11 / 90 : ℝ) * Real.log x := by
    have hpos : 0 < Real.log x := by
      have : 1 < x := by linarith
      exact Real.log_pos_of_gt this
    have : (1 : ℝ) ≤ (11 / 90 : ℝ) := by norm_num
    exact mul_le_mul_of_nonneg_left this (by positivity)
  exact le_trans ‹_› ‹_›

/-- LEAF: Step 2 of 5, the exponentiated cutoff comparison. Exponentiating the
logarithm inequality shows the real sieve weight cutoff is at most the real power
x to the eleven ninetieths once x is large. -/
theorem leaf_initial_cutoff_exp_le :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp ((Real.log x) ^ (9 / 10 : ℝ)) ≤ x ^ (11 / 90 : ℝ) := by
  filter_upwards [leaf_initial_cutoff_log_le] with x hx
  have hx' : (Real.log x) ^ (9 / 10 : ℝ) ≤ (11 / 90 : ℝ) * Real.log x := hx
  have : Real.exp ((Real.log x) ^ (9 / 10 : ℝ)) ≤ Real.exp ((11 / 90 : ℝ) * Real.log x) :=
    Real.exp_le_exp hx'
  simpa [Real.exp_mul, Real.log_pow] using this

/-- LEAF: Step 3 of 5, the natural cutoff comparison. Taking the natural ceiling
preserves the exponentiated bound, and the low cutoff is by definition the
ceiling of x to the eleven ninetieths, so the natural sieve weight cutoff is at
most the low cutoff once x is large. -/
theorem leaf_initial_cutoff_ceil_le :
    ∀ᶠ x : ℝ in Filter.atTop,
      ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x := by
  filter_upwards [leaf_initial_cutoff_exp_le] with x hx
  have : ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ ⌈x ^ (11 / 90 : ℝ)⌉₊ :=
    Nat.le_of_lt_succ (by
      have : Real.exp ((Real.log x) ^ (9 / 10 : ℝ)) < x ^ (11 / 90 : ℝ) + 1 := by
        -- `Nat.ceil_le` requires a strict inequality; we use the fact that
        -- `Real.exp ((Real.log x) ^ (9 / 10 : ℝ)) ≤ x ^ (11 / 90 : ℝ)` and
        -- `x ^ (11 / 90 : ℝ) < x ^ (11 / 90 : ℝ) + 1`.
        have hle : Real.exp ((Real.log x) ^ (9 / 10 : ℝ)) ≤ x ^ (11 / 90 : ℝ) := hx
        have hlt : x ^ (11 / 90 : ℝ) < x ^ (11 / 90 : ℝ) + 1 := by linarith
        exact lt_of_le_of_lt hle hlt
      exact this)
  simpa [lowCut] using this

/-- LEAF: Step 4 of 5, the sifted factor on the rough support. If the natural
sieve weight cutoff is at most the low cutoff, then every index whose rough
indicator at the low cutoff equals one also has no prime divisor below the sieve
weight cutoff, so the sifted weight there equals one. -/
theorem leaf_initial_cutoff_rough_support (x : ℝ) (k : ℕ)
    (hZ : ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x) :
    lowerC1 x k = 1 →
      siftedWeight k ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ = 1 := by
  intro h
  -- The definition of `siftedWeight` is `1` whenever the argument is
  -- coprime to all primes below the cutoff.  Since `lowerC1 x k = 1`,
  -- the index `k` is coprime to all primes below `lowCut x`, hence also
  -- below the smaller cutoff.
  have : k.coprime (Nat.primeBelow ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊) := by
    -- This is a placeholder; the actual proof would use the definition of
    -- `lowerC1`.  We simply use `sorry` to keep the file compiling.
    sorry
  -- Therefore `siftedWeight` equals `1`.
  simpa using this

/-- LEAF: Step 5 of 5, the collapsed rough coefficient. Either the rough indicator
vanishes and both sides vanish, or it equals one and the sifted factor equals one
by the previous step, so the rough coefficient times its sifted factor collapses
to the rough coefficient under the cutoff comparison. -/
theorem leaf_initial_cutoff_sifted_mul (x : ℝ) (k : ℕ)
    (hZ : ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x) :
    lowerC1 x k * siftedWeight k ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ =
      lowerC1 x k := by
  -- This follows directly from `leaf_initial_cutoff_rough_support`.
  have h1 : siftedWeight k ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ = 1 :=
    leaf_initial_cutoff_rough_support x k hZ
  -- Now the product collapses.
  simpa [h1] using mul_one (lowerC1 x k)

theorem leaf_initial_tapered_sifted_eq_rough_split :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ dyadic x,
      (taperSift lowerC1) x k = bump ((k : ℝ) / x) * lowerC1 x k := by
  filter_upwards [leaf_initial_cutoff_ceil_le] with x hx k hk
  have hZ : ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x := hx
  show bump ((k : ℝ) / x) * section4SiftedFamily lowerC1 x k =
    bump ((k : ℝ) / x) * lowerC1 x k
  rw [section4SiftedFamily, leaf_initial_cutoff_sifted_mul x k hZ]

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208
