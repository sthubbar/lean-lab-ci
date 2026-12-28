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
  have hpow := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ))).comp
    Real.tendsto_log_atTop
  filter_upwards [tendsto_atTop.1 hpow (90 / 11 : ℝ), eventually_gt_atTop (1 : ℝ)] with x hxpow hx
  change (90 / 11 : ℝ) ≤ Real.log x ^ (1 / 10 : ℝ) at hxpow
  have hlog := Real.log_pos hx
  have hsplit : Real.log x ^ (9 / 10 : ℝ) * Real.log x ^ (1 / 10 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hlog]
    norm_num
  have hbound := mul_le_mul_of_nonneg_left hxpow (Real.rpow_nonneg hlog.le (9 / 10 : ℝ))
  rw [hsplit] at hbound
  linarith

/-- LEAF: Step 2 of 5, the exponentiated cutoff comparison. Exponentiating the
logarithm inequality shows the real sieve weight cutoff is at most the real power
x to the eleven ninetieths once x is large. -/
theorem leaf_initial_cutoff_exp_le :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp ((Real.log x) ^ (9 / 10 : ℝ)) ≤ x ^ (11 / 90 : ℝ) := by
  filter_upwards [leaf_initial_cutoff_log_le, eventually_gt_atTop (1 : ℝ)] with x h hx
  calc
    _ ≤ Real.exp (Real.log x * (11 / 90 : ℝ)) :=
      Real.exp_le_exp.mpr (by simpa only [mul_comm] using h)
    _ = _ := (Real.rpow_def_of_pos (zero_lt_one.trans hx) (11 / 90 : ℝ)).symm

/-- LEAF: Step 3 of 5, the natural cutoff comparison. Taking the natural ceiling
preserves the exponentiated bound, and the low cutoff is by definition the
ceiling of x to the eleven ninetieths, so the natural sieve weight cutoff is at
most the low cutoff once x is large. -/
theorem leaf_initial_cutoff_ceil_le :
    ∀ᶠ x : ℝ in Filter.atTop,
      ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x := by
  filter_upwards [leaf_initial_cutoff_exp_le] with x hx
  exact Nat.ceil_mono hx

/-- LEAF: Step 4 of 5, the sifted factor on the rough support. If the natural
sieve weight cutoff is at most the low cutoff, then every index whose rough
indicator at the low cutoff equals one also has no prime divisor below the sieve
weight cutoff, so the sifted weight there equals one. -/
theorem leaf_initial_cutoff_rough_support (x : ℝ) (k : ℕ)
    (hZ : ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x) :
    lowerC1 x k = 1 →
      siftedWeight k ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ = 1 := by
  intro h
  have hk : k = 1 ∨ lowCut x ≤ k.minFac := by
    by_contra hnot
    simp [lowerC1, roughIndicator, hnot] at h
  have hs := hk.imp_right (hZ.trans ·)
  unfold siftedWeight
  exact ite_eq_left hs

/-- LEAF: Step 5 of 5, the collapsed rough coefficient. Either the rough indicator
vanishes and both sides vanish, or it equals one and the sifted factor equals one
by the previous step, so the rough coefficient times its sifted factor collapses
to the rough coefficient under the cutoff comparison. -/
theorem leaf_initial_cutoff_sifted_mul (x : ℝ) (k : ℕ)
    (hZ : ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x) :
    lowerC1 x k * siftedWeight k ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ =
      lowerC1 x k := by
  by_cases hk : k = 1 ∨ lowCut x ≤ k.minFac
  · have h : lowerC1 x k = 1 := by simp [lowerC1, roughIndicator, hk]
    rw [leaf_initial_cutoff_rough_support x k hZ h, mul_one]
  · have h : lowerC1 x k = 0 := by simp [lowerC1, roughIndicator, hk]
    rw [h, zero_mul]

/-- Assembly of `leaf_initial_tapered_sifted_eq_rough_split` from the five leaves.
The cutoff comparison supplies the eventually valid bound on the natural sieve
weight cutoff; unfolding the sifted family and collapsing the product by the
final leaf gives the sealed identity on every index, hence on the dyadic window. -/
theorem leaf_initial_tapered_sifted_eq_rough_split :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ dyadic x,
      (taperSift lowerC1) x k = bump ((k : ℝ) / x) * lowerC1 x k := by
  filter_upwards [leaf_initial_cutoff_ceil_le] with x hx k hk
  have hZ : ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x := hx
  show bump ((k : ℝ) / x) * section4SiftedFamily lowerC1 x k =
    bump ((k : ℝ) / x) * lowerC1 x k
  rw [section4SiftedFamily, leaf_initial_cutoff_sifted_mul x k hZ]

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208
