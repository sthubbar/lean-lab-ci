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

/-- Elementary core of the cutoff comparison: eventually the nine-tenths power of a
real variable is at most eleven ninetieths of it. AI wrote the Lean code. -/
private theorem cutoff_log_le_core_z6p3m :
    ∀ᶠ y : ℝ in Filter.atTop,
      y ^ (9 / 10 : ℝ) ≤ (11 / 90 : ℝ) * y := by
  rw [Filter.eventually_atTop]
  refine ⟨max ((90 / 11 : ℝ) ^ (10 : ℕ)) 1, ?_⟩
  intro y hy
  have hyC : (90 / 11 : ℝ) ^ (10 : ℕ) ≤ y := le_trans (le_max_left _ _) hy
  have hy1 : (1 : ℝ) ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hbase : 0 ≤ (90 / 11 : ℝ) := by norm_num
  have hpow : ((90 / 11 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = (90 / 11 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    norm_num
  have hy10 : (90 / 11 : ℝ) ≤ y ^ (1 / 10 : ℝ) := by
    calc (90 / 11 : ℝ) = ((90 / 11 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := hpow.symm
      _ ≤ y ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hyC (by norm_num)
  have hdiv : y ^ (9 / 10 : ℝ) = y / y ^ (1 / 10 : ℝ) := by
    have he : (9 / 10 : ℝ) = 1 - 1 / 10 := by norm_num
    rw [he, Real.rpow_sub hy0, Real.rpow_one]
  have hmul : (1 : ℝ) ≤ (11 / 90 : ℝ) * y ^ (1 / 10 : ℝ) := by
    have hstep := mul_le_mul_of_nonneg_left hy10 (by norm_num : (0 : ℝ) ≤ 11 / 90)
    have hone : (11 / 90 : ℝ) * (90 / 11 : ℝ) = 1 := by norm_num
    linarith
  rw [hdiv, div_le_iff₀ (Real.rpow_pos_of_pos hy0 _)]
  calc y = y * 1 := by ring
    _ ≤ y * ((11 / 90 : ℝ) * y ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul (le_of_lt hy0)
    _ = (11 / 90 : ℝ) * y * y ^ (1 / 10 : ℝ) := by ring

/-- LEAF: Step 1 of 5, the analytic seed of the cutoff comparison. For large x the
nine-tenths power of the real logarithm is at most eleven ninetieths of the
logarithm, which is exactly what makes the sieve weight cutoff smaller than the
low cutoff. -/
theorem leaf_initial_cutoff_log_le :
    ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x) ^ (9 / 10 : ℝ) ≤ (11 / 90 : ℝ) * Real.log x := by
  exact Real.tendsto_log_atTop.eventually cutoff_log_le_core_z6p3m

/-- LEAF: Step 2 of 5, the exponentiated cutoff comparison. Exponentiating the
logarithm inequality shows the real sieve weight cutoff is at most the real power
x to the eleven ninetieths once x is large. -/
theorem leaf_initial_cutoff_exp_le : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp ((Real.log x) ^ (9 / 10 : ℝ)) ≤ x ^ (11 / 90 : ℝ) := by
  filter_upwards [leaf_initial_cutoff_log_le, Filter.eventually_atTop.2 ⟨(1 : ℝ), fun x hx => hx⟩]
    with x hx hx1
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  calc (Real.log x) ^ (9 / 10 : ℝ) ≤ (11 / 90 : ℝ) * Real.log x := hx
    _ = Real.log x * (11 / 90 : ℝ) := by ring

/-- LEAF: Step 3 of 5, the natural cutoff comparison. Taking the natural ceiling
preserves the exponentiated bound, and the low cutoff is by definition the
ceiling of x to the eleven ninetieths, so the natural sieve weight cutoff is at
most the low cutoff once x is large. -/
theorem leaf_initial_cutoff_ceil_le :
    ∀ᶠ x : ℝ in Filter.atTop,
      ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x := by
  filter_upwards [leaf_initial_cutoff_exp_le] with x hx
  unfold lowCut
  exact Nat.ceil_mono hx

/-- LEAF: Step 4 of 5, the sifted factor on the rough support. If the natural
sieve weight cutoff is at most the low cutoff, then every index whose rough
indicator at the low cutoff equals one also has no prime divisor below the sieve
weight cutoff, so the sifted weight there equals one. -/
theorem leaf_initial_cutoff_rough_support (x : ℝ) (k : ℕ)
    (hZ : ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x) :
    lowerC1 x k = 1 →
      siftedWeight k ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ = 1 := by
  intro h1
  unfold lowerC1 at h1
  rw [rough_indicator_support] at h1
  rw [sifted_weight_support]
  intro p hp hpz hpn
  exact h1 p hp (lt_of_lt_of_le hpz hZ) hpn

/-- LEAF: Step 5 of 5, the collapsed rough coefficient. Either the rough indicator
vanishes and both sides vanish, or it equals one and the sifted factor equals one
by the previous step, so the rough coefficient times its sifted factor collapses
to the rough coefficient under the cutoff comparison. -/
theorem leaf_initial_cutoff_sifted_mul (x : ℝ) (k : ℕ)
    (hZ : ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x) :
    lowerC1 x k * siftedWeight k ⌈Real.exp ((Real.log x) ^ (9 / 10 : ℝ))⌉₊ =
      lowerC1 x k := by
  by_cases h1 : lowerC1 x k = 1
  · rw [h1, leaf_initial_cutoff_rough_support x k hZ h1, one_mul]
  · have h0 : lowerC1 x k = 0 := by
      unfold lowerC1 roughIndicator
      split_ifs with hcond
      · exfalso
        exact h1 (by unfold lowerC1 roughIndicator; rw [ite_eq_left hcond])
      · rfl
    rw [h0, zero_mul]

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
