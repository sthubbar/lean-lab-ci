/-
Job BHPS, Opus wave. Proof of the leaf `leaf_initial_tapered_sifted_eq_rough` of
LeanLab.BHP1997.SPLIT_leaf_upper_initial_mean_value, stated in namespace
LeanLab.BHP1997.Recut884_T131DiscardedSplit1208.

VERBATIM COPY: the target module has an import closure of 154 modules, too long to build
here. This file imports the two modules that define every name the statement uses,
Sifted312 for `section4SiftedFamily` and `siftedWeight`, and MinorantDefs1208 for
`lowerC1`, `lowCut` and `roughIndicator`, repeats the three local notations of the
target file character for character, and repeats the statement character for character
under the name `leaf_initial_tapered_sifted_eq_rough_BHPS`.

Proof: once log x is at least 10^10, exp ((log x)^(9/10)) is at most x^(11/90), so the
sieve cutoff is at most lowCut x, and the sifted factor is one wherever lowerC1 x k is one.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Sifted312
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.OpusBHPS

open Classical Filter MeasureTheory LeanLab.BHP1997.DecompC165b
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators

set_option quotPrecheck false

set_option quotPrecheck false in local notation "bump" =>
  (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))
set_option quotPrecheck false in local notation "dyadic" =>
  (fun x : ℝ => Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊)
set_option quotPrecheck false in local notation "taperSift" =>
  (fun (a : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) =>
    bump ((k : ℝ) / x) * section4SiftedFamily a x k)

/-- For log x at least 10^10, the sieve cutoff exp ((log x)^(9/10)) is at most
x^(11/90). -/
theorem exp_log_pow_le_rpow_BHPS {x : ℝ} (hx : Real.exp (10 ^ 10) ≤ x) :
    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ x ^ (11 / 90 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L := Real.log x with hLdef
  have hL : (10 : ℝ) ^ 10 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hx0]; exact hx
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have h10 : (10 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have h1 : ((10 : ℝ) ^ 10) ^ (1 / 10 : ℝ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (10 : ℝ) = ((10 : ℝ) ^ 10) ^ (1 / 10 : ℝ) := h1.symm
      _ ≤ L ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by norm_num) hL (by norm_num)
  have hsplit : L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have hpos : 0 < L ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hkey : L ^ (9 / 10 : ℝ) ≤ 11 / 90 * L := by
    nlinarith
  rw [Real.rpow_def_of_pos hx0, ← hLdef]
  apply Real.exp_le_exp.mpr
  linarith

theorem leaf_initial_tapered_sifted_eq_rough_BHPS :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ k ∈ dyadic x,
      (taperSift lowerC1) x k = bump ((k : ℝ) / x) * lowerC1 x k := by
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (10 ^ 10))] with x hx k _
  have hcut : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x := by
    unfold lowCut
    exact Nat.ceil_mono (exp_log_pow_le_rpow_BHPS hx)
  show bump ((k : ℝ) / x) * section4SiftedFamily lowerC1 x k =
    bump ((k : ℝ) / x) * lowerC1 x k
  congr 1
  unfold section4SiftedFamily lowerC1 roughIndicator siftedWeight
  by_cases h1 : k = 1 ∨ lowCut x ≤ k.minFac
  · have h2 : k = 1 ∨ ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k.minFac := by
      rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (hcut.trans h)
    rw [if_pos h1, if_pos h2]; norm_num
  · rw [if_neg h1]; norm_num

end LeanLab.BHP1997.OpusBHPS

#print axioms LeanLab.BHP1997.OpusBHPS.leaf_initial_tapered_sifted_eq_rough_BHPS
