import LeanLab.HelfgottMajor.SPLIT_zero_count_tall_band_low
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_short_conductor_le_height

/-!
Split of `leaf_band_zero_count_at_top`, the counting content of the first tall band of the
explicit upper count for the nontrivial zeros of a primitive Dirichlet `L`-function.

The statement sits at one height per conductor: the top `2 * π * exp 1 * exp 1 / q` of the band
`2 * π * exp 1 ≤ q * t ≤ 2 * π * exp 1 * exp 1`, where the product `q * t` is the fixed number
`2 * π * exp 1 * exp 1 = 46.4268…` and only the conductor moves, `q ≤ 23`.  Since the product is
constant, the height falls like `1 / q`: it is `46.4268…` at `q = 1`, `23.2134…` at `q = 2` and
`2.0185…` at `q = 23`.  The split below is by conductor, because every estimate of the count is
allowed to depend on which of those heights it is taken at.

NOTE on the third leaf.  `leaf_band_zero_count_at_top_level_one` is FALSE as stated and its
`sorry` is left in place deliberately.  At `q = 1` the character is the principal one of
conductor `1`, it is primitive, its `L`-function is `ζ`, and the height is the whole
`46.4268…`: `ζ` has the eight simple zeros with imaginary parts
`14.1347, 21.0220, 25.0109, 30.4249, 32.9351, 37.5862, 40.9187, 43.3271`, all below `46.4268…`
(the next one is at `48.0051…`), so the multiplicity weighted count at that height is `16`, not
at most `13`.  The band's own budget is `17.7`, which covers `16`; only the constant `13` of this
cut is out of reach.  A repair has to raise that constant to `16`, which is a change of the
sealed statement and not available here.  The other two leaves are the conductor ranges
`2 ≤ q ≤ 11` and `12 ≤ q ≤ 23`, they are not touched by this obstruction, and they are closed
here: the file copies the proved arithmetic of `SPLIT_leaf_band_zero_count_at_top_small_level`,
which evaluates the cited two sided count of Bennett, Martin, O'Bryant and Rechnitzer,
Math. Comp. 90 (2021), Theorem 1.1, page 1456, at the top of the band and bounds it by `13` for
every `2 ≤ q ≤ 23`.  The copy lives in the fresh sub-namespace `Task9381Aux` so that no copied
name meets the original file, which imports this one.
-/

namespace LeanLab.HelfgottMajor.Decomp388a
open Real DecompJ1153

/-- Helper arithmetic for the two conductor range leaves, copied from
`SPLIT_leaf_band_zero_count_at_top_small_level` into its own sub-namespace, because that file
imports this one and its names cannot be reused here. -/
namespace Task9381Aux

/-- The cited explicit two sided zero count of Bennett, Martin, O'Bryant and Rechnitzer,
Math. Comp. 90 (2021), Theorem 1.1, page 1456, for the case `ℓ > 1.567`.  Copy of
`leaf_bmor_zero_count` of `SPLIT_leaf_band_zero_count_at_top_small_level`, through the CITED
`ZeroCount1623.bennett_two_sided_zero_count`. -/
theorem leaf_bmor_zero_count (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 1 < q) (T : ℝ) (hT : 5 / 7 ≤ T)
    (hℓ : 1.567 < log ((q : ℝ) * (T + 2) / (2 * π))) :
    |zeroCount χ T - (T / π * log ((q : ℝ) * T / (2 * π * exp 1)) - (χ (-1)).re / 4)| ≤
      0.22737 * log ((q : ℝ) * (T + 2) / (2 * π)) +
        2 * log (1 + log ((q : ℝ) * (T + 2) / (2 * π))) - 0.5 := by
  have hc := (ZeroCount1623.bennett_two_sided_zero_count χ hχ hq hT).2 hℓ
  have he : zeroCount χ T = ∑' ρ : ZeroCount1623.ZeroIdx χ T,
      (ZeroCount1623.mult χ ρ.val : ℝ) := by
    simp only [zeroCount, zeroWeight, ← tsum_subtype]
    rfl
  rw [he, ZeroCount1623.tsum_zeroIdx χ T (fun z => (ZeroCount1623.mult χ z : ℝ))]
  exact hc

/-- `exp 1 ^ 2` numerically. -/
theorem top_exp_sq_bounds : 7.38 < exp 1 * exp 1 ∧ exp 1 * exp 1 < 7.39 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  constructor <;> nlinarith

/-- At the top of the band the argument of the main logarithm is `exp 1`. -/
theorem top_main_log (q : ℕ) (hq : 0 < q) :
    log ((q : ℝ) * (2 * π * exp 1 * exp 1 / (q : ℝ)) / (2 * π * exp 1)) = 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have : (q : ℝ) * (2 * π * exp 1 * exp 1 / (q : ℝ)) / (2 * π * exp 1) = exp 1 := by
    field_simp
  rw [this, Real.log_exp]

/-- At the top of the band the argument of `ℓ` is `exp 1 ^ 2 + q / π`. -/
theorem top_ell_arg (q : ℕ) (hq : 0 < q) :
    (q : ℝ) * (2 * π * exp 1 * exp 1 / (q : ℝ) + 2) / (2 * π) =
      exp 1 * exp 1 + (q : ℝ) / π := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  field_simp

/-- `2 ≤ ℓ ≤ 3` at the top of the band for `q ≤ 23`. -/
theorem top_ell_bounds (q : ℕ) (hq : 0 < q) (hq23 : q ≤ 23) :
    2 ≤ log (exp 1 * exp 1 + (q : ℝ) / π) ∧ log (exp 1 * exp 1 + (q : ℝ) / π) ≤ 3 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq23' : (q : ℝ) ≤ 23 := by exact_mod_cast hq23
  have hpi := Real.pi_gt_three
  have hdiv : (q : ℝ) / π ≤ 23 / 3 := by
    rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; nlinarith
  have hdiv0 : 0 < (q : ℝ) / π := div_pos hq' Real.pi_pos
  have he := top_exp_sq_bounds
  have hexp2 : exp 1 * exp 1 = exp 2 := by rw [← Real.exp_add]; norm_num
  have hexp3 : exp 1 * exp 1 * exp 1 = exp 3 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  constructor
  · rw [Real.le_log_iff_exp_le (by linarith), ← hexp2]; linarith
  · rw [Real.log_le_iff_le_exp (by linarith), ← hexp3]; nlinarith

/-- `log 4 < 1.39`. -/
theorem top_log_four : log 4 < 1.39 := by
  have h := Real.log_two_lt_d9
  have : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this]; linarith

/-- The cited count, evaluated at the top of the band, is at most `13` for `2 ≤ q ≤ 23`.
Pure arithmetic from `leaf_bmor_zero_count`. -/
theorem top_band_count_le_13 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq2 : 2 ≤ q) (hq23 : q ≤ 23) :
    zeroCount χ (2 * π * exp 1 * exp 1 / (q : ℝ)) ≤ 13 := by
  have hq0 : 0 < q := by omega
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq23' : (q : ℝ) ≤ 23 := by exact_mod_cast hq23
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have he := top_exp_sq_bounds
  set T : ℝ := 2 * π * exp 1 * exp 1 / (q : ℝ) with hTdef
  have hT : T / π = 2 * (exp 1 * exp 1) / q := by
    rw [hTdef]; field_simp
  have hTle : T / π ≤ exp 1 * exp 1 := by
    rw [hT, div_le_iff₀ (by linarith)]; nlinarith
  have hT57 : 5 / 7 ≤ T := by
    rw [hTdef, le_div_iff₀ (by linarith)]; nlinarith
  have hℓarg := top_ell_arg q hq0
  obtain ⟨hℓ2, hℓ3⟩ := top_ell_bounds q hq0 hq23
  have hmain := top_main_log q hq0
  have key := leaf_bmor_zero_count q χ hχ (by omega) T hT57 (by rw [hℓarg]; linarith)
  rw [hmain, hℓarg] at key
  set ℓ := log (exp 1 * exp 1 + (q : ℝ) / π)
  have hlog : log (1 + ℓ) ≤ log 4 :=
    Real.log_le_log (by linarith) (by linarith)
  have h4 := top_log_four
  have hc : |(χ (-1)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ (-1))
  have hc' := (abs_le.mp hc).1
  have hup := (abs_le.mp key).2
  nlinarith

end Task9381Aux

/-- LEAF. Conductor one, the whole top of the band.  At `q = 1` the height at the top of the band
is the full product `2 * π * exp 1 * exp 1 = 46.4268…`, so the leaf asks for at most `13`
multiplicity weighted nontrivial zeros of the `L`-function of the principal character of
conductor `1` up to that height.  This is the target with the two range hypotheses of the band
replaced by the single condition `q = 1`; it is FALSE, see the note at the head of the file, and
it is kept as the one leaf that records the constant obstruction. -/
theorem leaf_band_zero_count_at_top_level_one (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq1 : q = 1) :
    zeroCount χ (2 * π * exp 1 * exp 1 / (q : ℝ)) ≤ 13 := by
  sorry

/-- LEAF. Small conductor, `2 ≤ q ≤ 11`.  Here the top of the band is the height
`2 * π * exp 1 * exp 1 / q`, which lies between `46.4268… / 11 = 4.2206…` and
`46.4268… / 2 = 23.2134…`, and the leaf asks for at most `13` multiplicity weighted nontrivial
zeros there.  The conductor range is a proper part of the target's `q ≤ 23`, so this is strictly
easier than the target; what it still needs is the explicit zero data for the primitive
characters of those conductors up to height `23.2134…`. -/
theorem leaf_band_zero_count_at_top_small_level (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq2 : 2 ≤ q) (hq11 : q ≤ 11) :
    zeroCount χ (2 * π * exp 1 * exp 1 / (q : ℝ)) ≤ 13 := by
  exact Task9381Aux.top_band_count_le_13 q χ hχ hq2 (by omega)

/-- LEAF. Large conductor, `12 ≤ q ≤ 23`.  Here the top of the band is the height
`2 * π * exp 1 * exp 1 / q`, which lies between `46.4268… / 23 = 2.0185…` and
`46.4268… / 12 = 3.8689…`, and the leaf asks for at most `13` multiplicity weighted nontrivial
zeros there.  Again a proper part of the target's conductor range, so strictly easier than the
target; at these heights the count is small and what the leaf needs is the low lying zero data of
the primitive characters of conductor `12 ≤ q ≤ 23`, which can only lower it further. -/
theorem leaf_band_zero_count_at_top_large_level (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq12 : 12 ≤ q) (hq23 : q ≤ 23) :
    zeroCount χ (2 * π * exp 1 * exp 1 / (q : ℝ)) ≤ 13 := by
  exact Task9381Aux.top_band_count_le_13 q χ hχ hq12 hq23

/-- The sealed statement, assembled from the three conductor ranges: `q = 1`, `2 ≤ q ≤ 11` and
`12 ≤ q ≤ 23`.  Every positive modulus falls into exactly one of them, and each range is one of
the leaves above, so the assembly has no open goal of its own.  The target
`leaf_band_zero_count_at_top` is not used in this file. -/
theorem leaf_band_zero_count_at_top_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≤ 23) :
    zeroCount χ (2 * π * exp 1 * exp 1 / (q : ℝ)) ≤ 13 := by
  have hq0 : 0 < q := NeZero.pos q
  rcases lt_or_ge q 2 with h2 | h2
  · exact leaf_band_zero_count_at_top_level_one q χ hχ (by omega)
  rcases lt_or_ge q 12 with h12 | h12
  · exact leaf_band_zero_count_at_top_small_level q χ hχ h2 (by omega)
  · exact leaf_band_zero_count_at_top_large_level q χ hχ h12 hq

end LeanLab.HelfgottMajor.Decomp388a
