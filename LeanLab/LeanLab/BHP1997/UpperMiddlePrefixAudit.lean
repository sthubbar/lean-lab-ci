import LeanLab.BHP1997.UpperPrefixCounterexample866
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_lower
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper

/-!
P0069 pages 3 and 53. The finite cancellation example refutes both
middle-prefix comparisons and both cross-term leaves in the lab.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex DecompC165b

/-- The endpoint shared by the lower and upper middle ranges supplies
a counterexample to both comparisons and to both cross-term claims. -/
theorem upper_middle_prefix_leaves_refutation (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ¬ (type_of% @LEAF_prefix_filter_mid_lower) ∧
    ¬ (type_of% @LEAF_prefix_filter_mid_upper) ∧
    ¬ (type_of% @LEAF_prefix_filter_mid_lower_cross_term) ∧
    ¬ (type_of% @LEAF_prefix_filter_mid_upper_cross_term) := by
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  let ε : ℝ := 1 / 10 ^ 8
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := le_rfl
  obtain ⟨x, lam, χ, hY, hq, hχ, hb, hlo, hprefix, hfull⟩ :=
    upper_normalized_middle_prefix_counterexample hε hε8
  let Y := x ^ (11 / 20 + ε)
  let t := 3 / 2 * Y
  let S := rightInterval ε x
  let a (m : ℕ) := (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)
  let p := ∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ≤ t), a m
  let s := ∑ m ∈ S.filter (fun m : ℕ => ¬(m : ℝ) ≤ t), a m
  have ht₁ : Y ≤ t ∧ t ≤ 3 / 2 * Y := ⟨by dsimp [t]; linarith [show 2 ≤ Y from hY], le_rfl⟩
  have ht₂ : 3 / 2 * Y ≤ t ∧ t ≤ 2 * Y := ⟨le_rfl, by dsimp [t]; linarith [show 2 ≤ Y from hY]⟩
  have hp : ‖p‖ = 1 := hprefix
  have hzero : p + s = 0 := by
    refine (Finset.sum_filter_add_sum_filter_not S (fun m : ℕ => (m : ℝ) ≤ t) a).trans ?_
    exact norm_eq_zero.mp hfull
  have hs : s = -p := by
    calc
      s = (p + s) - p := by abel
      _ = -p := by rw [hzero, zero_sub]
  have hdiag : (p * (starRingEnd ℂ) p).re = ‖p‖ ^ 2 := by
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
      congrArg Complex.re (Complex.mul_conj p)
  have hcomp : ¬ ‖p‖ ≤ ‖∑ m ∈ S, a m‖ := by
    rw [hp, show ‖∑ m ∈ S, a m‖ = 0 from hfull]
    norm_num
  have hcross : ¬ 0 ≤ 2 * (p * (starRingEnd ℂ) s).re + ‖s‖ ^ 2 := by
    rw [hs, map_neg, mul_neg, Complex.neg_re, norm_neg, hdiag, hp]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact hcomp (h h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb hlo (A := 2)
      (by norm_num) x 3 (by norm_num) hq χ hχ t ht₁)
  · intro h
    exact hcomp (h h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb hlo (A := 2)
      (by norm_num) x 3 (by norm_num) hq χ hχ t ht₂)
  · intro h
    exact hcross (h h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb hlo (A := 2)
      (by norm_num) x 3 (by norm_num) hq χ hχ t ht₁ hY)
  · intro h
    exact hcross (h h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb hlo (A := 2)
      (by norm_num) x 3 (by norm_num) hq χ hχ t ht₂ hY)

end LeanLab.BHP1997.DecompC165d
