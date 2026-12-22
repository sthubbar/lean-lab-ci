/-
P0069 page 3, display 1.8. The existing modulus three witness
refutes the extra unrestricted prefix comparisons in the lab.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.RefuteUpperSlackNonprincipalTask886
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_lower_cross_term
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- CONDITIONAL on Theorem 4 and Lemma 9. Constant absorption
has the same quantifiers and bound as the refuted prefix estimate. -/
theorem upper_slack_uniform_constant_absorption_false_task895
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ¬ (type_of% @LEAF_uniform_constant_absorption) := by
  exact upper_slack_split_nonprincipal_twisted_false_task886 h4 h9

/-- CONDITIONAL on Theorem 4 and Lemma 9. The middle cutoff is shared
by both halves. The two prime terms cancel only in the full sum. -/
theorem upper_slack_middle_prefix_bounds_false_task895
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    (¬ (type_of% @LEAF_prefix_filter_mid_lower)) ∧
      (¬ (type_of% @LEAF_prefix_filter_mid_upper)) ∧
      (¬ (type_of% @LEAF_prefix_filter_mid_upper_cross_term)) := by
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  let ε : ℝ := 1 / 10 ^ 8
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := le_rfl
  obtain ⟨x, lam, χ, hY, hq, hχ, hb, hlo, hprefix, hfull⟩ :=
    upper_normalized_middle_prefix_counterexample hε hε8
  let Y := x ^ (11 / 20 + ε)
  let t := 3 / 2 * Y
  have hY2 : 2 ≤ Y := hY
  have htlo : Y ≤ t := by dsimp only [t]; linarith
  have hthi : t ≤ 2 * Y := by dsimp only [t]; linarith
  let P : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
    (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)
  let S : ℂ := ∑ m ∈ rightInterval ε x, (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)
  have hP : ‖P‖ = 1 := hprefix
  have hS : ‖S‖ = 0 := hfull
  have hcontr : ¬ ‖P‖ ≤ ‖S‖ := by rw [hP, hS]; norm_num
  refine ⟨fun h => hcontr ?_, fun h => hcontr ?_, fun h => ?_⟩
  · exact h h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb hlo
      (A := 2) (by norm_num) x 3 (by norm_num) hq χ hχ t ⟨htlo, le_rfl⟩
  · exact h h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb hlo
      (A := 2) (by norm_num) x 3 (by norm_num) hq χ hχ t ⟨le_rfl, hthi⟩
  · let R : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬ (m : ℝ) ≤ t),
      (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)
    have hsplit : S = P + R := LEAF_prefix_filter_mid_upper_sum_split (t := t) lam 3 χ
    have hcross : 0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 :=
      h h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb hlo
        (A := 2) (by norm_num) x 3 (by norm_num) hq χ hχ t ⟨le_rfl, hthi⟩ hY2
    have hsquare := Complex.normSq_add P R
    rw [← hsplit] at hsquare
    simp only [Complex.normSq_eq_norm_sq, hP, hS] at hsquare
    linarith

/-- Cancellation at P equal to one and R equal to minus one refutes
the unrestricted norm comparisons and the claimed cross-term sign. -/
theorem upper_slack_prefix_norm_comparisons_false_task895 :
    (¬ (type_of% @LEAF_prefix_filter_mid_lower_cross_term_prefix_le_full)) ∧
      (¬ (type_of% @LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_prefix_le_full)) ∧
      (¬ (type_of% @LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := h (1 : ℂ) (-1)
    norm_num at hc
  · intro h
    have hc := h (1 : ℂ) (-1)
    norm_num at hc
  · intro h
    have hc := h (1 : ℂ) (-1)
    rw [LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_expand] at hc
    norm_num at hc

end LeanLab.BHP1997.DecompC165d
