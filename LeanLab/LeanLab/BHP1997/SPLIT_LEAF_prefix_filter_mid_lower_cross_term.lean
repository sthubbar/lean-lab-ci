/-
Split of the lower-middle cross-term leaf into a complex norm expansion identity,
a prefix-versus-full norm comparison, and the squaring step that converts the
comparison into nonnegativity of the squared norm difference.
AI wrote the Lean code.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_lower

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the algebraic norm expansion step, expressing twice the real part of
the cross product plus the squared suffix norm as the difference of the squared
norms of the combined and kept sums. -/
theorem LEAF_prefix_filter_mid_lower_cross_term_norm_expand (P R : ℂ) :
    2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 = ‖P + R‖ ^ 2 - ‖P‖ ^ 2 := by
  have h := Complex.normSq_add P R
  simp only [Complex.normSq_eq_norm_sq] at h
  linarith

/-- LEAF: the prefix-versus-full norm comparison step, asserting that the kept
prefix sum has norm at most the norm of the combined kept and discarded sums. -/
theorem LEAF_prefix_filter_mid_lower_cross_term_prefix_le_full (P R : ℂ) :
    ‖P‖ ≤ ‖P + R‖ := by
  sorry

/-- LEAF: the squaring step, converting the prefix-versus-full norm comparison
into nonnegativity of the difference of squared norms. -/
theorem LEAF_prefix_filter_mid_lower_cross_term_sq_of_le (P R : ℂ)
    (h : ‖P‖ ≤ ‖P + R‖) :
    0 ≤ ‖P + R‖ ^ 2 - ‖P‖ ^ 2 := by
  have hP : 0 ≤ ‖P‖ := norm_nonneg _
  have hPR : 0 ≤ ‖P + R‖ := norm_nonneg _
  nlinarith

/-- Assembly: rewrite the cross term by the norm expansion identity and apply
the squaring step to the prefix-versus-full comparison. -/
theorem LEAF_prefix_filter_mid_lower_cross_term_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∀ x : ℝ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        x ^ (11 / 20 + ε) ≤ t ∧ t ≤ 3 / 2 * x ^ (11 / 20 + ε) →
        2 ≤ x ^ (11 / 20 + ε) →
        0 ≤ 2 * (((∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))) *
          (starRingEnd ℂ) (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q)))).re) +
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ^ 2  := by
  intro x q hq hqx χ hχ t ht hx2
  let P : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))
  let R : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))
  change 0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2
  rw [LEAF_prefix_filter_mid_lower_cross_term_norm_expand P R]
  exact LEAF_prefix_filter_mid_lower_cross_term_sq_of_le P R
    (LEAF_prefix_filter_mid_lower_cross_term_prefix_le_full P R)

end LeanLab.BHP1997.DecompC165d
