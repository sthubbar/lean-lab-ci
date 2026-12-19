/-
Split of the OPEN leaf `LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full` of
SPLIT_LEAF_prefix_filter_mid_upper_cross_term into the squared-norm expansion
identity, the cross-term nonnegativity estimate, and the conversion from a
nonnegative squared-norm difference to the norm comparison.  The new file adds
no definition and leaves every sealed statement untouched.  The assembly
`LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_split` has the target
statement verbatim and is proved from the three leaves with no sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper_cross_term

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the algebraic squared-norm expansion step, writing twice the real part
of the cross product of the kept-prefix sum and the conjugate of the
discarded-suffix sum, plus the squared norm of the suffix sum, as the difference
of the squared norms of the combined sum and the kept-prefix sum. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_expand (P R : ℂ) :
    2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 = ‖P + R‖ ^ 2 - ‖P‖ ^ 2 := by
  have h := Complex.normSq_add P R
  simp only [Complex.normSq_eq_norm_sq] at h
  linarith

/-- LEAF: the cross-term nonnegativity step, asserting that twice the real part
of the cross product of the kept-prefix sum with the conjugate of the
discarded-suffix sum, plus the squared norm of the suffix sum, is nonnegative;
this is the cancellation estimate that drives the prefix-versus-combined norm
comparison. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg (P R : ℂ) :
    0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 := by
  sorry

/-- LEAF: the norm-comparison step, converting nonnegativity of the difference
of the squared norms into the norm inequality between the kept-prefix sum and
the combined sum. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg
    (P R : ℂ) (h : 0 ≤ ‖P + R‖ ^ 2 - ‖P‖ ^ 2) : ‖P‖ ≤ ‖P + R‖ := by
  have hsq : ‖P‖ ^ 2 ≤ ‖P + R‖ ^ 2 := by linarith
  exact le_of_sq_le_sq hsq (norm_nonneg (P + R))

/-- Assembly: expand the squared-norm difference, apply cross-term
nonnegativity, and convert the resulting squared-norm comparison into the
prefix-versus-combined norm bound. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∀ x : ℝ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        3 / 2 * x ^ (11 / 20 + ε) ≤ t ∧ t ≤ 2 * x ^ (11 / 20 + ε) →
        2 ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
              ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q)) +
            ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
              ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ := by
  intro x q hq hqx χ hχ t ht hx2
  let P : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))
  let R : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))
  change ‖P‖ ≤ ‖P + R‖
  apply LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg P R
  rw [← LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_expand P R]
  exact LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg P R

end LeanLab.BHP1997.DecompC165d
