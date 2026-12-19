/-
Split of the OPEN leaf `LEAF_prefix_filter_mid_upper_cross_term` of
SPLIT_LEAF_prefix_filter_mid_upper into the squared-norm expansion identity, the
prefix-versus-combined norm comparison, and the squaring step.  The new file adds
no definition and leaves every sealed statement untouched.  The assembly
`LEAF_prefix_filter_mid_upper_cross_term_split` has the target statement verbatim
and is proved from the three leaves with no sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the algebraic squared-norm expansion step, writing twice the real part
of the cross product of the kept-prefix sum and the conjugate of the
discarded-suffix sum, plus the squared norm of the suffix sum, as the difference
of the squared norms of the combined sum and the kept-prefix sum. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_norm_expand (P R : ℂ) :
    2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 = ‖P + R‖ ^ 2 - ‖P‖ ^ 2 := by
  have h := Complex.normSq_add P R
  simp only [Complex.normSq_eq_norm_sq] at h
  rw [h]
  ring

/-- LEAF: the prefix-versus-combined norm comparison step, asserting that the
kept-prefix sum has norm at most the norm of the sum of the kept-prefix and
discarded-suffix sums, i.e. the full twisted sum over the right interval. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full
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
  have h := LEAF_prefix_filter_mid_upper_split h4 h9 hω hz hε hε8 hδ hb hX hA
    x q hq hqx χ hχ t ht
  have hsplit := LEAF_prefix_filter_mid_upper_sum_split (ε := ε) (x := x) (t := t) lam q χ
  rw [hsplit] at h
  exact h

/-- LEAF: the squaring step, converting the prefix-versus-combined norm
comparison into nonnegativity of the difference of the squared norms of the
combined sum and the kept-prefix sum. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg
    (P R : ℂ) (h : ‖P‖ ≤ ‖P + R‖) :
    0 ≤ ‖P + R‖ ^ 2 - ‖P‖ ^ 2 := by
  have hP : 0 ≤ ‖P‖ := norm_nonneg P
  have hPR : 0 ≤ ‖P + R‖ := norm_nonneg (P + R)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hPR hP)]

/-- Assembly: rewrite the cross term by the squared-norm expansion identity and
apply the squaring step to the prefix-versus-combined norm comparison. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_split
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
        0 ≤ 2 * (((∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))) *
          (starRingEnd ℂ) (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q)))).re) +
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ^ 2 := by
  intro x q hq hqx χ hχ t ht hx2
  let P : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))
  let R : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))
  have hbound : ‖P‖ ≤ ‖P + R‖ := by
    exact LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full
      h4 h9 hω hz hε hε8 hδ hb hX hA x q hq hqx χ hχ t ht hx2
  change 0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2
  rw [LEAF_prefix_filter_mid_upper_cross_term_norm_expand P R]
  exact LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg P R hbound

end LeanLab.BHP1997.DecompC165d
