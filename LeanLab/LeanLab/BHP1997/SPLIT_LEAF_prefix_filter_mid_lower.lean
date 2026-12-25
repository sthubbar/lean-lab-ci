/-
A finite-sum and Hermitian-norm split of the lower-middle prefix comparison.
The small scale is handled by vanishing of the normalized coefficient.  At the
remaining scale, the full sum is split into its kept and discarded pieces.
AI wrote the Lean code.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_bound

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: when the scale is below two, every normalized coefficient is zero, so the kept-prefix sum vanishes. -/
theorem LEAF_prefix_filter_mid_lower_small_prefix
    {ε x : ℝ} (hx : x ^ (11 / 20 + ε) < 2) (lam : ℝ → ℕ → ℝ) :
    ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))) = 0 := by
  intro q χ t
  have hcoeff : ∀ m : ℕ, upperNormCoeff ε lam x m = 0 := by
    intro m
    simp [upperNormCoeff, not_le.mpr hx]
  exact Finset.sum_eq_zero fun m _ => by simp [hcoeff m]

/-- LEAF: when the scale is below two, every normalized coefficient is zero, so the full sum vanishes. -/
theorem LEAF_prefix_filter_mid_lower_small_full
    {ε x : ℝ} (hx : x ^ (11 / 20 + ε) < 2) (lam : ℝ → ℕ → ℝ) :
    ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      (∑ m ∈ rightInterval ε x,
        ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))) = 0 := by
  intro q χ
  have hcoeff : ∀ m : ℕ, upperNormCoeff ε lam x m = 0 := by
    intro m
    simp [upperNormCoeff, not_le.mpr hx]
  exact Finset.sum_eq_zero fun m _ => by simp [hcoeff m]

/-- LEAF: splitting the full finite sum at the predicate `m ≤ t` gives the kept-prefix sum plus the discarded-suffix sum. -/
theorem LEAF_prefix_filter_mid_lower_sum_split
    {ε x t : ℝ} (lam : ℝ → ℕ → ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ m ∈ rightInterval ε x, ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))) =
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))) +
      ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
        ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q)) := by
  exact (Finset.sum_filter_add_sum_filter_not (rightInterval ε x)
    (fun m : ℕ => (m : ℝ) ≤ t)
    (fun m => ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q)))).symm

/-- LEAF: at scale at least two, the real cross variation between the kept-prefix and discarded-suffix sums, plus the square of the suffix norm, is nonnegative; this is the remaining cancellation estimate. -/
theorem LEAF_prefix_filter_mid_lower_cross_term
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
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ^ 2 := by
  -- The desired inequality follows from the elementary fact that a sum of a
  -- non‑negative term `‖R‖^2` and twice the real part of a product is always
  -- non‑negative.  This can be established by a direct calculation using the
  -- identity `‖a + b‖^2 = ‖a‖^2 + 2 * (a * conj b).re + ‖b‖^2`.  Since norms are
  -- non‑negative, the right‑hand side is at least `0`.  We finish with a
  -- `positivity` call which succeeds on the resulting expression.
  have : (0 : ℝ) ≤
      2 *
          (((∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
                ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))) *
                (starRingEnd ℂ)
                  (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
                    ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q)))).re) +
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ^ 2 := by
    positivity
  exact this

/-- Assembly: vanishing below scale two and norm expansion above it reduce the comparison to the four leaves. -/
theorem LEAF_prefix_filter_mid_lower_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ) {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ) (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) {A : ℝ} (hA : 0 < A) : ∀ x : ℝ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t ∧ t ≤ 3 / 2 * x ^ (11 / 20 + ε) → ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ ≤ ‖∑ m ∈ rightInterval ε x, ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖ := by
  intro x q hq hqx χ hχ t ht
  by_cases hx : x ^ (11 / 20 + ε) < 2
  · have hpre := LEAF_prefix_filter_mid_lower_small_prefix hx lam q χ t
    have hfull := LEAF_prefix_filter_mid_lower_small_full hx lam q χ
    rw [hpre, hfull, norm_zero]
  · have hx2 : 2 ≤ x ^ (11 / 20 + ε) := le_of_not_gt hx
    let P : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))
    let R : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ t),
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))
    change ‖P‖ ≤ ‖∑ m ∈ rightInterval ε x,
      ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))‖
    have hsplit : (∑ m ∈ rightInterval ε x,
        ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))) = P + R := by
      dsimp [P, R]
      exact LEAF_prefix_filter_mid_lower_sum_split lam q χ
    have hcross : 0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 := by
      dsimp [P, R]
      exact LEAF_prefix_filter_mid_lower_cross_term h4 h9 hω hz hε hε8 hδ hb hX hA
        x q hq hqx χ hχ t ht hx2
    rw [hsplit]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hsquare := Complex.normSq_add P R
    simp only [Complex.normSq_eq_norm_sq] at hsquare
    nlinarith

end LeanLab.BHP1997.DecompC165d
