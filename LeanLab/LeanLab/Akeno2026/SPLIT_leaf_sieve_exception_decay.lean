/-
Split of `leaf_sieve_exception_decay` into two leaves.

The analytic half of the product-form exceptional set has two inputs. The weighted sieve
turns a small level error sum at every `N` divisible by `6` into a product-form
representation, and the level of distribution bounds the count of `N` whose level error sum
is not small. The split states these two steps separately and derives the logarithmic
exceptional-set estimate with no direct `sorry`.
-/
import LeanLab.Akeno2026.SPLIT_akeno_thm1_3

namespace LeanLab.Akeno2026

open Real Finset

open scoped ContDiff ArithmeticFunction.vonMangoldt

/-- LEAF 1 of 2, the weighted sieve step: for every `A > 0` there are smooth weights
supported in `[1/2, 1]`, a positive threshold constant `C₂` and a height `X_s` such that for
every `X ≥ X_s` and every `N` with `6 ∣ N` in the window `(X/2, X]`, the inequality
`levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ X (log X)^{-(A+3)}` forces `ProdForm 13 N`. This is the
pointwise sieve transfer at the single level exponent `A + 3`. -/
theorem leaf_weights_transfer_to_prodForm (A : ℝ) (hA : 0 < A) :
    ∃ (w₁ w₂ : ℝ → ℝ) (C₂ X_s : ℝ),
      SmoothWeight (1 / 2) w₁ ∧ SmoothWeight (1 / 2) w₂ ∧ 0 < C₂ ∧ 2 ≤ X_s ∧
        ∀ X : ℝ, X_s ≤ X → ∀ N : ℕ, 6 ∣ N → X / 2 < (N : ℝ) → (N : ℝ) ≤ X →
          levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ * X / Real.log X ^ (A + 3) →
            ProdForm 13 N := by
  sorry

/-- LEAF 2 of 2, the level distribution count: for every `A > 0`, every pair of smooth
weights supported in `[1/2, 1]` and every positive threshold constant `C₂`, there are
`C₁ ≥ 0` and `X_l ≥ 2` such that for every `X ≥ X_l` at most `C₁ X (log X)^{-(A+3)}`
integers `N` divisible by `6` in `(X/2, X]` fail the level sum bound
`levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ X (log X)^{-(A+3)}`. This is the exceptional-set estimate
of the level of distribution at exponent `A + 3`. -/
theorem leaf_level_sum_exception_count (A : ℝ) (hA : 0 < A)
    (w₁ w₂ : ℝ → ℝ) (C₂ : ℝ) (hw₁ : SmoothWeight (1 / 2) w₁)
    (hw₂ : SmoothWeight (1 / 2) w₂) (hC₂ : 0 < C₂) :
    ∃ (C₁ X_l : ℝ), 0 ≤ C₁ ∧ 2 ≤ X_l ∧ ∀ X : ℝ, X_l ≤ X →
      (excCount (fun N => 6 ∣ N)
        (fun N => levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ * X / Real.log X ^ (A + 3)) X : ℝ) ≤
        C₁ * X / Real.log X ^ (A + 3) := by
  sorry

/-- Assembly: combine the pointwise sieve transfer and the level distribution count at
exponent `A + 3`. Exceptions to `ProdForm 13` among `6 ∣ N` are a subset of the level sum
exceptions of leaf 2. For `X ≥ max 3 e^1` the power `(log X)^{-(A+3)}` is at most
`(log X)^{-A}`, which gives the requested estimate. -/
theorem leaf_sieve_exception_decay_split :
    ∀ A : ℝ, 0 < A → ∃ (C X₀ : ℝ), 0 ≤ C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → (excCount (fun N => 6 ∣ N) (ProdForm 13) X : ℝ) ≤ C * X / Real.log X ^ A := by
  classical
  intro A hA
  obtain ⟨w₁, w₂, C₂, X_s, hw₁, hw₂, hC₂, hXs, htr⟩ :=
    leaf_weights_transfer_to_prodForm A hA
  obtain ⟨C₁, X_l, hC₁, hXl, hcnt⟩ :=
    leaf_level_sum_exception_count A hA w₁ w₂ C₂ hw₁ hw₂ hC₂
  refine ⟨C₁, max (max X_s X_l) (max 2 (Real.exp 1)), hC₁, ?_, ?_⟩
  · exact le_trans (le_max_left 2 (Real.exp 1))
      (le_max_right (max X_s X_l) (max 2 (Real.exp 1)))
  · intro X hX
    have hXsX : X_s ≤ X :=
      le_trans (le_max_left X_s X_l)
        (le_trans (le_max_left (max X_s X_l) (max 2 (Real.exp 1))) hX)
    have hXlX : X_l ≤ X :=
      le_trans (le_max_right X_s X_l)
        (le_trans (le_max_left (max X_s X_l) (max 2 (Real.exp 1))) hX)
    have h2X : 2 ≤ X :=
      le_trans (le_max_left 2 (Real.exp 1))
        (le_trans (le_max_right (max X_s X_l) (max 2 (Real.exp 1))) hX)
    have heX : Real.exp 1 ≤ X :=
      le_trans (le_max_right 2 (Real.exp 1))
        (le_trans (le_max_right (max X_s X_l) (max 2 (Real.exp 1))) hX)
    have hX0 : 0 < X := by linarith
    have hlog1 : 1 ≤ Real.log X := by
      have h := Real.log_le_log (Real.exp_pos 1) heX
      rwa [Real.log_exp] at h
    have hlogpos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hlog1
    have hpowle : Real.log X ^ A ≤ Real.log X ^ (A + 3) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hgrow : C₁ * X / Real.log X ^ (A + 3) ≤ C₁ * X / Real.log X ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogpos (A + 3))
        (Real.rpow_pos_of_pos hlogpos A)]
      exact mul_le_mul_of_nonneg_left hpowle (mul_nonneg hC₁ (le_of_lt hX0))
    have hsubset :
        excCount (fun N => 6 ∣ N) (ProdForm 13) X ≤
        excCount (fun N => 6 ∣ N)
          (fun N => levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ * X / Real.log X ^ (A + 3)) X := by
      unfold excCount
      apply Finset.card_le_card
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_Icc] at hN ⊢
      obtain ⟨hIcc, hwin, hS, hnot⟩ := hN
      have hNle : (N : ℝ) ≤ X := le_trans (by exact_mod_cast hIcc.2) (Nat.floor_le (le_of_lt hX0))
      refine ⟨hIcc, hwin, hS, ?_⟩
      intro hlev
      exact hnot (htr X hXsX N hS hwin hNle hlev)
    have hsubsetR :
        (excCount (fun N => 6 ∣ N) (ProdForm 13) X : ℝ) ≤
        (excCount (fun N => 6 ∣ N)
          (fun N => levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ * X / Real.log X ^ (A + 3)) X : ℝ) := by
      exact_mod_cast hsubset
    exact le_trans hsubsetR (le_trans (hcnt X hXlX) hgrow)

end LeanLab.Akeno2026
