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

/-- Restricting the filter to the multiples of `6` can only shrink `excCount`. -/
private theorem excCount_six_dvd_le_true_k7q2 {P : ℕ → Prop} (X : ℝ) :
    excCount (fun N => 6 ∣ N) P X ≤ excCount (fun _ => True) P X := by
  classical
  unfold excCount
  apply Finset.card_le_card
  intro N hN
  simp only [Finset.mem_filter, Finset.mem_Icc] at hN ⊢
  obtain ⟨hIcc, hx, _, hnot⟩ := hN
  exact ⟨hIcc, hx, trivial, hnot⟩

/-- A positive threshold `C₂` can be traded for a stronger decay: if `log X ≥ |C₂'| / C₂`,
the bound at exponent `A + 4` with constant `C₂'` is stronger than the bound at exponent
`A + 3` with constant `C₂`. Holds for either sign of `C₂'`. -/
private theorem levelSum_threshold_mono_k7q2 {A : ℝ} {C₂ C₂' : ℝ} (hC₂ : 0 < C₂)
    {X : ℝ} (hX : 2 ≤ X) (hlog1 : 1 ≤ Real.log X) (hlogge : |C₂'| / C₂ ≤ Real.log X) :
    C₂' * X / Real.log X ^ (A + 4) ≤ C₂ * X / Real.log X ^ (A + 3) := by
  have hlogpos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hlog1
  have hpowpos : ∀ r : ℝ, 0 < Real.log X ^ r := fun r => Real.rpow_pos_of_pos hlogpos r
  have hC₂'le : C₂' ≤ C₂ * Real.log X := by
    have h1 : |C₂'| ≤ Real.log X * C₂ := by
      rwa [div_le_iff₀ hC₂] at hlogge
    exact le_trans (le_abs_self C₂') (by rw [mul_comm]; exact h1)
  rw [div_le_div_iff₀ (hpowpos (A + 4)) (hpowpos (A + 3))]
  have hX0 : 0 ≤ X := by linarith
  have h1 : C₂' * X ≤ (C₂ * Real.log X) * X :=
    mul_le_mul_of_nonneg_right hC₂'le hX0
  have h2 : C₂' * X * Real.log X ^ (A + 3) ≤ (C₂ * Real.log X) * X * Real.log X ^ (A + 3) :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt (hpowpos (A + 3)))
  have hA4 : A + 4 = (A + 3) + 1 := by ring
  have h3 : (C₂ * Real.log X) * X * Real.log X ^ (A + 3) = C₂ * X * Real.log X ^ (A + 4) := by
    rw [hA4, Real.rpow_add hlogpos (A + 3) 1, Real.rpow_one]
    ring
  linarith

/-- LEAF 2 of 2, the level distribution count: for every `A > 0`, every pair of smooth
weights supported in `[1/2, 1]` and every positive threshold constant `C₂`, there are
`C₁ ≥ 0` and `X_l ≥ 2` such that for every `X ≥ X_l` at most `C₁ X (log X)^{-(A+3)}`
integers `N` divisible by `6` in `(X/2, X]` fail the level sum bound
`levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ X (log X)^{-(A+3)}`. This is the exceptional-set estimate
of the level of distribution at exponent `A + 3`.

Proof: the cited Theorem 1.1 of the paper, `akeno_thm1_1` at `θ = 0.1635`, `k = 2`,
`η = 1/2`, read at the exponent `A + 4`. The exceptions to the `C₂`-bound at `A + 3` are
fewer than the exceptions to the `C₂'`-bound at `A + 4` once `log X ≥ |C₂'| / C₂`, and the
`A + 4` saving is absorbed by `log X ≥ 1`. Restricting to `6 ∣ N` only shrinks the count.
The cited Theorem 1.1 is a cited, unproved statement in `LeanLab.Akeno2026.Statements`, so
the axiom report for this leaf lists the axioms of that citation; see the report. -/
theorem leaf_level_sum_exception_count (A : ℝ) (hA : 0 < A)
    (w₁ w₂ : ℝ → ℝ) (C₂ : ℝ) (hw₁ : SmoothWeight (1 / 2) w₁)
    (hw₂ : SmoothWeight (1 / 2) w₂) (hC₂ : 0 < C₂) :
    ∃ (C₁ X_l : ℝ), 0 ≤ C₁ ∧ 2 ≤ X_l ∧ ∀ X : ℝ, X_l ≤ X →
      (excCount (fun N => 6 ∣ N)
        (fun N => levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ * X / Real.log X ^ (A + 3)) X : ℝ) ≤
        C₁ * X / Real.log X ^ (A + 3) := by
  classical
  obtain ⟨C₁', C₂', hC'⟩ :=
    akeno_thm1_1 0.1635 (by norm_num) (by norm_num) (A + 4) (by linarith) 2 (1 / 2)
      (by norm_num) w₁ w₂ hw₁ hw₂
  refine ⟨|C₁'|, max 2 (max (Real.exp 1) (Real.exp (|C₂'| / C₂))), abs_nonneg _,
    le_max_left _ _, fun X hX => ?_⟩
  have h2X : 2 ≤ X := le_trans (le_max_left _ _) hX
  have heX : Real.exp 1 ≤ X :=
    le_trans (le_max_left (Real.exp 1) (Real.exp (|C₂'| / C₂)))
      (le_trans (le_max_right 2 _) hX)
  have hcX : Real.exp (|C₂'| / C₂) ≤ X :=
    le_trans (le_max_right (Real.exp 1) _) (le_trans (le_max_right 2 _) hX)
  have hlog1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) heX
    rwa [Real.log_exp] at h
  have hlogpos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hlog1
  have hpowpos : ∀ r : ℝ, 0 < Real.log X ^ r := fun r => Real.rpow_pos_of_pos hlogpos r
  have hlogge : |C₂'| / C₂ ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos (|C₂'| / C₂)) hcX
    rwa [Real.log_exp] at h
  have hmono : C₂' * X / Real.log X ^ (A + 4) ≤ C₂ * X / Real.log X ^ (A + 3) :=
    levelSum_threshold_mono_k7q2 hC₂ h2X hlog1 hlogge
  have hsubset :
      excCount (fun N => 6 ∣ N)
          (fun N => levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ * X / Real.log X ^ (A + 3)) X
        ≤ excCount (fun _ => True)
          (fun N => levelSum 0.1635 2 w₁ w₂ X N ≤ C₂' * X / Real.log X ^ (A + 4)) X := by
    exact le_trans (excCount_six_dvd_le_true_k7q2 X)
      (excCount_mono
        (P := fun N => levelSum 0.1635 2 w₁ w₂ X N ≤ C₂' * X / Real.log X ^ (A + 4))
        (Q := fun N => levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ * X / Real.log X ^ (A + 3))
        (fun N _ hN => le_trans hN hmono) X)
  have hbound := hC' X h2X
  have hpow4 : Real.log X ^ (A + 3) ≤ Real.log X ^ (A + 4) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hX0 : 0 ≤ X := by linarith
  have hcount :
      (excCount (fun N => 6 ∣ N)
          (fun N => levelSum 0.1635 2 w₁ w₂ X N ≤ C₂ * X / Real.log X ^ (A + 3)) X : ℝ)
        ≤ C₁' * X / Real.log X ^ (A + 4) :=
    le_trans (by exact_mod_cast hsubset) hbound
  refine le_trans hcount ?_
  rw [div_le_div_iff₀ (hpowpos (A + 4)) (hpowpos (A + 3))]
  have habs : C₁' * X * Real.log X ^ (A + 3) ≤ |C₁'| * X * Real.log X ^ (A + 3) := by
    have h1 : C₁' * X ≤ |C₁'| * X := mul_le_mul_of_nonneg_right (le_abs_self C₁') hX0
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt (hpowpos (A + 3)))
  have hgrow : |C₁'| * X * Real.log X ^ (A + 3) ≤ |C₁'| * X * Real.log X ^ (A + 4) :=
    mul_le_mul_of_nonneg_left hpow4 (by positivity)
  exact le_trans habs hgrow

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
