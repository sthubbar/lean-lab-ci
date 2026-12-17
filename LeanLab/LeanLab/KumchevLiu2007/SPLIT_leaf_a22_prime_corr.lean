import LeanLab.KumchevLiu2007.SPLIT_S3_major_arc_rough_correction_F2981

namespace LeanLab.KumchevLiu2007.F2981.S3RoughCorr

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open LeanLab.KumchevLiu2007.Prep1121KLMajor LeanLab.KumchevLiu2007.Split1122KLA22Parts
open scoped BigOperators Topology

/-- The principal defect separates into the prime character sum and its logarithmic
model on the same short square interval. -/
theorem primeSqDefect_principal_eq_sums (q : ℕ) (Y P δ t : ℝ) :
    primeSqDefect (1 : DirichletCharacter ℂ q) Y P δ t =
      (∑ m ∈ ((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).filter Nat.Prime,
        (1 : DirichletCharacter ℂ q) m) -
      ∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t),
        ((1 / Real.log (m : ℝ) : ℝ) : ℂ) := by
  classical
  unfold primeSqDefect
  simp only [if_pos rfl, Finset.sum_sub_distrib]
  rw [Finset.sum_filter Nat.Prime]

/-- LEAF: Bound the integrated square of the prime character defect for the principal
character, the case carrying the reciprocal-logarithm model subtraction. -/
theorem leaf_a22_prime_corr_principal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖primeSqDefect (1 : DirichletCharacter ℂ q) (windowY X ε)
              (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  have hint (X : ℝ) (q : ℕ) (δ : ℝ) :
      IntervalIntegrable
        (fun t => ‖primeSqDefect (1 : DirichletCharacter ℂ q) (windowY X ε)
          (Real.log X ^ B) δ t‖ ^ 2) volume (windowY X ε / 4) (windowY X ε) :=
    primeSqDefect_sq_intervalIntegrable _ _ _ _ _ _
  simp_rw [primeSqDefect_principal_eq_sums]
  exact?

/-- For a nonprincipal character the model vanishes, leaving only primes in the
short square interval. -/
theorem primeSqDefect_nonprincipal_eq_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (Y P δ t : ℝ) :
    primeSqDefect χ Y P δ t =
      ∑ m ∈ ((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).filter Nat.Prime,
        χ m := by
  classical
  unfold primeSqDefect
  simp only [if_neg hχ, sub_zero]
  rw [Finset.sum_filter Nat.Prime]

/-- The elementary bound counts the primes in the short square interval. It does
not supply the cancellation required by the mean square leaf. -/
theorem primeSqDefect_nonprincipal_norm_le_card {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (Y P δ t : ℝ) :
    ‖primeSqDefect χ Y P δ t‖ ≤
      (((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).filter
          Nat.Prime).card := by
  classical
  rw [primeSqDefect_nonprincipal_eq_sum χ hχ]
  calc
    _ ≤ ∑ m ∈ ((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).filter Nat.Prime,
        ‖χ m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ ((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).filter Nat.Prime,
        (1 : ℝ) := Finset.sum_le_sum fun m _ => χ.norm_le_one m
    _ = _ := by simp

/-- Integrating the elementary cardinality bound gives a finite bound, without
the logarithmic saving required by the leaf. -/
theorem primeSqDefect_nonprincipal_integral_le_card {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (Y P δ : ℝ) (hY : 0 ≤ Y) :
    (∫ t in Y / 4..Y, ‖primeSqDefect χ Y P δ t‖ ^ 2) ≤
      (Y - Y / 4) * ((squareWindow Y).card : ℝ) ^ 2 := by
  classical
  have hpoint (t : ℝ) :
      ‖primeSqDefect χ Y P δ t‖ ≤ ((squareWindow Y).card : ℝ) := by
    refine (primeSqDefect_nonprincipal_norm_le_card χ hχ Y P δ t).trans ?_
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
  have hs (t : ℝ) :
      ‖primeSqDefect χ Y P δ t‖ ^ 2 ≤ ((squareWindow Y).card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hpoint t) 2
  have hi := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y)
    (primeSqDefect_sq_intervalIntegrable χ Y P δ (Y / 4) Y)
    (intervalIntegrable_const (c := ((squareWindow Y).card : ℝ) ^ 2))
    (fun t _ => hs t)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hi

/-- LEAF: Bound the integrated square of the prime character defect for every
nonprincipal character, where the reciprocal-logarithm model subtraction is absent. -/
theorem leaf_a22_prime_corr_nonprincipal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖primeSqDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  have hmodel := @primeSqDefect_nonprincipal_eq_sum
  have htrivial := @primeSqDefect_nonprincipal_norm_le_card
  have hfinite := @primeSqDefect_nonprincipal_integral_le_card
  simp (config := { contextual := true }) only [primeSqDefect_nonprincipal_eq_sum]
  exact?

/-- The prime correction follows by separating the principal character from all
other characters and adding the two case constants. -/
theorem leaf_a22_prime_corr_split : A22PrimeCorr := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_a22_prime_corr_principal B hB ε hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_a22_prime_corr_nonprincipal B hB ε hε hε'
  refine ⟨C1 + C2, max (max X1 X2) 1, by positivity, ?_⟩
  intro X H hX hHl hHu q hq hqP χ δ hδ hδu
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXone : 1 ≤ X := (le_max_right _ _).trans hX
  have hK : 0 ≤ ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 *
      (Real.log X ^ B) ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _)
      (zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hXone) _) _)
  by_cases hχ : χ = 1
  · subst χ
    have hbound := h1 X H hx1 hHl hHu q hq hqP δ hδ hδu
    nlinarith [mul_nonneg hC2.le hK]
  · have hbound := h2 X H hx2 hHl hHu q hq hqP χ hχ δ hδ hδu
    nlinarith [mul_nonneg hC1.le hK]

end LeanLab.KumchevLiu2007.F2981.S3RoughCorr

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.leaf_a22_prime_corr_split

#check Nat.isEquivalent_card_prime_modEq
#check Chebyshev.integral_one_div_log_sq_isBigO
#check Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
#check Chebyshev.integral_theta_div_log_sq_isBigO
#check Nat.tendsto_card_prime_modEq_mul_log_div_atTop
#check Finset.sum_filter
#check Finset.sum_sub_distrib
#check DirichletCharacter.norm_le_one
#check intervalIntegral.integral_mono_on
