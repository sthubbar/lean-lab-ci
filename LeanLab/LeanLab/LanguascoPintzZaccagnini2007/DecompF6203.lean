import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_montgomery_thm12_3_1129

/-!
Decomposition of `leaf_montgomery_12_41_12_43_zeta1129` from
`SPLIT_montgomery_thm12_3_1129`.

The core estimate keeps the logarithm of `Y` in the two remainder terms.  A separate
elementary leaf replaces it by the logarithm of `T`, with the factor `B^6` supplied by
the hypothesis `log Y ≤ B log T`.  The assembly then has no gap other than the two
declared leaves.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: This is the zero-detection estimate for the two remainder terms, before the
logarithm of `Y` is replaced by the logarithm of `T`.  It is the analytic step giving the
two displayed remainder estimates and the resulting count, with free threshold constants
`A₁` and `A₂`.  It is easier than the parent because it has no parameter `B`, no
hypothesis involving `log Y`, and no lower threshold for `Y`. -/
theorem LEAF_6203_core_zero_count :
    ∃ A₁ A₂ C : ℝ, 1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 0 ≤ C ∧
      ∀ α σ T M X Y : ℝ, 1 / 2 ≤ α → α ≤ 1 → (1 + α) / 2 < σ →
      σ < 1 - 1 / Real.log T → 2 ≤ T →
      (∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      1 ≤ X → X ≤ Y →
      A₁ * M * Real.log T ^ (5 : ℕ) ≤ X ^ (2 * σ - 1 - α) →
      A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * Real.log T ^ (4 : ℕ) ≤
        Y ^ (2 * σ - 2 * α) →
      ∀ S : Finset ℂ,
        (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (Y ^ (2 - 2 * σ) * (Real.log Y) ^ (6 : ℕ) +
              X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ)) *
                (Real.log Y) ^ (5 : ℕ) + 1) * Real.log T ^ (2 : ℕ) := by
  sorry

/-- LEAF: This is the elementary logarithmic replacement used by the assembly.  Under
`log Y ≤ B log T`, the two remainder terms with `log Y` are at most the corresponding
terms with `log T`, and the additive one is at most the same additive one times `B^6`. -/
theorem LEAF_6203_log_replacement :
    ∀ B α σ T M X Y : ℝ, 1 ≤ B → 1 / 2 ≤ α → α ≤ 1 → σ < 1 → 2 ≤ T → 0 ≤ M →
      0 ≤ X → 1 ≤ Y → 0 ≤ Real.log Y → Real.log Y ≤ B * Real.log T →
      Y ^ (2 - 2 * σ) * (Real.log Y) ^ (6 : ℕ) +
          X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ)) *
            (Real.log Y) ^ (5 : ℕ) + 1 ≤
        B ^ (6 : ℕ) *
          (Y ^ (2 - 2 * σ) * (Real.log T) ^ (6 : ℕ) +
            X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ)) *
              (Real.log T) ^ (5 : ℕ) + 1) := by
  intro B α σ T M X Y hB hα hα1 hσ hT hM hX hY hlogY hlogYT
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB
  have hLT0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hLT : 0 ≤ Real.log T := hLT0.le
  have hBLT0 : 0 ≤ B * Real.log T := mul_nonneg hB0 hLT
  have hpow5 : (Real.log Y) ^ (5 : ℕ) ≤ (B * Real.log T) ^ (5 : ℕ) :=
    pow_le_pow_left₀ hlogY hlogYT 5
  have hpow6 : (Real.log Y) ^ (6 : ℕ) ≤ (B * Real.log T) ^ (6 : ℕ) :=
    pow_le_pow_left₀ hlogY hlogYT 6
  have hB5 : B ^ (5 : ℕ) ≤ B ^ (6 : ℕ) := pow_le_pow_left₀ hB0 hB 6
  have hLT5 : 0 ≤ Real.log T ^ (5 : ℕ) := pow_nonneg hLT 5
  have hR1 : 0 ≤ Y ^ (2 - 2 * σ) := Real.rpow_nonneg (by positivity) _
  have hR2 : 0 ≤ X ^ (2 - 2 * α) := Real.rpow_nonneg (by positivity) _
  have hR3 : 0 ≤ Y ^ (2 * α - 2 * σ) := Real.rpow_nonneg (by positivity) _
  have hM2 : 0 ≤ M ^ (2 : ℕ) := pow_nonneg hM 2
  have hterm6 : (Real.log Y) ^ (6 : ℕ) ≤ B ^ (6 : ℕ) * (Real.log T) ^ (6 : ℕ) := by
    rw [mul_pow] at hpow6
    exact hpow6
  have hterm5 : (Real.log Y) ^ (5 : ℕ) ≤ B ^ (6 : ℕ) * (Real.log T) ^ (5 : ℕ) := by
    calc
      (Real.log Y) ^ (5 : ℕ) ≤ (B * Real.log T) ^ (5 : ℕ) := hpow5
      _ = B ^ (5 : ℕ) * (Real.log T) ^ (5 : ℕ) := by rw [mul_pow]
      _ ≤ B ^ (6 : ℕ) * (Real.log T) ^ (5 : ℕ) :=
        mul_le_mul_of_nonneg_right hB5 hLT5
  have hone : 1 ≤ B ^ (6 : ℕ) := pow_le_one₀ hB0 hB
  have hleft1 := mul_le_mul_of_nonneg_left hterm6 hR1
  have hleft2 := mul_le_mul_of_nonneg_left hterm5 (mul_nonneg (mul_nonneg hR2 hR3) hM2)
  nlinarith

/-- Assembly of the core zero-count estimate and the logarithmic replacement. -/
theorem leaf_montgomery_12_41_12_43_zeta1129_F6203 :
    ∀ B : ℝ, 1 ≤ B → ∃ A₁ A₂ Y₀ C : ℝ, 1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ Y₀ ∧ 0 ≤ C ∧
      ∀ α σ T M X Y : ℝ, 1 / 2 ≤ α → α ≤ 1 → (1 + α) / 2 < σ → σ < 1 - 1 / Real.log T → 2 ≤ T →
      (∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      1 ≤ X → X ≤ Y → Y₀ ≤ Y → Real.log Y ≤ B * Real.log T →
      A₁ * M * Real.log T ^ (5 : ℕ) ≤ X ^ (2 * σ - 1 - α) →
      A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * Real.log T ^ (4 : ℕ) ≤ Y ^ (2 * σ - 2 * α) →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
              X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1) *
            Real.log T ^ (2 : ℕ) := by
  intro B hB
  obtain ⟨A₁, A₂, C₀, hA₁, hA₂, hC₀, hcount⟩ := LEAF_6203_core_zero_count
  have hCfin : 0 ≤ C₀ * B ^ (6 : ℕ) := mul_nonneg hC₀ (pow_nonneg (le_trans (by norm_num) hB) 6)
  refine ⟨A₁, A₂, 1, C₀ * B ^ (6 : ℕ), hA₁, hA₂, by norm_num, hCfin, ?_⟩
  intro α σ T M X Y hα hα1 hσ hσ1 hT hM hX hXY hY hlogYT hXbound hYbound S hS
  have hcore := hcount α σ T M X Y hα hα1 hσ hσ1 hT hM hX hXY hXbound hYbound S hS
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hreplace := LEAF_6203_log_replacement B α σ T M X Y hB hα hα1 hσ1 hT
    (by linarith [hM 2 (by linarith) (by norm_num) (by norm_num)]) hX (by linarith) hlogY0 hlogYT
  have hLT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hscale : C₀ * (Real.log T) ^ (2 : ℕ) ≥ 0 :=
    mul_nonneg hC₀ (pow_nonneg hLT0 2)
  have hmul := mul_le_mul_of_nonneg_left hreplace hscale
  calc
    (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        C₀ * (Y ^ (2 - 2 * σ) * (Real.log Y) ^ (6 : ℕ) +
            X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ)) *
              (Real.log Y) ^ (5 : ℕ) + 1) * Real.log T ^ (2 : ℕ) := hcore
    _ ≤ C₀ * (B ^ (6 : ℕ) *
          (Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
            X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1)) *
          Real.log T ^ (2 : ℕ) := hmul
    _ = (C₀ * B ^ (6 : ℕ)) *
          (Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
            X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1) *
          Real.log T ^ (2 : ℕ) := by ring

end
end LeanLab.LPZ2007
