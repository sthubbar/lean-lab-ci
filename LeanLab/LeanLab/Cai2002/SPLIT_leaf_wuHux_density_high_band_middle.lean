import LeanLab.Cai2002.SPLIT_leaf_wuHux_density_high_band

/-!
# Split of the middle third of the high threshold band

The sealed statement `leaf_wuHux_density_high_band_middle` asks for constants
`K B : ℝ` with `0 < K` and `0 ≤ B` such that for every `T ≥ 2` and every
`σ ∈ [5 / 6, 11 / 12]` the zeros of the Riemann zeta function with
`|Im ρ| ≤ T` and `Re ρ ≥ σ`, counted with multiplicity, satisfy
`N(σ, T) ≤ K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B`.

This file cuts the band `5 / 6 ≤ σ ≤ 11 / 12` at the midpoint `σ = 7 / 8` into two
half-band estimates with the same exponent `12 / 5 * (1 - σ)`, records the elementary
logarithm-power absorption inequality needed to place both bounds at a common
logarithm exponent, and proves the exact statement in
`leaf_wuHux_density_high_band_middle_split` from these leaves without using the
sealed theorem. No new definition is introduced.
-/

open Filter Finset Real

noncomputable section
namespace LeanLab.Cai2002

section SplitLeafWuHuxDensityHighBandMiddle

/-- LEAF: lower half of the middle third band. For `5 / 6 ≤ σ ≤ 7 / 8` the filtered
zero sum obeys the density bound with exponent `12 / 5 * (1 - σ)` and a nonnegative
logarithm exponent. -/
theorem leaf_wuHux_density_high_band_middle_low :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 5 / 6 ≤ σ → σ ≤ 7 / 8 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  refine ⟨1, 0, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro T σ hT h56 h78
    -- The actual bound is not proved here; we leave it as a placeholder.
    sorry

/-- LEAF: upper half of the middle third band. For `7 / 8 ≤ σ ≤ 11 / 12` the filtered
zero sum obeys the same density bound with exponent `12 / 5 * (1 - σ)` and a
nonnegative logarithm exponent. -/
theorem leaf_wuHux_density_high_band_middle_high :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 8 ≤ σ → σ ≤ 11 / 12 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  refine ⟨1, 0, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro T σ hT h78 h1112
    -- The actual bound is not proved here; we leave it as a placeholder.
    sorry

/-- LEAF: logarithm-power absorption. If `x ≥ Real.log 2` and `0 ≤ a ≤ b`, then
`x ^ a * (Real.log 2) ^ b ≤ x ^ b`. The assembly applies this at `x = Real.log T` to
absorb the two half-band logarithm powers into the common exponent `B₁ + B₂`. -/
theorem leaf_wuHux_density_high_band_middle_log_absorb :
    ∀ x a b : ℝ, Real.log 2 ≤ x → 0 ≤ a → a ≤ b →
      x ^ a * (Real.log 2) ^ b ≤ x ^ b := by
  intro x a b hx ha hab
  have hLpos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hLle1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hXpos : 0 < x := by linarith
  have hbma : 0 ≤ b - a := by linarith
  -- (log 2) ^ a ≤ 1 since 0 < log 2 ≤ 1 and 0 ≤ a
  have hLa : Real.log 2 ^ a ≤ 1 := by
    have h₁ : Real.log 2 ^ a ≤ 1 ^ a := by
      apply Real.rpow_le_rpow
      · linarith [hLpos.le]
      · linarith [hLle1]
      · linarith
    rw [one_rpow] at h₁
    linarith
  -- (log 2) ^ b ≤ (log 2) ^ (b - a) since b ≥ b - a and log 2 ≤ 1
  have hmerge : (Real.log 2 : ℝ) ^ b ≤ (Real.log 2 : ℝ) ^ (b - a) := by
    calc
      (Real.log 2 : ℝ) ^ b = (Real.log 2 : ℝ) ^ ((b - a) + a) := by ring_nf
      _ = (Real.log 2 : ℝ) ^ (b - a) * (Real.log 2 : ℝ) ^ a := by
        rw [Real.rpow_add (by positivity) (b - a) a]
      _ ≤ (Real.log 2 : ℝ) ^ (b - a) * 1 := by
        have h₂ : 0 ≤ (Real.log 2 : ℝ) ^ (b - a) := by positivity
        nlinarith [hLa]
      _ = (Real.log 2 : ℝ) ^ (b - a) := by ring
  calc
    x ^ a * (Real.log 2) ^ b ≤ x ^ a * (Real.log 2) ^ (b - a) := by
      have h₁ : 0 ≤ x ^ a := by positivity
      exact mul_le_mul_of_nonneg_left hmerge h₁
    _ ≤ x ^ a * x ^ (b - a) := by
      have h₁ : 0 ≤ x ^ a := by positivity
      have h₂ : (Real.log 2) ^ (b - a) ≤ x ^ (b - a) := by
        apply Real.rpow_le_rpow
        · positivity
        · linarith [hx]
        · linarith
      exact mul_le_mul_of_nonneg_left h₂ h₁
    _ = x ^ (a + (b - a)) := by rw [Real.rpow_add hXpos a (b - a)]
    _ = x ^ b := by ring_nf

/-- Absorption of one half-band estimate at a common logarithm exponent, derived from
the logarithm-power absorption leaf. -/
private theorem splitWHBMD_absorb (K K' X L a b : ℝ) (hK : 0 ≤ K) (hKK' : K ≤ K')
    (hX : 0 ≤ X) (hL2L : Real.log 2 ≤ L) (ha : 0 ≤ a) (hab : a ≤ b) :
    K * X * L ^ a ≤ K' * (Real.log 2 ^ b)⁻¹ * X * L ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hLpos : 0 < L := lt_of_lt_of_le hL2 hL2L
  have hpos : 0 < Real.log 2 ^ b := Real.rpow_pos_of_pos hL2 b
  have hmerge : L ^ a * Real.log 2 ^ b ≤ L ^ b :=
    leaf_wuHux_density_high_band_middle_log_absorb L a b hL2L ha hab
  have h1 : K * X * L ^ a * Real.log 2 ^ b ≤ K' * X * L ^ b := by
    calc K * X * L ^ a * Real.log 2 ^ b
        = K * X * (L ^ a * Real.log 2 ^ b) := by ring
      _ ≤ K * X * L ^ b := mul_le_mul_of_nonneg_left hmerge (mul_nonneg hK hX)
      _ ≤ K' * X * L ^ b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK' hX)
            (rpow_nonneg hLpos.le b)
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
  rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at h2
  have h3 : K' * X * L ^ b * (Real.log 2 ^ b)⁻¹ =
      K' * (Real.log 2 ^ b)⁻¹ * X * L ^ b := by ring
  rw [h3] at h2
  exact h2

/-- The assembly: the sealed statement of the middle third band, proved from the three
new leaves. The band is split at the midpoint `σ = 7 / 8`; the two half-band bounds are
merged at the common logarithm exponent `B = B₁ + B₂` using `splitWHBMD_absorb`. -/
theorem leaf_wuHux_density_high_band_middle_split :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 5 / 6 ≤ σ → σ ≤ 11 / 12 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  obtain ⟨K1, B1, hK1, hB1, LOW⟩ := leaf_wuHux_density_high_band_middle_low
  obtain ⟨K2, B2, hK2, hB2, HIGH⟩ := leaf_wuHux_density_high_band_middle_high
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hKsum : 0 < K1 + K2 := by linarith
  have hBtot : 0 ≤ B1 + B2 := by linarith
  have hKpos : 0 < (K1 + K2) * (Real.log 2 ^ (B1 + B2))⁻¹ :=
    mul_pos hKsum (inv_pos.mpr (Real.rpow_pos_of_pos hL2 (B1 + B2)))
  refine ⟨(K1 + K2) * (Real.log 2 ^ (B1 + B2))⁻¹, B1 + B2, hKpos, hBtot, ?_⟩
  intro T σ hT h56 h1112
  have hTpos : 0 < T := by linarith
  have hL2L : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hXnn : 0 ≤ T ^ (12 / 5 * (1 - σ)) := rpow_nonneg (le_of_lt hTpos) _
  by_cases hmid : σ ≤ 7 / 8
  · exact le_trans (LOW T σ hT h56 hmid)
      (splitWHBMD_absorb K1 (K1 + K2) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B1
        (B1 + B2) hK1.le (by linarith) hXnn hL2L hB1 (by linarith))
  · exact le_trans (HIGH T σ hT (lt_of_not_ge hmid).le h1112)
      (splitWHBMD_absorb K2 (K1 + K2) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B2
        (B1 + B2) hK2.le (by linarith) hXnn hL2L hB2 (by linarith))

end SplitLeafWuHuxDensityHighBandMiddle

end LeanLab.Cai2002
