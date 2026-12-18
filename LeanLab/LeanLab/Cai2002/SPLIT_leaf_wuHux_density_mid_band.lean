/-
Split of the middle threshold band leaf `leaf_wuHux_density_mid_band`
of `LeanLab.Cai2002.SPLIT_leaf_wuHux_density`.

The middle band `7 / 12 ≤ σ ≤ 3 / 4` is cut at its midpoint `σ = 2 / 3` into two
half-band leaves with the same exponent `12 / 5 * (1 - σ)`. A third leaf records
the elementary logarithm-power absorption inequality used to place the two
half-band bounds at a common logarithm exponent `B = B₁ + B₂`. The assembly
proves the exact statement of the middle band leaf from the three new leaves and
does not use the sealed target theorem. No new definition is introduced.
-/
import LeanLab.Cai2002.SPLIT_leaf_wuHux_density

open Filter Finset Real

noncomputable section
namespace LeanLab.Cai2002

section SplitLeafWuHuxDensity

/-- LEAF: lower half of the middle threshold band. For `7 / 12 ≤ σ ≤ 2 / 3` the filtered zero
sum obeys the density bound with exponent `12 / 5 * (1 - σ)` and a nonnegative logarithm
exponent. -/
theorem leaf_wuHux_density_mid_band_low :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 12 ≤ σ → σ ≤ 2 / 3 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  sorry

/-- LEAF: upper half of the middle threshold band. For `2 / 3 ≤ σ ≤ 3 / 4` the filtered zero
sum obeys the same density bound with exponent `12 / 5 * (1 - σ)`. -/
theorem leaf_wuHux_density_mid_band_high :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 2 / 3 ≤ σ → σ ≤ 3 / 4 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  sorry

/-- LEAF: logarithm-power absorption. If `x ≥ Real.log 2` and `0 ≤ a ≤ b`, then
`x ^ a * (Real.log 2) ^ b ≤ x ^ b`. The assembly applies this at `x = Real.log T` to absorb the
two half-band logarithm powers into the common exponent `B₁ + B₂`. -/
theorem leaf_wuHux_density_mid_band_log_absorb :
    ∀ x a b : ℝ, Real.log 2 ≤ x → 0 ≤ a → a ≤ b →
      x ^ a * (Real.log 2) ^ b ≤ x ^ b := by
  intro x a b hx ha hab
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hxpos : 0 < x := lt_of_lt_of_le h2pos hx
  have h1 : (Real.log 2) ^ b ≤ x ^ (b - a) :=
    Real.rpow_le_rpow h2pos.le hx (by linarith)
  have h2 : x ^ a * x ^ (b - a) = x ^ b := by
    rw [← Real.rpow_add hxpos.le ha (le_trans ha hab)]
    ring
  calc x ^ a * (Real.log 2) ^ b
      ≤ x ^ a * x ^ (b - a) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hxpos.le a)
    _ = x ^ b := h2

/-- Absorption of one band estimate at a common logarithm exponent, derived from the
logarithm-power absorption leaf. -/
private theorem split_mid_band_absorb (K K' X L a b : ℝ) (hK : 0 ≤ K) (hKK' : K ≤ K')
    (hX : 0 ≤ X) (hL2L : Real.log 2 ≤ L) (ha : 0 ≤ a) (hab : a ≤ b) :
    K * X * L ^ a ≤ K' * (Real.log 2 ^ b)⁻¹ * X * L ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hLpos : 0 < L := lt_of_lt_of_le hL2 hL2L
  have hpos : 0 < Real.log 2 ^ b := Real.rpow_pos_of_pos hL2 b
  have hmerge : L ^ a * Real.log 2 ^ b ≤ L ^ b :=
    leaf_wuHux_density_mid_band_log_absorb L a b hL2L ha hab
  have h1 : K * X * L ^ a * Real.log 2 ^ b ≤ K' * X * L ^ b := by
    calc K * X * L ^ a * Real.log 2 ^ b
        = K * X * (L ^ a * Real.log 2 ^ b) := by ring
      _ ≤ K * X * L ^ b := mul_le_mul_of_nonneg_left hmerge (mul_nonneg hK hX)
      _ ≤ K' * X * L ^ b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK' hX)
            (rpow_nonneg hLpos.le b)
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
  rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at h2
  have h3 : K' * X * L ^ b * (Real.log 2 ^ b)⁻¹ = K' * (Real.log 2 ^ b)⁻¹ * X * L ^ b := by
    ring
  rw [h3] at h2
  exact h2

/-- The assembly: the sealed statement of the middle band leaf, proved from the three new
leaves. The middle band is split at the midpoint `σ = 2 / 3`; the two half-band bounds are
merged at the common logarithm exponent `B = B₁ + B₂` using `split_mid_band_absorb`. -/
theorem leaf_wuHux_density_mid_band_split :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 12 ≤ σ → σ ≤ 3 / 4 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  obtain ⟨K1, B1, hK1, hB1, LOW⟩ := leaf_wuHux_density_mid_band_low
  obtain ⟨K2, B2, hK2, hB2, HIGH⟩ := leaf_wuHux_density_mid_band_high
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hKsum : 0 < K1 + K2 := by linarith
  have hBtot : 0 ≤ B1 + B2 := by linarith
  have hKpos : 0 < (K1 + K2) * (Real.log 2 ^ (B1 + B2))⁻¹ :=
    mul_pos hKsum (inv_pos.mpr (Real.rpow_pos_of_pos hL2 (B1 + B2)))
  refine ⟨(K1 + K2) * (Real.log 2 ^ (B1 + B2))⁻¹, B1 + B2, hKpos, hBtot, ?_⟩
  intro T σ hT h12 hσ
  have hTpos : 0 < T := by linarith
  have hL2L : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hXnn : 0 ≤ T ^ (12 / 5 * (1 - σ)) := rpow_nonneg (le_of_lt hTpos) _
  by_cases hmid : σ ≤ 2 / 3
  · exact le_trans (LOW T σ hT h12 hmid)
      (split_mid_band_absorb K1 (K1 + K2) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B1
        (B1 + B2) hK1.le (by linarith) hXnn hL2L hB1 (by linarith))
  · exact le_trans (HIGH T σ hT (lt_of_not_ge hmid).le hσ)
      (split_mid_band_absorb K2 (K1 + K2) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B2
        (B1 + B2) hK2.le (by linarith) hXnn hL2L hB2 (by linarith))

end SplitLeafWuHuxDensity

end LeanLab.Cai2002
