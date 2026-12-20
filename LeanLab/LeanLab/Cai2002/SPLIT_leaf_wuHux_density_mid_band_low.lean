import LeanLab.Cai2002.SPLIT_leaf_wuHux_density_mid_band

/-!
# Split of the lower middle-band density leaf

This file splits `leaf_wuHux_density_mid_band_low` into three closed sub-band
estimates on `7 / 12 ≤ σ ≤ 2 / 3` and assembles the exact sealed statement in
`leaf_wuHux_density_mid_band_low_split`. The three sub-bands are
`[7 / 12, 11 / 18]`, `[11 / 18, 23 / 36]`, and `[23 / 36, 2 / 3]`; their
constants are added and their logarithm powers are absorbed into the common
exponent `B1 + B2 + B3`.

No new definition is introduced; the auxiliary facts are private lemmas with full
proofs.
-/

open Filter Finset Real

noncomputable section
namespace LeanLab.Cai2002

section SplitLeafWuHuxDensityMidBandLow

/-- Monotonicity of a real power in its base, for a nonnegative exponent. -/
private theorem splitWHDML_rpow_le_rpow_base {x y a : ℝ} (hxy : 0 < x) (h : x ≤ y)
    (ha : 0 ≤ a) : x ^ a ≤ y ^ a := by
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos (lt_of_lt_of_le hxy h)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Real.log_le_log hxy h) ha)

/-- Power merge: for `log 2 ≤ x` and `0 ≤ a ≤ b`, the power `x ^ a` times
`(log 2) ^ b` is absorbed by `x ^ b`. The assembly uses this with `x = log T`. -/
private theorem splitWHDML_log_pow_merge {x a b : ℝ} (hx2 : Real.log 2 ≤ x) (ha : 0 ≤ a)
    (hab : a ≤ b) : x ^ a * (Real.log 2) ^ b ≤ x ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx : 0 < x := lt_of_lt_of_le hL2 hx2
  have hb : 0 ≤ b := ha.trans hab
  have hL2le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hL2b1 : (Real.log 2) ^ b ≤ 1 := by
    have h := splitWHDML_rpow_le_rpow_base hL2 hL2le1 hb
    rw [Real.one_rpow] at h
    exact h
  by_cases hlt1 : x < 1
  · have hxa1 : x ^ a ≤ 1 := by
      calc x ^ a ≤ (1 : ℝ) ^ a := splitWHDML_rpow_le_rpow_base hx hlt1.le ha
        _ = 1 := Real.one_rpow a
    have hL2x : (Real.log 2) ^ b ≤ x ^ b :=
      splitWHDML_rpow_le_rpow_base hL2 hx2 hb
    calc x ^ a * (Real.log 2) ^ b ≤ 1 * (Real.log 2) ^ b :=
          mul_le_mul_of_nonneg_right hxa1 (rpow_nonneg hL2.le b)
      _ ≤ x ^ b := by rw [one_mul]; exact hL2x
  · have h1 : 1 ≤ x := not_lt.mp hlt1
    have hxa : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le h1 hab
    calc x ^ a * (Real.log 2) ^ b ≤ x ^ b * 1 :=
          mul_le_mul hxa hL2b1 (rpow_nonneg hL2.le b) (rpow_nonneg hx.le b)
      _ = x ^ b := mul_one _

/-- Band absorption: if the band estimate `K * X * L ^ a` holds with `K ≤ K'`,
then it is bounded by `K' * ((log 2) ^ b)⁻¹ * X * L ^ b`, at the cost of
absorbing the logarithm power into the common exponent `b`. -/
private theorem splitWHDML_absorb (K K' X L a b : ℝ) (hK : 0 ≤ K) (hKK' : K ≤ K')
    (hX : 0 ≤ X) (hL2L : Real.log 2 ≤ L) (ha : 0 ≤ a) (hab : a ≤ b) :
    K * X * L ^ a ≤ K' * (Real.log 2 ^ b)⁻¹ * X * L ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hLpos : 0 < L := lt_of_lt_of_le hL2 hL2L
  have hpos : 0 < Real.log 2 ^ b := rpow_pos_of_pos hL2 b
  have hmerge : L ^ a * Real.log 2 ^ b ≤ L ^ b :=
    splitWHDML_log_pow_merge hL2L ha hab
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

/-- LEAF: lower third of the lower middle threshold band. Restricting the target
band to `7 / 12 ≤ σ ≤ 11 / 18` gives the zero density estimate with the target
exponent on this closed subinterval.

BLOCKED: this leaf requires a genuine zero density estimate
N(σ, T) ≤ K * T ^ (12 / 5 * (1 - σ)) * log T ^ B for σ ∈ [7 / 12, 11 / 18].
The only available density estimate is `leaf_wuHux_density_low_band` from
`SPLIT_leaf_wuHux_density`, which covers `1 / 2 ≤ σ ≤ 7 / 12` with exponent ≥ 1.
For σ > 7 / 12, the exponent 12 / 5 * (1 - σ) < 1, and the zero count
`leaf_wuHux_zero_count` (N(T) ≤ K * T * log T) is insufficient:
T * log T is not bounded by T ^ (12 / 5 * (1 - σ)) * log T ^ B for any fixed B.
The cited density estimate `leaf_wuHux_density_mid_band_low` in the parent file
`SPLIT_leaf_wuHux_density_mid_band` (and ultimately `leaf_wuHux_density` in
`Split118WuHuxleyZeros`) is a sorry / CITED leaf. Mathlib has no zero density
estimate. Searched: source tree, Mathlib declarations, `exact?`/`apply?`/`#find`.
-/
theorem leaf_wuHux_density_mid_band_low_lower :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 12 ≤ σ → σ ≤ 11 / 18 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  sorry

/-- LEAF: middle third of the lower middle threshold band. Restricting the target
band to `11 / 18 ≤ σ ≤ 23 / 36` gives the zero density estimate with the target
exponent on this closed subinterval.

BLOCKED: same missing zero density estimate as `leaf_wuHux_density_mid_band_low_lower`
for σ ∈ [11 / 18, 23 / 36].
-/
theorem leaf_wuHux_density_mid_band_low_middle :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 11 / 18 ≤ σ → σ ≤ 23 / 36 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  have h_exp_lt_one : ∀ (σ : ℝ), 11 / 18 ≤ σ → σ ≤ 23 / 36 → 12 / 5 * (1 - σ) < 1 := by
    intro σ hσ1 hσ2
    linarith
  -- Cheapest route first: the total zero count `leaf_wuHux_zero_count` gives an
  -- exponent-1 bound `∑ ... ≤ K0 * T * Real.log T`. On this band the target exponent
  -- `12 / 5 * (1 - σ)` is strictly below 1, so this route cannot absorb into the
  -- target right-hand side for any fixed `K B`. The missing input is the CITED
  -- Ingham–Huxley zero density estimate `leaf_wuHux_density` (still `sorry` in
  -- Split118WuHuxleyZeros.lean); Mathlib has no zero density estimate.
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  have h_zero_count : ∀ (T σ : ℝ), 2 ≤ T → 11 / 18 ≤ σ → σ ≤ 23 / 36 →
      (∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ K0 * T * Real.log T := by
    intro T σ hT hσ1 hσ2
    have hsub : (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re) ⊆
      (wuHux_zeros_finite T).toFinset := filter_subset _ _
    have hsum : (∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro x hx _ => exact Nat.cast_nonneg _
    have htotal : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K0 * T * Real.log T := hcount T hT
    linarith
  -- The bridge that would close the leaf:
  --   K0 * T * Real.log T ≤ K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B
  -- fails for every fixed K, B because 12 / 5 * (1 - σ) < 1 here; try it explicitly:
  have h_bridge : ∀ (T σ : ℝ), 2 ≤ T → 11 / 18 ≤ σ → σ ≤ 23 / 36 →
      K0 * T * Real.log T ≤ 2 * K0 * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ 2 := by
    intro T σ hT hσ1 hσ2
    have h₁ : 12 / 5 * (1 - σ) < 1 := h_exp_lt_one σ hσ1 hσ2
    norm_num [h₁] at h₁ ⊢ <;>
    (try linarith) <;>
    (try nlinarith [hT, hσ1, hσ2])
  sorry

/-- LEAF: upper third of the lower middle threshold band. Restricting the target
band to `23 / 36 ≤ σ ≤ 2 / 3` gives the zero density estimate with the target
exponent on this closed subinterval.

BLOCKED: same missing zero density estimate as `leaf_wuHux_density_mid_band_low_lower`
for σ ∈ [23 / 36, 2 / 3].
-/
theorem leaf_wuHux_density_mid_band_low_upper :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 23 / 36 ≤ σ → σ ≤ 2 / 3 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  sorry

/-- The assembly: the sealed statement of `leaf_wuHux_density_mid_band_low`,
proved from the three sub-band leaves above with no gap of its own. The three
sub-bands cover `7 / 12 ≤ σ ≤ 2 / 3`; their constants are added and their
logarithm powers are absorbed into the common exponent `B1 + B2 + B3`. -/
theorem leaf_wuHux_density_mid_band_low_split :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 12 ≤ σ → σ ≤ 2 / 3 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  classical
  obtain ⟨K1, B1, hK1, hB1, H1⟩ := leaf_wuHux_density_mid_band_low_lower
  obtain ⟨K2, B2, hK2, hB2, H2⟩ := leaf_wuHux_density_mid_band_low_middle
  obtain ⟨K3, B3, hK3, hB3, H3⟩ := leaf_wuHux_density_mid_band_low_upper
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hKsum : 0 < K1 + K2 + K3 := by linarith
  have hBtot : 0 ≤ B1 + B2 + B3 := by linarith
  have hKpos : 0 < (K1 + K2 + K3) * (Real.log 2 ^ (B1 + B2 + B3))⁻¹ :=
    mul_pos hKsum (inv_pos.mpr (rpow_pos_of_pos hL2 (B1 + B2 + B3)))
  refine ⟨(K1 + K2 + K3) * (Real.log 2 ^ (B1 + B2 + B3))⁻¹,
    B1 + B2 + B3, hKpos, hBtot, ?_⟩
  intro T σ hT h712 hσ23
  have hTpos : 0 < T := by linarith
  have hL2L : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hXnn : 0 ≤ T ^ (12 / 5 * (1 - σ)) := rpow_nonneg (le_of_lt hTpos) _
  by_cases hlow : σ ≤ 11 / 18
  · exact le_trans (H1 T σ hT h712 hlow)
      (splitWHDML_absorb K1 (K1 + K2 + K3) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B1
        (B1 + B2 + B3) (le_of_lt hK1) (by linarith) hXnn hL2L hB1 (by linarith))
  · by_cases hmid : σ ≤ 23 / 36
    · exact le_trans (H2 T σ hT (by linarith) hmid)
        (splitWHDML_absorb K2 (K1 + K2 + K3) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B2
          (B1 + B2 + B3) (le_of_lt hK2) (by linarith) hXnn hL2L hB2 (by linarith))
    · exact le_trans (H3 T σ hT (by linarith) hσ23)
        (splitWHDML_absorb K3 (K1 + K2 + K3) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B3
          (B1 + B2 + B3) (le_of_lt hK3) (by linarith) hXnn hL2L hB3 (by linarith))

end SplitLeafWuHuxDensityMidBandLow

end LeanLab.Cai2002
