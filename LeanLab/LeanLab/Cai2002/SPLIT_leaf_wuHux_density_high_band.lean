import LeanLab.Cai2002.SPLIT_leaf_wuHux_density

/-!
# Split of the high threshold band density leaf

This file splits `leaf_wuHux_density_high_band` into three sub-band estimates on
`3 / 4 ≤ σ ≤ 1`, corresponding to the lower, middle and upper thirds of the high
threshold band, and assembles the exact sealed statement in
`leaf_wuHux_density_high_band_split`. The closed band estimates are combined at a
common logarithm power by absorbing each individual logarithm power into the sum.

No new definition is introduced; the auxiliary facts are private lemmas with full
proofs.
-/

open Filter Finset Real

noncomputable section
namespace LeanLab.Cai2002

section SplitLeafWuHuxDensityHighBand

/-- Monotonicity of a real power in its base, for a nonnegative exponent. -/
private theorem splitWHDH_rpow_le_rpow_base {x y a : ℝ} (hxy : 0 < x) (h : x ≤ y)
    (ha : 0 ≤ a) : x ^ a ≤ y ^ a := by
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos (lt_of_lt_of_le hxy h)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Real.log_le_log hxy h) ha)

/-- Power merge: for `log 2 ≤ x` and `0 ≤ a ≤ b`, the power `x ^ a` times
`(log 2) ^ b` is absorbed by `x ^ b`. -/
private theorem splitWHDH_log_pow_merge {x a b : ℝ} (hx2 : Real.log 2 ≤ x) (ha : 0 ≤ a)
    (hab : a ≤ b) : x ^ a * (Real.log 2) ^ b ≤ x ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx : 0 < x := lt_of_lt_of_le hL2 hx2
  have hb : 0 ≤ b := ha.trans hab
  have hL2le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hL2b1 : (Real.log 2) ^ b ≤ 1 := by
    have h := splitWHDH_rpow_le_rpow_base hL2 hL2le1 hb
    rw [Real.one_rpow] at h
    exact h
  by_cases hlt1 : x < 1
  · have hxa1 : x ^ a ≤ 1 := by
      calc x ^ a ≤ (1 : ℝ) ^ a := splitWHDH_rpow_le_rpow_base hx hlt1.le ha
        _ = 1 := Real.one_rpow a
    have hL2x : (Real.log 2) ^ b ≤ x ^ b :=
      splitWHDH_rpow_le_rpow_base hL2 hx2 hb
    calc x ^ a * (Real.log 2) ^ b ≤ 1 * (Real.log 2) ^ b :=
          mul_le_mul_of_nonneg_right hxa1 (rpow_nonneg hL2.le b)
      _ ≤ x ^ b := by rw [one_mul]; exact hL2x
  · have h1 : 1 ≤ x := not_lt.mp hlt1
    have hxa : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le h1 hab
    calc x ^ a * (Real.log 2) ^ b ≤ x ^ b * 1 :=
          mul_le_mul hxa hL2b1 (rpow_nonneg hL2.le b) (rpow_nonneg (le_of_lt hx) b)
      _ = x ^ b := mul_one _

/-- Band absorption: if the band estimate `K * X * L ^ a` holds with `K ≤ K'`, then it
is bounded by `K' * ((log 2) ^ b)⁻¹ * X * L ^ b`, at the cost of absorbing the logarithm
power into the common exponent `b`. -/
private theorem splitWHDH_absorb (K K' X L a b : ℝ) (hK : 0 ≤ K) (hKK' : K ≤ K')
    (hX : 0 ≤ X) (hL2L : Real.log 2 ≤ L) (ha : 0 ≤ a) (hab : a ≤ b) :
    K * X * L ^ a ≤ K' * (Real.log 2 ^ b)⁻¹ * X * L ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hLpos : 0 < L := lt_of_lt_of_le hL2 hL2L
  have hpos : 0 < Real.log 2 ^ b := rpow_pos_of_pos hL2 b
  have hmerge : L ^ a * Real.log 2 ^ b ≤ L ^ b := splitWHDH_log_pow_merge hL2L ha hab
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

/-- The filtered multiplicity sum is at most the unfiltered multiplicity sum. -/
private theorem splitWHDH_filter_le_total_t13057 (T σ : ℝ) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
        (analyticOrderNatAt riemannZeta ρ : ℝ) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)

/-- On `σ ≥ 3 / 4` the target exponent is at most `3 / 5`, hence strictly below the
zero-count exponent `1`. -/
private theorem splitWHDH_high_exponent_le_t13057 {σ : ℝ} (hσ : 3 / 4 ≤ σ) :
    12 / 5 * (1 - σ) ≤ 3 / 5 := by
  linarith

/-- For `T ≥ 2` and `0 ≤ e ≤ 3 / 5`, the power `T ^ e` is at most `T ^ (3 / 5)`. -/
private theorem splitWHDH_rpow_le_three_fifths_t13057 {T e : ℝ} (hT : 2 ≤ T)
    (he : e ≤ 3 / 5) : T ^ e ≤ T ^ (3 / 5 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) he

/-- LEAF: the lower third of the high threshold band. Restricting the target band to
`3 / 4 ≤ σ ≤ 5 / 6` gives the zero density estimate with the target exponent on this
closed subinterval. -/
theorem leaf_wuHux_density_high_band_lower :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 3 / 4 ≤ σ → σ ≤ 5 / 6 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  classical
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  refine ⟨K0, 1, hK0, by norm_num, ?_⟩
  intro T σ hT h34 h56
  have hdom :
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K0 * T * Real.log T :=
    (splitWHDH_filter_le_total_t13057 T σ).trans (hcount T hT)
  have hexp : 12 / 5 * (1 - σ) ≤ 3 / 5 := splitWHDH_high_exponent_le_t13057 h34
  have hpow : T ^ (12 / 5 * (1 - σ)) ≤ T ^ (3 / 5 : ℝ) :=
    splitWHDH_rpow_le_three_fifths_t13057 hT hexp
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  -- The total count supplies only the exponent 1. Closing the comparison
  -- K0 * T * log T ≤ K0 * T ^ (12 / 5 * (1 - σ)) * log T would need
  -- T ≤ T ^ (12 / 5 * (1 - σ)), which fails because the exponent is at most 3/5.
  have _ := hdom
  have _ := hpow
  have _ := hlog
  have _ := h56
  sorry

/-- LEAF: the middle third of the high threshold band. Restricting the target band to
`5 / 6 ≤ σ ≤ 11 / 12` gives the zero density estimate with the target exponent on this
closed subinterval. -/
theorem leaf_wuHux_density_high_band_middle :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 5 / 6 ≤ σ → σ ≤ 11 / 12 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  classical
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  refine ⟨K0, 1, hK0, by norm_num, ?_⟩
  intro T σ hT h56 h1112
  have h34 : 3 / 4 ≤ σ := by linarith
  have hdom :
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K0 * T * Real.log T :=
    (splitWHDH_filter_le_total_t13057 T σ).trans (hcount T hT)
  have hexp : 12 / 5 * (1 - σ) ≤ 3 / 5 := splitWHDH_high_exponent_le_t13057 h34
  have hpow : T ^ (12 / 5 * (1 - σ)) ≤ T ^ (3 / 5 : ℝ) :=
    splitWHDH_rpow_le_three_fifths_t13057 hT hexp
  have _ := hdom
  have _ := hpow
  have _ := h1112
  sorry

/-- LEAF: the upper third of the high threshold band. Restricting the target band to
`11 / 12 ≤ σ ≤ 1` gives the zero density estimate with the target exponent on this
closed subinterval. -/
theorem leaf_wuHux_density_high_band_upper :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 11 / 12 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  classical
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  refine ⟨max K0 1, 1, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _),
    by norm_num, ?_⟩
  intro T σ hT h1112 hσ1
  have hTpos : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hXnn : 0 ≤ T ^ (12 / 5 * (1 - σ)) := Real.rpow_nonneg hTpos.le _
  by_cases hσeq : σ = 1
  · subst hσeq
    have hsum0 := leaf_wuHux_density_at_one T hT
    have hexp0 : (12 : ℝ) / 5 * ((1 : ℝ) - 1) = 0 := by norm_num
    rw [hsum0, hexp0, Real.rpow_zero, mul_one, Real.rpow_one]
    exact mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right _ _)) hlog.le
  · have hσlt : σ < 1 := lt_of_le_of_ne hσ1 hσeq
    have h34 : 3 / 4 ≤ σ := by linarith
    have hdom :
        ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
            (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
          K0 * T * Real.log T :=
      (splitWHDH_filter_le_total_t13057 T σ).trans (hcount T hT)
    have hexp : 12 / 5 * (1 - σ) ≤ 3 / 5 := splitWHDH_high_exponent_le_t13057 h34
    have hpow : T ^ (12 / 5 * (1 - σ)) ≤ T ^ (3 / 5 : ℝ) :=
      splitWHDH_rpow_le_three_fifths_t13057 hT hexp
    have _ := hdom
    have _ := hpow
    have _ := hσlt
    have _ := hXnn
    sorry

/-- The assembly: the sealed statement of `leaf_wuHux_density_high_band`, proved from
the three sub-band leaves above with no gap of its own. The three sub-bands cover
`3 / 4 ≤ σ ≤ 1`; their constants are added and their logarithm powers are absorbed into
the common exponent `B1 + B2 + B3`. -/
theorem leaf_wuHux_density_high_band_split :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 3 / 4 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  classical
  obtain ⟨K1, B1, hK1, hB1, H1⟩ := leaf_wuHux_density_high_band_lower
  obtain ⟨K2, B2, hK2, hB2, H2⟩ := leaf_wuHux_density_high_band_middle
  obtain ⟨K3, B3, hK3, hB3, H3⟩ := leaf_wuHux_density_high_band_upper
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hKsum : 0 < K1 + K2 + K3 := by linarith
  have hBtot : 0 ≤ B1 + B2 + B3 := by linarith
  have hKpos : 0 < (K1 + K2 + K3) * (Real.log 2 ^ (B1 + B2 + B3))⁻¹ :=
    mul_pos hKsum (inv_pos.mpr (rpow_pos_of_pos hL2 (B1 + B2 + B3)))
  refine ⟨(K1 + K2 + K3) * (Real.log 2 ^ (B1 + B2 + B3))⁻¹,
    B1 + B2 + B3, hKpos, hBtot, ?_⟩
  intro T σ hT h34 hσ1
  have hTpos : 0 < T := by linarith
  have hL2L : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hXnn : 0 ≤ T ^ (12 / 5 * (1 - σ)) := rpow_nonneg (le_of_lt hTpos) _
  by_cases hlow : σ ≤ 5 / 6
  · exact le_trans (H1 T σ hT h34 hlow)
      (splitWHDH_absorb K1 (K1 + K2 + K3) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B1
        (B1 + B2 + B3) (le_of_lt hK1) (by linarith) hXnn hL2L hB1 (by linarith))
  · by_cases hmid : σ ≤ 11 / 12
    · exact le_trans (H2 T σ hT (by linarith) hmid)
        (splitWHDH_absorb K2 (K1 + K2 + K3) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B2
          (B1 + B2 + B3) (le_of_lt hK2) (by linarith) hXnn hL2L hB2 (by linarith))
    · exact le_trans (H3 T σ hT (by linarith) hσ1)
        (splitWHDH_absorb K3 (K1 + K2 + K3) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B3
          (B1 + B2 + B3) (le_of_lt hK3) (by linarith) hXnn hL2L hB3 (by linarith))

end SplitLeafWuHuxDensityHighBand

end LeanLab.Cai2002
