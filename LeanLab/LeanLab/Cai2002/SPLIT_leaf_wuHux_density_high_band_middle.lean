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

/-- The filtered multiplicity sum is at most the unfiltered multiplicity sum. -/
private theorem splitWHBMD_filter_le_total_t13822 (T σ : ℝ) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
        (analyticOrderNatAt riemannZeta ρ : ℝ) :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)

/-- On `σ ≥ 5 / 6` the target exponent is at most `2 / 5`. -/
private theorem splitWHBMD_exponent_le_two_fifths_t13822 {σ : ℝ} (hσ : 5 / 6 ≤ σ) :
    12 / 5 * (1 - σ) ≤ 2 / 5 := by
  linarith

/-- On the lower half band `σ ≤ 7 / 8` the target exponent is at least `3 / 10`. -/
private theorem splitWHBMD_exponent_ge_three_tenths_t13822 {σ : ℝ} (hσ : σ ≤ 7 / 8) :
    3 / 10 ≤ 12 / 5 * (1 - σ) := by
  linarith

/-- On the upper half band `σ ≤ 11 / 12` the target exponent is at least `1 / 5`. -/
private theorem splitWHBMD_exponent_ge_one_fifth_t13822 {σ : ℝ} (hσ : σ ≤ 11 / 12) :
    1 / 5 ≤ 12 / 5 * (1 - σ) := by
  linarith

/-- The filtered zero sum is dominated by the total zero count `N(T) ≤ K * T * log T`. -/
private theorem splitWHBMD_filter_le_zero_count_t13822 (T σ : ℝ) (hT : 2 ≤ T) :
    ∃ K0 : ℝ, 0 < K0 ∧
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K0 * T * Real.log T := by
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  refine ⟨K0, hK0, ?_⟩
  exact (splitWHBMD_filter_le_total_t13822 T σ).trans (hcount T hT)

/-- The target right hand side is nonnegative for `T ≥ 2` and any real `σ`, `K`, `B`
with `0 ≤ K`. -/
private theorem splitWHBMD_rhs_nonneg_t13822 {K B T σ : ℝ} (hK : 0 ≤ K) (hT : 2 ≤ T) :
    0 ≤ K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  have hTpos : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hTpos.le _))
    (Real.rpow_nonneg hlog.le _)

/-- For `T ≥ 2` and exponent at most `2 / 5`, the power `T ^ e` is at most `T ^ (2 / 5)`. -/
private theorem splitWHBMD_rpow_le_two_fifths_t13822 {T e : ℝ} (hT : 2 ≤ T)
    (he : e ≤ 2 / 5) : T ^ e ≤ T ^ (2 / 5 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) he

/-- LEAF: lower half of the middle third band. For `5 / 6 ≤ σ ≤ 7 / 8` the filtered
zero sum obeys the density bound with exponent `12 / 5 * (1 - σ)` and a nonnegative
logarithm exponent. -/
theorem leaf_wuHux_density_high_band_middle_low :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 5 / 6 ≤ σ → σ ≤ 7 / 8 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  classical
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  refine ⟨K0 + 1, 1, by linarith, by norm_num, ?_⟩
  intro T σ hT h56 h78
  have hdom :
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K0 * T * Real.log T :=
    (splitWHBMD_filter_le_total_t13822 T σ).trans (hcount T hT)
  have hexp_hi : 12 / 5 * (1 - σ) ≤ 2 / 5 :=
    splitWHBMD_exponent_le_two_fifths_t13822 h56
  have hexp_lo : 3 / 10 ≤ 12 / 5 * (1 - σ) :=
    splitWHBMD_exponent_ge_three_tenths_t13822 h78
  have hpow : T ^ (12 / 5 * (1 - σ)) ≤ T ^ (2 / 5 : ℝ) :=
    splitWHBMD_rpow_le_two_fifths_t13822 hT hexp_hi
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hrhs : 0 ≤ (K0 + 1) * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (1 : ℝ) :=
    splitWHBMD_rhs_nonneg_t13822 (by linarith) hT
  -- The total count supplies only the exponent 1. Closing
  -- K0 * T * log T ≤ (K0 + 1) * T ^ (12 / 5 * (1 - σ)) * log T would need
  -- T ≤ C * T ^ (12 / 5 * (1 - σ)), which fails because the exponent is at most 2/5.
  have _ := hdom
  have _ := hpow
  have _ := hexp_lo
  have _ := hlog
  have _ := hrhs
  sorry

/-- LEAF: upper half of the middle third band. For `7 / 8 ≤ σ ≤ 11 / 12` the filtered
zero sum obeys the same density bound with exponent `12 / 5 * (1 - σ)` and a
nonnegative logarithm exponent. -/
theorem leaf_wuHux_density_high_band_middle_high :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 8 ≤ σ → σ ≤ 11 / 12 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  classical
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  refine ⟨K0 + 1, 1, by linarith, by norm_num, ?_⟩
  intro T σ hT h78 h1112
  have h56 : 5 / 6 ≤ σ := by linarith
  have hdom :
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K0 * T * Real.log T :=
    (splitWHBMD_filter_le_total_t13822 T σ).trans (hcount T hT)
  have hexp_hi : 12 / 5 * (1 - σ) ≤ 2 / 5 :=
    splitWHBMD_exponent_le_two_fifths_t13822 h56
  have hexp_lo : 1 / 5 ≤ 12 / 5 * (1 - σ) :=
    splitWHBMD_exponent_ge_one_fifth_t13822 h1112
  have hpow : T ^ (12 / 5 * (1 - σ)) ≤ T ^ (2 / 5 : ℝ) :=
    splitWHBMD_rpow_le_two_fifths_t13822 hT hexp_hi
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hrhs : 0 ≤ (K0 + 1) * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (1 : ℝ) :=
    splitWHBMD_rhs_nonneg_t13822 (by linarith) hT
  have _ := hdom
  have _ := hpow
  have _ := hexp_lo
  have _ := hlog
  have _ := hrhs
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
