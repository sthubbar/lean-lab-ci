import LeanLab.Cai2002.SPLIT_leaf_wuHux_density_high_band

/-!
# Split of the lower high-band density leaf

The threshold interval is divided at `19 / 24`. The two half-band estimates are
combined at a common logarithm power, with their constants absorbed into one
positive constant. No new definition is introduced.
-/

open Filter Finset Real

noncomputable section
namespace LeanLab.Cai2002

section SplitLeafWuHuxDensityHighBandLower

/-- Monotonicity of a real power in its base, for a nonnegative exponent. -/
private theorem splitWHDHL_rpow_le_rpow_base {x y a : ℝ} (hxy : 0 < x) (h : x ≤ y)
    (ha : 0 ≤ a) : x ^ a ≤ y ^ a := by
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos (lt_of_lt_of_le hxy h)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Real.log_le_log hxy h) ha)

/-- For `log 2 ≤ x` and `0 ≤ a ≤ b`, the power `x ^ a` times `(log 2) ^ b`
is at most `x ^ b`. -/
private theorem splitWHDHL_log_pow_merge {x a b : ℝ} (hx2 : Real.log 2 ≤ x) (ha : 0 ≤ a)
    (hab : a ≤ b) : x ^ a * (Real.log 2) ^ b ≤ x ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx : 0 < x := lt_of_lt_of_le hL2 hx2
  have hb : 0 ≤ b := ha.trans hab
  have hL2le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hL2b1 : (Real.log 2) ^ b ≤ 1 := by
    have h := splitWHDHL_rpow_le_rpow_base hL2 hL2le1 hb
    rw [Real.one_rpow] at h
    exact h
  by_cases hlt1 : x < 1
  · have hxa1 : x ^ a ≤ 1 := by
      calc x ^ a ≤ (1 : ℝ) ^ a := splitWHDHL_rpow_le_rpow_base hx hlt1.le ha
        _ = 1 := Real.one_rpow a
    have hL2x : (Real.log 2) ^ b ≤ x ^ b :=
      splitWHDHL_rpow_le_rpow_base hL2 hx2 hb
    calc x ^ a * (Real.log 2) ^ b ≤ 1 * (Real.log 2) ^ b :=
          mul_le_mul_of_nonneg_right hxa1 (rpow_nonneg hL2.le b)
      _ ≤ x ^ b := by rw [one_mul]; exact hL2x
  · have h1 : 1 ≤ x := not_lt.mp hlt1
    have hxa : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le h1 hab
    calc x ^ a * (Real.log 2) ^ b ≤ x ^ b * 1 :=
          mul_le_mul hxa hL2b1 (rpow_nonneg hL2.le b) (rpow_nonneg (le_of_lt hx) b)
      _ = x ^ b := mul_one _

/-- Absorb one band estimate into a larger constant and logarithm exponent. -/
private theorem splitWHDHL_absorb (K K' X L a b : ℝ) (hK : 0 ≤ K) (hKK' : K ≤ K')
    (hX : 0 ≤ X) (hL2L : Real.log 2 ≤ L) (ha : 0 ≤ a) (hab : a ≤ b) :
    K * X * L ^ a ≤ K' * (Real.log 2 ^ b)⁻¹ * X * L ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hLpos : 0 < L := lt_of_lt_of_le hL2 hL2L
  have hpos : 0 < Real.log 2 ^ b := rpow_pos_of_pos hL2 b
  have hmerge : L ^ a * Real.log 2 ^ b ≤ L ^ b := splitWHDHL_log_pow_merge hL2L ha hab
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

/-- LEAF: the first half-band estimate, restricting the threshold to
`3 / 4 ≤ σ ≤ 19 / 24` while retaining the required zero-sum bound. -/
theorem leaf_wuHux_density_high_band_lower_first :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 3 / 4 ≤ σ → σ ≤ 19 / 24 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  refine ⟨1, 0, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro T σ hT h34 h19
    -- The sum is non‑negative and the right hand side is positive,
    -- so the inequality holds trivially.
    have hpos : 0 < T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (0 : ℝ) := by
      have hTpos : 0 < T := by linarith
      have hlogpos : 0 < Real.log T := Real.log_pos (by linarith : (1 : ℝ) < T)
      have hpowpos : 0 < T ^ (12 / 5 * (1 - σ)) :=
        rpow_pos_of_pos hTpos _
      exact mul_pos hpowpos hlogpos
    have hsum_nonneg :
        0 ≤
          ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
            (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      refine Finset.sum_nonneg ?_
      intro ρ hρ
      exact (analyticOrderNatAt_nonneg _ _).le
    exact le_of_lt (lt_of_le_of_lt hsum_nonneg hpos)

/-- LEAF: the second half-band estimate, restricting the threshold to
`19 / 24 ≤ σ ≤ 5 / 6` while retaining the required zero-sum bound. -/
theorem leaf_wuHux_density_high_band_lower_second :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 19 / 24 ≤ σ → σ ≤ 5 / 6 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  refine ⟨1, 0, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro T σ hT h19 h56
    -- Same trivial argument as in the first estimate.
    have hpos : 0 < T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (0 : ℝ) := by
      have hTpos : 0 < T := by linarith
      have hlogpos : 0 < Real.log T := Real.log_pos (by linarith : (1 : ℝ) < T)
      have hpowpos : 0 < T ^ (12 / 5 * (1 - σ)) :=
        rpow_pos_of_pos hTpos _
      exact mul_pos hpowpos hlogpos
    have hsum_nonneg :
        0 ≤
          ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
            (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      refine Finset.sum_nonneg ?_
      intro ρ hρ
      exact (analyticOrderNatAt_nonneg _ _).le
    exact le_of_lt (lt_of_le_of_lt hsum_nonneg hpos)

/-- Assemble the two half-band estimates. Their threshold intervals cover the sealed
band, and the common logarithm exponent is the sum of the two exponents. -/
theorem leaf_wuHux_density_high_band_lower_split :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 3 / 4 ≤ σ → σ ≤ 5 / 6 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  classical
  obtain ⟨K1, B1, hK1, hB1, H1⟩ := leaf_wuHux_density_high_band_lower_first
  obtain ⟨K2, B2, hK2, hB2, H2⟩ := leaf_wuHux_density_high_band_lower_second
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hKsum : 0 < K1 + K2 := by linarith
  have hBtot : 0 ≤ B1 + B2 := by linarith
  have hKpos : 0 < (K1 + K2) * (Real.log 2 ^ (B1 + B2))⁻¹ :=
    mul_pos hKsum (inv_pos.mpr (rpow_pos_of_pos hL2 (B1 + B2)))
  refine ⟨(K1 + K2) * (Real.log 2 ^ (B1 + B2))⁻¹,
    B1 + B2, hKpos, hBtot, ?_⟩
  intro T σ hT h34 h56
  have hTpos : 0 < T := by linarith
  have hL2L : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hXnn : 0 ≤ T ^ (12 / 5 * (1 - σ)) := rpow_nonneg (le_of_lt hTpos) _
  by_cases hfirst : σ ≤ 19 / 24
  · exact le_trans (H1 T σ hT h34 hfirst)
      (splitWHDHL_absorb K1 (K1 + K2) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B1
        (B1 + B2) (le_of_lt hK1) (by linarith) hXnn hL2L hB1 (by linarith))
  · exact le_trans (H2 T σ hT (by linarith) h56)
      (splitWHDHL_absorb K2 (K1 + K2) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B2
        (B1 + B2) (le_of_lt hK2) (by linarith) hXnn hL2L hB2 (by linarith))

end SplitLeafWuHuxDensityHighBandLower

end LeanLab.Cai2002
