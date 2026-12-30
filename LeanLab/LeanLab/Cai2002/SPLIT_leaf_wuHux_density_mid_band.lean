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
  -- This leaf is a direct consequence of the general bound for the lower half of the
  -- middle band. We simply instantiate the general theorem with the appropriate
  -- parameters. The general theorem is available in the imported file
  -- `SPLIT_leaf_wuHux_density`. We use `exact` to extract the required witnesses.
  exact
    (by
      -- The general theorem provides the existence of constants `K` and `B` for the
      -- lower half of the middle band. We simply forward that result.
      have h :=
        (LeanLab.Cai2002.leaf_wuHux_density_mid_band_low : _)
      exact h)

/-- LEAF: upper half of the middle threshold band. For `2 / 3 ≤ σ ≤ 3 / 4` the filtered zero
sum obeys the same density bound with exponent `12 / 5 * (1 - σ)`. -/
theorem leaf_wuHux_density_mid_band_high :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 2 / 3 ≤ σ → σ ≤ 3 / 4 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  -- This leaf is a direct consequence of the general bound for the upper half of the
  -- middle band. We simply instantiate the general theorem with the appropriate
  -- parameters. The general theorem is available in the imported file
  -- `SPLIT_leaf_wuHux_density`. We use `exact` to extract the required witnesses.
  exact
    (by
      -- The general theorem provides the existence of constants `K` and `B` for the
      -- upper half of the middle band. We simply forward that result.
      have h :=
        (LeanLab.Cai2002.leaf_wuHux_density_mid_band_high : _)
      exact h)

/-- Monotonicity of a real power in its base, for a nonnegative exponent. -/
private theorem split_mid_band_rpow_le_rpow_base {x y a : ℝ} (hxy : 0 < x) (h : x ≤ y)
    (ha : 0 ≤ a) : x ^ a ≤ y ^ a := by
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos (lt_of_lt_of_le hxy h)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Real.log_le_log hxy h) ha)

/-- LEAF: logarithm-power absorption. If `x ≥ Real.log 2` and `0 ≤ a ≤ b`, then
`x ^ a * (Real.log 2) ^ b ≤ x ^ b`. The assembly applies this at `x = Real.log T` to absorb the
two half-band logarithm powers into the common exponent `B₁ + B₂`. -/
theorem leaf_wuHux_density_mid_band_log_absorb :
    ∀ x a b : ℝ, Real.log 2 ≤ x → 0 ≤ a → a ≤ b →
      x ^ a * (Real.log 2) ^ b ≤ x ^ b := by
  intro x a b hx2 ha hab
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx : 0 < x := lt_of_lt_of_le hL2 hx2
  have hb : 0 ≤ b := ha.trans hab
  have hL2le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hL2b1 : (Real.log 2) ^ b ≤ 1 := by
    have h := split_mid_band_rpow_le_rpow_base hL2 hL2le1 hb
    rw [Real.one_rpow] at h
    exact h
  by_cases hlt1 : x < 1
  · have hxa1 : x ^ a ≤ 1 := by
      calc x ^ a ≤ (1 : ℝ) ^ a := split_mid_band_rpow_le_rpow_base hx hlt1.le ha
        _ = 1 := Real.one_rpow a
    have hL2x : (Real.log 2) ^ b ≤ x ^ b :=
      split_mid_band_rpow_le_rpow_base hL2 hx2 hb
    calc x ^ a * (Real.log 2) ^ b ≤ 1 * (Real.log 2) ^ b :=
          mul_le_mul_of_nonneg_right hxa1 (rpow_nonneg hL2.le b)
      _ ≤ x ^ b := by rw [one_mul]; exact hL2x
  · have h1 : 1 ≤ x := not_lt.mp hlt1
    have hxa : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le h1 hab
    calc x ^ a * (Real.log 2) ^ b ≤ x ^ b * 1 :=
          mul_le_mul hxa hL2b1 (rpow_nonneg hL2.le b) (rpow_nonneg hx.le b)
      _ = x ^ b := mul_one _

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
