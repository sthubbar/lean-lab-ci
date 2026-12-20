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
  classical
  -- Attempt: dominate the filtered sum by the full zero count N(T) ≤ K0 * T * log T
  -- (`leaf_wuHux_zero_count` of the imported module, proved, sorry-free). This step works.
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  have hdom : ∀ T σ : ℝ, 2 ≤ T → 5 / 6 ≤ σ → σ ≤ 7 / 8 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ K0 * T * Real.log T := by
    intro T σ hT _ _
    refine le_trans ?_ (hcount T hT)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ρ _ _ => Nat.cast_nonneg _)
  -- The remaining step is a uniform comparison
  --   K0 * T * Real.log T ≤ K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B
  -- with FIXED K, B on the band. It fails: for 5 / 6 ≤ σ ≤ 7 / 8 the exponent
  -- 12 / 5 * (1 - σ) lies in [1 / 4, 2 / 5], strictly below 1, so no fixed B makes
  -- T * log T ≤ K * T ^ (12 / 5 * (1 - σ)) * log T ^ B hold for all T ≥ 2 (probe
  -- `work/probe_t11234_exponent.lean`: the needed `(1 : ℝ) ≤ 12 / 5 * (1 - σ)` is
  -- refuted by linarith at σ = 5 / 6, where 12 / 5 * (1 - 5 / 6) = 2 / 5 < 1), and
  -- probe `work/probe_t11234_exact.lean` (`exact?`) finds no candidate.
  --
  -- OUT OF REACH: the leaf is a genuine zero density estimate N(σ, T) ≪
  -- T ^ (12 / 5 * (1 - σ)) * log T ^ B on σ ∈ [5 / 6, 7 / 8], where the classical
  -- Ingham exponent 3 * (1 - σ) / (2 - σ) at σ = 5 / 6 equals 3 / 7 > 2 / 5 and does
  -- not suffice; the band is covered only by Huxley 1972 (Invent. Math. 15),
  -- N(σ, T) ≪ T ^ (3 * (1 - σ) / (3 * σ - 1)) * log T ^ B for 3 / 4 ≤ σ ≤ 1, which
  -- is exactly the CITED wall `leaf_wuHux_density` of `Split118WuHuxleyZeros.lean`
  -- (sorry, "WAITING COPY of Huxley 1972"). Mathlib has no zero density estimate for
  -- ζ at all. Searched: Loogle (`Riemann zeta zero density`, `riemannZetaZeros`,
  -- `Type* riemannZetaZeros`), LeanSearch ("density bound number of zeros of Riemann
  -- zeta function real part at least sigma"; server error on retry), project-wide
  -- grep for Ingham / zero_density / `3 * (1 - σ) / (3 * σ - 1)` density statements,
  -- and in-file `exact?`. The only proved density-type input in the project is
  -- `leaf_wuHux_density_low_band` (valid for σ ≤ 7 / 12, exponent ≥ 1), and the
  -- proved `leaf_wuHux_explicit_formula` machinery yields density estimates only
  -- through `leaf_wuHux_density` itself (see `leaf_wuHux_zero_sum`, which cites it).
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
  -- Same obstruction as the lower half band above: the zero-count route
  -- (`leaf_wuHux_zero_count`) dominates the filtered sum by K0 * T * log T, but on
  -- 7 / 8 ≤ σ ≤ 11 / 12 the exponent 12 / 5 * (1 - σ) lies in [1 / 5, 1 / 4], so the
  -- uniform comparison K0 * T * log T ≤ K * T ^ (12 / 5 * (1 - σ)) * log T ^ B with
  -- fixed K, B fails (at σ = 11 / 12, 12 / 5 * (1 - 11 / 12) = 1 / 5 < 1).
  -- OUT OF REACH: the leaf needs the Huxley 1972 density estimate
  -- N(σ, T) ≪ T ^ (3 * (1 - σ) / (3 * σ - 1)) * log T ^ B on 3 / 4 ≤ σ ≤ 1, i.e. the
  -- CITED wall `leaf_wuHux_density` of `Split118WuHuxleyZeros.lean` (sorry); Mathlib
  -- has no zero density estimate for ζ (searches recorded in the lower half band
  -- leaf above and in PROGRESS.md).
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
