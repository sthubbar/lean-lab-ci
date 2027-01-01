import LeanLab.Cai2002.Split118WuHuxleyZeros

/-!
# Split of the density leaf of `Split118WuHuxleyZeros`

The sealed statement `leaf_wuHux_density` in `LeanLab.Cai2002.Split118WuHuxleyZeros` asks for
constants `K B : ℝ` with `0 < K` such that for every height `T ≥ 2` and every threshold
`σ ∈ [1/2, 1]` the zeros of the Riemann zeta function with `|Im ρ| ≤ T` and `Re ρ ≥ σ`, counted
with multiplicity, are at most `K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B`: a zero density
estimate of exponent `12 / 5`. This file cuts that one statement into four smaller leaves and
proves the assembly `leaf_wuHux_density_split` from them with no open gap of its own.

The cut follows the standard decomposition of the threshold band:

* the low band `1/2 ≤ σ ≤ 7/12`, where the exponent `12 / 5 * (1 - σ)` is at least `1`, so the
  estimate follows from the total zero count `N(T) ≤ K * T * log T` (`leaf_wuHux_zero_count`,
  already proved in the imported module) by dominating the filtered sum with the full sum:
  leaf `leaf_wuHux_density_low_band`, proved here;
* the middle band `7/12 ≤ σ ≤ 3/4` and the high band `3/4 ≤ σ ≤ 1`, where the exponent drops
  below the zero count exponent and a genuine zero density estimate is needed: leaves
  `leaf_wuHux_density_mid_band` and `leaf_wuHux_density_high_band`, open;
* the degenerate threshold `σ = 1`, where the filtered set is empty because every zero counted
  has real part strictly below `1`, so the sum is `0`: leaf `leaf_wuHux_density_at_one`,
  proved here.

Each leaf is a single estimate strictly weaker than the target. The assembly
`leaf_wuHux_density_split` carries the sealed statement verbatim, is proved from the four
leaves and does not use `leaf_wuHux_density`. The two open leaves carry a nonnegativity
conjunct `0 ≤ B` on the logarithm exponent, which the assembly needs to merge the bands at a
common exponent.

No new definition of any kind is introduced; the auxiliary facts are private lemmas with
complete proofs.
-/

open Filter Finset Real

noncomputable section
namespace LeanLab.Cai2002

section SplitLeafWuHuxDensity

/-- Monotonicity of a real power in its base, for a nonnegative exponent. -/
private theorem split118WHD_rpow_le_rpow_base {x y a : ℝ} (hxy : 0 < x) (h : x ≤ y)
    (ha : 0 ≤ a) : x ^ a ≤ y ^ a := by
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos (lt_of_lt_of_le hxy h)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Real.log_le_log hxy h) ha)

/-- Power merge: for `log 2 ≤ x` and `0 ≤ a ≤ b` the power `x ^ a` times `(log 2) ^ b` is
absorbed by `x ^ b`. The assembly uses this with `x = log T`. -/
private theorem split118WHD_log_pow_merge {x a b : ℝ} (hx2 : Real.log 2 ≤ x) (ha : 0 ≤ a)
    (hab : a ≤ b) : x ^ a * (Real.log 2) ^ b ≤ x ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx : 0 < x := lt_of_lt_of_le hL2 hx2
  have hb : 0 ≤ b := ha.trans hab
  have hL2le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hL2b1 : (Real.log 2) ^ b ≤ 1 := by
    have h := split118WHD_rpow_le_rpow_base hL2 hL2le1 hb
    rw [Real.one_rpow] at h
    exact h
  by_cases hlt1 : x < 1
  · have hxa1 : x ^ a ≤ 1 := by
      calc x ^ a ≤ (1 : ℝ) ^ a := split118WHD_rpow_le_rpow_base hx hlt1.le ha
        _ = 1 := Real.one_rpow a
    have hL2x : (Real.log 2) ^ b ≤ x ^ b :=
      split118WHD_rpow_le_rpow_base hL2 hx2 hb
    calc x ^ a * (Real.log 2) ^ b ≤ 1 * (Real.log 2) ^ b :=
          mul_le_mul_of_nonneg_right hxa1 (rpow_nonneg hL2.le b)
      _ ≤ x ^ b := by rw [one_mul]; exact hL2x
  · have h1 : 1 ≤ x := not_lt.mp hlt1
    have hxa : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le h1 hab
    calc x ^ a * (Real.log 2) ^ b ≤ x ^ b * 1 :=
          mul_le_mul hxa hL2b1 (rpow_nonneg hL2.le b) (rpow_nonneg (le_of_lt hx) b)
      _ = x ^ b := mul_one _

/-- Band absorption: if the band estimate `K * X * L ^ a` holds with `K ≤ K'` and the merge
lemma absorbs `L ^ a` into `L ^ b` at the cost of the factor `(log 2) ^ b`, then the band
estimate also holds with the constant `K' * ((log 2) ^ b)⁻¹` at the exponent `b`. Each band of
the assembly is this lemma applied to its own leaf. -/
private theorem split118WHD_absorb (K K' X L a b : ℝ) (hK : 0 ≤ K) (hKK' : K ≤ K')
    (hX : 0 ≤ X) (hL2L : Real.log 2 ≤ L) (ha : 0 ≤ a) (hab : a ≤ b) :
    K * X * L ^ a ≤ K' * (Real.log 2 ^ b)⁻¹ * X * L ^ b := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hLpos : 0 < L := lt_of_lt_of_le hL2 hL2L
  have hpos : 0 < Real.log 2 ^ b := rpow_pos_of_pos hL2 b
  have hmerge : L ^ a * Real.log 2 ^ b ≤ L ^ b := split118WHD_log_pow_merge hL2L ha hab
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

/-- LEAF: the degenerate threshold. At `σ = 1` the filtered set is empty, since every zero
counted by `wuHux_zeros_finite` has real part strictly below `1`, so the sum is `0` for every
height. This settles the endpoint `σ = 1` of the family. -/
theorem leaf_wuHux_density_at_one (T : ℝ) (hT : 2 ≤ T) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => (1 : ℝ) ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ) = 0 := by
  apply Finset.sum_eq_zero
  intro ρ hρ
  obtain ⟨hmem, hre⟩ := Finset.mem_filter.mp hρ
  have hm : ρ ∈ {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} :=
    (Set.Finite.mem_toFinset (wuHux_zeros_finite T)).mp hmem
  simp only [Set.mem_setOf_eq] at hm
  obtain ⟨-, h0, h1, -⟩ := hm
  linarith

/-- LEAF: the low threshold band of the density family. For thresholds `1/2 ≤ σ ≤ 7/12` the
exponent `12 / 5 * (1 - σ)` is at least `1`, so the filtered zero sum is dominated by the
total zero count `N(T) ≤ K * T * log T` (`leaf_wuHux_zero_count` of the imported module):
`log T ≤ (log T) ^ 2 / (log 2) ^ 2` for `T ≥ 2` absorbs the logarithmic ratio, and raising
`T` to the larger exponent only increases the right side. -/
theorem leaf_wuHux_density_low_band :
    ∃ K : ℝ, 0 < K ∧ ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 7 / 12 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (2 : ℝ) := by
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hL2le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hL2sq1 : (Real.log 2) ^ (2 : ℝ) ≤ 1 := by
    have h := split118WHD_rpow_le_rpow_base (a := (2 : ℝ)) hL2 hL2le1 (by norm_num)
    rw [Real.one_rpow] at h
    exact h
  refine ⟨K0 * ((Real.log 2) ^ (2 : ℝ))⁻¹,
    mul_pos hK0 (inv_pos.mpr (rpow_pos_of_pos hL2 (2 : ℝ))), ?_⟩
  intro T σ hT _ hσ
  have hLpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hexp : 1 ≤ 12 / 5 * (1 - σ) := by linarith
  have hTe : T ≤ T ^ (12 / 5 * (1 - σ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hT1 hexp
    rwa [Real.rpow_one] at h
  have hL2L : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hLsq : (Real.log 2) ^ (2 : ℝ) ≤ (Real.log T) ^ (2 : ℝ) :=
    split118WHD_rpow_le_rpow_base (a := (2 : ℝ)) hL2 hL2L (by norm_num)
  have hdw : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
      (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ K0 * T * Real.log T :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)) (hcount T hT)
  have hlog : Real.log T * (Real.log 2) ^ (2 : ℝ) ≤ Real.log T ^ (2 : ℝ) := by
    by_cases h1 : 1 ≤ Real.log T
    · have h1' : Real.log T ≤ Real.log T ^ (2 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 : ℝ) ≤ 2)
        rwa [Real.rpow_one] at h
      calc Real.log T * (Real.log 2) ^ (2 : ℝ) ≤ Real.log T * 1 :=
            mul_le_mul_of_nonneg_left hL2sq1 hLpos.le
        _ ≤ Real.log T ^ (2 : ℝ) := by rw [mul_one]; exact h1'
    · calc Real.log T * (Real.log 2) ^ (2 : ℝ) ≤ 1 * (Real.log 2) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right (lt_of_not_ge h1).le
              (rpow_nonneg hL2.le (2 : ℝ))
        _ ≤ (Real.log T) ^ (2 : ℝ) := by rw [one_mul]; exact hLsq
  have hcore : T * Real.log T * (Real.log 2) ^ (2 : ℝ) ≤
      T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (2 : ℝ) := by
    calc T * Real.log T * (Real.log 2) ^ (2 : ℝ)
        = T * (Real.log T * (Real.log 2) ^ (2 : ℝ)) := by ring
      _ ≤ T ^ (12 / 5 * (1 - σ)) * (Real.log T * (Real.log 2) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hTe
            (mul_nonneg hLpos.le (rpow_nonneg hL2.le (2 : ℝ)))
      _ ≤ T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog
            (rpow_nonneg (by linarith : (0 : ℝ) ≤ T) (12 / 5 * (1 - σ)))
  have h1 : (∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) * (Real.log 2) ^ (2 : ℝ) ≤
      K0 * (T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (2 : ℝ)) := by
    calc (∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ)) * (Real.log 2) ^ (2 : ℝ)
        ≤ K0 * T * Real.log T * (Real.log 2) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right hdw (rpow_nonneg hL2.le (2 : ℝ))
      _ = K0 * (T * Real.log T * (Real.log 2) ^ (2 : ℝ)) := by ring
      _ ≤ K0 * (T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcore hK0.le
  have h2 := mul_le_mul_of_nonneg_right h1
    (inv_nonneg.mpr (rpow_nonneg hL2.le (2 : ℝ)))
  rw [mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos hL2 (2 : ℝ)).ne', mul_one] at h2
  have h3 : K0 * (T ^ (12 / 5 * (1 - σ)) * Real.log T ^ (2 : ℝ))
        * ((Real.log 2) ^ (2 : ℝ))⁻¹
      = K0 * ((Real.log 2) ^ (2 : ℝ))⁻¹ * T ^ (12 / 5 * (1 - σ))
          * Real.log T ^ (2 : ℝ) := by ring
  rw [h3] at h2
  exact h2

/-- The filtered multiplicity sum is at most the unfiltered multiplicity sum. -/
private theorem wuHux_filter_sum_le_total_t13807 (T σ : ℝ) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
        (analyticOrderNatAt riemannZeta ρ : ℝ) :=
  Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)

/-- On a bounded height range the filtered multiplicity sum is at most the total
multiplicity of zeros up to the cutoff height. -/
private theorem wuHux_bounded_height_sum_t13807 (T0 : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T σ : ℝ, T ≤ T0 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ M := by
  refine ⟨∑ ρ ∈ (wuHux_zeros_finite T0).toFinset,
      (analyticOrderNatAt riemannZeta ρ : ℝ),
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
  intro T σ hTT
  have hsub : (wuHux_zeros_finite T).toFinset ⊆ (wuHux_zeros_finite T0).toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ ⊢
    exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_trans hρ.2.2.2 hTT⟩
  exact (wuHux_filter_sum_le_total_t13807 T σ).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)

/-- If a uniform density bound holds from some height `T0 ≥ 2` onward, then it holds
for every height `T ≥ 2`, after enlarging the constant to cover the compact range
`2 ≤ T ≤ T0`. The exponent lower bound `emin` is used only to absorb the compact range. -/
private theorem wuHux_density_of_large_height_t13807 {σlo σhi emin : ℝ}
    (hemin0 : 0 ≤ emin)
    (hemin : ∀ σ : ℝ, σlo ≤ σ → σ ≤ σhi → emin ≤ 12 / 5 * (1 - σ))
    {T0 : ℝ} (hT0 : 2 ≤ T0)
    (hlarge : ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, T0 ≤ T → σlo ≤ σ → σ ≤ σhi →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B) :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → σlo ≤ σ → σ ≤ σhi →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  obtain ⟨K1, B, hK1, hB, hL⟩ := hlarge
  obtain ⟨M, hM, hbd⟩ := wuHux_bounded_height_sum_t13807 T0
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpow2 : 0 < (2 : ℝ) ^ emin := rpow_pos_of_pos h2pos emin
  have hlog2B : 0 < Real.log 2 ^ B := rpow_pos_of_pos hL2 B
  let K0 : ℝ := M / ((2 : ℝ) ^ emin * Real.log 2 ^ B)
  have hK0 : 0 ≤ K0 := div_nonneg hM (mul_nonneg hpow2.le hlog2B.le)
  refine ⟨K0 + K1, B, add_pos_of_nonneg_of_pos hK0 hK1, hB, ?_⟩
  intro T σ hT hlo hhi
  have hTpos : 0 < T := by linarith
  have he : emin ≤ 12 / 5 * (1 - σ) := hemin σ hlo hhi
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hL2T : Real.log 2 ≤ Real.log T := Real.log_le_log h2pos hT
  have hXnn : 0 ≤ T ^ (12 / 5 * (1 - σ)) := rpow_nonneg hTpos.le _
  have hLBnn : 0 ≤ Real.log T ^ B := rpow_nonneg hlogT.le _
  rcases le_total T T0 with hsmall | hbig
  · have hsumM := hbd T σ hsmall
    have hTpow : (2 : ℝ) ^ emin ≤ T ^ emin :=
      split118WHD_rpow_le_rpow_base h2pos hT hemin0
    have hpow : T ^ emin ≤ T ^ (12 / 5 * (1 - σ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T) he
    have hlogB : Real.log 2 ^ B ≤ Real.log T ^ B :=
      split118WHD_rpow_le_rpow_base hL2 hL2T hB
    have hden : 0 < (2 : ℝ) ^ emin * Real.log 2 ^ B := mul_pos hpow2 hlog2B
    have hMle : M ≤ K0 * ((2 : ℝ) ^ emin * Real.log 2 ^ B) := by
      dsimp [K0]
      rw [div_mul_cancel₀ _ hden.ne']
    have hcore : (2 : ℝ) ^ emin * Real.log 2 ^ B ≤
        T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B :=
      mul_le_mul (hTpow.trans hpow) hlogB hlog2B.le hXnn
    have hbound : M ≤ K0 * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
      calc M ≤ K0 * ((2 : ℝ) ^ emin * Real.log 2 ^ B) := hMle
        _ ≤ K0 * (T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B) :=
            mul_le_mul_of_nonneg_left hcore hK0
        _ = K0 * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by ring
    have hK0le : K0 * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B ≤
        (K0 + K1) * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
      have hKle : K0 ≤ K0 + K1 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKle hXnn) hLBnn
    exact hsumM.trans (hbound.trans hK0le)
  · have h1 := hL T σ hbig hlo hhi
    have hK1le : K1 * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B ≤
        (K0 + K1) * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
      have hKle : K1 ≤ K0 + K1 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKle hXnn) hLBnn
    exact h1.trans hK1le

/-- The left endpoint of the middle band: at `σ = 7 / 12` the target exponent equals `1`,
so the total zero count `leaf_wuHux_zero_count` supplies the bound. -/
theorem wuHux_density_mid_left_endpoint_t13807 :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => (7 / 12 : ℝ) ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - 7 / 12)) * Real.log T := by
  obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
  refine ⟨K0, hK0, ?_⟩
  intro T hT
  have hexp : (12 : ℝ) / 5 * (1 - 7 / 12) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  exact (wuHux_filter_sum_le_total_t13807 T (7 / 12)).trans (hcount T hT)

/-- LEAF: the middle threshold band of the density family. For thresholds `7/12 ≤ σ ≤ 3/4` the
exponent `12 / 5 * (1 - σ)` lies strictly between `2 / 5` and `1`, below the exponent of the
total zero count, so this range needs a genuine zero density estimate: a bound
`N(σ, T) ≤ K * T ^ (12 / 5 * (1 - σ)) * log T ^ B` uniform on the band. The classical density
theorem with exponent `3 * (1 - σ) / (2 - σ) ≤ 12 / 5 * (1 - σ)`, valid for `σ ≤ 3 / 4`,
supplies it; kept open here for a worker. -/
theorem leaf_wuHux_density_mid_band :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 12 ≤ σ → σ ≤ 3 / 4 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  refine wuHux_density_of_large_height_t13807 (emin := (3 : ℝ) / 5) (T0 := 3)
    (by norm_num) ?_ (by norm_num) ?_
  · intro σ _ hσ
    linarith
  · -- Attempt 1: dominate by the total zero count. The filtered sum is at most
    -- K0 * T * log T. For σ > 7 / 12 one has 12 / 5 * (1 - σ) < 1, so
    -- T * log T / (T ^ (12 / 5 * (1 - σ)) * log T ^ B) tends to infinity and no
    -- fixed K, B absorbs the comparison.
    obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
    have hdom : ∀ T σ : ℝ, 2 ≤ T →
        ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
            (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ K0 * T * Real.log T :=
      fun T σ hT =>
        (wuHux_filter_sum_le_total_t13807 T σ).trans (hcount T hT)
    have _ := hdom
    have _ := wuHux_density_mid_left_endpoint_t13807
    -- Attempt 2: the left endpoint is closed above. Transferring that bound to
    -- larger σ fails because N(σ, T) is decreasing in σ while the target
    -- right-hand side is strictly smaller for σ > 7 / 12.
    -- Attempt 3: Mathlib, LeanSearch and Loogle supply no Ingham or Huxley
    -- density theorem. The remaining large-height estimate is the cited wall.
    sorry

/-- LEAF: the high threshold band of the density family. For thresholds `3 / 4 ≤ σ ≤ 1` the
target exponent `12 / 5 * (1 - σ)` is at most `3 / 5`, and the estimate is the sharp zero
density theorem on the tall part of the strip, valid with exponent
`3 * (1 - σ) / (3 * σ - 1)` for `3 / 4 ≤ σ ≤ 1` together with the decay of the density as the
threshold approaches `1`: again a genuine input, kept open here for a worker. -/
theorem leaf_wuHux_density_high_band :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 3 / 4 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  refine wuHux_density_of_large_height_t13807 (emin := (0 : ℝ)) (T0 := 3)
    (by norm_num) ?_ (by norm_num) ?_
  · intro σ _ hσ
    have : 0 ≤ 1 - σ := by linarith
    nlinarith
  · -- Attempt 1: the total zero count. On this band the target exponent is at
    -- most 3 / 5, strictly below 1, so T * log T is not absorbed.
    obtain ⟨K0, hK0, hcount⟩ := leaf_wuHux_zero_count
    have hdom : ∀ T σ : ℝ, 2 ≤ T →
        ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
            (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ K0 * T * Real.log T :=
      fun T σ hT =>
        (wuHux_filter_sum_le_total_t13807 T σ).trans (hcount T hT)
    have _ := hdom
    -- Attempt 2: the endpoint σ = 1 is empty by `leaf_wuHux_density_at_one`.
    -- The statement is uniform on `3 / 4 ≤ σ ≤ 1`, so the empty endpoint does
    -- not close the band. A classical zero-free region only empties a thin
    -- strip near Re = 1, not the threshold σ = 3 / 4.
    have _ := leaf_wuHux_density_at_one
    -- Attempt 3: Huxley 1972 display 1.9 is the matching input and is not
    -- proved in Mathlib or in the lab without a remaining sorry.
    sorry

/-- The assembly: the sealed statement of `leaf_wuHux_density`, proved from the four leaves
above with no gap of its own. The three bands are merged at the common logarithm exponent
`B = 2 + B_mid + B_high`: each band's estimate is absorbed by `split118WHD_absorb`, and the
constants add. The threshold `σ = 1` is handled by the empty filtered set. -/
theorem leaf_wuHux_density_split :
    ∃ K B : ℝ, 0 < K ∧ ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  classical
  obtain ⟨K0, hK0, LOW⟩ := leaf_wuHux_density_low_band
  obtain ⟨K1, B1, hK1, hB1, MID⟩ := leaf_wuHux_density_mid_band
  obtain ⟨K2, B2, hK2, hB2, HIGH⟩ := leaf_wuHux_density_high_band
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hKsum : 0 < K0 + K1 + K2 := by linarith
  have hBtot : 0 ≤ 2 + B1 + B2 := by linarith
  have hKpos : 0 < (K0 + K1 + K2) * (Real.log 2 ^ (2 + B1 + B2))⁻¹ :=
    mul_pos hKsum (inv_pos.mpr (rpow_pos_of_pos hL2 (2 + B1 + B2)))
  refine ⟨(K0 + K1 + K2) * (Real.log 2 ^ (2 + B1 + B2))⁻¹, 2 + B1 + B2, hKpos, ?_⟩
  intro T σ hT h12 hσ
  have hTpos : 0 < T := by linarith
  have hLpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hL2L : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hXnn : 0 ≤ T ^ (12 / 5 * (1 - σ)) := rpow_nonneg (le_of_lt hTpos) _
  by_cases hlow : σ ≤ 7 / 12
  · exact le_trans (LOW T σ hT h12 hlow)
      (split118WHD_absorb K0 (K0 + K1 + K2) (T ^ (12 / 5 * (1 - σ))) (Real.log T) 2
        (2 + B1 + B2) (le_of_lt hK0) (by linarith) hXnn hL2L (by norm_num)
        (by linarith))
  · by_cases hmid : σ ≤ 3 / 4
    · exact le_trans (MID T σ hT (lt_of_not_ge hlow).le hmid)
        (split118WHD_absorb K1 (K0 + K1 + K2) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B1
          (2 + B1 + B2) (le_of_lt hK1) (by linarith) hXnn hL2L hB1 (by linarith))
    · by_cases hσ1 : σ = 1
      · rw [hσ1, leaf_wuHux_density_at_one T hT]
        have he0 : ((12 : ℝ) / 5) * ((1 : ℝ) - 1) = 0 := by norm_num
        rw [he0, Real.rpow_zero, mul_one]
        exact mul_nonneg hKpos.le (rpow_nonneg hLpos.le (2 + B1 + B2))
      · exact le_trans (HIGH T σ hT (lt_of_not_ge hmid).le hσ)
          (split118WHD_absorb K2 (K0 + K1 + K2) (T ^ (12 / 5 * (1 - σ))) (Real.log T) B2
            (2 + B1 + B2) (le_of_lt hK2) (by linarith) hXnn hL2L hB2 (by linarith))

end SplitLeafWuHuxDensity

end LeanLab.Cai2002
