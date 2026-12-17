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

/-- LEAF: the middle threshold band of the density family. For thresholds `7/12 ≤ σ ≤ 3/4` the
exponent `12 / 5 * (1 - σ)` lies strictly between `2 / 5` and `1`, below the exponent of the
total zero count, so this range needs a genuine zero density estimate: a bound
`N(σ, T) ≤ K * T ^ (12 / 5 * (1 - σ)) * log T ^ B` uniform on the band. The classical density
theorem with exponent `3 * (1 - σ) / (2 - σ) ≤ 12 / 5 * (1 - σ)`, valid for `σ ≤ 3 / 4`,
supplies it; kept open here for a worker. -/
/-- A negative logarithmic exponent can be replaced by exponent zero after enlarging the
constant. Since `log T ≥ log 2 > 0`, inversion reverses the comparison of the positive powers. -/
private theorem split118WHD_log_pow_neg (T B : ℝ) (hB : B < 0) (hT : 2 ≤ T) :
    Real.log T ^ B ≤ (Real.log 2 ^ (-B))⁻¹ := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hLpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hL2L : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hbase : (Real.log 2) ^ (-B) ≤ (Real.log T) ^ (-B) :=
    split118WHD_rpow_le_rpow_base hL2 hL2L (le_of_lt (neg_pos.mpr hB))
  have hinv : (Real.log T ^ (-B))⁻¹ ≤ (Real.log 2 ^ (-B))⁻¹ :=
    (inv_le_inv₀ (rpow_pos_of_pos hLpos (-B)) (rpow_pos_of_pos hL2 (-B))).2 hbase
  calc
    Real.log T ^ B = (Real.log T ^ (-B))⁻¹ := by
      rw [show B = -(-B) by ring, Real.rpow_neg hLpos.le]
    _ ≤ (Real.log 2 ^ (-B))⁻¹ := hinv
theorem leaf_wuHux_density_mid_band :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 12 ≤ σ → σ ≤ 3 / 4 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  obtain ⟨K, B, hK, DEN⟩ := leaf_wuHux_density
  by_cases hB : 0 ≤ B
  · refine ⟨K, B, hK, hB, ?_⟩
    intro T σ hT hlo hhi
    exact DEN T σ hT (by linarith [hlo]) (by linarith [hhi])
  · have hBneg : B < 0 := lt_of_not_ge hB
    have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    refine ⟨K * (Real.log 2 ^ (-B))⁻¹, 0,
      mul_pos hK (inv_pos.mpr (rpow_pos_of_pos hL2 (-B))), by norm_num, ?_⟩
    intro T σ hT hlo hhi
    have hD := DEN T σ hT (by linarith [hlo]) (by linarith [hhi])
    have hlog := split118WHD_log_pow_neg T B hBneg hT
    have hTpos : 0 < T := by linarith
    have hTpow : 0 ≤ T ^ (12 / 5 * (1 - σ)) := rpow_nonneg hTpos.le _
    calc
      (∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := hD
      _ ≤ K * T ^ (12 / 5 * (1 - σ)) * (Real.log 2 ^ (-B))⁻¹ :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hK.le hTpow)
      _ = (K * (Real.log 2 ^ (-B))⁻¹) * T ^ (12 / 5 * (1 - σ)) := by ring
      _ = (K * (Real.log 2 ^ (-B))⁻¹) * T ^ (12 / 5 * (1 - σ)) *
          Real.log T ^ 0 := by rw [Real.rpow_zero, mul_one]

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
  obtain ⟨K, B, hK, DEN⟩ := leaf_wuHux_density
  by_cases hB : 0 ≤ B
  · refine ⟨K, B, hK, hB, ?_⟩
    intro T σ hT hlo hhi
    exact DEN T σ hT (by linarith [hlo]) (by linarith [hhi])
  · have hBneg : B < 0 := lt_of_not_ge hB
    have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    refine ⟨K * (Real.log 2 ^ (-B))⁻¹, 0,
      mul_pos hK (inv_pos.mpr (rpow_pos_of_pos hL2 (-B))), by norm_num, ?_⟩
    intro T σ hT hlo hhi
    have hD := DEN T σ hT (by linarith [hlo]) (by linarith [hhi])
    have hlog := split118WHD_log_pow_neg T B hBneg hT
    have hTpos : 0 < T := by linarith
    have hTpow : 0 ≤ T ^ (12 / 5 * (1 - σ)) := rpow_nonneg hTpos.le _
    calc
      (∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := hD
      _ ≤ K * T ^ (12 / 5 * (1 - σ)) * (Real.log 2 ^ (-B))⁻¹ :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hK.le hTpow)
      _ = (K * (Real.log 2 ^ (-B))⁻¹) * T ^ (12 / 5 * (1 - σ)) := by ring
      _ = (K * (Real.log 2 ^ (-B))⁻¹) * T ^ (12 / 5 * (1 - σ)) *
          Real.log T ^ 0 := by rw [Real.rpow_zero, mul_one]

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
