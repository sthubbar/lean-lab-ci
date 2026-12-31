import LeanLab.KumchevLiu2007.DecompF13516

/-!
Split decomposition for `leaf_factor_support_card_bound_t13516` in
`DecompF13516.lean`.
The cardinality bound is reduced to a pure counting fact about
`factorSupport`, an eventual positivity estimate, an algebraic identity
for the quotient, and an eventual lower bound of one for that quotient.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1: pure cardinality bound for factorSupport.
When `z > 0` and `1 ≤ M / z`, the primes in `factorSupport M z` lie
between `2` and `M / z`, so there are at most `M / z` of them. -/
theorem leaf_factor_support_card_le_div_t13516 (M z : ℝ)
    (hz : 0 < z) (hM : 1 ≤ M / z) :
    ((factorSupport M z).card : ℝ) ≤ M / z := by
  have hdiv : 0 ≤ M / z := by linarith
  have hMpos : 0 ≤ M := by
    have h : 0 < M / z := by linarith
    have h' : 0 < M := by
      apply mul_pos (by linarith) hz
    linarith
  have hsub : factorSupport M z ⊆ Finset.Icc 1 ⌊M / z⌋₊ := by
    intro p hp
    simp only [factorSupport, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_hr, hpr, _hzle, hple⟩ := hp
    rw [Finset.mem_Icc]
    exact ⟨hpr.one_le, (Nat.le_floor_iff hdiv).2 hple⟩
  calc ((factorSupport M z).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊M / z⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (⌊M / z⌋₊ : ℝ) := by
        simp
    _ ≤ M / z := Nat.floor_le hdiv

/-- LEAF. Step 2: eventual positivity of the window and the cutoff.
For positive `B` and `ε`, eventually `windowY X ε`, `Real.log X ^ B`,
and `Task506b.z0 X B ε` are all strictly positive. -/
theorem leaf_factor_support_eventually_pos_t13516 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 0 < windowY X ε ∧ 0 < Real.log X ^ B ∧
      0 < Task506b.z0 X B ε := by
  have h1 : ∀ᶠ X : ℝ in atTop, 1 < X := eventually_gt_atTop (1 : ℝ)
  filter_upwards [h1] with X hX
  constructor
  · -- 0 < windowY X ε
    exact Real.rpow_pos_of_pos (by linarith) _
  constructor
  · -- 0 < Real.log X ^ B
    have hL : 0 < Real.log X := Real.log_pos hX
    exact Real.rpow_pos_of_pos hL hB
  · -- 0 < Task506b.z0 X B ε
    dsimp [Task506b.z0, Task506b.Y]
    have hY : 0 < (X : ℝ) ^ (7 / 12 + ε / 2) := Real.rpow_pos_of_pos (by linarith) _
    have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (Real.log_pos hX) hB
    exact mul_pos (Real.rpow_pos_of_pos hY _) (zpow_pos hP (-2))

/-- LEAF. Step 3: algebraic identity for the quotient.
When the window and the exponent factor are positive, the quotient
`Real.sqrt (windowY X ε) / Task506b.z0 X B ε` equals
`windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2`. -/
theorem leaf_factor_support_ratio_eq_t13516 (B ε X : ℝ)
    (hY : 0 < windowY X ε) (hP : 0 < Real.log X ^ B) :
    Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
  have hz0 : Task506b.z0 X B ε = windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
    dsimp [Task506b.z0, Task506b.Y]
    have hYeq : (X : ℝ) ^ (7 / 12 + ε / 2 : ℝ) = windowY X ε := by
      dsimp [windowY]
      <;> rfl
    rw [hYeq]
    <;> norm_num

  rw [hz0]
  have h1 : Real.sqrt (windowY X ε) = (windowY X ε : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    <;> norm_num
  rw [h1]
  rw [zpow_neg, zpow_ofNat]
  have h2 : 0 < windowY X ε := hY
  have h3 : 0 < Real.log X ^ B := hP
  calc
    (windowY X ε : ℝ) ^ (1 / 2 : ℝ) / ((windowY X ε : ℝ) ^ (1 / 4 : ℝ) * ((Real.log X ^ B) ^ 2)⁻¹)
        = (windowY X ε : ℝ) ^ (1 / 2 : ℝ) * (Real.log X ^ B) ^ 2 / (windowY X ε : ℝ) ^ (1 / 4 : ℝ) := by
      field_simp [h2.ne', h3.ne']
      <;> ring_nf
      <;> field_simp [h2.ne', h3.ne']
      <;> ring_nf
    _ = (windowY X ε : ℝ) ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
      have h4 : (windowY X ε : ℝ) ^ (1 / 2 : ℝ) / (windowY X ε : ℝ) ^ (1 / 4 : ℝ) = (windowY X ε : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_sub h2.le]
        <;> norm_num
        <;> field_simp [h2.ne']
        <;> ring_nf
      calc
        (windowY X ε : ℝ) ^ (1 / 2 : ℝ) * (Real.log X ^ B) ^ 2 / (windowY X ε : ℝ) ^ (1 / 4 : ℝ)
            = ((windowY X ε : ℝ) ^ (1 / 2 : ℝ) / (windowY X ε : ℝ) ^ (1 / 4 : ℝ)) * (Real.log X ^ B) ^ 2 := by ring
          _ = (windowY X ε : ℝ) ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by rw [h4]

/-- LEAF. Step 4: eventual lower bound of one for the quotient.
For positive `B` and `ε`, eventually
`windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2` is at least one. -/
theorem leaf_factor_support_ratio_ge_one_t13516 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
  have h1 : ∀ᶠ X : ℝ in atTop, Real.exp 1 ≤ X := eventually_ge_atTop (Real.exp 1)
  filter_upwards [h1] with X hX
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  
  -- windowY X ε = X^(7/12 + ε/2) ≥ X ≥ exp(1) > 1 since 7/12 + ε/2 > 0
  have hYge1 : 1 ≤ windowY X ε := by
    apply Real.one_le_rpow
    · linarith
    · norm_num
  
  -- Real.log X ≥ 1 since X ≥ exp(1)
  have hLge1 : 1 ≤ Real.log X := by
    have h : Real.log X ≥ Real.log (Real.exp 1) := Real.log_le_log (by linarith) hX
    rw [Real.log_exp] at h
    linarith
  
  have hPge1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hLge1 hB.le
  
  have hYfour : 1 ≤ windowY X ε ^ (1 / 4 : ℝ) := by
    apply Real.one_le_rpow
    · linarith
    · norm_num
  
  have hPsq : 1 ≤ (Real.log X ^ B) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hPge1 2
  
  exact mul_le_mul_of_one_le_of_one_le hYfour hPsq

/-- Assembly theorem for `leaf_factor_support_card_bound_t13516`.
The cardinality bound follows by inserting the eventual positivity,
the quotient identity, and the eventual lower bound into the pure
counting bound. -/
theorem leaf_factor_support_card_bound_t13516_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let z0 := Task506b.z0 X B ε
      let S := factorSupport (Real.sqrt Y) z0
      (S.card : ℝ) ≤ Real.sqrt Y / z0 := by
  filter_upwards [leaf_factor_support_eventually_pos_t13516 B ε hB hε,
    leaf_factor_support_ratio_ge_one_t13516 B ε hB hε] with X hpos hge
  dsimp only
  refine leaf_factor_support_card_le_div_t13516
    (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε) hpos.2.2 ?_
  rw [leaf_factor_support_ratio_eq_t13516 B ε X hpos.1 hpos.2.1]
  exact hge

end

end LeanLab.KumchevLiu2007.BlockSplit628
