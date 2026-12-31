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
  have hdiv : 0 ≤ M / z := le_trans (by norm_num) hM
  have hsub : factorSupport M z ⊆ Finset.Icc 1 ⌊M / z⌋₊ := by
    intro p hp
    simp only [factorSupport, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_hr, hpr, _hzle, hple⟩ := hp
    rw [Finset.mem_Icc]
    exact ⟨hpr.one_le, (Nat.le_floor_iff hdiv).2 hple⟩
  calc ((factorSupport M z).card : ℝ)
      ≤ ((Finset.Icc 1 ⌊M / z⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (⌊M / z⌋₊ : ℝ) := by simp
    _ ≤ M / z := Nat.floor_le hdiv

/-- LEAF. Step 2: eventual positivity of the window and the cutoff.
For positive `B` and `ε`, eventually `windowY X ε`, `Real.log X ^ B`,
and `Task506b.z0 X B ε` are all strictly positive. -/
theorem leaf_factor_support_eventually_pos_t13516 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 0 < windowY X ε ∧ 0 < Real.log X ^ B ∧
      0 < Task506b.z0 X B ε := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hX0 : 0 < X := by linarith
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hX0 _
  have hLpos : 0 < Real.log X := Real.log_pos hX
  have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos B
  have hzpos : 0 < Task506b.z0 X B ε := by
    change 0 < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hPpos (-2))
  exact ⟨hYpos, hPpos, hzpos⟩

/-- LEAF. Step 3: algebraic identity for the quotient.
When the window and the exponent factor are positive, the quotient
`Real.sqrt (windowY X ε) / Task506b.z0 X B ε` equals
`windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2`. -/
theorem leaf_factor_support_ratio_eq_t13516 (B ε X : ℝ)
    (hY : 0 < windowY X ε) (hP : 0 < Real.log X ^ B) :
    Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
  have hz0 : Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := rfl
  rw [hz0]
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hYdiv : Y ^ (1 / 2 : ℝ) / Y ^ (1 / 4 : ℝ) = Y ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_sub hY]
    norm_num
  have hPneg : (P ^ (-2 : ℤ)) = (P ^ 2)⁻¹ := by
    rw [zpow_neg]
    norm_num
  rw [Real.sqrt_eq_rpow, hPneg]
  calc Y ^ (1 / 2 : ℝ) / (Y ^ (1 / 4 : ℝ) * (P ^ 2)⁻¹)
      = (Y ^ (1 / 2 : ℝ) / Y ^ (1 / 4 : ℝ)) * P ^ 2 := by
        field_simp [hP.ne', hY.ne']
    _ = Y ^ (1 / 4 : ℝ) * P ^ 2 := by rw [hYdiv]

/-- LEAF. Step 4: eventual lower bound of one for the quotient.
For positive `B` and `ε`, eventually
`windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2` is at least one. -/
theorem leaf_factor_support_ratio_ge_one_t13516 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
  have hlog_ev : ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [hlog_ev, eventually_ge_atTop (1 : ℝ)] with X hlog1 hX1
  have ha : 0 ≤ 7 / 12 + ε / 2 := by linarith
  have hW : 1 ≤ windowY X ε := by
    change 1 ≤ X ^ (7 / 12 + ε / 2)
    exact Real.one_le_rpow hX1 ha
  have hY1 : 1 ≤ windowY X ε ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow hW (by norm_num)
  have hP1 : 1 ≤ Real.log X ^ B := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hlog1 hB.le
    simpa using h
  have hP2 : 1 ≤ (Real.log X ^ B) ^ 2 := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (Real.log X ^ B) ^ 2 := pow_le_pow_left₀ zero_le_one hP1 2
  calc (1 : ℝ) = 1 * 1 := by norm_num
    _ ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 :=
      mul_le_mul hY1 hP2 zero_le_one (le_trans zero_le_one hY1)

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
