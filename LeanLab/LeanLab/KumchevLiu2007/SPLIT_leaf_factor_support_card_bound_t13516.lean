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
  have hdiv : 0 ≤ M / z := zero_le_one.trans hM
  have hsub : factorSupport M z ⊆ Finset.Icc 1 ⌊M / z⌋₊ := by
    intro p hp
    simp only [factorSupport, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hprime, _, hle⟩ := hp
    exact Finset.mem_Icc.mpr ⟨hprime.one_le, (Nat.le_floor_iff hdiv).2 hle⟩
  calc
    ((factorSupport M z).card : ℝ) ≤ ((Finset.Icc 1 ⌊M / z⌋₊).card : ℝ) := by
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
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (Real.log_pos hX) _
  refine ⟨hY, hP, ?_⟩
  change 0 < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
  exact mul_pos (Real.rpow_pos_of_pos hY _) (zpow_pos hP _)

/-- LEAF. Step 3: algebraic identity for the quotient.
When the window and the exponent factor are positive, the quotient
`Real.sqrt (windowY X ε) / Task506b.z0 X B ε` equals
`windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2`. -/
theorem leaf_factor_support_ratio_eq_t13516 (B ε X : ℝ)
    (hY : 0 < windowY X ε) (hP : 0 < Real.log X ^ B) :
    Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
  let Y := windowY X ε
  let P := Real.log X ^ B
  change Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) = Y ^ (1 / 4 : ℝ) * P ^ 2
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_div_eq_mul_div,
    ← div_mul_eq_mul_div₀, Real.sqrt_eq_rpow, ← Real.rpow_sub (show 0 < Y from hY),
    show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num]

/-- LEAF. Step 4: eventual lower bound of one for the quotient.
For positive `B` and `ε`, eventually
`windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2` is at least one. -/
theorem leaf_factor_support_ratio_ge_one_t13516 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with X hX hL
  have hY : 1 ≤ windowY X ε :=
    Real.one_le_rpow hX (show 0 ≤ 7 / 12 + ε / 2 by linarith)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hY (by norm_num))
    (one_le_pow₀ (Real.one_le_rpow hL hB.le))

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
