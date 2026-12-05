import LeanLab.HelfgottMajor.SPLIT_negative_bottom_order_upper_upper_half

/-!
# Split of the last third of the negative upper window

The source argument behind the original estimate is the local zero count and endpoint error
calculation on book Part IV page 431. The proportional subdivision in the sealed files is not
that argument. External interval checks recorded in the folder ledger give zeros that refute
the universal last-third estimate. This file therefore makes only the elementary next split.
It partitions the last third at minus forty-nine forty-eighths and isolates the two resulting
count estimates together with their exact budget identity. No analytic zero estimate is
claimed proved here.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF Lower-half step. The multiplicity sum over zeros whose ordinates lie from minus
twenty-five twenty-fourths to minus forty-nine forty-eighths is at most one forty-eighth of
the small height budget. This is the lower half of the partition used by the assembly. -/
theorem negative_bottom_order_last_third_lower_half_F6126 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -(49 / 48)}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤
      (0.15 * log (q : ℝ) + 3.389) / 48 := by
  sorry

/-- LEAF Upper-half step. The multiplicity sum over zeros whose ordinates lie from minus
forty-nine forty-eighths to minus one is at most one forty-eighth of the small height budget.
This is the upper half of the partition used by the assembly. -/
theorem negative_bottom_order_last_third_upper_half_F6126 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(49 / 48) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤
      (0.15 * log (q : ℝ) + 3.389) / 48 := by
  sorry

/-- LEAF Budget step. Two forty-eighth shares of the small height budget add exactly to the
twenty-fourth share required by the assembly. -/
theorem negative_bottom_order_last_third_budget_F6126 (q : ℕ) :
    (0.15 * log (q : ℝ) + 3.389) / 48 +
        (0.15 * log (q : ℝ) + 3.389) / 48 =
      (0.15 * log (q : ℝ) + 3.389) / 24 := by
  ring

#eval decide ((24 / 48 + 24 / 48 : ℚ) = 24 / 24)

/-- The last-third estimate assembled from its two half-window estimates. The two indicators
exhaust the original window without overlap, and the two budget shares add exactly. -/
theorem negative_bottom_order_upper_upper_half_last_third_F6126 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}, Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -1} (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤ (0.15 * log (q : ℝ) + 3.389) / 24 := by
  have hlow := negative_bottom_order_last_third_lower_half_F6126 q χ T
  have hhigh := negative_bottom_order_last_third_upper_half_F6126 q χ T
  have hpt : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ ≤
        Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -(49 / 48)}
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ +
          Set.indicator {ρ | -(49 / 48) ≤ ρ.val.im ∧ ρ.val.im < -1}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ := by
    intro ρ
    have hw : ρ ∈ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -1} ↔
        (-(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -1) := Iff.rfl
    have ha : ρ ∈ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} |
        -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -(49 / 48)} ↔
        (-(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -(49 / 48)) := Iff.rfl
    have hb : ρ ∈ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} | -(49 / 48) ≤ ρ.val.im ∧ ρ.val.im < -1} ↔
        (-(49 / 48) ≤ ρ.val.im ∧ ρ.val.im < -1) := Iff.rfl
    by_cases hmem : -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -1
    · rw [Set.indicator_of_mem (hw.mpr hmem)]
      by_cases hcut : ρ.val.im < -(49 / 48)
      · rw [Set.indicator_of_mem (ha.mpr ⟨hmem.1, hcut⟩),
          Set.indicator_of_notMem (fun h => absurd (hb.mp h).1 (not_le.mpr hcut))]
        simp
      · have hle : -(49 / 48) ≤ ρ.val.im := le_of_not_gt hcut
        rw [Set.indicator_of_notMem (fun h => absurd (ha.mp h).2 (not_lt.mpr hle)),
          Set.indicator_of_mem (hb.mpr ⟨hle, hmem.2⟩)]
        simp
    · rw [Set.indicator_of_notMem (fun h => hmem (hw.mp h)),
        Set.indicator_of_notMem
          (fun h => hmem ⟨(ha.mp h).1, lt_trans (ha.mp h).2 (by norm_num)⟩),
        Set.indicator_of_notMem
          (fun h => hmem ⟨le_trans (by norm_num : -(25 / 24 : ℝ) ≤ -(49 / 48)) (hb.mp h).1,
            (hb.mp h).2⟩)]
      simp
  have hs0 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
    ZeroCount1623.summable_zeroIdx χ T _
  have hs1 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -(49 / 48)}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
    ZeroCount1623.summable_zeroIdx χ T _
  have hs2 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | -(49 / 48) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
    ZeroCount1623.summable_zeroIdx χ T _
  calc
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ)
        ≤ ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          (Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -(49 / 48)}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ +
            Set.indicator {ρ | -(49 / 48) ≤ ρ.val.im ∧ ρ.val.im < -1}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
      Summable.tsum_le_tsum hpt hs0 (hs1.add hs2)
    _ = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -(49 / 48)}
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
            Set.indicator {ρ | -(49 / 48) ≤ ρ.val.im ∧ ρ.val.im < -1}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
      Summable.tsum_add hs1 hs2
    _ ≤ (0.15 * log (q : ℝ) + 3.389) / 48 +
        (0.15 * log (q : ℝ) + 3.389) / 48 := add_le_add hlow hhigh
    _ = (0.15 * log (q : ℝ) + 3.389) / 24 :=
      negative_bottom_order_last_third_budget_F6126 q

example : type_of% @negative_bottom_order_upper_upper_half_last_third_F6126 =
    type_of% @negative_bottom_order_upper_upper_half_last_third := rfl

end LeanLab.HelfgottMajor.Decomp431a
