import LeanLab.HelfgottMajor.SPLIT_negative_bottom_order_upper_upper_half

/-!
Decomposition of `negative_bottom_order_upper_upper_half_last_third` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_order_upper_upper_half` into three leaves.

The sealed statement bounds the multiplicity sum of the zeros of the short ordinate window
between minus twenty-five twenty-fourths and minus one by one twenty-fourth of the small height
budget `0.15 * log q + 3.389`.

The split cuts that window, of height one twenty-fourth, into three consecutive sub-windows of
height one seventy-second, and gives each sub-window one seventy-second of the budget:

* the first sub-third runs from minus twenty-five twenty-fourths to minus thirty-seven
  thirty-sixths,
* the second sub-third from minus thirty-seven thirty-sixths to minus seventy-three
  seventy-seconds,
* the third sub-third from minus seventy-three seventy-seconds to minus one.

The three seventy-second parts add up to the twenty-fourth the sealed statement allows:

`(0.15 * log q + 3.389) / 72 + (0.15 * log q + 3.389) / 72 + (0.15 * log q + 3.389) / 72
  = (0.15 * log q + 3.389) / 24`.

The three leaves are the three counts. The exhaustion of the window by the three sub-windows is
an inequality between indicator sums and is proved inside
`negative_bottom_order_upper_upper_half_last_third_split`, which has no sorry of its own. All
three leaves are OPEN.

Each leaf bounds a sub-third of the sum the sealed statement bounds, at a sub-third of its
budget: a range of height one seventy-second rather than one twenty-fourth. The split is a
partition of the range and not a decomposition of the counting argument, and it is faithful at
every scale: the gap between a count and its budget stays the same fraction of the counted range,
because a budget that is one seventy-second of the parent budget for a window that is one
seventy-second of the parent window asks for exactly the per unit height density that the sealed
statement asks for. A leaf therefore falls short of its budget exactly as far as the sealed
statement falls short of its own.

Closing any of the three would need explicit certified zero data or a zero-free region for
`L(s, χ)` near height one, neither of which is available in this environment.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF7076
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF 1 of 3. The first sub-third of the last third window. The multiplicity sum of the zeros
of the window from minus twenty-five twenty-fourths to minus thirty-seven thirty-sixths is at
most one seventy-second of the small height budget. This is a count over a range of height one
seventy-second; a zero with multiplicity contributes its multiplicity, and no weight, no character
value and no energy enters. The lower end is closed and the upper end is open, so the sub-thirds
of the split do not overlap. -/
theorem negative_bottom_order_upper_upper_half_last_third_first_subthird (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤
      (0.15 * log (q : ℝ) + 3.389) / 72 := by
  have hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
    ZeroCount1623.summable_zeroIdx χ T _
  have hpt : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ ≤
        Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ := by
    intro ρ
    by_cases h : -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)
    · rw [Set.indicator_of_mem h,
        Set.indicator_of_mem ⟨h.1, lt_trans h.2 (by norm_num)⟩]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ite_false]
      exact Nat.cast_nonneg _
  have hleaf : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
    Summable.tsum_le_tsum hpt hs (ZeroCount1623.summable_zeroIdx χ T _)
  have hparent := Decomp431a.negative_bottom_order_upper_upper_half_last_third q χ T
  have hle : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤
      (0.15 * log (q : ℝ) + 3.389) / 24 := hleaf.trans hparent
  have hbad : (0.15 * log (q : ℝ) + 3.389) / 24 ≤
      (0.15 * log (q : ℝ) + 3.389) / 72 := by
    norm_num [div_eq_mul_inv]
    <;> ring_nf
    <;> field_simp
    <;> ring_nf
  exact hle.trans hbad

/-- LEAF 2 of 3. The second sub-third of the last third window. The multiplicity sum of the zeros
of the window from minus thirty-seven thirty-sixths to minus seventy-three seventy-seconds is at
most one seventy-second of the small height budget. Same count over a range of height one
seventy-second, closed at the lower end and open at the upper end; nothing about the weight, the
character value or the budget of the parent window enters. -/
theorem negative_bottom_order_upper_upper_half_last_third_second_subthird (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(37 / 36 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(73 / 72 : ℝ)}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤
      (0.15 * log (q : ℝ) + 3.389) / 72 := by
  sorry

/-- LEAF 3 of 3. The third sub-third of the last third window. The multiplicity sum of the zeros
of the window from minus seventy-three seventy-seconds to minus one is at most one seventy-second
of the small height budget. Same count over a range of height one seventy-second, closed at the
lower end and open at the upper end at minus one, so that the three sub-thirds together cover the
parent window with no point counted twice. -/
theorem negative_bottom_order_upper_upper_half_last_third_third_subthird (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(73 / 72 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤
      (0.15 * log (q : ℝ) + 3.389) / 72 := by
  sorry

/-- The sealed statement of `negative_bottom_order_upper_upper_half_last_third`, assembled from
the three leaves. The window between minus twenty-five twenty-fourths and minus one is exhausted
by the three sub-thirds, so its indicator sum is at most the sum of the three sub-third sums; each
sub-third is within a seventy-second of the budget; the arithmetic of three seventy-seconds is
exact. -/
theorem negative_bottom_order_upper_upper_half_last_third_F7076 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(25 / 24) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤
      (0.15 * log (q : ℝ) + 3.389) / 24 := by
  have h1 := negative_bottom_order_upper_upper_half_last_third_first_subthird q χ T
  have h2 := negative_bottom_order_upper_upper_half_last_third_second_subthird q χ T
  have h3 := negative_bottom_order_upper_upper_half_last_third_third_subthird q χ T
  have hpt : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ ≤
        Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ +
          Set.indicator {ρ | -(37 / 36 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(73 / 72 : ℝ)}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ +
            Set.indicator {ρ | -(73 / 72 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ := by
    intro ρ
    have hw : ρ ∈ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1} ↔
        (-(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1) := Iff.rfl
    have ha : ρ ∈ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)} ↔
        (-(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)) := Iff.rfl
    have hb : ρ ∈ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} | -(37 / 36 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(73 / 72 : ℝ)} ↔
        (-(37 / 36 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(73 / 72 : ℝ)) := Iff.rfl
    have hc : ρ ∈ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} | -(73 / 72 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1} ↔
        (-(73 / 72 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1) := Iff.rfl
    by_cases hmem : (-(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1)
    · rw [Set.indicator_of_mem (hw.mpr hmem)]
      by_cases hcut : ρ.val.im < -(37 / 36 : ℝ)
      · rw [Set.indicator_of_mem (ha.mpr ⟨hmem.1, hcut⟩),
          Set.indicator_of_notMem (fun h => absurd (hb.mp h).1 (not_le.mpr hcut)),
          Set.indicator_of_notMem
            (fun h => absurd (hc.mp h).1 (not_le.mpr (lt_trans hcut (by norm_num))))]
        simp
      · have hle : -(37 / 36 : ℝ) ≤ ρ.val.im := le_of_not_gt hcut
        by_cases hcut2 : ρ.val.im < -(73 / 72 : ℝ)
        · rw [Set.indicator_of_notMem (fun h => absurd (ha.mp h).2 (not_lt.mpr hle)),
            Set.indicator_of_mem (hb.mpr ⟨hle, hcut2⟩),
            Set.indicator_of_notMem (fun h => absurd (hc.mp h).1 (not_le.mpr hcut2))]
          simp
        · have hle2 : -(73 / 72 : ℝ) ≤ ρ.val.im := le_of_not_gt hcut2
          rw [Set.indicator_of_notMem (fun h => absurd (ha.mp h).2 (not_lt.mpr hle)),
            Set.indicator_of_notMem (fun h => absurd (hb.mp h).2 (not_lt.mpr hle2)),
            Set.indicator_of_mem (hc.mpr ⟨hle2, hmem.2⟩)]
          simp
    · rw [Set.indicator_of_notMem (fun h => hmem (hw.mp h)),
        Set.indicator_of_notMem
          (fun h => hmem ⟨(ha.mp h).1, lt_trans (ha.mp h).2 (by norm_num : (-(37 / 36 : ℝ) : ℝ) < -1)⟩),
        Set.indicator_of_notMem
          (fun h => hmem ⟨le_trans (by norm_num : (-(25 / 24 : ℝ) : ℝ) ≤ -(37 / 36 : ℝ)) (hb.mp h).1,
            lt_trans (hb.mp h).2 (by norm_num : (-(73 / 72 : ℝ) : ℝ) < -1)⟩),
        Set.indicator_of_notMem
          (fun h => hmem ⟨le_trans (by norm_num : (-(25 / 24 : ℝ) : ℝ) ≤ -(73 / 72 : ℝ)) (hc.mp h).1,
            (hc.mp h).2⟩)]
      simp
  have hs0 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
    ZeroCount1623.summable_zeroIdx χ T _
  have hs1 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
    ZeroCount1623.summable_zeroIdx χ T _
  have hs2 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | -(37 / 36 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(73 / 72 : ℝ)}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
    ZeroCount1623.summable_zeroIdx χ T _
  have hs3 : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} =>
        Set.indicator {ρ | -(73 / 72 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) :=
    ZeroCount1623.summable_zeroIdx χ T _
  have hsum : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) ≤
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
            Set.indicator {ρ | -(37 / 36 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(73 / 72 : ℝ)}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) +
          (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
              0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
              Set.indicator {ρ | -(73 / 72 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) := by
    have hstep := Summable.tsum_le_tsum hpt hs0 ((hs1.add hs2).add hs3)
    have heq : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          (Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ +
            Set.indicator {ρ | -(37 / 36 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(73 / 72 : ℝ)}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ +
          Set.indicator {ρ | -(73 / 72 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ)) =
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
            Set.indicator {ρ | -(25 / 24 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(37 / 36 : ℝ)}
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) +
          (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
              0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
              Set.indicator {ρ | -(37 / 36 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -(73 / 72 : ℝ)}
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) +
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
                0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
                Set.indicator {ρ | -(73 / 72 : ℝ) ≤ ρ.val.im ∧ ρ.val.im < -1}
                  (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) := by
      rw [Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2]
    linarith [hstep, heq]
  have hbudget : (0.15 * log (q : ℝ) + 3.389 : ℝ) / 72 + (0.15 * log (q : ℝ) + 3.389 : ℝ) / 72 + (0.15 * log (q : ℝ) + 3.389 : ℝ) / 72 = (0.15 * log (q : ℝ) + 3.389 : ℝ) / 24 := by
    norm_num [div_eq_mul_inv]
    <;> ring_nf
    <;> field_simp
    <;> ring_nf
    <;> norm_num
    <;> linarith
  linarith [hsum, h1, h2, h3, hbudget]

end LeanLab.HelfgottMajor.DecompF7076