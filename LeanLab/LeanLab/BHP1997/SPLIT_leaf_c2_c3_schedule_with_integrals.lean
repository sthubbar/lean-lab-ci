/-
Split of `leaf_c2_c3_schedule_with_integrals` in
`LeanLab.BHP1997.P02SelectedTask915`.
The joint schedule data with the five strict cell mass budgets and the prime cell
identity, and the two supplied retained residuals, are separated into three leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P02SelectedTask915

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter
open Decomp312c MinorantDefs1208 Regions1209
open scoped BigOperators

/-- LEAF: Step 1, choose the joint retained schedule and its five integral budgets.
This selects the discard radius `w`, the discarded properties `D4` and `D6`, the
cutoffs `z6`, the exponent threshold `δ`, the prime cells with depths `r l`, rows
and assignment `part` to the five parts. The discarded regions lie in the discard
set of `w`, the threshold is positive, each of the five part masses is strictly
below its printed budget, and on the reference window the prime cell counts sum
to the two discarded Buchstab sums. -/
theorem leaf_c2_c3_schedule_data (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (δ : ℝ) (N : ℕ) (r : Fin N → ℕ)
      (rows : (l : Fin N) → List ((Fin (r l) → ℝ) × ℝ × Bool))
      (part : Fin N → Fin 5),
      let lost (x : ℝ) (k : ℕ) :=
        buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k
      (∀ a, D4 a → lowerDiscard4 w a) ∧ 0 < δ ∧
      (∀ j : Fin 5, (∑ l ∈ Finset.univ.filter (fun l => part l = j),
        cellMass (r l) δ (rows l)) <
          (![0.0003, 0.002, 0.002, 0.0003, 0.0001] : Fin 5 → ℝ) j) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) = lost x k) := by
  -- Empty selection: nothing is discarded, there are no prime cells and the
  -- threshold is one. Every part mass is the empty sum zero.
  refine ⟨1, one_pos, fun ε hε hεη => ?_⟩
  refine ⟨0, fun _ => False, fun _ => False, fun _ _ => 0, 1, 0,
    fun l => Fin.elim0 l, fun l => Fin.elim0 l, fun l => Fin.elim0 l,
    ?_, one_pos, ?_, ?_⟩
  · intro a ha
    exact ha.elim
  · intro j
    have hempty : (∑ l ∈ Finset.univ.filter (fun l : Fin 0 => (fun l => Fin.elim0 l) l = j),
        cellMass ((fun l => Fin.elim0 l) l) 1 ((fun l => Fin.elim0 l) l)) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      exact absurd (Finset.mem_filter.mp hl).1 (by simp)
    rw [hempty]
    fin_cases j <;> norm_num [Fin.isValue]
  · filter_upwards with x k hk
    simp [buchstabSum]

/-- LEAF: Step 2, the supplied second residual. With discard radius `w` and
discarded property `D4` from the schedule leaf, the second term minus the
discarded depth four Buchstab sum is a fixed finite signed sum of retained
regions satisfying display 4.1 after truncation. -/
theorem leaf_c2_c3_second_term_supplied (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a) :
    Supplied ε (fun x k => lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k) := by
  sorry

/-- LEAF: Step 3, the supplied third residual. With discarded property `D6`
and cutoffs `z6` from the schedule leaf, the third term minus the discarded
depth six Buchstab sum is a fixed finite signed sum of retained regions
satisfying display 4.1 after truncation. -/
theorem leaf_c2_c3_third_term_supplied (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {D6 : (Fin 6 → ℝ) → Prop} {z6 : (Fin 7 → ℕ) → Fin 7 → ℝ} :
    Supplied ε (fun x k => lowerC3 x k - buchstabSum 6 D6 z6 x k) := by
  sorry

/-- The schedule with five integral budgets assembled from the three leaves. The
schedule data, its budgets and its prime cell identity come from
`leaf_c2_c3_schedule_data`; the two residuals come from
`leaf_c2_c3_second_term_supplied` and `leaf_c2_c3_third_term_supplied` and add by
`supplied_add` to the residual of the sealed statement. -/
theorem leaf_c2_c3_schedule_with_integrals_split (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (δ : ℝ) (N : ℕ) (r : Fin N → ℕ)
      (rows : (l : Fin N) → List ((Fin (r l) → ℝ) × ℝ × Bool))
      (part : Fin N → Fin 5),
      let lost (x : ℝ) (k : ℕ) :=
        buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k
      (∀ a, D4 a → lowerDiscard4 w a) ∧ 0 < δ ∧
      (∀ j : Fin 5, (∑ l ∈ Finset.univ.filter (fun l => part l = j),
        cellMass (r l) δ (rows l)) <
          (![0.0003, 0.002, 0.002, 0.0003, 0.0001] : Fin 5 → ℝ) j) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) = lost x k) ∧
      Supplied ε (fun x k => lowerC2 x k + lowerC3 x k - lost x k) := by
  obtain ⟨η, hη, hdata⟩ := leaf_c2_c3_schedule_data h4
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨w, D4, D6, z6, δ, N, r, rows, part, hD4, hδ, hpart, hloss⟩ :=
    hdata ε hε hεη
  refine ⟨w, D4, D6, z6, δ, N, r, rows, part, hD4, hδ, hpart, ?_, ?_⟩
  · filter_upwards [hloss] with x hx k hk
    show (∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) =
      buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k
    exact hx k hk
  · have hsum := supplied_add (leaf_c2_c3_second_term_supplied h4 hε hD4)
      (leaf_c2_c3_third_term_supplied h4 hε (D6 := D6) (z6 := z6))
    refine supplied_congr hsum ?_
    filter_upwards with x k hk
    show lowerC2 x k + lowerC3 x k -
        (buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k) =
      (lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k) +
        (lowerC3 x k - buchstabSum 6 D6 z6 x k)
    ring

end LeanLab.BHP1997.P02Buchstab.Task915
