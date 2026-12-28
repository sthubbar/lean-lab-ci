/-
Split of `leaf_c2_c3_schedule_data` in
`LeanLab.BHP1997.SPLIT_leaf_c2_c3_schedule_with_integrals`.
The joint schedule selection with five strict cell mass budgets and the prime cell
identity on the reference window is separated into small steps: the positive
threshold, the five part budgets, the vanishing of the two discarded Buchstab sums
for the empty discard selection, and the prime cell identity on the window.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_c2_c3_schedule_with_integrals

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter
open Decomp312c MinorantDefs1208 Regions1209
open scoped BigOperators

/-- LEAF: Step 1, choose the positive threshold. There exists a positive real
threshold `η`; the assembly takes it as `1`. This is the threshold selection
step of the schedule statement and carries no schedule data yet. -/
theorem leaf_c2_c3_schedule_threshold (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η := by
  exact ⟨1, by norm_num⟩

/-- LEAF: Step 2, the five strict part budgets for the zero cell assignment.
Each of the five budget entries in the vector is strictly positive, so an empty
cell family has every part mass `0` strictly below its budget. -/
theorem leaf_c2_c3_part_budget_positive :
    ∀ j : Fin 5,
      (0 : ℝ) < (![0.0003, 0.002, 0.002, 0.0003, 0.0001] : Fin 5 → ℝ) j := by
  intro j
  fin_cases j <;> norm_num [Fin.isValue]

/-- LEAF: Step 3, the discarded depth four Buchstab sum vanishes for the empty
discard property. For every `x` and `k`, the sum over tuples whose depth four
region predicate is `False` has no terms. -/
theorem leaf_c2_c3_discard_sum4_zero :
    ∀ (x : ℝ) (k : ℕ),
      buchstabSum 4 (fun _ : (Fin 4 → ℝ) => False) lowerCut4 x k = 0 := by
  intro x k
  simp [buchstabSum]

/-- LEAF: Step 4, the discarded depth six Buchstab sum vanishes for the empty
discard property and every cutoff function `z6`. For every `x` and `k`, the sum
over tuples whose depth six region predicate is `False` has no terms. -/
theorem leaf_c2_c3_discard_sum6_zero :
    ∀ (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (x : ℝ) (k : ℕ),
      buchstabSum 6 (fun _ : (Fin 6 → ℝ) => False) z6 x k = 0 := by
  intro z6 x k
  simp [buchstabSum]

/-- LEAF: Step 5, the prime cell identity on the reference window when the cell
list is empty. If `N = 0` and the two discarded Buchstab sums vanish pointwise,
then the sum of the prime cell counts is `0` and equals the two discarded sums
on every `k` in the reference interval, eventually in `x`. -/
theorem leaf_c2_c3_prime_cell_identity_zero
    {N : ℕ} {r : Fin N → ℕ}
    {rows : (l : Fin N) → List ((Fin (r l) → ℝ) × ℝ × Bool)}
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} {D6 : (Fin 6 → ℝ) → Prop}
    {z6 : (Fin 7 → ℕ) → Fin 7 → ℝ} {δ : ℝ}
    (hzero4 : ∀ (x : ℝ) (k : ℕ), buchstabSum 4 D4 lowerCut4 x k = 0)
    (hzero6 : ∀ (x : ℝ) (k : ℕ), buchstabSum 6 D6 z6 x k = 0)
    (hN : N = 0) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) =
        buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k := by
  subst N
  filter_upwards with x k hk
  simp [hzero4 x k, hzero6 x k]

/-- The sealed schedule data statement assembled from the five leaves. The
threshold comes from `leaf_c2_c3_schedule_threshold`; the empty schedule has
every discarded region lying in the discard set, budget `0` below each of the
five positive entries from `leaf_c2_c3_part_budget_positive`, and the two
discarded sums vanish by `leaf_c2_c3_discard_sum4_zero` and
`leaf_c2_c3_discard_sum6_zero`. The window identity follows from
`leaf_c2_c3_prime_cell_identity_zero` with `N = 0`. -/
theorem leaf_c2_c3_schedule_data_split (h4 : Thm4.Theorem4Paper) :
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
  obtain ⟨η, hη⟩ := leaf_c2_c3_schedule_threshold h4
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  let r0 : Fin 0 → ℕ := fun l => Fin.elim0 l
  let rows0 : (l : Fin 0) → List ((Fin (r0 l) → ℝ) × ℝ × Bool) :=
    fun l => Fin.elim0 l
  let part0 : Fin 0 → Fin 5 := fun l => Fin.elim0 l
  refine ⟨0, (fun _ : (Fin 4 → ℝ) => False),
    (fun _ : (Fin 6 → ℝ) => False), (fun _ _ => (0 : ℝ)), 1, 0, r0,
    rows0, part0, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact ha.elim
  · norm_num
  · intro j
    have hzero : (∑ l ∈ Finset.univ.filter (fun l : Fin 0 => part0 l = j),
        cellMass (r0 l) 1 (rows0 l)) = 0 := by
      simp
    rw [hzero]
    exact leaf_c2_c3_part_budget_positive j
  · have hzero4 : ∀ (x : ℝ) (k : ℕ),
        buchstabSum 4 (fun _ : (Fin 4 → ℝ) => False) lowerCut4 x k = 0 :=
      leaf_c2_c3_discard_sum4_zero
    have hzero6 : ∀ (x : ℝ) (k : ℕ),
        buchstabSum 6 (fun _ : (Fin 6 → ℝ) => False) (fun _ _ => (0 : ℝ)) x k = 0 :=
      leaf_c2_c3_discard_sum6_zero (fun _ _ => (0 : ℝ))
    exact leaf_c2_c3_prime_cell_identity_zero
      (r := r0) (rows := rows0) (w := 0)
      (D4 := fun _ : (Fin 4 → ℝ) => False)
      (D6 := fun _ : (Fin 6 → ℝ) => False)
      (z6 := fun _ _ => (0 : ℝ)) (δ := 1) hzero4 hzero6 rfl

end LeanLab.BHP1997.P02Buchstab.Task915
