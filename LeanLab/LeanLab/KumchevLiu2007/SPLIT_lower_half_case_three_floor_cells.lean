/-
Kumchev and Liu 2007, arXiv 0801.0130.
The floor cells follow the real-window proof in PerronSquareWindow628.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped Classical

/-- P0088 page 12 Case 3. The two floors of the real short window
define finitely many measurable cells. On each cell, membership in
the short sum is a condition on integer squares. -/
theorem case_three_floor_cells (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ (cell : ℝ → ℕ) (J : Finset ℕ), Measurable cell ∧ (∀ t, cell t ∈ J) ∧
      ∀ t ∈ Set.Ioc x (2 * x), ∀ n : ℕ,
        ((Nat.unpair (cell t)).1 < n ^ 2 ∧ n ^ 2 ≤ (Nat.unpair (cell t)).2) ↔
        t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y := by
  let I := Set.Ioc x (2 * x)
  let P := fun t : ℝ => (⌊t⌋₊, ⌊t + y⌋₊)
  let cell := fun t : ℝ => if t ∈ I then Nat.pair (P t).1 (P t).2 else 0
  let J := insert 0 (((Finset.Iic ⌊2 * x⌋₊) ×ˢ (Finset.Iic ⌊2 * x + y⌋₊)).image
    (fun p : ℕ × ℕ => Nat.pair p.1 p.2))
  have hP : Measurable P :=
    Nat.measurable_floor.prodMk (Nat.measurable_floor.comp (measurable_id.add_const y))
  have hc : Measurable cell :=
    Measurable.ite measurableSet_Ioc ((measurable_of_countable
      (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp hP) measurable_const
  refine ⟨cell, J, hc, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ I
    · simp only [cell, ht, ite_true, J, Finset.mem_insert, Finset.mem_image]
      right
      exact ⟨P t, Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (Nat.floor_le_floor ht.2),
        Finset.mem_Iic.mpr (Nat.floor_le_floor (by linarith [ht.2]))⟩, rfl⟩
    · simp [cell, ht, J]
  · intro t ht n
    change t ∈ I at ht
    simp only [cell, ht, ite_true, Nat.unpair_pair, P]
    have ht0 : 0 ≤ t := hx.trans ht.1.le
    have hLeft : ⌊t⌋₊ < n ^ 2 ↔ t < (n : ℝ) ^ 2 :=
      (Nat.floor_lt (n := n ^ 2) ht0).trans (by rw [Nat.cast_pow])
    have hRight : n ^ 2 ≤ ⌊t + y⌋₊ ↔ (n : ℝ) ^ 2 ≤ t + y := by
      rw [Nat.le_floor_iff (add_nonneg ht0 hy), Nat.cast_pow]
    rw [hLeft, hRight]

end LeanLab.KumchevLiu2007.BlockSplit628
