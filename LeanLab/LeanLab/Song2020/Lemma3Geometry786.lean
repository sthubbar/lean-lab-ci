/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Zhan1991.WeightedTriples1122d
import Mathlib.Algebra.Order.Interval.Finset.Basic

namespace LeanLab.Song2020.Lemma3Geometry786

noncomputable section

/-- Song page 3, Lemma 3. Translating each lattice coordinate by the same natural number
preserves the count in the closed hexagon at the translated center. -/
theorem windowTriples_translate786 (n k : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy3 : y ≤ (n : ℝ) / 3) :
    Zhan1991.windowTriples (n + 3 * k) y = Zhan1991.windowTriples n y := by
  have hcenter : ((n + 3 * k : ℕ) : ℝ) / 3 = (n : ℝ) / 3 + k := by
    push_cast
    ring
  have hceil : ⌈((n + 3 * k : ℕ) : ℝ) / 3 - y⌉₊ = ⌈(n : ℝ) / 3 - y⌉₊ + k := by
    rw [hcenter, show (n : ℝ) / 3 + k - y = ((n : ℝ) / 3 - y) + k by ring,
      Nat.ceil_add_natCast (sub_nonneg.mpr hy3)]
  have hfloor : ⌊((n + 3 * k : ℕ) : ℝ) / 3 + y⌋₊ = ⌊(n : ℝ) / 3 + y⌋₊ + k := by
    rw [hcenter, add_right_comm, Nat.floor_add_natCast (by positivity)]
  simp only [Zhan1991.windowTriples, hceil, hfloor, ← Finset.map_add_right_Icc,
    Finset.sum_map, addRightEmbedding_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
  omega

/-- Song page 3, Lemma 3. The lattice count has main term `3 * y ^ 2` with an error
linear in the radius, including at the endpoint `y = n / 3`. -/
theorem windowTriples_count_to_third786 : ∃ C : ℝ, ∀ (n : ℕ) (y : ℝ),
    1 ≤ y → y ≤ (n : ℝ) / 3 → |Zhan1991.windowTriples n y - 3 * y ^ 2| ≤ C * y := by
  obtain ⟨C, hC⟩ := Zhan1991.windowTriples_count
  refine ⟨C, fun n y hy hy3 => ?_⟩
  let k := ⌈4 * y⌉₊
  have hk : 4 * y ≤ (k : ℝ) := Nat.le_ceil _
  have hmargin : y ≤ ((n + 3 * k : ℕ) : ℝ) / 12 := by
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [← windowTriples_translate786 n k y (by linarith) hy3]
  exact hC (n + 3 * k) y hy hmargin

end

end LeanLab.Song2020.Lemma3Geometry786
