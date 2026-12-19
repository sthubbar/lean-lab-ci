/-
The unweighted kernel window in P0088 page 7 before display 27.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.KernelInner687

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Task556a Task556d Task687 KernelSumSplit1122
open scoped BigOperators

/-- The unweighted finite kernel window telescopes. Each endpoint contributes
at most four times the edge scale. P0088 page 7 before display 27. This is
the exact statement of KernelSumSplitP2.kernel_window_sum. -/
theorem kernel_window_sum_clean :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 / 2 → ∀ X Y : ℝ, 1 ≤ X - Y → ∀ n m2 : ℕ,
      |∑ m1 ∈ primeWindow X Y, Kb b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))| ≤
        C * edgeDecay X Y b n m2 := by
  refine ⟨8, by norm_num, ?_⟩
  intro b hb hb' X Y hXY n m2
  let a : ℕ := ⌈X - Y⌉₊
  let z : ℕ := ⌈X⌉₊
  have heD0 : 0 ≤ edgeDecay X Y b n m2 :=
    KernelSumPieces1122.edgeDecay_nonneg _ _ _ _ _ hb.le
  rw [primeWindow_eq_Ico]
  change |∑ m1 ∈ Finset.Ico a z, _| ≤ _
  by_cases he : z ≤ a
  · rw [Finset.Ico_eq_empty_of_le he, Finset.sum_empty, abs_zero]
    positivity
  have haz : a ≤ z := (lt_of_not_ge he).le
  have hX : 0 < X := Nat.ceil_pos.mp (show 0 < z by omega)
  have ha : X - Y ≤ (a : ℝ) := Nat.le_ceil _
  have ha' : (a : ℝ) < X - Y + 1 := Nat.ceil_lt_add_one (by linarith)
  have hz : X ≤ (z : ℝ) := Nat.le_ceil _
  have hz' : (z : ℝ) < X + 1 := Nat.ceil_lt_add_one hX.le
  let s : ℤ := -(n : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) + a
  let rlo : ℝ := -(n : ℝ) + (m2 : ℝ) ^ 2 + (X - Y)
  let rhi : ℝ := -(n : ℝ) + (m2 : ℝ) ^ 2 + X
  have heD : edgeDecay X Y b n m2 = min 1 (1 / (b * (min |rlo| |rhi| + 1))) := by
    unfold edgeDecay
    have hlo : (n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y) = -rlo := by dsimp [rlo]; ring
    have hhi : (n : ℝ) - (m2 : ℝ) ^ 2 - X = -rhi := by dsimp [rhi]; ring
    rw [hlo, hhi, abs_neg, abs_neg]
  have hbound (r : ℝ) (k : ℤ) (hr : |r - (k : ℝ)| ≤ 1) (hd : min |rlo| |rhi| ≤ |r|) :
      |kernelPrimitive b k| ≤ 4 * edgeDecay X Y b n m2 := by
    apply (kernelPrimitive_near_bound b r k hb hb' hr).trans
    rw [heD]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine min_le_min_left 1 (one_div_le_one_div_of_le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  have hlo : |kernelPrimitive b (s - 1)| ≤ 4 * edgeDecay X Y b n m2 := by
    apply hbound rlo (s - 1) _ (min_le_left _ _)
    have h : rlo - ((s - 1 : ℤ) : ℝ) = X - Y - a + 1 := by
      dsimp [rlo, s]
      push_cast
      ring
    rw [h, abs_le]
    constructor <;> linarith
  have hhi : |kernelPrimitive b (s + (z - a : ℕ) - 1)| ≤ 4 * edgeDecay X Y b n m2 := by
    apply hbound rhi (s + (z - a : ℕ) - 1) _ (min_le_right _ _)
    have h : rhi - ((s + (z - a : ℕ) - 1 : ℤ) : ℝ) = X - z + 1 := by
      dsimp [rhi, s]
      push_cast [Nat.cast_sub haz]
      ring
    rw [h, abs_le]
    constructor <;> linarith
  rw [Finset.sum_Ico_eq_sum_range]
  have hs : (∑ i ∈ Finset.range (z - a),
      Kb b (-(n : ℤ) + ((a + i : ℕ) : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) =
      ∑ i ∈ Finset.range (z - a), Kb b (s + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    dsimp [s]
    push_cast
    ring
  rw [hs, Task687.kernel_sum_range]
  calc
    _ ≤ |kernelPrimitive b (s + (z - a : ℕ) - 1)| + |kernelPrimitive b (s - 1)| :=
      abs_sub _ _
    _ ≤ _ := by linarith

end LeanLab.KumchevLiu2007.BlockSplit628
