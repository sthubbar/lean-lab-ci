/-
P0088 page 3 and Liu and Zhan 1997 page 381.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- P0088 page 3 and Liu and Zhan 1997 page 381.
A shift of at most one quarter matches the two dyadic endpoint conventions
on natural numbers. -/
theorem liu_zhan_dyadic_endpoints762 (M : ℝ) :
    ∃ R : ℝ, M - 1 / 4 ≤ R ∧ R ≤ M ∧
      ∀ n : ℕ, M ≤ (n : ℝ) ∧ (n : ℝ) < 2 * M ↔
        R < (n : ℝ) ∧ (n : ℝ) ≤ 2 * R := by
  let K := ⌈2 * M⌉
  let T := ((K : ℝ) - 1 / 2) / 2
  let R := min M T
  have hK : 2 * M ≤ (K : ℝ) := Int.le_ceil _
  refine ⟨R, le_min (by linarith) (by dsimp [T]; linarith), min_le_left _ _, ?_⟩
  intro n
  have hUpper : (n : ℝ) < 2 * M ↔ (n : ℝ) ≤ 2 * R := by
    constructor
    · intro h
      have hk : (n : ℤ) < K := by
        apply Int.lt_ceil.mpr
        simpa using h
      have hk' : (n : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast (show (n : ℤ) + 1 ≤ K by omega)
      have hmin : (n : ℝ) / 2 ≤ R := by
        apply le_min
        · linarith
        · dsimp [T]
          linarith
      linarith
    · intro h
      have hRT : R ≤ T := min_le_right _ _
      have hk : (n : ℝ) < (K : ℝ) := by
        dsimp only [T] at hRT
        linarith
      have hk' : (n : ℤ) < K := by exact_mod_cast hk
      simpa using Int.lt_ceil.mp hk'
  have hLower : M ≤ (n : ℝ) ↔ R < (n : ℝ) := by
    constructor
    · intro h
      rcases h.lt_or_eq with hlt | heq
      · exact (min_le_left _ _).trans_lt hlt
      · have hk : (K : ℝ) = 2 * n := by
          have hcast : 2 * M = (((2 : ℤ) * n : ℤ) : ℝ) := by
            push_cast
            rw [heq]
          dsimp only [K]
          rw [hcast, Int.ceil_intCast]
          push_cast
          rfl
        exact (min_le_right M T).trans_lt (by dsimp [T]; linarith)
    · intro h
      by_contra! hn
      have hk : (2 * (n : ℤ)) < K := by
        apply Int.lt_ceil.mpr
        push_cast
        linarith
      have hk' : 2 * (n : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast (show 2 * (n : ℤ) + 1 ≤ K by omega)
      have hle : (n : ℝ) ≤ R := le_min hn.le (by dsimp [T]; linarith)
      exact (not_lt_of_ge hle) h
  exact and_congr hLower hUpper

end LeanLab.KumchevLiu2007.BlockSplit628
