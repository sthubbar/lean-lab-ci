/-
Baker, Harman and Pintz 1997, pages 49 and 50.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312

namespace LeanLab.BHP1997.DecompC165d

/-- P0069 pages 49 and 50. Within a dyadic prime block, the Buchstab contribution
equals a difference of rough indicators at the endpoints of the intersected range. -/
theorem l34s_dyadic_rough_band (k j : ℕ) (w z r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let lower : ℕ := max (2 ^ j) (max ⌈w⌉₊ (⌊r⌋₊ + 1))
    let upper : ℕ := min (2 ^ (j + 1)) (min ⌈z⌉₊ (⌊s⌋₊ + 1))
    (∑ p ∈ k.primeFactors.filter (fun p : ℕ =>
        w ≤ (p : ℝ) ∧ (p : ℝ) < z ∧ Nat.log 2 p = j ∧ r < (p : ℝ) ∧ (p : ℝ) ≤ s),
      upperRough (k / p) (p : ℝ)) =
        upperRough k (lower : ℝ) - upperRough k ((max lower upper : ℕ) : ℝ) := by
  classical
  dsimp only
  let lower : ℕ := max (2 ^ j) (max ⌈w⌉₊ (⌊r⌋₊ + 1))
  let upper : ℕ := min (2 ^ (j + 1)) (min ⌈z⌉₊ (⌊s⌋₊ + 1))
  change _ = upperRough k (lower : ℝ) - upperRough k ((max lower upper : ℕ) : ℝ)
  have hfilter :
      k.primeFactors.filter (fun p : ℕ =>
        w ≤ (p : ℝ) ∧ (p : ℝ) < z ∧ Nat.log 2 p = j ∧ r < (p : ℝ) ∧ (p : ℝ) ≤ s) =
      k.primeFactors.filter (fun p : ℕ =>
        (lower : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < ((max lower upper : ℕ) : ℝ)) := by
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    have hlog : Nat.log 2 p = j ↔ 2 ^ j ≤ p ∧ p < 2 ^ (j + 1) :=
      Nat.log_eq_iff (Or.inr ⟨by decide, (Nat.prime_of_mem_primeFactors hp).ne_zero⟩)
    rw [← Nat.ceil_le (a := w), ← Nat.lt_ceil (a := z), hlog,
      ← Nat.floor_lt hr, ← Nat.le_floor_iff hs]
    simp only [Nat.cast_le, Nat.cast_lt, lower, upper, max_le_iff, lt_max_iff, lt_min_iff]
    omega
  rw [hfilter]
  have horder : (lower : ℝ) ≤ ((max lower upper : ℕ) : ℝ) := by
    exact_mod_cast le_max_left lower upper
  linarith only [upper_rough_buchstab_step k horder]

end LeanLab.BHP1997.DecompC165d
