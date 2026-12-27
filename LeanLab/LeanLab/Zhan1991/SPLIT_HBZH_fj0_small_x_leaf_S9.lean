/-
OPUS-HBZH, VERBATIM COPY. Proof of `fj0_small_x_leaf_S9` of
`SPLIT_fj0_pointwise_leaf_S9.lean`. The target's import closure runs through
`SPLIT_theorem2_1122.lean` and is not built on this machine, so this file imports only
Mathlib and copies `aj`, `dyad`, `fj` of `SPLIT_theorem2_1122.lean` and the statement
character for character. AI wrote this code.
-/
import Mathlib

namespace LeanLab.Zhan1991.HBZHCopy
open Finset Real
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

noncomputable section

def aj (j n : ℕ) : ℂ :=
  if j = 1 then (Real.log n : ℂ) else if j ≤ 10 then 1 else (μ n : ℂ)

def dyad (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => x < n)

def fj {q : ℕ} (j : ℕ) (x : ℝ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ dyad x, aj j n * χ n * (n : ℂ) ^ (-s)

theorem fj0_small_x_leaf_S9 (j : ℕ) (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (hj : j < 10) (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x < 1) :
    ‖fj (j + 1) x χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤ 1 := by
  have hfl : ⌊2 * x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> push_cast <;> linarith
  have hd : dyad x = {1} := by
    unfold dyad
    rw [hfl]
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩; omega
    · rintro rfl; refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩; push_cast; exact hx2
  unfold fj
  rw [hd, Finset.sum_singleton]
  simp only [Nat.cast_one, Complex.one_cpow, mul_one, map_one]
  unfold aj
  by_cases h1 : j + 1 = 1
  · simp [h1]
  · have h2 : j + 1 ≤ 10 := by omega
    have h0 : j ≠ 0 := by omega
    simp [h0, h2]

end

end LeanLab.Zhan1991.HBZHCopy

#print axioms LeanLab.Zhan1991.HBZHCopy.fj0_small_x_leaf_S9
