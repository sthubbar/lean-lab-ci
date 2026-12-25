/-
Negation of leaf_long_order_domination561 from SPLIT_leaf_long_prefix_replacement561.lean,
line 752.  The statement has no positivity hypothesis on epsilon.  For epsilon = -1 and
D = 0 the length is x ^ (-9/20), at most 1 for x at least 1, so the order is 0, while the
floor of log x ^ 0 is 1.
The definitions length512 and order512 are copied verbatim from Decomp512a.lean lines 72
to 77, identical to Decomp561d.lean lines 12 to 20.
AI wrote the Lean code.  Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.PBHP.Local
open Classical

/-- P0069 page 1: the long interval length Y. -/
noncomputable def length512 (ε x : ℝ) : ℝ := x ^ (11 / 20 + ε)

/-- P0069 page 3: the Farey order Q. -/
noncomputable def order512 (ε x : ℝ) : ℕ :=
  ⌊(length512 ε x ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ)) ^ (1 / 2 : ℝ) / 2⌋₊

theorem pbhp_U05_long_order_domination_false :
    ¬ (∀ (ε D : ℝ) (hD : 0 ≤ D), ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ⌊Real.log x ^ (2 * D)⌋₊ ≤ order512 ε x) := by
  intro h
  obtain ⟨X, hX⟩ := h (-1) 0 le_rfl
  set x : ℝ := max X 1 with hxdef
  have hx1 : 1 ≤ x := le_max_right _ _
  have hx0 : 0 < x := by linarith
  have h1 := hX x (le_max_left _ _)
  have hlen : length512 (-1) x ≤ 1 := by
    unfold length512
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hlen0 : 0 ≤ length512 (-1) x := by
    unfold length512; exact Real.rpow_nonneg hx0.le _
  have hord : order512 (-1) x = 0 := by
    unfold order512
    apply Nat.floor_eq_zero.mpr
    have a1 : length512 (-1) x ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ) ≤ 1 :=
      Real.rpow_le_one hlen0 hlen (by norm_num)
    have a0 : 0 ≤ length512 (-1) x ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ) :=
      Real.rpow_nonneg hlen0 _
    have a2 : (length512 (-1) x ^ (2 * (1 / 16 - 1 / 10 ^ 5) : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one a0 a1 (by norm_num)
    linarith
  rw [hord] at h1
  simp at h1

end LeanLab.BHP1997.PBHP.Local
