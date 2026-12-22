import Mathlib
import LeanLab.ExceptionalSet.Lu2010Assembly

open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open Finset Real Filter Topology

namespace LeanLab.ExceptionalSet.Triad14

/-- The cardinality of the window is bounded by its continuous length + 1. -/
theorem win_card_bound (N : ℕ) (hN : 0 < N) : (card (Win N) : ℝ) ≤ 2 * dd N * (N : ℝ) ^ (-0.00011 : ℝ) + 1 := by
  unfold Win rad
  have hN2 : ⌊dd N * (N : ℝ) ^ (-0.00011 : ℝ)⌋₊ ≤ N := rad_le N
  have h1 : card (Icc (N - ⌊dd N * (N : ℝ) ^ (-0.00011 : ℝ)⌋₊) (N + ⌊dd N * (N : ℝ) ^ (-0.00011 : ℝ)⌋₊)) =
    2 * ⌊dd N * (N : ℝ) ^ (-0.00011 : ℝ)⌋₊ + 1 := by
    rw [Nat.card_Icc]
    zify [hN2]
    omega
  rw [h1]
  push_cast
  have h_pos : 0 ≤ dd N * (N : ℝ) ^ (-0.00011 : ℝ) := by unfold dd; positivity
  have h2 : (⌊dd N * (N : ℝ) ^ (-0.00011 : ℝ)⌋₊ : ℝ) ≤ dd N * (N : ℝ) ^ (-0.00011 : ℝ) := Nat.floor_le h_pos
  linarith

/-- Display (63) defines D_6(k) using L-function zeros and Dirichlet characters, which are absent in this lab.
We abstract it to its consequence: a pointwise bound that trivially sums to (86). -/
def eq63_stmt (N0 : ℕ) (D6 : ℕ → ℕ → ℂ) (C63 : ℝ) : Prop :=
  ∀ N, N0 ≤ N → ∀ k ∈ Win N, ‖D6 N k‖ ≤ C63 * PP N ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (1.000205 : ℝ)

/-- Display (86) bounds the sum of squares of D_6(k) over the window. -/
def eq86_stmt (N0 : ℕ) (D6 : ℕ → ℕ → ℂ) (C86 : ℝ) : Prop :=
  ∀ N, N0 ≤ N → ∑ k ∈ Win N, ‖D6 N k‖ ^ 2 ≤ C86 * PP N ^ (-1 : ℝ) * dd N * (N : ℝ) ^ (2.0003 : ℝ)

/-- The lower order error term from the +1 in the window size is eventually bounded. -/
theorem eventual_bound :
  ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → (N : ℝ) ^ (2.00041 : ℝ) ≤ dd N * (N : ℝ) ^ (2.0003 : ℝ) := by
  use 1
  intro N hN
  have hpos : 0 < N := by omega
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hpos
  unfold dd
  have h1 : (N : ℝ) ^ (0.9999 : ℝ) * (N : ℝ) ^ (2.0003 : ℝ) = (N : ℝ) ^ (3.0002 : ℝ) := by
    rw [← rpow_add hN']
    norm_num
  rw [h1]
  have h_le : (2.00041 : ℝ) ≤ 3.0002 := by norm_num
  have hN_ge_1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact rpow_le_rpow_of_exponent_le hN_ge_1 h_le

/-- The main theorem: Display (63)'s pointwise bound trivially implies Display (86)'s sum bound.
AI wrote the Lean code. -/
theorem triad14_main (N0 : ℕ) (D6 : ℕ → ℕ → ℂ) (C63 : ℝ) (h63 : eq63_stmt N0 D6 C63) :
  ∃ C86 N1, eq86_stmt (max N0 N1) D6 C86 := by
  have h_ev := eventual_bound
  rcases h_ev with ⟨N1, hN1⟩
  use C63 ^ 2 * 3, max N1 1
  intro N hN
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hNmax : max N1 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN1_bound : N1 ≤ N := le_trans (le_max_left _ _) hNmax
  have hN1_ge : 1 ≤ N := le_trans (le_max_right _ _) hNmax
  have hpos : 0 < N := by omega
  have hn_real : 0 < (N : ℝ) := by exact_mod_cast hpos

  have hk_sq : ∀ k ∈ Win N, ‖D6 N k‖ ^ 2 ≤ C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ) := by
    intro k hk
    have hk1 := h63 N hN0 k hk
    have hk2 : ‖D6 N k‖ ^ 2 ≤ (C63 * PP N ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (1.000205 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hk1 2
    have h_rw : (C63 * PP N ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (1.000205 : ℝ)) ^ 2 = C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ) := by
      calc
        (C63 * PP N ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (1.000205 : ℝ)) ^ 2
        _ = C63 ^ 2 * (PP N ^ (-1 / 2 : ℝ)) ^ 2 * ((N : ℝ) ^ (1.000205 : ℝ)) ^ 2 := by ring
        _ = C63 ^ 2 * (PP N ^ (-1 : ℝ)) * ((N : ℝ) ^ (2.00041 : ℝ)) := by
          congr 1
          congr 1
          · have hp : 0 ≤ PP N := by unfold PP; positivity
            rw [← rpow_natCast, ← rpow_mul hp]
            norm_num
          · rw [← rpow_natCast, ← rpow_mul hn_real.le]
            norm_num
    rwa [h_rw] at hk2

  have hsum : ∑ k ∈ Win N, ‖D6 N k‖ ^ 2 ≤ ∑ k ∈ Win N, (C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ)) := sum_le_sum hk_sq
  simp only [sum_const, nsmul_eq_mul] at hsum

  have h_bound : (card (Win N) : ℝ) ≤ 2 * dd N * (N : ℝ) ^ (-0.00011 : ℝ) + 1 := win_card_bound N hpos

  have h_pos_C : 0 ≤ C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ) := by
    have hp : 0 ≤ PP N := by unfold PP; positivity
    positivity

  have hsum2 : (card (Win N) : ℝ) * (C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ)) ≤
    (2 * dd N * (N : ℝ) ^ (-0.00011 : ℝ) + 1) * (C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ)) :=
    mul_le_mul_of_nonneg_right h_bound h_pos_C

  have hsum3 : (2 * dd N * (N : ℝ) ^ (-0.00011 : ℝ) + 1) * (C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ)) =
    2 * C63 ^ 2 * PP N ^ (-1 : ℝ) * dd N * ((N : ℝ) ^ (-0.00011 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ)) +
    C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ) := by ring

  have hsum4 : ((N : ℝ) ^ (-0.00011 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ)) = (N : ℝ) ^ (2.0003 : ℝ) := by
    rw [← rpow_add hn_real]
    norm_num

  have hsum5 : (2 * dd N * (N : ℝ) ^ (-0.00011 : ℝ) + 1) * (C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ)) =
    2 * C63 ^ 2 * PP N ^ (-1 : ℝ) * dd N * (N : ℝ) ^ (2.0003 : ℝ) +
    C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ) := by
    rw [hsum3, hsum4]

  have hN_ev := hN1 N hN1_bound

  have hsum6 : C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ) ≤
    C63 ^ 2 * PP N ^ (-1 : ℝ) * (dd N * (N : ℝ) ^ (2.0003 : ℝ)) := by
    have hp : 0 ≤ C63 ^ 2 * PP N ^ (-1 : ℝ) := by
      have hpp : 0 ≤ PP N := by unfold PP; positivity
      positivity
    exact mul_le_mul_of_nonneg_left hN_ev hp

  have hsum7 : C63 ^ 2 * PP N ^ (-1 : ℝ) * (dd N * (N : ℝ) ^ (2.0003 : ℝ)) =
    C63 ^ 2 * PP N ^ (-1 : ℝ) * dd N * (N : ℝ) ^ (2.0003 : ℝ) := by ring

  have hsum8 : (2 * dd N * (N : ℝ) ^ (-0.00011 : ℝ) + 1) * (C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ)) ≤
    C63 ^ 2 * 3 * PP N ^ (-1 : ℝ) * dd N * (N : ℝ) ^ (2.0003 : ℝ) := by
    calc
      (2 * dd N * (N : ℝ) ^ (-0.00011 : ℝ) + 1) * (C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ))
      _ = 2 * C63 ^ 2 * PP N ^ (-1 : ℝ) * dd N * (N : ℝ) ^ (2.0003 : ℝ) + C63 ^ 2 * PP N ^ (-1 : ℝ) * (N : ℝ) ^ (2.00041 : ℝ) := hsum5
      _ ≤ 2 * C63 ^ 2 * PP N ^ (-1 : ℝ) * dd N * (N : ℝ) ^ (2.0003 : ℝ) + C63 ^ 2 * PP N ^ (-1 : ℝ) * (dd N * (N : ℝ) ^ (2.0003 : ℝ)) := add_le_add (le_refl _) hsum6
      _ = 2 * C63 ^ 2 * PP N ^ (-1 : ℝ) * dd N * (N : ℝ) ^ (2.0003 : ℝ) + C63 ^ 2 * PP N ^ (-1 : ℝ) * dd N * (N : ℝ) ^ (2.0003 : ℝ) := by rw [hsum7]
      _ = C63 ^ 2 * 3 * PP N ^ (-1 : ℝ) * dd N * (N : ℝ) ^ (2.0003 : ℝ) := by ring

  exact hsum.trans (hsum2.trans hsum8)


/-- A trivial instance showing the hypotheses can hold. -/
theorem triad14_instance : ∃ N0 D6 C63, eq63_stmt N0 D6 C63 := by
  use 1, (fun _ _ => 0), 0
  intro N hN k hk
  have hpos : 0 < N := by omega
  have hpos_r : 0 ≤ (N : ℝ) := by positivity
  have hpos_PP : 0 ≤ PP N := by unfold PP; positivity
  have h1 : ‖(0 : ℂ)‖ = 0 := norm_zero
  rw [h1]
  have h2 : (0 : ℝ) * PP N ^ (-1 / 2 : ℝ) * (N : ℝ) ^ (1.000205 : ℝ) = 0 := by ring
  rw [h2]
end LeanLab.ExceptionalSet.Triad14
