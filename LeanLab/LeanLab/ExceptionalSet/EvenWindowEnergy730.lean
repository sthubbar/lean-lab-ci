import LeanLab.ExceptionalSet.SPLIT_leaf_arc_energy_window

/-!
The even frequency window from the initial Hardy Littlewood mean square.
Bhowmik and Grimmelt page 13 display 3.8 supplies the arithmetic input explicitly.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a

open Finset Real
open LeanLab.ExceptionalSet.BG2026.Supply385 (error)
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel (FX)
open LeanLab.ExceptionalSet.PintzAlthofer2026Model (Vfun)

/-- The initial segment bound in Bhowmik and Grimmelt page 13 display 3.8 gives
energy on the even frequency window after the cut arc reconstruction estimate. -/
theorem arc_energy_even_window_of_initial_energy (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε) (hsublinear : ε < 3 / 2 - 2 * Θ)
    (henergy : ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ range (N + 1),
        (RΛ n - (if Even n then Sing n else 0) * (n : ℝ)) ^ 2)
        ≤ C * (N : ℝ) ^ (3 / 2 + 2 * Θ + ε)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ n ∈ (range (X + 1)).filter Even,
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t)
          (n : ℤ)‖ ^ 2) ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨Ce, hCe, Xe, hE⟩ := henergy
  obtain ⟨Cs, hCs, Xs, hS⟩ := leaf_singular_energy ε hε
  refine ⟨2 * Ce + 2 * Cs, by positivity, max (max Xe Xs) 1, fun X hX => ?_⟩
  let window := (range (X + 1)).filter Even
  let main := fun n : ℕ => (RΛ n - (if Even n then Sing n else 0) * (n : ℝ)) ^ 2
  let reconstruction := fun n : ℕ => ‖fourierCoeff (Vfun X X.sqrt X.sqrt) (n : ℤ) -
    ((Real.exp (-(n : ℝ) / X) * (n : ℝ) * Sing n : ℝ) : ℂ)‖ ^ 2
  let p := 3 / 2 + 2 * Θ + ε
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have herr : (∑ n ∈ window, (error n) ^ 2) ≤ Ce * (X : ℝ) ^ p := calc
    _ = ∑ n ∈ window, main n := by
      refine sum_congr rfl fun n hn => ?_
      have he : Even n := (mem_filter.mp hn).2
      change (r2 n - (n : ℝ) * Sing n) ^ 2 = main n
      have hr : RΛ n = r2 n := rfl
      simp only [main, hr, ite_eq_left he, mul_comm (Sing n) (n : ℝ)]
    _ ≤ ∑ n ∈ range (X + 1), main n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)
    _ ≤ _ := hE X (by omega)
  have hmod : (∑ n ∈ window, reconstruction n) ≤ Cs * (X : ℝ) ^ p := by
    have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hb : (X : ℝ) ^ (5 / 2 + ε) ≤ (X : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le hXR (by dsimp [p]; linarith)
    exact (hS X (by omega)).trans (mul_le_mul_of_nonneg_left hb hCs)
  calc
    _ ≤ ∑ n ∈ window, (2 * (error n) ^ 2 + 2 * reconstruction n) :=
      sum_le_sum fun n hn => leaf_window_term_split Θ hΘ1 hΘ2 hZF ε hε hsublinear X hX1 n hn
    _ = 2 * (∑ n ∈ window, (error n) ^ 2) + 2 * (∑ n ∈ window, reconstruction n) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (Ce * (X : ℝ) ^ p) + 2 * (Cs * (X : ℝ) ^ p) :=
      add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num))
        (mul_le_mul_of_nonneg_left hmod (by norm_num))
    _ = _ := by dsimp only [p]; ring

end LeanLab.ExceptionalSet.BG2026.Decomp522a

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.arc_energy_even_window_of_initial_energy
