import Mathlib

/-!
Finite-sample obstructions for the two bands of
SPLIT_leaf_moment_full_mass_plancherel.
These bookkeeping facts do not use the admitted discrete Plancherel bound.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompJ1153

/-- One sample of multiplicity at least one contributes at least its squared norm
to any finite band containing it. -/
theorem moment_band_single_le_t12437 {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (g : ι → ℂ) (ρ : ι) (s : Set ι)
    (hs : ρ ∈ s) (hord : 1 ≤ m ρ) :
    ‖g ρ‖ ^ 2 ≤ ∑' z, s.indicator (fun z => (m z : ℝ) * ‖g z‖ ^ 2) z := by
  classical
  rw [tsum_fintype]
  have hsingle := Finset.single_le_sum (s := Finset.univ)
    (f := s.indicator (fun z => (m z : ℝ) * ‖g z‖ ^ 2))
    (fun z _ => by
      by_cases hz : z ∈ s
      · rw [Set.indicator_of_mem hz]
        exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      · simp [Set.indicator, hz])
    (Finset.mem_univ ρ)
  rw [Set.indicator_of_mem hs] at hsingle
  have hord' : (1 : ℝ) ≤ (m ρ : ℝ) := by
    exact_mod_cast hord
  calc
    ‖g ρ‖ ^ 2 = 1 * ‖g ρ‖ ^ 2 := by rw [one_mul]
    _ ≤ (m ρ : ℝ) * ‖g ρ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hord' (sq_nonneg ‖g ρ‖)
    _ ≤ _ := hsingle

/-- A band energy bound fails if one sample already exceeds it. -/
theorem moment_band_not_le_t12437 {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (g : ι → ℂ) (ρ : ι) (s : Set ι) (C : ℝ)
    (hs : ρ ∈ s) (hord : 1 ≤ m ρ) (hbig : C < ‖g ρ‖ ^ 2) :
    ¬ ((∑' z, s.indicator (fun z => (m z : ℝ) * ‖g z‖ ^ 2) z) ≤ C) := by
  exact not_le_of_gt (hbig.trans_le (moment_band_single_le_t12437 m g ρ s hs hord))

#print axioms moment_band_single_le_t12437
#print axioms moment_band_not_le_t12437

end LeanLab.HelfgottMajor.DecompJ1153
