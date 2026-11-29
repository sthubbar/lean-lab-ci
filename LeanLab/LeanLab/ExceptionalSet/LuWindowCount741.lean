/-
Lu 2010 pages 2360, 2361, 2369, 2391 and 2392. The local exceptional set bound.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.LuMass741

namespace LeanLab.ExceptionalSet.LuWindowCount741

open Lu2010Assembly Lu2010Formula63 Lu2010Main63 SplitS5LuZeros Feed1122WindowCount

attribute [local instance] Classical.propDecidable

/-- The exact window statement for Lu's concrete zeros, conditional on density display 38
and the major arc bounds of displays 84 and 85 for one fixed height. -/
theorem window_count_of_density_and_major
    (h38 : ∃ A : ℝ, 0 ≤ A ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      Decomp1545a.Density38 (luFamilyH height39 N) Exponent.modulus
        (fun z => z.rho.re) (fun z => z.rho.im) A)
    (M : ℝ) (J : MajorInputs63 (luFamily M) (fun _ => M)) :
    ∃ (C : ℝ) (N0 : ℕ), 0 ≤ C ∧ 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (((Finset.Icc (N - ⌊(N : ℝ) ^ (0.99979 : ℝ)⌋₊)
            (N + ⌊(N : ℝ) ^ (0.99979 : ℝ)⌋₊)).filter
          (fun n : ℕ => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ)
        ≤ C * (N : ℝ) ^ (0.8787026 : ℝ) := by
  have h39 := mass39_luFamily (LuMass741.mass39_display_of_density38 h38) M
  let I := ((((((J.toInputsL h39).toInputsS Lu2010Bound12.bound12_proved).toInputsM).toInputsC
    ).toInputsO).toInputsT).toInputs
  obtain ⟨N2, K, hK, hwin⟩ := window_count I
  refine ⟨K + 2, max N2 1, by linarith, le_max_right _ _, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : 0 < N := hN1
  have hb := hwin N (le_trans (le_max_left _ _) hN)
  have hθ : θw = 0.8787026 := rfl
  rw [hθ] at hb
  have hcard := Finset.card_le_card (filter_subset N hN0)
  have hu := Finset.card_union_le (bad N) ({0, 2} : Finset ℕ)
  have h2 : ({0, 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  have hnat : ((Finset.Icc (N - ⌊(N : ℝ) ^ (0.99979 : ℝ)⌋₊)
      (N + ⌊(N : ℝ) ^ (0.99979 : ℝ)⌋₊)).filter
        (fun n : ℕ => Even n ∧ ¬ IsGoldbachSum n)).card ≤ (bad N).card + 2 := by omega
  have hreal : (((Finset.Icc (N - ⌊(N : ℝ) ^ (0.99979 : ℝ)⌋₊)
      (N + ⌊(N : ℝ) ^ (0.99979 : ℝ)⌋₊)).filter
        (fun n : ℕ => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ) ≤ ((bad N).card : ℝ) + 2 := by
    exact_mod_cast hnat
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (0.8787026 : ℝ) := Real.one_le_rpow hNR (by norm_num)
  nlinarith

#print axioms window_count_of_density_and_major

end LeanLab.ExceptionalSet.LuWindowCount741
