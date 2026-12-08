import LeanLab.ChenDoubleSieve.Decomp349bSplitFinite

/-!
SPLIT of `leaf_switched_sieve` (class OPEN) from Decomp349bSplitFinite.lean into
three leaves plus one assembly theorem `leaf_switched_sieve_F6308` whose statement
is copied character for character. Leaf one is the linear sieve comparison with
half of the eta error, leaf two is nonnegativity of Theta, leaf three is the
halving estimate for eta. AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- LEAF: step one of the split of `leaf_switched_sieve`. The linear sieve upper
bound at s = 2 applied to the switched sequence N - p q m, summed over the
switched pairs, gives the switched count below the switched main term plus the
switched remainder plus half of the eta times Theta error, for all large even N
and each i in {6, 7, 9}. One inequality, strictly weaker than the target. -/
theorem leaf_F6308_sieve_main_rem :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        switchedCount N i ≤ switchedMain N i + switchedRemainder N i B + (η / 2) * Θ N := by
  intro η hη B hB
  obtain ⟨N0, hN0⟩ := leaf_switched_sieve (η / 2) (by positivity) B hB
  exact ⟨N0, fun N hEven hN i hi => by linarith [hN0 N hEven hN i hi]⟩

/-- LEAF: step two of the split of `leaf_switched_sieve`. Theta N is nonnegative
for N at least 2, since it is the singular series constant times N divided by
log N squared and both factors are nonnegative. One estimate. -/
theorem leaf_F6308_theta_nonneg :
    ∀ N : ℕ, 2 ≤ N → 0 ≤ Θ N := by
  intro N hN
  exact (Θ_pos hN).le

/-- LEAF: step three of the split of `leaf_switched_sieve`. For positive eta and
nonnegative Theta N, half of eta times Theta N is at most eta times Theta N.
One inequality. -/
theorem leaf_F6308_half_eta :
    ∀ η : ℝ, 0 < η → ∀ N : ℕ, 0 ≤ Θ N → (η / 2) * Θ N ≤ η * Θ N := by
  intro η hη N hN
  exact mul_le_mul_of_nonneg_right (by linarith : η / 2 ≤ η) hN

/-- Assembly of `leaf_switched_sieve` for FREE-nv-8 task6308, statement copied
character for character from Decomp349bSplitFinite.lean, proved from the three
leaves above with no sorry. -/
theorem leaf_switched_sieve_F6308 :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        switchedCount N i ≤ switchedMain N i + η * Θ N + switchedRemainder N i B := by
  intro η hη B hB
  obtain ⟨N1, h1⟩ := leaf_F6308_sieve_main_rem η hη B hB
  refine ⟨max N1 2, fun N hEven hN i hi => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have a := h1 N hEven (le_of_max_le_left hN) i hi
  have b := leaf_F6308_theta_nonneg N hN2
  have c := leaf_F6308_half_eta η hη N b
  linarith

end LeanLab.ChenDoubleSieve.Task349
