import LeanLab.OpenProblems.DecompJ1235
import LeanLab.OpenProblems.CoveringCandidates

/-!
# Feed1122DecompJ1235Split

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.

Below eight million, the reciprocal certificate leaves only the 828 listed periods.
The residue certificate rules out coverings at those periods. It uses the divisibility
reduction in the public update of 28 September 2026.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.Feed1122DecompJ1235Split

open LeanLab.OpenProblems.Erdos273
open LeanLab.OpenProblems.Novelty1615

/-- Assembly: the parent target, identical statement to `Novelty1615.lcm_ge_8000000`, from the two LEAFs. -/
theorem lcm_ge_8000000 : LcmBound 5 8000000 := by
  intro S hS hi hp
  by_contra hcon
  push Not at hcon
  have hpos : ∀ s ∈ S, 0 < s.1 := by
    intro s hs
    obtain ⟨p, -, h5, h⟩ := hp s hs
    omega
  have hL : S.lcm Prod.fst ≠ 0 := by
    intro h0
    obtain ⟨s, hs, h⟩ := Finset.lcm_eq_zero_iff.1 h0 |> fun h => (Set.mem_image _ _ _).1 h
    exact (hpos s hs).ne' h
  have hsub : S.image Prod.fst ⊆
      (Nat.divisors (S.lcm Prod.fst)).filter (fun d => (d + 1).Prime ∧ 4 ≤ d) := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨p, hpp, h5, h⟩ := hp s hs
    have e : s.1 + 1 = p := by omega
    refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Finset.dvd_lcm hs, hL⟩, ?_, ?_⟩
    · rw [e]; exact hpp
    · omega
  have hsum := one_le_sum_inv hS hpos
  have heq : (∑ s ∈ S, (1 : ℚ) / s.1) = ∑ m ∈ S.image Prod.fst, (1 : ℚ) / m :=
    (Finset.sum_image (s := S) (g := Prod.fst) (f := fun d : ℕ => (1 : ℚ) / d) hi).symm
  have hle : (∑ m ∈ S.image Prod.fst, (1 : ℚ) / m) ≤
      ∑ d ∈ (Nat.divisors (S.lcm Prod.fst)).filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlt := leaf_recip_lt_one _ hcon (leaf_no_cover_at_candidates hS hi hp)
  rw [heq] at hsum
  linarith

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
