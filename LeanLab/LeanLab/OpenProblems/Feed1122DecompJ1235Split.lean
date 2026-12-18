import LeanLab.OpenProblems.DecompJ1235
import LeanLab.OpenProblems.Feed1122Novelty1615Stack
import LeanLab.OpenProblems.Erdos273ReciprocalData

/-!
# Feed1122DecompJ1235Split: a sound split of Novelty1615.lcm_ge_8000000

AI wrote this Lean code. Erdős 273 is OPEN and binary Goldbach is OPEN; nothing here touches either.

The leaves `leaf_min_card` and `leaf_card_lt_of_lcm_lt` of DecompJ1235 are not used. Instead the parent
`lcm_ge_8000000` is split along the reciprocal test `one_le_sum_inv`: a covering with lcm `L` has its
moduli among the divisors `d` of `L` with `d + 1` prime and `4 ≤ d`, so outside a finite list of
candidate lcms the reciprocal sum is below 1. The list `candidates` holds the 828 values `L < 8000000`
whose divisor reciprocal sum is at least 1, computed in floating point by this session; the largest sum
below 1 is about 0.999986 and the smallest sum at or above 1 is about 1.000029, so rounding cannot move
any value across 1. The remaining candidates need a genuine covering search, the step the forum thread 273
reports as an unrefereed computer search.
-/

namespace LeanLab.OpenProblems.Feed1122DecompJ1235Split

open LeanLab.OpenProblems.Erdos273
open LeanLab.OpenProblems.Novelty1615

/-- LEAF: the reciprocal test step of the forum thread 273 search, every lcm below 8000000 outside the
candidate list fails the reciprocal test. Class MEDIUM, a finite but large computation over 8000000 values,
true by the sieve run recorded in the file header. -/
theorem leaf_recip_lt_one (L : ℕ) (hL : L < 8000000) (hC : L ∉ candidates) :
    (∑ d ∈ (Nat.divisors L).filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) < 1 := by
  apply Erdos273Reciprocal.reciprocal_lt_one_of_certificate isCandidate
    Erdos273Reciprocal.certificate_slices L hL
  exact Bool.eq_false_iff.mpr (fun h => hC ((isCandidate_iff L).mp h))

/-- LEAF: the covering search step of the forum thread 273 search, no covering with distinct moduli
`p - 1`, `p ≥ 5` prime, has its lcm in the candidate list. Class HARD, an exhaustive covering search over
828 lcm values, reported in the thread as an unrefereed computer search. -/
theorem leaf_no_cover_at_candidates {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    S.lcm Prod.fst ∉ candidates := by
  simpa only [Feed1122Split.badList_eq_candidates] using
    (Feed1122Stack.leaf_no_cover_bad_proved S hS hi hp)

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
