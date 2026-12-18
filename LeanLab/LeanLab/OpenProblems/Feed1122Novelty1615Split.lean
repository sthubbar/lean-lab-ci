import LeanLab.OpenProblems.Novelty1615
import LeanLab.OpenProblems.Erdos273ReciprocalData
import LeanLab.OpenProblems.Feed1122Novelty1615Stack

/-!
# Erdős 273, Novelty1615: split of `lcm_ge_8000000`

AI wrote this Lean code. Erdős 273 is OPEN and so is binary Goldbach; nothing here touches either.
The only open step of `Novelty1615.lcm_ge_8000000` is `hsmall`, which under the hypotheses there is
equivalent to the whole bound, since `one_le_sum_inv` already gives the reverse inequality. The
naive reading of `hsmall`, that the admissible reciprocal divisor sum of every `L < 8000000` is below
`1`, is FALSE: at `L = 55440` the sum is about `1.0437`. So the split follows the shape of the
public search, https://github.com/veljjanoski/erdos273, as quoted in the novelty report
OpenProblems-deepseek-20261103T1237Z section 1.4: first the reciprocal test discards every lcm below
`8000000` except an explicit candidate list, then each candidate is ruled out by an exhaustive
residue search. The candidate list `badList` below was computed by this session in Python with exact
rational arithmetic, 828 values; the reduction to it is mine, the residue search is the cited one.
-/

namespace LeanLab.OpenProblems.Novelty1615.Feed1122Split

open LeanLab.OpenProblems.Erdos273 LeanLab.OpenProblems.Novelty1615
open LeanLab.OpenProblems.Feed1122DecompJ1235Split

/-- The admissible reciprocal divisor sum of `L`: the sum of `1/m` over divisors `m` of `L` with
`m ≥ 4` and `m + 1` prime. These are exactly the moduli `p - 1`, `p ≥ 5` prime, that can occur in a
covering of lcm `L`; the quantity is the one bounded below by the reciprocal test `one_le_sum_inv`
of Erdos273.lean. -/
def admRecip (L : ℕ) : ℚ :=
  ∑ m ∈ (Nat.divisors L).filter (fun m => 4 ≤ m ∧ (m + 1).Prime), (1 : ℚ) / m

/-- LEAF: reciprocal filter step of the cited search, the finite certificate that every lcm below
`8000000` outside `badList` fails the reciprocal test `one_le_sum_inv`. Class MEDIUM: a pure
finite computation over `L < 8000000`, checked in Python by session burst-20261122-S105. -/
theorem leaf_recip_classification :
    ∀ L : ℕ, 0 < L → L < 8000000 → 1 ≤ admRecip L → L ∈ badList := by
  intro L _ hL hGe
  by_contra hOut
  have hRejected : isCandidate L = false := by
    exact Bool.eq_false_iff.mpr (fun hc => hOut (badList_eq_candidates.symm ▸ (isCandidate_iff L).mp hc))
  have hlt := Erdos273Reciprocal.reciprocal_lt_one_of_certificate isCandidate
    Erdos273Reciprocal.certificate_slices L hL hRejected
  exact (not_lt_of_ge hGe) (by simpa [admRecip, and_comm] using hlt)

/-- LEAF: residue search step of the cited search, https://github.com/veljjanoski/erdos273: no
covering with distinct moduli `p - 1`, `p ≥ 5` prime, has its lcm in the candidate list `badList`.
Every element of `badList` is below `8000000`, so this is implied by the cited claim and is no
stronger than it. Class HARD: an exhaustive residue assignment search per candidate. -/
theorem leaf_no_cover_bad :
    ∀ S : Finset (ℕ × ℤ), Covers S → Set.InjOn Prod.fst (S : Set (ℕ × ℤ)) →
      (∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) → S.lcm Prod.fst ∉ badList := by
  exact Feed1122Stack.leaf_no_cover_bad_proved

/-- Assembly, sorry free from the two LEAFs: the identical statement of
`Novelty1615.lcm_ge_8000000`. -/
theorem lcm_ge_8000000_proved : LcmBound 5 8000000 := by
  intro S hS hi hp
  by_contra hcon
  push Not at hcon
  have hpos : ∀ s ∈ S, 0 < s.1 := by
    intro s hs
    obtain ⟨p, -, h5, h⟩ := hp s hs
    omega
  have hL : 0 < S.lcm Prod.fst := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨s, hs, h⟩ := Finset.lcm_eq_zero_iff.1 h0 |> fun h => (Set.mem_image _ _ _).1 h
    exact (hpos s hs).ne' h
  have hT : ∀ m ∈ S.image Prod.fst, m ∣ S.lcm Prod.fst ∧
      (m + 1).Prime ∧ 4 ≤ m := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hm
    refine ⟨Finset.dvd_lcm hs, ?_⟩
    obtain ⟨p, hpp, h5, h⟩ := hp s hs
    have e : s.1 + 1 = p := by omega
    refine ⟨by rw [e]; exact hpp, ?_⟩
    omega
  have hsum := one_le_sum_inv hS hpos
  have heq : (∑ s ∈ S, (1 : ℚ) / s.1) = ∑ m ∈ S.image Prod.fst, (1 : ℚ) / m := by
    exact (Finset.sum_image (s := S) (g := Prod.fst)
      (f := fun d : ℕ => (1 : ℚ) / d) hi).symm
  rw [heq] at hsum
  have hsub : S.image Prod.fst ⊆
      (Nat.divisors (S.lcm Prod.fst)).filter (fun m => 4 ≤ m ∧ (m + 1).Prime) := by
    intro m hm
    obtain ⟨hd, hpr, h4⟩ := hT m hm
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hd, hL.ne'⟩, h4, hpr⟩
  have hle : (∑ m ∈ S.image Prod.fst, (1 : ℚ) / m) ≤ admRecip (S.lcm Prod.fst) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact leaf_no_cover_bad S hS hi hp
    (leaf_recip_classification _ hL hcon (hsum.trans hle))

end LeanLab.OpenProblems.Novelty1615.Feed1122Split
