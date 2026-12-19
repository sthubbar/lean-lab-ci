import LeanLab.OpenProblems.CoveringCandidatesBatch1
import LeanLab.OpenProblems.CoveringCandidatesBatch2
import LeanLab.OpenProblems.CoveringCandidatesBatch3
import LeanLab.OpenProblems.CoveringCandidatesBatch4
import LeanLab.OpenProblems.CoveringCandidatesBatch5
import LeanLab.OpenProblems.CoveringCandidatesBatch6
import LeanLab.OpenProblems.CoveringCandidatesBatch7
import LeanLab.OpenProblems.CoveringCandidatesBatch8
import LeanLab.OpenProblems.CoveringCandidatesBatch9
import LeanLab.OpenProblems.CoveringCandidates7207200
import LeanLab.OpenProblems.ReciprocalCandidates

/-!
# Checked residue assignments for the Erdős 273 candidate periods

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.
The source is the public search update of 28 September 2026.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.CoveringCandidates

open LeanLab.OpenProblems.CoveringQuotientCertificate
open LeanLab.OpenProblems.ReciprocalCandidates
open LeanLab.OpenProblems.Feed1122DecompJ1235Split
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def checkedPeriodBatches : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  coveringPeriodBatch1 ++ coveringPeriodBatch2 ++ coveringPeriodBatch3 ++ coveringPeriodBatch4 ++ coveringPeriodBatch5 ++ coveringPeriodBatch6 ++ coveringPeriodBatch7 ++ coveringPeriodBatch8 ++ coveringPeriodBatch9 ++
    [⟨[7207200], by simpa using cover7207200_checked⟩]

private def checkedPeriods : List ℕ := checkedPeriodBatches.flatMap Subtype.val

private theorem check_of_mem_checkedPeriods {L : ℕ} (hL : L ∈ checkedPeriods) :
    checkCoveringLCM L = true := by
  obtain ⟨periods, _, hL⟩ := List.mem_flatMap.mp hL
  exact List.all_eq_true.mp periods.property L hL

/-- Multiply a period by powers of two while keeping it below eight million. -/
def liftCandidatePeriod (L : ℕ) : ℕ := L * 2 ^ Nat.log 2 (7999999 / L)

private theorem allCandidatePeriodsLift :
    candidates.all (fun L => checkedPeriods.contains (liftCandidatePeriod L)) = true := by
  decide +kernel

theorem check_lifted_candidate {L : ℕ} (hL : L ∈ candidates) :
    checkCoveringLCM (liftCandidatePeriod L) = true :=
  check_of_mem_checkedPeriods (List.contains_iff_mem.mp (List.all_eq_true.mp allCandidatePeriodsLift L hL))

open LeanLab.OpenProblems.Erdos273

/-- LEAF: the covering search step of the forum thread 273 search, no covering with distinct moduli
`p - 1`, `p ≥ 5` prime, has its lcm in the candidate list. Class HARD, an exhaustive covering search over
828 lcm values, reported in the thread as an unrefereed computer search. -/
theorem leaf_no_cover_at_candidates {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    S.lcm Prod.fst ∉ candidates := by
  intro hC
  let L := S.lcm Prod.fst
  let M := liftCandidatePeriod L
  have hmod : ∀ s ∈ S, (s.1 + 1).Prime ∧ 4 ≤ s.1 := by
    intro s hs
    obtain ⟨p, hpp, hp5, hform⟩ := hp s hs
    have heq : s.1 + 1 = p := by omega
    exact ⟨heq.symm ▸ hpp, by omega⟩
  have hdiv : ∀ s ∈ S, s.1 ∣ L := fun _ hs => Finset.dvd_lcm hs
  have hL : L ≠ 0 := by
    intro hz
    obtain ⟨s, hs, hzero⟩ := Finset.lcm_eq_zero_iff.1 hz |> fun h => (Set.mem_image _ _ _).1 h
    exact (by have := (hmod s hs).2; omega : s.1 ≠ 0) hzero
  have hLM : L ∣ M := dvd_mul_right _ _
  have hM : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero hL) (by positivity)
  have heven : 2 ∣ M := by
    obtain ⟨s, hs, _⟩ := hS 0
    have he := (hmod s hs).1.eq_two_or_odd.resolve_left (by have := (hmod s hs).2; omega)
    have ht : 2 ∣ s.1 := by omega
    exact ht.trans ((hdiv s hs).trans hLM)
  exact CoveringQuotientCertificate.not_covers_of_checkCoveringLCM hM heven hi
    (fun s hs => (hdiv s hs).trans hLM) hmod (check_lifted_candidate hC) hS

end LeanLab.OpenProblems.CoveringCandidates
