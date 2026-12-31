/-
Split of the S-basis failure statement in Statements.lean.
The failure list of the run from seed 1 is cut into four consecutive stages
up to 10 ^ 7; each stage records that no new failure is appended.
-/
import LeanLab.SteinStein1965.Statements

namespace LeanLab.SteinStein1965

/-- LEAF. Base stage: up to 10 ^ 3 the S-algorithm from seed 1 records no failures. -/
theorem leaf_failures_base :
    (sAlg (primeA 1) 1 (nextA 1) (10 ^ 3)).2 = [] := by
  sorry

/-- LEAF. First extension stage: moving the upper limit from 10 ^ 3 to 10 ^ 5 appends no failure. -/
theorem leaf_failures_stage1 :
    (sAlg (primeA 1) 1 (nextA 1) (10 ^ 5)).2 =
      (sAlg (primeA 1) 1 (nextA 1) (10 ^ 3)).2 := by
  sorry

/-- LEAF. Second extension stage: moving the upper limit from 10 ^ 5 to 10 ^ 6 appends no failure. -/
theorem leaf_failures_stage2 :
    (sAlg (primeA 1) 1 (nextA 1) (10 ^ 6)).2 =
      (sAlg (primeA 1) 1 (nextA 1) (10 ^ 5)).2 := by
  sorry

/-- LEAF. Third extension stage: moving the upper limit from 10 ^ 6 to 10 ^ 7 appends no failure. -/
theorem leaf_failures_stage3 :
    (sAlg (primeA 1) 1 (nextA 1) (10 ^ 7)).2 =
      (sAlg (primeA 1) 1 (nextA 1) (10 ^ 6)).2 := by
  sorry

/-- The split statement, assembled from the four stage identities by transitivity. -/
theorem sBasis1_cited_split : SBasisClaim1 := by
  unfold SBasisClaim1 sPrime
  exact Eq.trans leaf_failures_stage3
    (Eq.trans leaf_failures_stage2 (Eq.trans leaf_failures_stage1 leaf_failures_base))

end LeanLab.SteinStein1965
