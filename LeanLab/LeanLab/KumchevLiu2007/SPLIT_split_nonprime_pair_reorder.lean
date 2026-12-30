import LeanLab.KumchevLiu2007.SPLIT_nonprime_root_correlation

namespace LeanLab.KumchevLiu2007.Recut932

open MeasureTheory Real Task556a Task556d
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
noncomputable section

/-- LEAF. Step one of the reindexing: unfold the definition of the off
diagonal into the explicit triple sum over translate integers, roots and
erased roots, with the real part on each ordered product. -/
theorem split_nonprime_leaf_unfold_offDiagonal_r8k4 (X H B ε : ℝ) :
    offDiagonal (intervalNumbers X H)
        ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime))
        (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)) =
      ∑ n ∈ intervalNumbers X H,
        ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
          ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
            (primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
              (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                ((n : ℤ) - (r : ℤ)^2))).re := by
  rfl

/-- LEAF. Step two of the reindexing: interchange the outer finite sum over
the translate integers with the finite sum over the nonprime roots, leaving
the erased-root sum in place. -/
theorem split_nonprime_leaf_swap_outer_sum_r8k4 (X H B ε : ℝ) :
    (∑ n ∈ intervalNumbers X H,
        ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
          ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
            (primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
              (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                ((n : ℤ) - (r : ℤ)^2))).re) =
      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
        ∑ n ∈ intervalNumbers X H,
          ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
            (primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
              (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                ((n : ℤ) - (r : ℤ)^2))).re := by
  exact Finset.sum_comm

/-- LEAF. Step three of the reindexing: for each fixed root, interchange the
inner finite sum over the translate integers with the finite sum over the
other erased roots. -/
theorem split_nonprime_leaf_swap_inner_sum_r8k4 (X H B ε : ℝ) (m : ℕ) :
    (∑ n ∈ intervalNumbers X H,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
          (primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
            (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (r : ℤ)^2))).re) =
      ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
        ∑ n ∈ intervalNumbers X H,
          (primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
            (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (r : ℤ)^2))).re := by
  exact Finset.sum_comm

/-- LEAF. Step four of the reindexing: pull the real part out of the finite
sum over the translate integers for each ordered pair of distinct roots. -/
theorem split_nonprime_leaf_real_part_sum_r8k4 (X H B ε : ℝ) (m r : ℕ) :
    (∑ n ∈ intervalNumbers X H,
        primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
          (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
            ((n : ℤ) - (r : ℤ)^2))).re =
      ∑ n ∈ intervalNumbers X H,
        (primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
          (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
            ((n : ℤ) - (r : ℤ)^2))).re := by
  exact Complex.re_sum _ _

/-- Assemble the reindexing from the four leaves: unfold the off diagonal,
interchange the outer and inner finite sums and pull out the real part. -/
theorem split_nonprime_pair_reorder_split (X H B ε : ℝ) :
    offDiagonal (intervalNumbers X H)
        ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime))
        (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)) =
      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime),
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime)).erase m,
          (∑ n ∈ intervalNumbers X H,
            primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
              (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                ((n : ℤ) - (r : ℤ)^2))).re := by
  classical
  rw [split_nonprime_leaf_unfold_offDiagonal_r8k4 X H B ε]
  rw [split_nonprime_leaf_swap_outer_sum_r8k4 X H B ε]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [split_nonprime_leaf_swap_inner_sum_r8k4 X H B ε m]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (split_nonprime_leaf_real_part_sum_r8k4 X H B ε m r).symm

end
end LeanLab.KumchevLiu2007.Recut932
