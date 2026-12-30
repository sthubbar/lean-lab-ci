import LeanLab.KumchevLiu2007.SPLIT_prime_root_correlation

namespace LeanLab.KumchevLiu2007.Recut932

open MeasureTheory Real Task556a Task556d
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
noncomputable section

/-- LEAF: unfold the off diagonal into the triple sum over the translate set and
the ordered distinct root pairs, keeping the real part inside the sums. -/
theorem leaf_offDiagonal_unfold (s roots : Finset ℕ) (c : ℕ → ℕ → ℂ) :
    offDiagonal s roots c =
      ∑ n ∈ s, ∑ m ∈ roots, ∑ r ∈ roots.erase m,
        (c n m * (starRingEnd ℂ) (c n r)).re := by
  rfl

/-- LEAF: interchange the outer translate sum with the root sum in the triple
sum. -/
theorem leaf_sum_comm_nm (s roots : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ n ∈ s, ∑ m ∈ roots, ∑ r ∈ roots.erase m, f n m r) =
      ∑ m ∈ roots, ∑ n ∈ s, ∑ r ∈ roots.erase m, f n m r := by
  rw [Finset.sum_comm]

/-- LEAF: for each fixed first root, interchange the translate sum with the
distinct second root sum. -/
theorem leaf_sum_comm_nr (s roots : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ m ∈ roots, ∑ n ∈ s, ∑ r ∈ roots.erase m, f n m r) =
      ∑ m ∈ roots, ∑ r ∈ roots.erase m, ∑ n ∈ s, f n m r := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]

/-- LEAF: move the real part outside the translate sum on each ordered distinct
root pair. -/
theorem leaf_realpart_sum (s roots : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    (∑ m ∈ roots, ∑ r ∈ roots.erase m, ∑ n ∈ s, (f n m r).re) =
      ∑ m ∈ roots, ∑ r ∈ roots.erase m, (∑ n ∈ s, f n m r).re := by
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (Complex.re_sum s (fun n => f n m r)).symm

/-- Assembly of the pair reindexing from the four generic leaves. -/
theorem split_prime_pair_reorder_k9v4_split (X H B ε : ℝ) :
    offDiagonal (intervalNumbers X H)
        ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime)
        (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)) =
      ∑ m ∈ (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime,
        ∑ r ∈ ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime).erase m,
          (∑ n ∈ intervalNumbers X H,
            primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2) *
              (starRingEnd ℂ) (primeMinor X (windowY X ε) H (Real.log X ^ B)
                ((n : ℤ) - (r : ℤ)^2))).re := by
  classical
  let roots : Finset ℕ := (roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime
  let c : ℕ → ℕ → ℂ := fun n m =>
    primeMinor X (windowY X ε) H (Real.log X ^ B) ((n : ℤ) - (m : ℤ)^2)
  change offDiagonal (intervalNumbers X H) roots c =
    ∑ m ∈ roots, ∑ r ∈ roots.erase m,
      (∑ n ∈ intervalNumbers X H, c n m * (starRingEnd ℂ) (c n r)).re
  calc
    offDiagonal (intervalNumbers X H) roots c
        = ∑ n ∈ intervalNumbers X H, ∑ m ∈ roots, ∑ r ∈ roots.erase m,
            (c n m * (starRingEnd ℂ) (c n r)).re :=
          leaf_offDiagonal_unfold (intervalNumbers X H) roots c
    _ = ∑ m ∈ roots, ∑ n ∈ intervalNumbers X H, ∑ r ∈ roots.erase m,
            (c n m * (starRingEnd ℂ) (c n r)).re :=
          leaf_sum_comm_nm (intervalNumbers X H) roots
            (fun n m r => (c n m * (starRingEnd ℂ) (c n r)).re)
    _ = ∑ m ∈ roots, ∑ r ∈ roots.erase m, ∑ n ∈ intervalNumbers X H,
            (c n m * (starRingEnd ℂ) (c n r)).re :=
          leaf_sum_comm_nr (intervalNumbers X H) roots
            (fun n m r => (c n m * (starRingEnd ℂ) (c n r)).re)
    _ = ∑ m ∈ roots, ∑ r ∈ roots.erase m,
            (∑ n ∈ intervalNumbers X H, c n m * (starRingEnd ℂ) (c n r)).re :=
          leaf_realpart_sum (intervalNumbers X H) roots
            (fun n m r => c n m * (starRingEnd ℂ) (c n r))

end
end LeanLab.KumchevLiu2007.Recut932
