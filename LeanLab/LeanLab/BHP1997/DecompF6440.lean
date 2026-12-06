/-
Split of `Fable1129M1Kept.leaf_kept_D_three_516` into the two disjoint exponent blocks
`c <= 1/8` and `1/8 < c` on the third prime exponent.  The target family splits pointwise:
at each triple of primes the defining if condition is cut on `expo eps x p3 <= 1/8`, and the
two block sums add back to the full sum.  The assembly is proved without a gap from the two
block estimates by the prefix glue `prefix52_add` and `prefix52_congr`, using the pointwise
identity `threeSum_split_block`.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129M1Kept
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
open scoped BigOperators
open MeasureTheory

/-- The three prime sum over a region of exponent triples is the sum of its two blocks at
the third exponent `1/8`: the block `c <= 1/8` plus the block `1/8 < c`.  Pointwise identity
of the coefficient families, proved by the trichotomy on `expo eps x p3` inside the sum. -/
theorem threeSum_split_block (P : ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) :
    threeSum (fun a b c => P a b c ∧ c ≤ 1/8) ε x m
      + threeSum (fun a b c => P a b c ∧ ¬(c ≤ 1/8)) ε x m
      = threeSum P ε x m := by
  unfold threeSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  refine Finset.sum_congr rfl fun p3 _ => ?_
  by_cases h : expo ε x p3 ≤ 1/8 <;> simp [h, and_assoc]

/-- LEAF: the low block of the three prime sum over D: the estimate of the target family cut
to the third prime exponent at most `1/8`, the thin sliver where the third exponent sits at
the bottom of its range just above the sieve cutoff.  This is the first of the two exponent
blocks of the argument; the full family is the disjoint union of this block and the upper
block.  A feasible sample is `eps = 1/1000`, `(a, b, c) = (13/50, 3/20, 1/8)`. -/
theorem leaf_F6440_three_516_low (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ∧ c ≤ 1/8) ε) := by
  sorry

/-- LEAF: the upper block of the three prime sum over D: the estimate of the target family cut
to the third prime exponent above `1/8`, the bulk of the family where the third exponent is
away from the bottom of its range.  This is the second of the two exponent blocks; with the
low block it partitions the family, since every third exponent is on one side of `1/8`.
A feasible sample is `eps = 1/1000`, `(a, b, c) = (1/4, 3/20, 7/50)`. -/
theorem leaf_F6440_three_516_upper (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ∧ ¬(c ≤ 1/8)) ε) := by
  sorry

/-- The complete three prime estimate over D is assembled from its low and upper exponent
blocks: add the two block estimates with the prefix glue and rewrite each coefficient by the
pointwise block identity `threeSum_split_block`. -/
theorem leaf_kept_D_three_516_F6440 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Prefix52 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε) := by
  have hlow := leaf_F6440_three_516_low h4 h9 hε hε8
  have hupper := leaf_F6440_three_516_upper h4 h9 hε hε8
  have hadd := prefix52_add hlow hupper
  exact prefix52_congr hadd ⟨0, fun x _ m _ => threeSum_split_block _ ε x m⟩

end LeanLab.BHP1997.Fable1129M1Kept
