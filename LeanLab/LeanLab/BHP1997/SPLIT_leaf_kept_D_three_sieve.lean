/-
Split of `leaf_kept_D_three_sieve` into three disjoint ordered-pair region estimates.
The assembly uses the disjoint partition of the three-prime sieve family by the first
two ordered pair regions and the proved `Prefix52` glue. No existing declaration is
changed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129M1Kept
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
open scoped BigOperators
open MeasureTheory

/-- The three ordered-pair region families partition an arbitrary three-prime sieve
family. The first region uses `upperPairRegion` on `(a, b)`, the second uses it on
`(a, c)` after the first fails, and the third is the remainder. -/
private theorem D_three_sieve_partition3
    (P Q R : ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) :
    threeSieve (fun a b c => P a b c ∧ Q a b c) ε x m +
      threeSieve (fun a b c => P a b c ∧ ¬ Q a b c ∧ R a b c) ε x m +
      threeSieve (fun a b c => P a b c ∧ ¬ Q a b c ∧ ¬ R a b c) ε x m =
    threeSieve P ε x m := by
  unfold threeSieve
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  refine Finset.sum_congr rfl fun p3 _ => ?_
  by_cases hP : P (expo ε x p1) (expo ε x p2) (expo ε x p3)
  · by_cases hQ : Q (expo ε x p1) (expo ε x p2) (expo ε x p3)
    <;> by_cases hR : R (expo ε x p1) (expo ε x p2) (expo ε x p3)
    <;> simp [hP, hQ, hR]
  · simp [hP]

/-- LEAF: Step 1 of 3. Bound the low three-prime sieve family on the first ordered
pair region, where the first two prime exponents lie in `upperPairRegion`. This
isolates the first grouping estimate while retaining every low-region condition. -/
theorem leaf_kept_D_three_sieve_pair_ab (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ upperPairRegion ε a b) ε) := by
  sorry

/-- LEAF: Step 2 of 3. Bound the low three-prime sieve family when the first ordered
pair region fails and the first-and-third pair region holds. This isolates the second
grouping estimate without overlapping Step 1. -/
theorem leaf_kept_D_three_sieve_pair_ac (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ ¬upperPairRegion ε a b ∧ upperPairRegion ε a c) ε) := by
  sorry

/-- LEAF: Step 3 of 3. Bound the remaining low three-prime sieve family when both
ordered pair regions fail. This is the residual estimate after the first two grouping
estimates and completes the partition of the target region. -/
theorem leaf_kept_D_three_sieve_remainder (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ ¬upperPairRegion ε a b ∧ ¬upperPairRegion ε a c) ε) := by
  sorry

/-- Assemble the three region estimates by their disjoint finite-sum partition. -/
theorem leaf_kept_D_three_sieve_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  have h1 := leaf_kept_D_three_sieve_pair_ab h4 h9 hε hε8
  have h2 := leaf_kept_D_three_sieve_pair_ac h4 h9 hε hε8
  have h3 := leaf_kept_D_three_sieve_remainder h4 h9 hε hε8
  have hsum := prefix52_add (prefix52_add h1 h2) h3
  refine prefix52_congr hsum ⟨0, fun x hx m hm => ?_⟩
  let P : ℝ → ℝ → ℝ → Prop := fun a b c =>
    pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε
  let Q : ℝ → ℝ → ℝ → Prop := fun a b c => upperPairRegion ε a b
  let R : ℝ → ℝ → ℝ → Prop := fun a b c => upperPairRegion ε a c
  simpa only [P, Q, R, and_assoc] using (D_three_sieve_partition3 P Q R ε x m)

end LeanLab.BHP1997.Fable1129M1Kept
