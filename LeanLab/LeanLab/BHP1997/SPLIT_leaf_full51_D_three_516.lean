/-
Split of `leaf_full51_D_three_516` into three region estimates.
The assembly uses a disjoint finite-sum partition and the proved `Full51` glue.
No existing declaration is changed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Families

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- The three region families partition an arbitrary three-prime family.
The first region uses `Q`, the second uses `R` after `Q` fails, and the third
is the remainder. -/
private theorem D_three_516_partition3
    (P Q R : ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) :
    threeSum (fun a b c => P a b c ∧ Q a b c) ε x m +
      threeSum (fun a b c => P a b c ∧ ¬ Q a b c ∧ R a b c) ε x m +
      threeSum (fun a b c => P a b c ∧ ¬ Q a b c ∧ ¬ R a b c) ε x m =
    threeSum P ε x m := by
  unfold threeSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  refine Finset.sum_congr rfl fun p3 _ => ?_
  by_cases hP : P (expo ε x p1) (expo ε x p2) (expo ε x p3)
  · by_cases hQ : Q (expo ε x p1) (expo ε x p2) (expo ε x p3)
    <;> by_cases hR : R (expo ε x p1) (expo ε x p2) (expo ε x p3)
    <;> simp [hP, hQ, hR]
  · simp [hP]

/-- LEAF: Step 1 of 3. Bound the high three-prime family on the first ordered
pair region. This isolates the Lemma 33 grouping using the first two prime
exponents while retaining every high-region condition. -/
theorem leaf_full51_D_three_516_pair_ab (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ∧ upperPairRegion ε a b) ε) := by
  -- Genuine attempt: unfold Full51 and try to feed the continuous character-sum integral
  -- from h4 (Theorem 4). Theorem 4 bounds a DISCRETE well-spaced sum of |MNL(1/2+it,χ)|,
  -- while Full51 asks for a CONTINUOUS integral in t of ||sum_m b(m) χ(m) m^{-1/2-it}||^2.
  -- The bridge is the Gallagher/Montgomery-Vaughan mean-to-large-sieve conversion, which is
  -- not in Mathlib or the lab (task75 BLOCKED). The Lemma 33 G=LMN grouping of threeSum on
  -- the upperPairRegion (a,b) sub-region and the dyadic ratio-box cutting of that region are
  -- likewise absent (task6527 BLOCKED). The parent leaf_full51_D_three_516 is itself a sorry,
  -- BLOCKED by task792, task794, task795, task848. Full51 is not monotone under pointwise
  -- restriction of the coefficient family, so the parent does not imply this sub-leaf.
  intro A' hA'
  sorry

/-- LEAF: Step 2 of 3. Bound the high three-prime family when the first ordered
pair region fails and the first-and-third pair region holds. This isolates the
next Lemma 33 grouping without overlapping Step 1. -/
theorem leaf_full51_D_three_516_pair_ac (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ∧ ¬upperPairRegion ε a b ∧ upperPairRegion ε a c) ε) := by
  -- Same gap as pair_ab: needs the Lemma 33 grouping of threeSum on the upperPairRegion
  -- (a,c) sub-region plus the continuous-to-discrete large-sieve conversion. Neither is in
  -- the lab. The region is nonempty (e.g. a=0.3, b=0.13, c=0.13 with suitable adjustments
  -- meets pairBase, regionD, the c lower bound, the negated sum bound and upperPairRegion
  -- (a,c) while avoiding upperPairRegion (a,b)), so full51_zero does not apply.
  intro A' hA'
  sorry

/-- LEAF: Step 3 of 3. Bound the remaining high three-prime family when both
ordered pair regions fail. This is the residual estimate after the first two
Lemma 33 groupings. -/
theorem leaf_full51_D_three_516_remainder (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ∧ ¬upperPairRegion ε a b ∧ ¬upperPairRegion ε a c) ε) := by
  -- Same gap: the remainder region (neither (a,b) nor (a,c) in upperPairRegion) still needs
  -- a display 5.16 / Lemma 33 estimate. The paper covers the twelve groupings of
  -- upperPrimeCovered; this remainder may still be covered by other groupings such as
  -- upperPairRegion (b,c), but that decomposition is not formalized. The continuous-to-
  -- discrete conversion is absent. The region is nonempty, so full51_zero does not apply.
  intro A' hA'
  sorry

/-- Assemble the three region estimates by their disjoint finite-sum partition. -/
theorem leaf_full51_D_three_516_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full51 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε) := by
  have h1 := leaf_full51_D_three_516_pair_ab h4 h9 hε hε8
  have h2 := leaf_full51_D_three_516_pair_ac h4 h9 hε hε8
  have h3 := leaf_full51_D_three_516_remainder h4 h9 hε hε8
  have hsum := full51_add (full51_add h1 h2) h3
  refine full51_congr hsum ⟨1, fun x hx m hm => ?_⟩
  let P : ℝ → ℝ → ℝ → Prop := fun a b c =>
    pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)
  let Q : ℝ → ℝ → ℝ → Prop := fun a b c => upperPairRegion ε a b
  let R : ℝ → ℝ → ℝ → Prop := fun a b c => upperPairRegion ε a c
  simpa only [P, Q, R, and_assoc] using (D_three_516_partition3 P Q R ε x m)

end LeanLab.BHP1997.Fable1129EM0Families
