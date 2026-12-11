/-
Split of `Fable1129M1Kept.leaf_kept_two_lemma33`, task FREE-or-2 task6449.

The target is display 5.2 of page 43, uniform in the prefix cut, for the part of the third sum
of 5.15 with `(β1, β2)` in `upperPairRegion` and outside D. The region `upperPairRegion` is the
union of the three alternatives R, P1, P2 of page 48. This file cuts the target into the three
region pieces, one identity that reassembles the two prime sum from the three disjoint pieces,
and one assembly that chains them with `prefix52_add` and `prefix52_congr`.

The three region pieces are LEAF lemmas and stay open. The identity is a finite double sum and
is a LEAF. The assembly `leaf_kept_two_lemma33_F6449` has the exact statement of the target and
no sorry.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129M1Kept
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
open scoped BigOperators
open MeasureTheory

/-! ### The three region pieces of the two prime sum over `upperPairRegion` -/

/-- LEAF: the part of the two prime sum of 5.15 with `(β1, β2)` in the first alternative R of
page 48, that is `2 β2 - θ2 + ε ≤ β1 ≤ (36 θ2 - 2)/11 - ε`, and outside D. This is one of the
three disjoint pieces of the target region. -/
theorem leaf_F6449_region_R (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b ∧
      (2*b-(2*(1/16-1/10^5))+ε ≤ a ∧ a ≤ (36*(2*(1/16-1/10^5))-2)/11-ε)) ε) := by
  sorry

/-- LEAF: the part of the two prime sum of 5.15 with `(β1, β2)` in the second alternative P1 of
page 48, that is `|4 β1 + 3 β2 - 2| ≤ θ2 - ε` and not in R, and outside D. This is the second of
the three disjoint pieces of the target region. -/
theorem leaf_F6449_region_P1 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b ∧
      ¬(2*b-(2*(1/16-1/10^5))+ε ≤ a ∧ a ≤ (36*(2*(1/16-1/10^5))-2)/11-ε) ∧
      |4*a+3*b-2| ≤ 2*(1/16-1/10^5)-ε) ε) := by
  sorry

/-- LEAF: the part of the two prime sum of 5.15 with `(β1, β2)` in the third alternative P2 of
page 48, that is `|4 β1 + β2 - 2| ≤ θ2 - ε` and not in R or P1, and outside D. This is the third
of the three disjoint pieces of the target region. -/
theorem leaf_F6449_region_P2 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b ∧
      ¬(2*b-(2*(1/16-1/10^5))+ε ≤ a ∧ a ≤ (36*(2*(1/16-1/10^5))-2)/11-ε) ∧
      ¬(|4*a+3*b-2| ≤ 2*(1/16-1/10^5)-ε) ∧ |4*a+b-2| ≤ 2*(1/16-1/10^5)-ε) ε) := by
  sorry

/-! ### The reassembly identity -/

/-- LEAF: the two prime sum over `upperPairRegion` is the sum of the three disjoint region pieces
R, P1, P2, pointwise in the cut and the cofactor. The indicator of a disjoint union is the sum of
the indicators, so the double sum splits. -/
theorem twoSum_F6449_upperPairRegion_split {ε x : ℝ} (m : ℕ) :
    twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b) ε x m =
      twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b ∧
        (2*b-(2*(1/16-1/10^5))+ε ≤ a ∧ a ≤ (36*(2*(1/16-1/10^5))-2)/11-ε)) ε x m +
      twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b ∧
        ¬(2*b-(2*(1/16-1/10^5))+ε ≤ a ∧ a ≤ (36*(2*(1/16-1/10^5))-2)/11-ε) ∧
        |4*a+3*b-2| ≤ 2*(1/16-1/10^5)-ε) ε x m +
      twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b ∧
        ¬(2*b-(2*(1/16-1/10^5))+ε ≤ a ∧ a ≤ (36*(2*(1/16-1/10^5))-2)/11-ε) ∧
        ¬(|4*a+3*b-2| ≤ 2*(1/16-1/10^5)-ε) ∧ |4*a+b-2| ≤ 2*(1/16-1/10^5)-ε) ε x m := by
  sorry

/-! ### The assembly -/

/-- The target of task FREE-or-2 task6449, proved from the three region leaves and the reassembly
identity, with no sorry. -/
theorem leaf_kept_two_lemma33_F6449 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b) ε) := by
  refine prefix52_congr
    (prefix52_add
      (prefix52_add (leaf_F6449_region_R h4 h9 hε hε8) (leaf_F6449_region_P1 h4 h9 hε hε8))
      (leaf_F6449_region_P2 h4 h9 hε hε8)) ?_
  refine ⟨0, fun x _ m _ => ?_⟩
  exact (twoSum_F6449_upperPairRegion_split m).symm

end LeanLab.BHP1997.Fable1129M1Kept