/-
Decomposition of `Fable1129M1Kept.leaf_kept_two_lemma35_Q2` for FREE-nv-9 task9883.

The argument follows page 50 of P0069.  The third prime sum in the repaired Q2 region is first
split by Buchstab's identity into the sieve term and the three prime term.  The two analytic
estimates are separate LEAFs.  The assembly below has no `sorry`.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129M1Kept

open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
open scoped BigOperators
open MeasureTheory

/-- LEAF: The Buchstab identity splits each coefficient of the repaired Q2 two prime sum into
the sieve coefficient and the three prime coefficient with the new prime exponent at least
`c1`.  This is one coefficient identity. -/
theorem leaf_q2_buchstab_identity {ε x : ℝ} {m : ℕ} (hx : 1 ≤ x) :
    twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m =
    twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m -
    threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε x m := by
  sorry

/-- LEAF: The sieve part of the repaired Q2 two prime sum satisfies the uniform prefix mean
square estimate in display 5.2.  This is one family estimate after the Buchstab split. -/
theorem leaf_q2_sieve_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  sorry

/-- LEAF: The three prime part of the repaired Q2 two prime sum satisfies the uniform prefix
mean square estimate in display 5.2.  The third exponent is at least `c1`.  This is one family
estimate after the Buchstab split. -/
theorem leaf_q2_three_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε) := by
  sorry

/-- The repaired Q2 two prime family has the uniform prefix mean square estimate in display
5.2.  The proof is the Buchstab coefficient identity followed by the two family estimates and
the sign and addition rules for `Prefix52`. -/
theorem leaf_kept_two_lemma35_Q2_F9883 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  have hsieve := leaf_q2_sieve_prefix h4 h9 hε hε8
  have hthree := leaf_q2_three_prefix h4 h9 hε hε8
  have hsum := prefix52_add hsieve (prefix52_neg hthree)
  refine prefix52_congr hsum ⟨1, ?_⟩
  intro x hx m hm
  exact (leaf_q2_buchstab_identity hx).symm

end LeanLab.BHP1997.Fable1129M1Kept
