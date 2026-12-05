/-
SPLIT of `Fable1129EM0Families.leaf_full51_D_sieve`.

The family over region D is separated into its lower and upper exponent halves at the
first exponent `1/4`. The coefficient identity is proved here. The two mean square estimates
remain as LEAF statements for separate workers.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Families

namespace LeanLab.BHP1997.Fable1129EM0Families

open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- The coefficient over region D is the sum of its lower and upper exponent halves. This is
a pointwise divisor sum identity. -/
theorem twoSieve_D_split {ε x : ℝ} (m : ℕ) :
    twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε x m =
      twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b ∧ a ≤ 1 / 4) ε x m +
        twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b ∧ ¬(a ≤ 1 / 4)) ε x m := by
  unfold twoSieve
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p1 hp1
  apply Finset.sum_congr rfl
  intro p2 hp2
  by_cases hD : pairBase ε (expo ε x p1) (expo ε x p2) ∧
      regionD ε (expo ε x p1) (expo ε x p2)
  · by_cases hlow : expo ε x p1 ≤ 1 / 4
    · have hL : pairBase ε (expo ε x p1) (expo ε x p2) ∧
          regionD ε (expo ε x p1) (expo ε x p2) ∧ expo ε x p1 ≤ 1 / 4 :=
        ⟨hD.1, hD.2, hlow⟩
      have hU : pairBase ε (expo ε x p1) (expo ε x p2) ∧
          regionD ε (expo ε x p1) (expo ε x p2) ∧ ¬(expo ε x p1 ≤ 1 / 4) :=
        ⟨hD.1, hD.2, by simp [hlow]⟩
      simp [hD, hL, hU]
    · have hL : pairBase ε (expo ε x p1) (expo ε x p2) ∧
          regionD ε (expo ε x p1) (expo ε x p2) ∧ expo ε x p1 ≤ 1 / 4 :=
        ⟨hD.1, hD.2, by simp [hlow]⟩
      have hU : pairBase ε (expo ε x p1) (expo ε x p2) ∧
          regionD ε (expo ε x p1) (expo ε x p2) ∧ ¬(expo ε x p1 ≤ 1 / 4) :=
        ⟨hD.1, hD.2, hlow⟩
      simp [hD, hL, hU]
  · have hL : ¬(pairBase ε (expo ε x p1) (expo ε x p2) ∧
        regionD ε (expo ε x p1) (expo ε x p2) ∧ expo ε x p1 ≤ 1 / 4) := by
      simp [hD]
    have hU : ¬(pairBase ε (expo ε x p1) (expo ε x p2) ∧
        regionD ε (expo ε x p1) (expo ε x p2) ∧ ¬(expo ε x p1 ≤ 1 / 4)) := by
      simp [hD]
    simp [hD, hL, hU]

/-- LEAF: The mean square estimate on the lower exponent half of region D, where the first
prime exponent is at most one quarter. -/
theorem leaf_full51_D_sieve_lower
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b ∧ a ≤ 1 / 4) ε) := by
  sorry

/-- LEAF: The mean square estimate on the upper exponent half of region D, where the first
prime exponent is greater than one quarter. -/
theorem leaf_full51_D_sieve_upper
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b ∧ ¬(a ≤ 1 / 4)) ε) := by
  sorry

/-- The mean square estimate over region D follows from the two exponent half estimates and
the proved coefficient identity. -/
theorem leaf_full51_D_sieve_F6411
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε) := by
  have hlower := leaf_full51_D_sieve_lower h4 h9 hε hε8
  have hupper := leaf_full51_D_sieve_upper h4 h9 hε hε8
  have hsum := full51_add hlower hupper
  apply full51_congr hsum
  refine ⟨0, ?_⟩
  intro x hx m hm
  exact twoSieve_D_split ε x m

end LeanLab.BHP1997.Fable1129EM0Families
