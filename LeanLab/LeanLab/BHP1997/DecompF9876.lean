/-
SPLIT of `Fable1129M1Kept.leaf_kept_two_lemma35_Q1` for FREE-nv-2 task9876.

The Q1 two-prime family is decomposed by one Buchstab step. The first term is a
sieve family and the second term is a three-prime family. The two estimates and
the pointwise decomposition are isolated as LEAF lemmas. The assembly has the
target statement and contains no sorry.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129M1Kept

open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
open scoped BigOperators
open MeasureTheory

/-- LEAF: One Buchstab step splits the Q1 two-prime sum into the Q1 sieve sum minus the
three-prime sum whose third exponent is at least the sieve cutoff. The identity holds on
the right interval once the height is at least one. -/
theorem LEAF_Q1_Buchstab_identity {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
        ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m =
      twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
        ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m -
      threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧
        ¬upperPairRegion ε a b ∧ regionQ1 ε a b ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε x m := by
  refine ⟨1, fun x hx m hm => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hmpos : 0 < m := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  unfold twoSum twoSieve threeSum
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_⟩
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      pairBase ε (expo ε x p1) (expo ε x p2) ∧
      (¬regionD ε (expo ε x p1) (expo ε x p2) ∧
       ¬upperPairRegion ε (expo ε x p1) (expo ε x p2) ∧
       regionQ1 ε (expo ε x p1) (expo ε x p2))
  · rw [if_pos hc, if_pos hc]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
    obtain ⟨hb1, -, -⟩ := id h5
    rw [buchstab_reindex m (p1 * p2) p2
      (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) hmpos h4
      ((c_le_expo_iff hε.le hx1 h2.pos _).mp hb1)]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrpos : 0 < r := Nat.pos_of_mem_divisors hr
    refine ite_iff_congr ?_ _
    constructor
    · rintro ⟨g1, g2, g3, g4⟩
      exact ⟨h1, h2, g1, h3, g3, g4, h5, h6,
        (c_le_expo_iff hε.le hx1 hrpos _).mpr g2⟩
    · rintro ⟨-, -, g1, -, g3, g4, -, -, g2⟩
      exact ⟨g1, (c_le_expo_iff hε.le hx1 hrpos _).mp g2, g3, g4⟩
  · rw [if_neg hc, if_neg hc, Finset.sum_eq_zero]
    · simp
    · intro r _
      rw [if_neg]
      rintro ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
      exact hc ⟨g1, g2, g4, (Dvd.intro r rfl).trans g6, g7, g8, g9⟩

/-- LEAF: The Q1 sieve part obtained by the Buchstab step has the uniform prefix bound.
This is the sieve estimate for the region Q1. -/
theorem LEAF_Q1_sieve_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε) := by
  sorry

/-- LEAF: The three-prime part obtained by the Buchstab step has the uniform prefix bound.
The third prime has exponent at least the sieve cutoff, and the first two exponents remain
in Q1. -/
theorem LEAF_Q1_threeSum_prefix (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε) := by
  sorry

/-- Assembly of the Q1 prefix bound from the Buchstab identity and the two part estimates. -/
theorem leaf_kept_two_lemma35_Q1_F9876 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε) := by
  have hs := LEAF_Q1_sieve_prefix h4 h9 hε hε8
  have ht := LEAF_Q1_threeSum_prefix h4 h9 hε hε8
  have hd := prefix52_add hs (prefix52_neg ht)
  obtain ⟨X, hX⟩ := LEAF_Q1_Buchstab_identity hε hε8
  exact prefix52_congr hd ⟨X, hX⟩

end LeanLab.BHP1997.Fable1129M1Kept
