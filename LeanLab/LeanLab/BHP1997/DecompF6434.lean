/-
Decomposition of `leaf_full51_two_lemma35_Q2`.

The argument first decomposes the remaining factor in the Q2 family. Buchstab's identity
replaces it by an upper roughness term and a three prime term. The upper roughness term is
handled by the sieve estimate. The three prime term is handled by the P2 exponent window.

The two analytic leaves remain open. The Buchstab identity, both endpoint inequalities, and
the assembly are proved.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Families
import LeanLab.BHP1997.Lemma35

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- LEAF: The Buchstab step replaces the rough cofactor in the Q2 family by an upper rough
cofactor minus the three prime cofactor. The identity is pointwise in the integer being
summed. The small case is one positive integer with no prime divisors, where all three sums
are zero. -/
theorem leaf_full51_two_lemma35_Q2_buchstab_F6434 {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 0 < m) :
    twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m =
    twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m -
    threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε x m := by
  unfold twoSum twoSieve threeSum
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      pairBase ε (expo ε x p1) (expo ε x p2) ∧
      ¬regionD ε (expo ε x p1) (expo ε x p2) ∧
      ¬upperPairRegion ε (expo ε x p1) (expo ε x p2) ∧
      ¬regionQ1 ε (expo ε x p1) (expo ε x p2) ∧
      regionQ2 ε (expo ε x p1) (expo ε x p2)
  · rw [if_pos hc, if_pos hc]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
    obtain ⟨hb1, -, -⟩ := id h5
    rw [buchstab_reindex m (p1 * p2) p2
      (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) hm h4
      ((c_le_expo_iff hε.le hx h2.pos _).mp hb1)]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrpos := Nat.pos_of_mem_divisors hr
    refine ite_iff_congr ?_ _
    constructor
    · rintro ⟨g1, g2, g3, g4⟩
      exact ⟨h1, h2, g1, h3, g3, g4, h5, h6, h7, h8,
        (c_le_expo_iff hε.le hx hrpos _).mpr g2⟩
    · rintro ⟨-, -, g1, -, g3, g4, -, -, g2⟩
      exact ⟨g1, (c_le_expo_iff hε.le hx hrpos _).mp g2, g3, g4⟩
  · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩),
    Finset.sum_eq_zero]
    · simp
    · intro r _
      rw [if_neg]
      rintro ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
      exact hc ⟨g1, g2, g4, (Dvd.intro r rfl).trans g6, g7, g8, g9⟩

/-- LEAF: The lower endpoint of the P2 exponent window is valid in the Q2 region. If the
third exponent is at least c1 and does not exceed the second exponent, then the grouped
exponent lies between minus theta2 plus epsilon and theta2 minus epsilon. The small case
takes all three exponents equal to c1. -/
theorem leaf_Q2_P2_lower_F6434 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10 ^ 8)
    {a b c : ℝ}
    (hQ : pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b)
    (hc : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) (hcb : c ≤ b) :
    -(2*(1/16-1/10^5)) + ε ≤ 4 * (a + b) + c - 2 := by
  have hq := hQ.2.2.2.2
  exact LeanLab.BHP1997.Lemma35.Q2_low (b1 := a) (b2 := b) (b3 := c)
    (th2 := 2*(1/16-1/10^5))
    (c1 := (1+7*(2*(1/16-1/10^5)))/15-ε) ε hε.le hc hq.2.2

/-- LEAF: The upper endpoint of the P2 exponent window is valid in the repaired Q2 region.
If the third exponent does not exceed the second exponent, then the grouped exponent is at
most theta2 minus epsilon. The small case takes the second and third exponents equal. -/
theorem leaf_Q2_P2_upper_F6434 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10 ^ 8)
    {a b c : ℝ}
    (hQ : pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b)
    (hcb : c ≤ b) :
    4 * (a + b) + c - 2 ≤ 2*(1/16-1/10^5) - ε := by
  have hq := hQ.2.2.2.2
  exact LeanLab.BHP1997.Lemma35.Q2_repair (b1 := a) (b2 := b) (b3 := c)
    (th2 := 2*(1/16-1/10^5)) (ε := ε) hcb hq.2.1

/-- LEAF: The sieve estimate controls the upper rough cofactor in the Q2 family. This leaf
contains the two prime sum after Buchstab's step and has no three prime term. The first
test case is the empty sum, and the last test case is the upper endpoint of Q2. -/
theorem leaf_full51_twoSieve_Q2_F6434 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10 ^ 8) :
    Full51 ε (twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  sorry

/-- LEAF: The P2 window estimate controls the three prime cofactor in the Q2 family. The
two endpoint leaves give the exact exponent interval needed after grouping the first two
prime factors. The first test case is the empty sum, and the last test case has the third
exponent equal to the second exponent. -/
theorem leaf_full51_threeSum_Q2_F6434 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10 ^ 8)
    (hlow : ∀ a b c : ℝ,
      (pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
        ¬regionQ1 ε a b ∧ regionQ2 ε a b) →
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c → c ≤ b →
      -(2*(1/16-1/10^5)) + ε ≤ 4 * (a + b) + c - 2)
    (hhigh : ∀ a b c : ℝ,
      (pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
        ¬regionQ1 ε a b ∧ regionQ2 ε a b) → c ≤ b →
      4 * (a + b) + c - 2 ≤ 2*(1/16-1/10^5) - ε) :
    Full51 ε (threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε) := by
  sorry

/-- The Q2 full sum is assembled from the upper rough term and the three prime term by
Buchstab's identity. The sign of the three prime term and equality of coefficients are
handled by the existing linear glue. -/
theorem leaf_full51_two_lemma35_Q2_F6434 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  have hlow := leaf_Q2_P2_lower_F6434 hε hε8
  have hhigh := leaf_Q2_P2_upper_F6434 hε hε8
  have hsieve := leaf_full51_twoSieve_Q2_F6434 h4 h9 hε hε8
  have hthree := leaf_full51_threeSum_Q2_F6434 h4 h9 hε hε8 hlow hhigh
  have hsum := full51_add hsieve (full51_neg hthree)
  refine full51_congr hsum ⟨1, fun x hx m hm => ?_⟩
  have hmpos : 0 < m := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  have hid := leaf_full51_two_lemma35_Q2_buchstab_F6434 hε (le_trans (by norm_num) hx) hmpos
  calc
    twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m +
        (-threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧
          ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b ∧
          (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε x m) =
        twoSieve (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
          ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m -
        threeSum (fun a b c => pairBase ε a b ∧ ¬regionD ε a b ∧
          ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b ∧
          (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε x m := by ring
    _ = twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε x m := eq.symm hid

/-- The assembly has exactly the type of the source theorem. -/
example : type_of% @leaf_full51_two_lemma35_Q2_F6434 =
    type_of% @leaf_full51_two_lemma35_Q2 := rfl

end LeanLab.BHP1997.Fable1129EM0Families
