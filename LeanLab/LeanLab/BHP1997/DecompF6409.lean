import LeanLab.BHP1997.Fable1129EM0Cut
import LeanLab.BHP1997.Fable1129EM0Families

namespace LeanLab.BHP1997.DecompF6409
open Classical Complex DecompC165b LowerShortC165
open LeanLab.BHP1997.Fable1129EM0Count
open LeanLab.BHP1997.Fable1129EM0Families
open LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators FourierTransform
open MeasureTheory

/-- LEAF: the first family in the decomposition of the raw coefficient is the rough sieve
family. This is the full sum estimate for that single signed family. -/
theorem leaf_F6409_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) := by
  sorry

/-- LEAF: the second family in the decomposition of the raw coefficient is the single prime
sieve family. This is the full sum estimate for that family before its sign is applied. -/
theorem leaf_F6409_prime_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (oneSieve ε) := by
  sorry

/-- LEAF: the third family in the decomposition of the raw coefficient is the two-prime sum
in the first exponent region. This is the full sum estimate for that single family. -/
theorem leaf_F6409_two_region_one (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b) ε) := by
  sorry

/-- LEAF: the fourth family in the decomposition of the raw coefficient is the two-prime sum
in the first quadrilateral region. This is the full sum estimate for that single family. -/
theorem leaf_F6409_two_region_q1 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      regionQ1 ε a b) ε) := by
  sorry

/-- LEAF: the fifth family in the decomposition of the raw coefficient is the two-prime sum
in the second quadrilateral region. This is the full sum estimate for that single family. -/
theorem leaf_F6409_two_region_q2 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  sorry

/-- LEAF: the sixth family in the decomposition of the raw coefficient is the balanced
two-prime product family above the first exponent threshold. This is the full sum estimate for
that single family. -/
theorem leaf_F6409_two_prime_product (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      ¬regionQ1 ε a b ∧ ¬regionQ2 ε a b ∧ ¬(a+2*b ≤ 1)) ε) := by
  sorry

/-- LEAF: the seventh family is the signed combination of the three sieve and sum families in
the distinguished region. The combined coefficient is the direct sum of those three pieces,
so its estimate follows from their individual estimates by linearity. -/
theorem leaf_F6409_distinguished_region (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m =>
      twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε x m
      - threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
          (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
          a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε x m
      - threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
          (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
          ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m) := by
  sorry

/-- LEAF: the eighth family in the decomposition of the raw coefficient is the four-prime sum
in the distinguished region. This is the full sum estimate for that single family. -/
theorem leaf_F6409_four_prime_region (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε) := by
  sorry

/-- The decomposition of the raw coefficient into the eight estimated families gives the full
raw sum estimate. The proof is only linear assembly of the eight leaves and the coefficient
identity. -/
theorem leaf_full51_rawLower_F6409 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (rawLower ε x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  have h0 := leaf_F6409_sieve h4 h9 hε hε8
  have h1 := full51_neg (leaf_F6409_prime_sieve h4 h9 hε hε8)
  have h2 := leaf_F6409_two_region_one h4 h9 hε hε8
  have h3 := leaf_F6409_two_region_q1 h4 h9 hε hε8
  have h4' := leaf_F6409_two_region_q2 h4 h9 hε hε8
  have h5 := leaf_F6409_two_prime_product h4 h9 hε hε8
  have h6 := leaf_F6409_distinguished_region h4 h9 hε hε8
  have h7 := leaf_F6409_four_prime_region h4 h9 hε hε8
  have hsum := full51_add (full51_add (full51_add (full51_add (full51_add
    (full51_add (full51_add (full51_add h0 h1) h2) h3) h4') h5) h6) h7
  obtain ⟨X, hX⟩ := rawLower_kept_identity hε hε8
  refine full51_congr hsum ⟨X, fun x hx m hm => ?_⟩
  have hmem := hX x hx m hm
  linarith

/-- The assembly has exactly the type of the split target. -/
example : type_of% @leaf_full51_rawLower_F6409 =
    type_of% @Fable1129EM0Cut.leaf_full51_rawLower := rfl

end LeanLab.BHP1997.DecompF6409
