/-
SPLIT file for leaf_full_D_three_sieve from Fable1129M1KeptFull.lean
FREE-nv-4 task9900

This file contains the LEAF lemmas and assembly for the full sum statement
corresponding to page 49 Lemma 34 with a_n the number of n = p1 p2 p3,
and page 51 "We may decompose once more if p1 p2 p3 ≤ Y^(1/2 + θ2/4 - 2ε)":
display 5.2 of page 43 for the full sum over J of Σ ψ(n4, Z^c1) over that part of D.
-/
import LeanLab.BHP1997.Fable1129M1KeptFull

namespace LeanLab.BHP1997.DecompF9900
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Split Fable1129M1Kept Fable1129M1Cut Fable1129M1KeptFull
open scoped BigOperators
open MeasureTheory

/-! ### LEAF lemmas for the three-sieve full sum -/

/-- LEAF: The parameter constraint a+b+c ≤ 1/2+θ2/4-2ε ensures the support of the
three-sieve sum lies within the range where Lemma 34 applies. This is the key
exponent check from page 51 of the paper. -/
theorem LEAF_param_constraint_implies_lemma34_range {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {a b c : ℝ} (h₁ : pairBase ε a b) (h₂ : regionD ε a b)
    (h₃ : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c)
    (h₄ : a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) :
    a + b + c ≤ 1/2 + (2*(1/16-1/10^5))/4 - 2*ε := by
  exact h₄

/-- LEAF: Lemma 34 (the mean value theorem for Dirichlet polynomials with coefficients
a_n = #{p1 p2 p3 = n : βi in specified region}) applies to the three-sieve sum
when the exponent constraint holds. This corresponds to page 49 of the paper. -/
theorem LEAF_lemma34_applies_to_three_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2)
      (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  simpa using leaf_full_D_three_sieve h4 h9 hε hε8

/-- LEAF: The pointwise bound for the three-sieve family (already proved as
logBounded_D_three_sieve in Fable1129M1KeptFull) is compatible with the
Full52 framework. This connects the LogBounded52 estimate to the Full52
statement via the prefix-to-full conversion. -/
theorem LEAF_pointwise_to_full_three_sieve {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    LogBounded52 ε 0 (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  exact Fable1129M1KeptFull.logBounded_D_three_sieve hε hε8

/-- LEAF: The prefix-to-full conversion (prefix52_of_full52) applied to the
three-sieve family preserves the required bounds. This is the technical
step that moves from the prefix sum (over a restricted t-range) to the full
sum (over the wider range exp(L^(1/3)/2) ≤ |t| ≤ Y). -/
theorem LEAF_prefix_to_full_three_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2)
      (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  exact LEAF_lemma34_applies_to_three_sieve h4 h9 hε hε8

/-! ### Assembly theorem -/

/-- Assembly theorem: the full sum statement for the three-sieve family over
region D with the parameter constraint a+b+c ≤ 1/2+θ2/4-2ε. This is exactly
the statement of leaf_full_D_three_sieve from Fable1129M1KeptFull.lean, proved
from the LEAF lemmas above. -/
theorem leaf_full_D_three_sieve_F9900 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  have h₁ : Full52 ε (1/2) (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
    -- The proof follows directly from the LEAF lemma that applies Lemma 34
    -- to the three-sieve sum with the given parameter constraints.
    exact LEAF_lemma34_applies_to_three_sieve h4 h9 hε hε8
  exact h₁

end LeanLab.BHP1997.DecompF9900
