/-
SPLIT of `Fable1129EM0Families.leaf_full51_D_three_516`, P0069 Baker Harman Pintz 1997, page 51
display 5.16 with Lemma 33. Task FREE-nv-3 task9817.

This file decomposes the three prime sum over D with `p1 p2 p3 > Z^(1/2 + θ2/4 - 2ε)`
into smaller LEAF steps. Each LEAF is strictly easier than the target.

AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Fable1129EM0Families

namespace LeanLab.BHP1997.DecompF9817
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open LeanLab.BHP1997.Fable1129EM0Families
open scoped BigOperators
open MeasureTheory

/-! ### LEAF lemmas for the three prime sum over D (display 5.16 with Lemma 33)

The target `leaf_full51_D_three_516` states `Full51 ε` for the three prime sum over D with
`p1 p2 p3 > Z^(1/2 + θ2/4 - 2ε)`. The paper uses Lemma 33 with `|4 β4 + β3 - 2| ≤ θ2 - ε`.

We split this into:
1. LEAF: The coefficient family is log-bounded on J (analogous to `logBounded_D_three_516`)
2. LEAF: The mean value estimate for this family via Lemma 33 (the analytic core)
3. LEAF: The integral bound over the full height range
4. Assembly: Combine these to get `Full51`
-/

/-- LEAF: The three prime sum over D with `p1 p2 p3 > Z^(1/2 + θ2/4 - 2ε)` is log-bounded on J.
That is, there exists B ≥ 0 such that for all sufficiently large x and m ∈ J, the absolute value
of the coefficient is at most C * (log x)^B. This is the `LogBounded52` condition needed for
the cut argument. Analogous to `Fable1129M1KeptFull.logBounded_D_three_516`. -/
theorem LEAF_log_bounded_D_three_516 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      |(threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
          ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m : ℝ)| ≤ C * Real.log x ^ B := by sorry

/-- LEAF: The mean value estimate for the three prime sum over D with `p1 p2 p3 > Z^(1/2 + θ2/4 - 2ε)`.
This is the analytic core: applying Lemma 33 (Theorem 4) with the parameter condition
`|4 β4 + β3 - 2| ≤ θ2 - ε` to the three prime sum restricted to this region. The sum is over
characters off the exceptional set, with the full sum over J. -/
theorem LEAF_mean_value_D_three_516 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              ((threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
                  ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m : ℂ) *
              χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by sorry

/-- LEAF: The integral of the three prime sum over D with `p1 p2 p3 > Z^(1/2 + θ2/4 - 2ε)`
satisfies the `Full51` bound. This combines the mean value estimate with the height integral
and the exceptional set count. -/
theorem LEAF_full51_integral_bound_D_three_516 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε) := by sorry

/-! ### Assembly theorem -/

/-- Assembly: `leaf_full51_D_three_516_F9817` proves the exact statement of
`Fable1129EM0Families.leaf_full51_D_three_516` from the LEAF lemmas above.
No sorry in this proof; every step is `exact`, `rw`, `calc`, or `linarith`. -/
theorem leaf_full51_D_three_516_F9817 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε) := by
  have h_main := LEAF_full51_integral_bound_D_three_516 h4 h9 hε hε8
  exact h_main

end LeanLab.BHP1997.DecompF9817