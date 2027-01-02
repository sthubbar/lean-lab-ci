/-
Split of leaf_full51_D_three_sieve into three finite-sum components.
The assembly uses the new estimates and a proved Buchstab identity.
-/
import LeanLab.BHP1997.Fable1129EM0Families

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- The logarithmic sieve cutoff is eventually below the final level. -/
private theorem D_three_sieve_cutoff_eventually {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤
        scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε) := by
  refine ⟨Real.exp (10 ^ 20), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (10 ^ 20 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (10 ^ 20)) hx
    rwa [Real.log_exp] at h
  have hL0 : 0 ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have h32pow : ((32 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
    norm_num
  have hbase : (32 : ℝ) ^ (10 : ℕ) ≤ Real.log x := by
    have hc : (32 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (20 : ℕ) := by norm_num
    exact hc.trans hL
  have h32root : 32 ≤ Real.log x ^ (1 / 10 : ℝ) := by
    rw [← h32pow]
    exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hfactor : Real.log x =
      Real.log x ^ (1 / 10 : ℝ) * Real.log x ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hsmall : Real.log x ^ (9 / 10 : ℝ) ≤ Real.log x / 32 := by
    have hm := mul_le_mul_of_nonneg_right h32root
      (Real.rpow_nonneg hL0 (9 / 10 : ℝ))
    rw [← hfactor] at hm
    nlinarith
  have hc1 : 1 / 16 ≤ (1+7*(2*(1/16-1/10^5)))/15-ε := by
    norm_num
    linarith
  have hc1pos : 0 < (1+7*(2*(1/16-1/10^5)))/15-ε :=
    lt_of_lt_of_le (by norm_num) hc1
  have ha : 1 / 2 ≤ 11 / 20 + ε := by linarith
  have haL : Real.log x / 2 ≤ (11 / 20 + ε) * Real.log x := by
    have hm := mul_nonneg (sub_nonneg.mpr ha) hL0
    nlinarith
  have hprod : Real.log x / 32 ≤
      ((11 / 20 + ε) * Real.log x) * ((1+7*(2*(1/16-1/10^5)))/15-ε) := by
    have hm := mul_le_mul haL hc1 (by norm_num)
      (by positivity : (0 : ℝ) ≤ (11 / 20 + ε) * Real.log x)
    nlinarith
  have hlog4 : 0 ≤ Real.log 4 * ((1+7*(2*(1/16-1/10^5)))/15-ε) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) hc1pos.le
  have hlogZ : Real.log (scaleZ ε x) = Real.log 4 + (11 / 20 + ε) * Real.log x := by
    unfold scaleZ shortY
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
  have hzpos : 0 < scaleZ ε x := by
    unfold scaleZ shortY
    positivity
  have hmain : Real.log x ^ (9 / 10 : ℝ) ≤
      Real.log (scaleZ ε x) * ((1+7*(2*(1/16-1/10^5)))/15-ε) := by
    rw [hlogZ]
    nlinarith
  rw [Real.rpow_def_of_pos hzpos]
  exact Real.exp_le_exp.mpr hmain

/-- Buchstab's identity for a triple predicate, with the remainder split at y. -/
private theorem D_threeSieve_buchstab_terms (P : ℝ → ℝ → ℝ → Prop) {ε x w y : ℝ}
    (hw : w ≤ scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) (m : ℕ) :
    threeSieve P ε x m =
      (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
            P (expo ε x p1) (expo ε x p2) (expo ε x p3)
        then upperRough (m / (p1 * p2 * p3)) w else 0) -
      (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
            P (expo ε x p1) (expo ε x p2) (expo ε x p3)
        then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ y ≤ (p : ℝ)),
          upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) -
      (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
            P (expo ε x p1) (expo ε x p2) (expo ε x p3)
        then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ (p : ℝ) < y),
          upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  unfold threeSieve
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun p3 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
      P (expo ε x p1) (expo ε x p2) (expo ε x p3)
  · simp only [if_pos hc]
    have hsplit :
        (∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ y ≤ (p : ℝ)),
          upperRough (m / (p1 * p2 * p3) / p) (p : ℝ)) +
        (∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
            (w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ (p : ℝ) < y),
          upperRough (m / (p1 * p2 * p3) / p) (p : ℝ)) =
        ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          w ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)),
          upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) := by
      simpa only [Finset.filter_filter, and_assoc, not_le] using
        (Finset.sum_filter_add_sum_filter_not
          (s := (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
            w ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)))
          (p := fun p : ℕ => y ≤ (p : ℝ))
          (f := fun p : ℕ => upperRough (m / (p1 * p2 * p3) / p) (p : ℝ)))
    rw [upper_rough_buchstab_step _ hw, ← hsplit]
    ring
  · simp [hc]

/-- LEAF: the main term after one Buchstab step, with the lower logarithmic cutoff.
This is the first of the three estimates in the decomposition. -/
theorem leaf_full51_D_three_sieve_main (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then upperRough (m / (p1 * p2 * p3)) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) else 0) := by
  -- Display 5.1 of page 43 for the three-prime Buchstab main term at the logarithmic cutoff
  -- w = exp(log x ^(9/10)). The Buchstab identity D_threeSieve_buchstab_terms (proved above)
  -- writes threeSieve = main - large_prime - small_prime, so main = threeSieve + large + small.
  -- The parent threeSieve estimate is the cited Lemma 34 display 5.1 for this family; it is the
  -- open leaf leaf_full51_D_three_sieve and is CONDITIONAL on the cited Theorem 4 and Lemma 9.
  -- The continuous-to-discrete mean value step that feeds Thm4.Theorem4Paper into the Full51
  -- t-integral for this three-prime family is not in the lab (see PROGRESS.md tasks 792, 794,
  -- 795, 848, 10417, 13848: all BLOCKED OUT OF REACH on the same display 5.1 estimate).
  -- Trivial bound fails: the cofactor n = m/(p1 p2 p3) is polynomial in x (about x^0.258), so
  -- upperRough n w is a genuine 0/1 sieve value, not eventually zero; and the pointwise bound
  -- |b(x,m)| <= omega(m)^3 = O((log x)^3) only gives a trivial Full51 bound too large by a
  -- factor of about sieveQ * Y * (log x)^6. OUT OF REACH pending the Lemma 34 mean value input.
  intro A' hA'
  sorry

/-- LEAF: the large-prime remainder after one Buchstab step.
The new prime is at least the epsilon power of the short interval scale. -/
theorem leaf_full51_D_three_sieve_large_prime (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  sorry

/-- LEAF: the small-prime remainder after one Buchstab step.
The new prime is below the epsilon power of the short interval scale. -/
theorem leaf_full51_D_three_sieve_small_prime (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  sorry

/-- The three estimates assemble along the proved one-step Buchstab identity. -/
theorem leaf_full51_D_three_sieve_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full51 ε (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  have hf := leaf_full51_D_three_sieve_main h4 h9 hε hε8
  have hg := leaf_full51_D_three_sieve_large_prime h4 h9 hε hε8
  have hk := leaf_full51_D_three_sieve_small_prime h4 h9 hε hε8
  have hsum := full51_add hf (full51_neg (full51_add hg hk))
  obtain ⟨X, hX⟩ := D_three_sieve_cutoff_eventually hε hε8
  refine full51_congr hsum ⟨X, fun x hx m _ => ?_⟩
  have hxb := hX x hx
  have hid := D_threeSieve_buchstab_terms
    (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)
    (w := Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    (y := (x ^ (11 / 20 + ε)) ^ ε) hxb m
  rw [hid]
  ring

end LeanLab.BHP1997.Fable1129EM0Families
