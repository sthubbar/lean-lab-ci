/-
Split the logarithmic-cutoff estimate into a fixed-cutoff term and two Buchstab
remainders.  The assembly uses only the three new estimates and the finite identity.
-/
import LeanLab.BHP1997.SPLIT_leaf_full51_D_sieve

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- The logarithmic cutoff is eventually at least two. -/
private theorem D_main_split_cutoff_two_eventually :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (2 : ℝ) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) := by
  refine ⟨Real.exp 1, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at h
  have hpow : (1 : ℝ) ≤ Real.log x ^ (9 / 10 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hL
      (by norm_num : (0 : ℝ) ≤ 9 / 10)
    simpa using h
  have hexp : Real.exp 1 ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) :=
    Real.exp_le_exp.mpr hpow
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  exact htwo.trans hexp

/-- One Buchstab step from the fixed cutoff two to `w`, split at three. -/
private theorem D_main_split_buchstab_terms (P : ℝ → ℝ → Prop) {ε x w : ℝ}
    (hw : (2 : ℝ) ≤ w) (m : ℕ) :
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          P (expo ε x p1) (expo ε x p2)
      then upperRough (m / (p1 * p2)) w else 0) =
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          P (expo ε x p1) (expo ε x p2)
      then upperRough (m / (p1 * p2)) (2 : ℝ) else 0) -
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          P (expo ε x p1) (expo ε x p2)
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) -
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          P (expo ε x p1) (expo ε x p2)
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) := by
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      P (expo ε x p1) (expo ε x p2)
  · simp only [if_pos hc]
    have hsplit :
        (∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w) ∧ (3 : ℝ) ≤ (p : ℝ)),
          upperRough (m / (p1 * p2) / p) (p : ℝ)) +
        (∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w) ∧ (p : ℝ) < (3 : ℝ)),
          upperRough (m / (p1 * p2) / p) (p : ℝ)) =
        ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w),
          upperRough (m / (p1 * p2) / p) (p : ℝ) := by
      simpa only [Finset.filter_filter, and_assoc, not_le] using
        (Finset.sum_filter_add_sum_filter_not
          (s := (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < w))
          (p := fun p : ℕ => (3 : ℝ) ≤ (p : ℝ))
          (f := fun p : ℕ => upperRough (m / (p1 * p2) / p) (p : ℝ)))
    rw [upper_rough_buchstab_step _ hw, ← hsplit]
    ring
  · simp [hc]

/-- The sifting indicator at cutoff two is one: every prime factor is at least two. -/
private theorem upperRough_eq_one_two_t13715 (n : ℕ) : upperRough n (2 : ℝ) = 1 := by
  unfold upperRough
  rw [if_pos]
  intro p hp
  have hprime := (Nat.mem_primeFactors.mp hp).1
  exact_mod_cast hprime.two_le

/-- The logarithmic cutoff is eventually strictly above two. -/
private theorem D_main_cutoff_gt_two_eventually_t13715 :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (2 : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ)) := by
  refine ⟨Real.exp 2, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (2 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 2) hx
    rwa [Real.log_exp] at h
  have hpow : (1 : ℝ) ≤ Real.log x ^ (9 / 10 : ℝ) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (9 / 10 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hL
      (by norm_num : (0 : ℝ) ≤ 9 / 10)
    exact h2.trans h
  have hexp : Real.exp 1 ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) :=
    Real.exp_le_exp.mpr hpow
  have htwo : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  exact htwo.trans_le hexp

/-- LEAF: the fixed-cutoff term after one Buchstab step from two to the logarithmic cutoff.
This is the first estimate in the decomposition. -/
theorem leaf_full51_D_sieve_main_lower_cutoff (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then upperRough (m / (p1 * p2)) (2 : ℝ) else 0) := by
  refine full51_congr (b := fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then (1 : ℝ) else 0) ?_ ⟨0, fun x _ m _ => ?_⟩
  · sorry
  · refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
    by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        (pairBase ε (expo ε x p1) (expo ε x p2) ∧
          regionD ε (expo ε x p1) (expo ε x p2))
    · rw [if_pos hc, if_pos hc]
      exact (upperRough_eq_one_two_t13715 _).symm
    · rw [if_neg hc, if_neg hc]

/-- LEAF: the remainder with a new prime at least three after the Buchstab step.
This is the second estimate in the decomposition. -/
theorem leaf_full51_D_sieve_main_above_three (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          ((2 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) := by
  sorry

/-- The below-three inner sum is the indicator that two divides the cofactor: a prime
below three is two, and two is below the logarithmic cutoff once it exceeds two. -/
private theorem D_main_below_three_inner_t13715 {x : ℝ}
    (hw : (2 : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ))) (n : ℕ) :
    (∑ p ∈ n.primeFactors.filter (fun p : ℕ =>
        ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
          (p : ℝ) < (3 : ℝ)),
      upperRough (n / p) (p : ℝ)) =
    if (2 : ℕ) ∈ n.primeFactors then (1 : ℝ) else 0 := by
  have hfilter : n.primeFactors.filter (fun p : ℕ =>
      ((2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
        (p : ℝ) < (3 : ℝ)) =
      n.primeFactors.filter (fun p : ℕ => p = 2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpF, ⟨_h2, _hw'⟩, h3⟩
      have hprime := (Nat.mem_primeFactors.mp hpF).1
      have hp3 : p < 3 := by exact_mod_cast h3
      have hp2 : p = 2 := by
        have h2le := hprime.two_le
        omega
      exact ⟨hpF, hp2⟩
    · rintro ⟨hpF, rfl⟩
      exact ⟨hpF, ⟨by norm_num, by exact_mod_cast hw⟩, by norm_num⟩
  rw [hfilter, Finset.filter_eq]
  split_ifs with h2F
  · rw [Finset.sum_singleton]
    exact upperRough_eq_one_two_t13715 _
  · rw [Finset.sum_empty]

/-- For large x the below-three remainder is the count of pairs with an even cofactor. -/
private theorem D_main_below_three_eventually_t13715 {ε : ℝ} :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ,
      (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
            (pairBase ε (expo ε x p1) (expo ε x p2) ∧
              regionD ε (expo ε x p1) (expo ε x p2))
        then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
            ((2 : ℝ) ≤ (p : ℝ) ∧
              (p : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧ (p : ℝ) < (3 : ℝ)),
          upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) =
      ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
            (pairBase ε (expo ε x p1) (expo ε x p2) ∧
              regionD ε (expo ε x p1) (expo ε x p2))
        then (if (2 : ℕ) ∈ (m / (p1 * p2)).primeFactors then (1 : ℝ) else 0) else 0 := by
  obtain ⟨X, hX⟩ := D_main_cutoff_gt_two_eventually_t13715
  refine ⟨X, fun x hx m => ?_⟩
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      (pairBase ε (expo ε x p1) (expo ε x p2) ∧
        regionD ε (expo ε x p1) (expo ε x p2))
  · rw [if_pos hc, if_pos hc]
    exact D_main_below_three_inner_t13715 (hX x hx) _
  · rw [if_neg hc, if_neg hc]

/-- LEAF: the remainder with a new prime below three after the Buchstab step.
This is the third estimate in the decomposition. -/
theorem leaf_full51_D_sieve_main_below_three (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then ∑ p ∈ (m / (p1 * p2)).primeFactors.filter (fun p : ℕ =>
          ((2 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / (p1 * p2) / p) (p : ℝ) else 0) := by
  obtain ⟨X, hX⟩ := D_main_below_three_eventually_t13715 (ε := ε)
  refine full51_congr (b := fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2))
      then (if (2 : ℕ) ∈ (m / (p1 * p2)).primeFactors then (1 : ℝ) else 0) else 0) ?_
    ⟨X, fun x hx m _ => (hX x hx m).symm⟩
  sorry

/-- The three estimates assemble along the proved finite Buchstab identity. -/
theorem leaf_full51_D_sieve_main_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧ (pairBase ε (expo ε x p1) (expo ε x p2) ∧ regionD ε (expo ε x p1) (expo ε x p2)) then upperRough (m / (p1 * p2)) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) else 0) := by
  have hlower := leaf_full51_D_sieve_main_lower_cutoff h4 h9 hε hε8
  have habove := leaf_full51_D_sieve_main_above_three h4 h9 hε hε8
  have hbelow := leaf_full51_D_sieve_main_below_three h4 h9 hε hε8
  have hsum := full51_add hlower (full51_neg (full51_add habove hbelow))
  obtain ⟨X, hX⟩ := D_main_split_cutoff_two_eventually
  refine full51_congr hsum ⟨X, fun x hx m _ => ?_⟩
  have hid := D_main_split_buchstab_terms
    (fun a b => pairBase ε a b ∧ regionD ε a b)
    (ε := ε) (x := x)
    (w := Real.exp (Real.log x ^ (9 / 10 : ℝ))) (hX x hx) m
  convert hid.symm using 1 <;> ring

end LeanLab.BHP1997.Fable1129EM0Families
