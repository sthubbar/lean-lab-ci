/-
Split the large-prime remainder into the part below three and the part at least three.
The assembly uses the two new estimates and a finite filter partition.
-/
import LeanLab.BHP1997.SPLIT_leaf_full51_D_three_sieve

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- Finite partition of the triple large-prime remainder by whether the new prime is below three. -/
private theorem D_three_large_prime_split_terms {ε x : ℝ} (m : ℕ) :
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) +
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) =
    (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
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
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun p3 _ => ?_
  by_cases hc : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
      (pairBase ε (expo ε x p1) (expo ε x p2) ∧
        regionD ε (expo ε x p1) (expo ε x p2) ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
        expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
          1/2+(2*(1/16-1/10^5))/4-2*ε)
  · simp only [if_pos hc]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
        (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)))
      (p := fun p : ℕ => (3 : ℝ) ≤ (p : ℝ))
      (f := fun p : ℕ => upperRough (m / (p1 * p2 * p3) / p) (p : ℝ))
    rw [add_comm]
    simpa only [Finset.filter_filter, and_assoc, not_le] using hsplit
  · simp only [if_neg hc, zero_add, add_zero]

/-- Full51 holds for the identically zero coefficient family. -/
private theorem full51_zero_m4w9z {ε : ℝ} : Full51 ε (fun _ _ => (0 : ℝ)) := by
  intro A' hA'
  refine ⟨1, fun x hx q hq1 hq2 => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := hx
  have hL : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
      ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ rightInterval ε x,
            (((fun _ _ => (0 : ℝ)) x m) : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun χ _ => ?_
    have hzero : (fun t : ℝ => ‖∑ m ∈ rightInterval ε x,
            ((((fun _ _ => (0 : ℝ)) x m) : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) = fun _ => 0 := by
      funext t
      simp
    rw [hzero]
    simp
  rw [hL]
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hR : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') := by positivity
  simpa using mul_nonneg zero_le_one hR

/-- For large x the new prime cutoff exceeds three, so the below-three filter is empty. -/
private theorem D_three_large_prime_below_three_eventually_m4w9z {ε : ℝ} :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ,
      (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
            (pairBase ε (expo ε x p1) (expo ε x p2) ∧
              regionD ε (expo ε x p1) (expo ε x p2) ∧
              (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
              expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
                1/2+(2*(1/16-1/10^5))/4-2*ε)
        then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (p : ℝ) < (3 : ℝ)),
          upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) = 0 := by
  refine ⟨Real.exp ((Real.log 3) ^ (10 / 9 : ℝ)), fun x hx m => ?_⟩
  have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (Real.log 3) ^ (10 / 9 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have hpow : Real.log 3 ≤ Real.log x ^ (9 / 10 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hlog3pos.le _) hlogx (by norm_num : (0 : ℝ) ≤ 9 / 10)
    have hmul : ((Real.log 3) ^ (10 / 9 : ℝ)) ^ (9 / 10 : ℝ) = Real.log 3 := by
      rw [← Real.rpow_mul hlog3pos.le]
      norm_num
    rwa [hmul] at h
  have hexp3 : (3 : ℝ) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) := by
    have h := Real.exp_le_exp.mpr hpow
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h
  have hinner : ∀ (p1 p2 p3 : ℕ),
      (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
        ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
          (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
        (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (p : ℝ) < (3 : ℝ)) = ∅ := by
    intro p1 p2 p3
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    rintro ⟨⟨⟨hlo, _hhi⟩, _hmid⟩, hlt⟩
    have hcontra : Real.exp (Real.log x ^ (9 / 10 : ℝ)) < 3 := lt_of_le_of_lt hlo hlt
    linarith
  refine Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ =>
    Finset.sum_eq_zero fun p3 _ => ?_
  rw [hinner p1 p2 p3]
  simp

/-- LEAF: the first estimate restricts the new prime to values below three.
This is the lower piece of the finite partition used by the assembly. -/
theorem leaf_full51_D_three_sieve_large_prime_below_three
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (p : ℝ) < (3 : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  obtain ⟨X, hX⟩ := D_three_large_prime_below_three_eventually_m4w9z (ε := ε)
  refine full51_congr full51_zero_m4w9z ⟨X, fun x hx m _ => ?_⟩
  exact (hX x hx m).symm

/-- LEAF: the second estimate restricts the new prime to values at least three.
This is the upper piece of the finite partition used by the assembly. -/
theorem leaf_full51_D_three_sieve_large_prime_above_three
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          (pairBase ε (expo ε x p1) (expo ε x p2) ∧
            regionD ε (expo ε x p1) (expo ε x p2) ∧
            (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧
            expo ε x p1 + expo ε x p2 + expo ε x p3 ≤
              1/2+(2*(1/16-1/10^5))/4-2*ε)
      then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ =>
          ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (3 : ℝ) ≤ (p : ℝ)),
        upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  sorry

/-- The two estimates assemble along the proved finite filter partition. -/
theorem leaf_full51_D_three_sieve_large_prime_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full51 ε (fun x m => ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors, if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧ (pairBase ε (expo ε x p1) (expo ε x p2) ∧ regionD ε (expo ε x p1) (expo ε x p2) ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p3 ∧ expo ε x p1 + expo ε x p2 + expo ε x p3 ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) then ∑ p ∈ (m / (p1 * p2 * p3)).primeFactors.filter (fun p : ℕ => (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) ∧ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)), upperRough (m / (p1 * p2 * p3) / p) (p : ℝ) else 0) := by
  have hbelow := leaf_full51_D_three_sieve_large_prime_below_three h4 h9 hε hε8
  have habove := leaf_full51_D_three_sieve_large_prime_above_three h4 h9 hε hε8
  have hsum := full51_add hbelow habove
  refine full51_congr hsum ⟨0, fun x hx m _ => ?_⟩
  have hid := D_three_large_prime_split_terms (ε := ε) (x := x) m
  exact hid

end LeanLab.BHP1997.Fable1129EM0Families

