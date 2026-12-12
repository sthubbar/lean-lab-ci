/-
P0069 page 27. Regrouping the finite Möbius divisor sum by its largest prime.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a

namespace LeanLab.BHP1997.Task795

open Classical
open scoped BigOperators

/-- P0069 page 27, the display immediately before 4.16.
Separate the unit divisor and group the other divisors by their largest prime. -/
theorem moebius_sum_by_largest_prime (l : ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ (Thm2.primorialBelow (l : ℝ)).divisors,
      (ArithmeticFunction.moebius d : ℝ) * g d) =
      g 1 - ∑ p ∈ l.primesBelow, ∑ d ∈ (Thm2.primorialBelow (p : ℝ)).divisors,
        (ArithmeticFunction.moebius d : ℝ) * g (p * d) := by
  let P (n : ℕ) := ∏ p ∈ n.primesBelow, p
  have hP (n : ℕ) : Thm2.primorialBelow (n : ℝ) = P n := by
    unfold Thm2.primorialBelow P Nat.primesBelow
    rw [Nat.ceil_natCast]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_lt]
    tauto
  simp_rw [hP]
  induction l with
  | zero => simp [P]
  | succ n ih =>
      by_cases hn : n.Prime
      · have hnmem : n ∉ n.primesBelow := by simp [Nat.mem_primesBelow]
        have hN : P n ≠ 0 :=
          ne_of_gt (Finset.prod_pos fun p hp => (Nat.mem_primesBelow.mp hp).2.pos)
        have hnot : ¬ n ∣ P n := by
          apply hn.prime.not_dvd_finsetProd
          intro p hp hnp
          have hp' := Nat.mem_primesBelow.mp hp
          exact (Nat.ne_of_lt hp'.1) ((Nat.prime_dvd_prime_iff_eq hn hp'.2).mp hnp).symm
        have hcop := hn.coprime_iff_not_dvd.mpr hnot
        have hnext : P (n + 1) = n * P n := by
          simp only [P, Nat.primesBelow_succ, ite_eq_left hn, Finset.prod_insert hnmem]
        have hproduct : n * P n ≠ 0 := Nat.mul_ne_zero hn.ne_zero hN
        have hdiv : (n * P n).divisors = (P n).divisors ∪ ((P n).divisors.image fun d => n * d) := by
          ext d
          rw [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
          constructor
          · rintro ⟨hd, -⟩
            obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
            rcases (Nat.dvd_prime hn).mp ha with rfl | rfl
            · exact Or.inl (by simpa using Nat.mem_divisors.mpr ⟨hb, hN⟩)
            · exact Or.inr ⟨b, Nat.mem_divisors.mpr ⟨hb, hN⟩, rfl⟩
          · rintro (hd | ⟨e, he, rfl⟩)
            · exact ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_left _ _), hproduct⟩
            · exact ⟨mul_dvd_mul_left n (Nat.dvd_of_mem_divisors he), hproduct⟩
        have hdis : Disjoint (P n).divisors ((P n).divisors.image fun d => n * d) := by
          refine Finset.disjoint_left.mpr ?_
          intro d hd he
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he
          exact hnot ((dvd_mul_right n e).trans (Nat.dvd_of_mem_divisors hd))
        have hsign :
            (∑ d ∈ (P n).divisors, (ArithmeticFunction.moebius (n * d) : ℝ) * g (n * d)) =
              -(∑ d ∈ (P n).divisors, (ArithmeticFunction.moebius d : ℝ) * g (n * d)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro d hd
          have hnd : n.Coprime d := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hnd,
            ArithmeticFunction.moebius_apply_prime hn]
          push_cast
          ring
        rw [hnext, hdiv, Finset.sum_union hdis, Finset.sum_image, hsign, ih,
          Nat.primesBelow_succ, ite_eq_left hn, Finset.sum_insert hnmem]
        · ring
        · intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left hn.pos hab
      · have hnext : P (n + 1) = P n := by
          simp only [P, Nat.primesBelow_succ, ite_eq_right hn]
        simpa only [hnext, Nat.primesBelow_succ, ite_eq_right hn] using ih


/-- P0069 pages 27 and 28, displays 4.15 and 4.16.
For any finite collection of factor tuples, replace their dependent rough
cofactor by the unsifted term minus the sum over its prime and divisor.
In the paper the tuple weight is the product of the three coefficients. -/
theorem regroup_dependent_rough_cofactor {ι : Type*} (T : Finset ι)
    (r l : ι → ℕ) (weight : ι → ℝ) :
    (∑ i ∈ T, weight i * DecompC165b.siftedWeight (r i) (l i)) =
      (∑ i ∈ T, weight i) -
      ∑ i ∈ T, weight i *
        ∑ p ∈ (l i).primesBelow, ∑ d ∈ (Thm2.primorialBelow (p : ℝ)).divisors with p * d ∣ r i,
          (ArithmeticFunction.moebius d : ℝ) := by
  classical
  have hr (i : ι) : DecompC165b.siftedWeight (r i) (l i) =
      1 - ∑ p ∈ (l i).primesBelow, ∑ d ∈ (Thm2.primorialBelow (p : ℝ)).divisors with p * d ∣ r i,
        (ArithmeticFunction.moebius d : ℝ) := by
    have h := Decomp312a.sifted_mobius_expansion (r i) (l i : ℝ)
    rw [Nat.ceil_natCast] at h
    rw [h]
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_filter, one_dvd, ite_true] using
      moebius_sum_by_largest_prime (l i) (fun d => if d ∣ r i then 1 else 0)
  simp_rw [hr, mul_sub, mul_one, Finset.sum_sub_distrib]

end LeanLab.BHP1997.Task795
