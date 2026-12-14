/-
P0059 arXiv 1407.7902v1, page 2 display 2.5 and page 13 proof of Corollary 1.2.
The central integral estimate and the two printed prime partitions.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.Decomp92
import LeanLab.Verifications.PrattCertificates

namespace LeanLab.KadiriLumley2014.Task834

open Real Set MeasureTheory Task64 Task92 LeanLab.Verifications.Pratt

/-- Page 2 display 2.5 for the polynomial weight. The central weighted
theta difference is bounded by the enclosing theta difference times
the central mass. -/
theorem centralThetaIntegral_le_endpoint (m : ℕ) {δ u X a : ℝ}
    (hδ : 0 ≤ δ) (hX : 0 ≤ X) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) :
    centralThetaIntegral m δ u X a ≤
      (Chebyshev.theta (Real.exp u * (X * (1 + δ * (1 - a)))) -
        Chebyshev.theta (X * (1 + δ * a))) * (∫ t in a..(1 - a), weight m t) := by
  let L (t : ℝ) := X * (1 + δ * t)
  let U (t : ℝ) := Real.exp u * L t
  let C := Chebyshev.theta (U (1 - a)) - Chebyshev.theta (L a)
  have hmono : Monotone L := by
    intro s t h
    dsimp [L]
    gcongr
  have hab : a ≤ 1 - a := by linarith
  have hb : 1 - a ≤ 1 := by linarith
  have hInt := weighted_difference_integrable Chebyshev.theta_mono m hδ (Real.exp_nonneg u) hX
  change (∫ t in a..(1 - a), (Chebyshev.theta (U t) - Chebyshev.theta (L t)) * weight m t) ≤
    C * (∫ t in a..(1 - a), weight m t)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
  · apply hInt.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb
  · exact ((weight_continuous m).const_mul C).intervalIntegrable _ _
  · intro t ht
    have hlow := Chebyshev.theta_mono (hmono ht.1)
    have hupp := Chebyshev.theta_mono
      (mul_le_mul_of_nonneg_left (hmono ht.2) (Real.exp_nonneg u))
    exact mul_le_mul_of_nonneg_right (sub_le_sub hupp hlow)
      (weight_nonneg m ⟨ha.trans ht.1, ht.2.trans hb⟩)

/-- Page 13 proof of Corollary 1.2. The large factor of the predecessor of
the prime paired with 211 is prime. -/
private theorem prime_factor_plus_two : Nat.Prime 399999999999999979 := by
  refine pratt 399999999999999979 2
    [(2, 1), (3, 3), (23, 1), (211, 1), (239851, 1), (6363769, 1)]
    (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact pB (by decide +kernel)

/-- Page 13 proof of Corollary 1.2. The large factor of the predecessor of
the prime paired with 313 is prime. -/
private theorem prime_factor_plus_four : Nat.Prime 37379684141669 := by
  refine pratt 37379684141669 2 [(2, 2), (11, 1), (389, 1), (18913, 1), (115471, 1)]
    (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals exact pB (by decide +kernel)

/-- Page 13 proof of Corollary 1.2. The printed pair for N plus two
consists of primes and has sum N plus two. -/
theorem printed_partition_plus_two :
    Nat.Prime 211 ∧ Nat.Prime (4 * 10 ^ 18 - 209) ∧
      211 + (4 * 10 ^ 18 - 209 : ℕ) = 4 * 10 ^ 18 + 2 := by
  refine ⟨pB (by decide +kernel), ?_, by norm_num⟩
  change Nat.Prime 3999999999999999791
  refine pratt 3999999999999999791 11 [(2, 1), (5, 1), (399999999999999979, 1)]
    (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Nat.prime_two
  · exact Nat.prime_five
  · exact prime_factor_plus_two

/-- Page 13 proof of Corollary 1.2. The printed pair for N plus four
consists of primes and has sum N plus four. -/
theorem printed_partition_plus_four :
    Nat.Prime 313 ∧ Nat.Prime (4 * 10 ^ 18 - 309) ∧
      313 + (4 * 10 ^ 18 - 309 : ℕ) = 4 * 10 ^ 18 + 4 := by
  refine ⟨pB (by decide +kernel), ?_, by norm_num⟩
  change Nat.Prime 3999999999999999691
  refine pratt 3999999999999999691 3 [(2, 1), (3, 2), (5, 1), (29, 1), (41, 1), (37379684141669, 1)]
    (by norm_num) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five
  · exact pB (by decide +kernel)
  · exact pB (by decide +kernel)
  · exact prime_factor_plus_four

end LeanLab.KadiriLumley2014.Task834
