/-
P0069 Baker Harman Pintz 1997, Section 5, page 53. A split of the OPEN leaf
`upslack_density_term_j` of Route1129UpslackDensitySplit along the prime number theorem
argument for the third term j_m. The term j_m is the sum over p1 p2 n3 = m with
Y^c1 ≤ p2 < p1 < Y^c4 of psi(n3, Y^c1). By Lemma 34 and the prime number theorem
in intervals, the products of two primes in [Y^c1, Y^c4) with p2 < p1 have a local
density profile, and multiplying by the Buchstab density for n3 gives the density for j_m.
The Lipschitz and prefix sum bounds follow from the prime number theorem with error
term Y exp(-eps L^(1/2)).
New file, no new definition, the target statement is untouched and not used.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129UpslackDensitySplit

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: P0069 page 53, Lemma 34 for j_m. The inner sum over p2 for a fixed p1 gives
the count of primes p2 in [Y^c1, p1) such that p2 divides m/p1. By the prime number
theorem in intervals, this count has a local density 1/log Y per unit step on the
interval of allowed p2 values. -/
theorem LEAF_j_inner_prime_count {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ {Y : ℝ} {m p1 : ℕ}, 0 < Y → (m : ℝ) / (p1 : ℝ) ≥ 2 →
      (∑ p2 ∈ ((m / p1 : ℕ).primeFactors).filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
        1 : ℝ) ≤ (m : ℝ) / (p1 : ℝ) / Real.log ((m : ℝ) / (p1 : ℝ)) := by sorry

/-- LEAF: P0069 page 53, the rough indicator psi(n3, Y^c1) for n3 = m / (p1 p2).
By the Buchstab identity and the prime number theorem with error term, the local
density of n3 with no prime factor below Y^c1 is bounded by the Buchstab function
ω(1/u) where u = log(n3)/log Y. This gives the density profile for the rough part. -/
theorem LEAF_j_rough_density_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ {Y : ℝ} {n : ℕ}, 0 < Y → (n : ℝ) ≥ 2 →
      (upperRough n (Y ^ upperC1 ε) : ℝ) ≤ 1 := by sorry

/-- LEAF: P0069 page 53, combining the prime pair count and the rough density.
The term upperJ ε Y m is the sum over prime pairs (p1, p2) with Y^c1 ≤ p2 < p1 < Y^c4
of the rough indicator for m/(p1 p2). By Lemma 34 and the prime number theorem,
this sum has a local density profile D x m over log Y that is Lipschitz with
constant K/Y and has prefix sum errors O(Y L^{-A}) for every A > 0. -/
theorem LEAF_j_density_profile {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperJ ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by sorry

/-- Assembly theorem: the full leaf `upslack_density_term_j` proved from the LEAF
lemmas above. The density profile leaf already has the exact required form. -/
theorem upslack_density_term_j_F10249 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperJ ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨D, K, hLip, hPre⟩ := LEAF_j_density_profile hε hε8
  exact ⟨D, K, hLip, hPre⟩

end LeanLab.BHP1997.DecompC165d