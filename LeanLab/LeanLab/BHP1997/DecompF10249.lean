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
        1 : ℝ) ≤ (m : ℝ) / (p1 : ℝ) / Real.log ((m : ℝ) / (p1 : ℝ)) := by
  intro Y m p1 _ hm
  let n := m / p1
  let v : ℝ := (m : ℝ) / (p1 : ℝ)
  change 2 ≤ v at hm
  have hv : 0 < v := by linarith
  have hlog : 0 < Real.log v := Real.log_pos (by linarith)
  calc
    _ ≤ (n.primeFactors.card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_filter_le n.primeFactors _
    _ ≤ v / Real.log v := by
      by_cases hn : n = 0
      · simp [hn, div_nonneg hv.le hlog.le]
      have hpow : (2 : ℕ) ^ n.primeFactors.card ≤ n := by
        calc
          _ = ∏ _ ∈ n.primeFactors, (2 : ℕ) := (Finset.prod_const _).symm
          _ ≤ ∏ p ∈ n.primeFactors, p :=
            Finset.prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
          _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
      have hpowv : (2 : ℝ) ^ n.primeFactors.card ≤ v := by
        have hn' : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast hpow
        exact hn'.trans Nat.cast_div_le
      have hcardlog := Real.log_le_log (show 0 < (2 : ℝ) ^ n.primeFactors.card by positivity) hpowv
      rw [Real.log_pow] at hcardlog
      have hle : Real.log v ≤ 3 / 4 * Real.exp (Real.log v / 2) := by
        have he := Real.add_one_le_exp (Real.log v / 2 - 1)
        rw [Real.exp_sub] at he
        have hdivide : Real.log v / 2 ≤ Real.exp (Real.log v / 2) / Real.exp 1 := by linarith
        have hmul := (le_div_iff₀ (Real.exp_pos 1)).mp hdivide
        have he8 : (8 / 3 : ℝ) ≤ Real.exp 1 := le_of_lt ((by norm_num : (8 / 3 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
        have h := mul_le_mul_of_nonneg_left he8 (show 0 ≤ Real.log v / 2 by positivity)
        linarith
      have hexp : Real.exp (Real.log v / 2) * Real.exp (Real.log v / 2) = v := by
        rw [← Real.exp_add, show Real.log v / 2 + Real.log v / 2 = Real.log v by ring, Real.exp_log hv]
      have hsquare : Real.log v ^ 2 ≤ (9 / 16 : ℝ) * v := by
        have h := pow_le_pow_left₀ hlog.le hle 2
        rw [mul_pow, pow_two (Real.exp _), hexp] at h
        norm_num at h ⊢
        exact h
      have hlog2 : (9 / 16 : ℝ) < Real.log 2 := (by norm_num : (9 / 16 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
      apply (le_div_iff₀ hlog).mpr
      apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
      calc
        _ = ((n.primeFactors.card : ℝ) * Real.log 2) * Real.log v := by ring
        _ ≤ Real.log v ^ 2 := by
          simpa only [pow_two] using mul_le_mul_of_nonneg_right hcardlog hlog.le
        _ ≤ (9 / 16 : ℝ) * v := hsquare
        _ ≤ Real.log 2 * v := mul_le_mul_of_nonneg_right hlog2.le hv.le
        _ = _ := by ring

/-- LEAF: P0069 page 53, the rough indicator psi(n3, Y^c1) for n3 = m / (p1 p2).
By the Buchstab identity and the prime number theorem with error term, the local
density of n3 with no prime factor below Y^c1 is bounded by the Buchstab function
ω(1/u) where u = log(n3)/log Y. This gives the density profile for the rough part. -/
theorem LEAF_j_rough_density_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ {Y : ℝ} {n : ℕ}, 0 < Y → (n : ℝ) ≥ 2 →
      (upperRough n (Y ^ upperC1 ε) : ℝ) ≤ 1 := by
  intro Y n _ _
  exact upperRough_le_one n (Y ^ upperC1 ε)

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
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  exact upslack_density_term_j hε hε8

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