/-
P0069 page 53. Share the raw coefficient divisor bounds with the Perron kernel.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.UpperCoefficientCore

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- P0069, page 53. The sifting indicator psi is at most one. -/
theorem upperRough_le_one (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough; split_ifs <;> norm_num

/-- P0069, page 53. Distinct prime factors of m that are all at least w have product at most m,
so w to the power of their number is at most m. PROVED. -/
theorem upper_large_primes_pow_le {w : ℝ} (hw : 0 ≤ w) {m : ℕ} (hm : m ≠ 0)
    (S : Finset ℕ) (hS : S ⊆ m.primeFactors) (hSw : ∀ p ∈ S, w ≤ (p : ℝ)) :
    w ^ S.card ≤ (m : ℝ) := by
  have hdvd : (∏ p ∈ S, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset S m.primeFactors (fun p => p) hS).trans
      (Nat.prod_primeFactors_dvd m)
  have hle : (∏ p ∈ S, p) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
  calc w ^ S.card = ∏ _p ∈ S, w := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ S, (p : ℝ) := by gcongr with p hp; exact hSw p hp
    _ = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (m : ℝ) := by exact_mod_cast hle

/-- P0069, page 53 with page 50: c1 = (1 + 7 theta2)/15 - eps is at least 1/9 for eps <= 10^-8. -/
theorem upperC1_ge {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 1 / 9 ≤ upperC1 ε := by
  unfold upperC1; norm_num at hε8 ⊢; linarith

/-- P0069, page 53. Every prime in the sums for g, h, j, k is at least Y^c1 with c1 >= 1/9,
and m <= 2Y <= Y^2, so at most 18 distinct such primes divide m. PROVED. -/
theorem upper_large_prime_card_le {ε Y : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 2 ≤ Y)
    {m : ℕ} (hm : m ≠ 0) (hmY : (m : ℝ) ≤ 2 * Y)
    (S : Finset ℕ) (hS : S ⊆ m.primeFactors) (hSw : ∀ p ∈ S, Y ^ upperC1 ε ≤ (p : ℝ)) :
    S.card ≤ 18 := by
  have hY0 : 0 < Y := by linarith
  have h1 := upper_large_primes_pow_le (Real.rpow_nonneg hY0.le _) hm S hS hSw
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le] at h1
  have h2 : (m : ℝ) ≤ Y ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
  have h3 : upperC1 ε * (S.card : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_left_iff (by linarith)).mp (h1.trans h2)
  have h4 := upperC1_ge hε8
  have h5 : (S.card : ℝ) ≤ 18 := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  exact_mod_cast h5

/-- A sum of terms in [0, a] over a finset with at most N elements is in [0, N a]. -/
theorem upper_sum_bound {S : Finset ℕ} {f : ℕ → ℝ} {a : ℝ} {N : ℕ} (ha : 0 ≤ a)
    (hN : S.card ≤ N)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ a) : 0 ≤ ∑ p ∈ S, f p ∧ ∑ p ∈ S, f p ≤ N * a := by
  refine ⟨Finset.sum_nonneg fun p hp => (hf p hp).1, ?_⟩
  calc ∑ p ∈ S, f p ≤ ∑ _p ∈ S, a := Finset.sum_le_sum fun p hp => (hf p hp).2
    _ = S.card * a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) ha

/-- P0069, page 53. The divisor bound for the raw b1 on m <= 2Y with Y >= 2:
|b1(m)| <= 1 + 18 + 18^2 + 18^3, since g is at most 1 and h, j and the kept part of k are sums
over at most 18, 18^2 and 18^3 tuples of primes at least Y^c1, each term in [0, 1]. PROVED. -/
theorem upper_raw_abs_le {ε Y : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 2 ≤ Y)
    {m : ℕ} (hm : m ≠ 0) (hmY : (m : ℝ) ≤ 2 * Y) :
    |upperRawWeight ε Y m| ≤ 1 + 18 + 18 ^ 2 + 18 ^ 3 := by
  have hcard : ∀ n : ℕ, n ∣ m → ∀ P : ℕ → Prop,
      ((n.primeFactors.filter fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ P p).card ≤ 18) := by
    intro n hn P
    apply upper_large_prime_card_le hε8 hY hm hmY
    · intro p hp
      exact Nat.primeFactors_mono hn hm (Finset.mem_filter.mp hp).1
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1
  have hdivp : ∀ {n p : ℕ}, p ∈ n.primeFactors → n / p ∣ n := fun hp =>
    Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hp).2.1
  -- the three nested ranges
  have hG := upperRough_nonneg m (Y ^ upperC1 ε)
  have hG' := upperRough_le_one m (Y ^ upperC1 ε)
  have hH : 0 ≤ upperH ε Y m ∧ upperH ε Y m ≤ (18 : ℕ) * 1 := by
    unfold upperH
    exact upper_sum_bound (by positivity) (hcard m dvd_rfl _)
      (fun p _ => ⟨upperRough_nonneg _ _, upperRough_le_one _ _⟩)
  have hJ : 0 ≤ upperJ ε Y m ∧ upperJ ε Y m ≤ (18 : ℕ) * ((18 : ℕ) * 1) := by
    unfold upperJ
    apply upper_sum_bound (by positivity) (hcard m dvd_rfl _)
    intro p1 hp1
    exact upper_sum_bound (by positivity) (hcard (m / p1) (hdivp (Finset.mem_filter.mp hp1).1) _)
      (fun p _ => ⟨upperRough_nonneg _ _, upperRough_le_one _ _⟩)
  have hK : 0 ≤ upperKept ε Y m ∧
      upperKept ε Y m ≤ (18 : ℕ) * ((18 : ℕ) * ((18 : ℕ) * 1)) := by
    unfold upperKept
    apply upper_sum_bound (by positivity) (hcard m dvd_rfl _)
    intro p1 hp1
    have h1 := hdivp (Finset.mem_filter.mp hp1).1
    apply upper_sum_bound (by positivity) (hcard (m / p1) h1 _)
    intro p2 hp2
    apply upper_sum_bound (by positivity) (hcard (m / p1 / p2) ((hdivp (Finset.mem_filter.mp hp2).1).trans h1) _)
    intro p3 _
    split_ifs
    · exact ⟨upperRough_nonneg _ _, upperRough_le_one _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  unfold upperRawWeight upperG
  push_cast at hH hJ hK
  rw [abs_le]
  constructor <;> nlinarith [hH.1, hH.2, hJ.1, hJ.2, hK.1, hK.2]

end LeanLab.BHP1997.DecompC165d
