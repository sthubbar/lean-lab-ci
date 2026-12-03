/-
Split of the OPEN leaf `upper_self_scaled_deleted_centred_prefix_bound` of
SPLIT_upper_self_scaled_principal_centred_prefix_bound into a MEDIUM leaf, a HARD leaf and a
proved conversion lemma, with an assembly that carries that same statement, proved from them and
using no sorry.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The deleted part of k_m at the
self scale Y = m counts m = p1 p2 p3 n4 with m^c1 ≤ p3 < p2 < p1 < m^c4, n4 free of primes below
p3, and the exponent triple in the deleted set E. The paper evaluates its mass by the prime number
theorem and partial summation, which sees m as a product of distinct primes times n4. Integers m
with a repeated prime factor p ≥ m^c1 are not counted correctly by that heuristic, and the paper
discards them silently as a lower order error.

Leaf 1, MEDIUM: the terms with m divisible by p^2 for some prime p ≥ m^c1 contribute O(Y^(1-c1)).
Leaf 2, HARD: the main part, m with no repeated prime factor above m^c1, has the centred prefix
bound at the density upperDeletedIntegral over log Y, by the PNT and partial summation.
Lemma, PROVED here: Y^(1-c1) is eventually below C Y (log x)^(-A) for every A.

This file adds no definition and edits no existing file. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_principal_centred_prefix_bound
import LeanLab.BHP1997.S146RepeatedPrime

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-! ### Private helpers for `upper_self_scaled_deleted_repeated_prime_bound` -/

private lemma upperC1_eq (ε : ℝ) : upperC1 ε = 93743 / 750000 - ε := by
  unfold upperC1
  norm_num

private lemma upperC1_pos {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  rw [upperC1_eq]
  have h1 : (0 : ℝ) < 1 / 10 ^ 8 := by norm_num
  have h2 : (0 : ℝ) < 93743 / 750000 := by norm_num
  linarith

private lemma upperC1_ge_ninth {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (1 : ℝ) / 9 ≤ upperC1 ε := by
  rw [upperC1_eq]
  have h1 : (1 : ℝ) / 9 ≤ 93743 / 750000 - 1 / 10 ^ 8 := by norm_num
  linarith

private lemma upperC1_le_eighth {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperC1 ε ≤ 1 / 8 := by
  rw [upperC1_eq]
  have h2 : (0 : ℝ) < ε := hε
  linarith

/-- A set of distinct primes, each at least `M ^ c` and each dividing `n ≤ M`, has at most `1 / c`
elements. -/
private lemma card_primeFactors_le_inv {n M : ℕ} (hM : 2 ≤ M) (hnM : n ≤ M) {c : ℝ} (hc : 0 < c)
    {s : Finset ℕ} (hs : s ⊆ n.primeFactors) (hge : ∀ p ∈ s, (M : ℝ) ^ c ≤ (p : ℝ)) :
    (s.card : ℝ) ≤ 1 / c := by
  by_cases hn2 : 2 ≤ n
  · have hpr : ∀ p ∈ s, Prime p := fun p hp =>
      Nat.prime_iff.mp (Nat.mem_primeFactors.mp (hs hp)).1
    have hdvd : ∀ p ∈ s, p ∣ n := fun p hp => (Nat.mem_primeFactors.mp (hs hp)).2.1
    have hprod_dvd : ∏ p ∈ s, p ∣ n := Finset.prod_primes_dvd n hpr hdvd
    have hprod_le : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h := Nat.le_of_dvd (by omega : 0 < n) hprod_dvd
      exact_mod_cast h
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hn0 : (0:ℝ) < (n:ℝ) := by linarith
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hp0 : ∀ p ∈ s, (0:ℝ) < (p : ℝ) := by
      intro p hp
      have h2 : 0 < p := by
        have := (Nat.mem_primeFactors.mp (hs hp)).1.two_le
        omega
      exact_mod_cast h2
    have hlow : ∀ p ∈ s, (n : ℝ) ^ c ≤ (p : ℝ) := by
      intro p hp
      calc (n : ℝ) ^ c ≤ (M : ℝ) ^ c :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnM) hc.le
        _ ≤ (p : ℝ) := hge p hp
    have hlogp : ∀ p ∈ s, c * Real.log (n:ℝ) ≤ Real.log (p:ℝ) := by
      intro p hp
      have h1 : Real.log ((n:ℝ)^c) ≤ Real.log (p:ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hn0 c) (hlow p hp)
      rwa [Real.log_rpow hn0] at h1
    have hlogprod : Real.log (∏ p ∈ s, (p:ℝ)) = ∑ p ∈ s, Real.log (p:ℝ) :=
      Real.log_prod (fun p hp => ne_of_gt (hp0 p hp))
    have hcast : (∏ p ∈ s, ((p : ℕ) : ℝ)) = ((∏ p ∈ s, p : ℕ) : ℝ) := by push_cast; ring
    have hprod_le' : (∏ p ∈ s, (p:ℝ)) ≤ (n:ℝ) := by
      rw [hcast]; exact hprod_le
    have hsumge : (s.card : ℝ) * (c * Real.log (n:ℝ)) ≤ ∑ p ∈ s, Real.log (p:ℝ) := by
      have h1 : ∑ p ∈ s, (c * Real.log (n:ℝ)) ≤ ∑ p ∈ s, Real.log (p:ℝ) :=
        Finset.sum_le_sum hlogp
      rwa [Finset.sum_const, nsmul_eq_mul] at h1
    have hpos_prod : (0:ℝ) < ∏ p ∈ s, (p:ℝ) := Finset.prod_pos (fun p hp => hp0 p hp)
    have hupper : ∑ p ∈ s, Real.log (p:ℝ) ≤ Real.log (n:ℝ) := by
      rw [← hlogprod]
      exact Real.log_le_log hpos_prod hprod_le'
    have hmain : (s.card : ℝ) * (c * Real.log (n:ℝ)) ≤ Real.log (n:ℝ) := le_trans hsumge hupper
    have hcle : (s.card : ℝ) * c ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have hmul := mul_lt_mul_of_pos_right hcon hlogn
      nlinarith [hmain, hmul]
    rw [le_div_iff₀ hc]
    linarith [hcle]
  · have hs0 : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      have hmem : p ∈ n.primeFactors := hs hp
      interval_cases n <;> simp at hmem
    rw [hs0]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private lemma upperRough_le_one (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough
  split_ifs <;> norm_num

private lemma four_rpow_ge_two : (2 : ℝ) ≤ (4 : ℝ) ^ (11 / 20 : ℝ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, ← Real.rpow_natCast (2:ℝ) 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) * (11 / 20)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rwa [Real.rpow_one] at h2

private lemma upperK_nonneg (ε Y : ℝ) (m : ℕ) : 0 ≤ upperK ε Y m := by
  unfold upperK
  exact Finset.sum_nonneg (fun p1 _ =>
    Finset.sum_nonneg (fun p2 _ => Finset.sum_nonneg (fun p3 _ => upperRough_nonneg _ _)))

private lemma upperKept_le_upperK (ε Y : ℝ) (m : ℕ) : upperKept ε Y m ≤ upperK ε Y m := by
  unfold upperKept upperK
  exact Finset.sum_le_sum (fun p1 _ => Finset.sum_le_sum (fun p2 _ => Finset.sum_le_sum (fun p3 _ => by
    split_ifs with h
    · exact le_rfl
    · exact upperRough_nonneg _ _)))

private lemma upperKept_nonneg (ε Y : ℝ) (m : ℕ) : 0 ≤ upperKept ε Y m := by
  unfold upperKept
  exact Finset.sum_nonneg (fun p1 _ =>
    Finset.sum_nonneg (fun p2 _ => Finset.sum_nonneg (fun p3 _ => by
      split_ifs with h
      · exact upperRough_nonneg _ _
      · exact le_rfl)))

/-- A sum of `upperRough` over primes of `n` that are all at least `M ^ c`, where `n ≤ M`, has at
most `1 / c` terms. -/
private lemma sum_rough_filter_le {ε : ℝ} (hc : 0 < upperC1 ε) {M : ℕ} (hM : 2 ≤ M) {n : ℕ}
    (hn : n ≤ M) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ p ∈ n.primeFactors, P p → (M : ℝ) ^ upperC1 ε ≤ (p : ℝ)) (g : ℕ → ℕ) :
    (∑ p ∈ n.primeFactors.filter P, upperRough (g p) (p : ℝ)) ≤ 1 / upperC1 ε := by
  calc ∑ p ∈ n.primeFactors.filter P, upperRough (g p) (p : ℝ)
      ≤ ∑ p ∈ n.primeFactors.filter P, (1 : ℝ) :=
        Finset.sum_le_sum (fun p _ => upperRough_le_one _ _)
    _ = ((n.primeFactors.filter P).card : ℝ) := by simp
    _ ≤ 1 / upperC1 ε :=
        card_primeFactors_le_inv hM hn hc (Finset.filter_subset _ _)
          (fun p hp => hP p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)

set_option maxHeartbeats 1000000 in
/-- The deleted weight at the self scale is a bounded multiple of `(1/c1)^3`. -/
private lemma upperK_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {m : ℕ} (hm : 2 ≤ m) :
    upperK ε (m : ℝ) m ≤ (1 / upperC1 ε) * ((1 / upperC1 ε) * (1 / upperC1 ε)) := by
  classical
  have hc : 0 < upperC1 ε := upperC1_pos hε hε8
  have hcn : (0:ℝ) < 1 / upperC1 ε := by positivity
  unfold upperK
  set F1 : Finset ℕ := m.primeFactors.filter (fun p : ℕ =>
    (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε) with hF1
  set F2 : ℕ → Finset ℕ := fun p1 => (m / p1).primeFactors.filter (fun p : ℕ =>
    (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)) with hF2
  set F3 : ℕ → ℕ → Finset ℕ := fun p1 p2 => (m / p1 / p2).primeFactors.filter (fun p : ℕ =>
    (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)) with hF3
  have h3 : ∀ p1 ∈ F1, ∀ p2 ∈ F2 p1,
      (∑ p3 ∈ F3 p1 p2, upperRough (m / p1 / p2 / p3) (p3 : ℝ)) ≤ 1 / upperC1 ε := by
    intro p1 hp1 p2 hp2
    calc (∑ p3 ∈ F3 p1 p2, upperRough (m / p1 / p2 / p3) (p3 : ℝ))
        ≤ ∑ p3 ∈ F3 p1 p2, (1:ℝ) := Finset.sum_le_sum (fun p3 _ => upperRough_le_one _ _)
      _ = ((F3 p1 p2).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 1 / upperC1 ε := by
          rw [hF3]
          exact card_primeFactors_le_inv hm (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
            hc (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2.1)
  calc (∑ p1 ∈ F1, ∑ p2 ∈ F2 p1, ∑ p3 ∈ F3 p1 p2, upperRough (m / p1 / p2 / p3) (p3 : ℝ))
      ≤ ∑ p1 ∈ F1, ∑ p2 ∈ F2 p1, (1 / upperC1 ε) :=
        Finset.sum_le_sum (fun p1 hp1 => Finset.sum_le_sum (fun p2 hp2 => h3 p1 hp1 p2 hp2))
    _ = ∑ p1 ∈ F1, ((F2 p1).card : ℝ) * (1 / upperC1 ε) := by
        refine Finset.sum_congr rfl (fun p1 _ => ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p1 ∈ F1, (1 / upperC1 ε) * (1 / upperC1 ε) := by
        refine Finset.sum_le_sum (fun p1 hp1 => ?_)
        apply mul_le_mul_of_nonneg_right _ hcn.le
        rw [hF2]
        exact card_primeFactors_le_inv hm (Nat.div_le_self _ _) hc (Finset.filter_subset _ _)
          (fun p hp => (Finset.mem_filter.mp hp).2.1)
    _ = (F1.card : ℝ) * ((1 / upperC1 ε) * (1 / upperC1 ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / upperC1 ε) * ((1 / upperC1 ε) * (1 / upperC1 ε)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hF1]
        exact card_primeFactors_le_inv hm (le_refl m) hc (Finset.filter_subset _ _)
          (fun p hp => (Finset.mem_filter.mp hp).2.1)

set_option maxHeartbeats 1000000 in
/-- The deleted density weight at the self scale is bounded, P0069 page 53. -/
private lemma priv_weight_bounded {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 4 ≤ x → ∀ m ∈ rightInterval ε x,
      |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
          (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m)| ≤ B := by
  have hc : 0 < upperC1 ε := upperC1_pos hε hε8
  have hcn : (0:ℝ) < 1 / upperC1 ε := by positivity
  have hc9 : 1 / 9 ≤ upperC1 ε := upperC1_ge_ninth hε hε8
  have h9 : (1 / upperC1 ε) ≤ 9 := by
    rw [div_le_iff₀ hc]; nlinarith
  have hcube : (1 / upperC1 ε) * ((1 / upperC1 ε) * (1 / upperC1 ε)) ≤ 729 := by
    nlinarith [h9, hcn.le, mul_nonneg hcn.le hcn.le]
  refine ⟨1458, by norm_num, fun x hx4 m hm => ?_⟩
  have hY2 : (2 : ℝ) ≤ x ^ (11 / 20 + ε) := by
    have h1 : (4 : ℝ) ^ (11 / 20 : ℝ) ≤ (4:ℝ) ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4 : ℝ) ^ (11 / 20 + ε) ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow (by norm_num) hx4 (by linarith)
    exact le_trans four_rpow_ge_two (le_trans h1 h2)
  have hY0 : (0:ℝ) < x ^ (11 / 20 + ε) := by linarith
  have hlogY : (0:ℝ) < Real.log (x ^ (11 / 20 + ε)) := Real.log_pos (by linarith)
  have hmem := Finset.mem_Ioc.mp (by simpa [rightInterval] using hm)
  have hm1 : 1 ≤ m := by
    have : (0:ℕ) ≤ ⌊x ^ (11 / 20 + ε)⌋₊ := Nat.zero_le _
    omega
  have hm2 : 2 ≤ m := by
    have h2 : 2 ≤ ⌊x ^ (11 / 20 + ε)⌋₊ := Nat.le_floor (by exact_mod_cast hY2)
    omega
  have hmR : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    le_trans (by exact_mod_cast hmem.2) (Nat.floor_le (by positivity))
  have hlogm : Real.log (m : ℝ) ≤ 2 * Real.log (x ^ (11 / 20 + ε)) := by
    have h1 : Real.log (m : ℝ) ≤ Real.log (2 * x ^ (11 / 20 + ε)) :=
      Real.log_le_log (by exact_mod_cast hm1) hmR
    rw [Real.log_mul (by norm_num) (ne_of_gt hY0)] at h1
    have h2 : Real.log 2 ≤ Real.log (x ^ (11 / 20 + ε)) := Real.log_le_log (by norm_num) hY2
    linarith
  have hratio0 : 0 ≤ Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hm1)) hlogY.le
  have hratio2 : Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) ≤ 2 := by
    rw [div_le_iff₀ hlogY]; linarith
  have hKe := upperKept_le_upperK ε (m : ℝ) m
  have hK0 := upperK_nonneg ε (m : ℝ) m
  have hKle := upperK_le hε hε8 hm2
  have hd1 : 0 ≤ upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m := by linarith
  have hd2 : upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m ≤ 729 := by
    have h1 : upperK ε (m : ℝ) m ≤ 729 := le_trans hKle hcube
    have h2 : 0 ≤ upperKept ε (m : ℝ) m := upperKept_nonneg _ _ _
    linarith [h1, hKe, h2]
  have hrat : |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))| ≤ 2 := by
    rw [abs_of_nonneg hratio0]; exact hratio2
  have hdabs : |upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m| ≤ 729 := by
    rw [abs_of_nonneg hd1]; exact hd2
  calc |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
        (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m)|
      = |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))| *
        |upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m| := abs_mul _ _
    _ ≤ 2 * 729 := mul_le_mul hrat hdabs (abs_nonneg _) (by norm_num)
    _ = 1458 := by norm_num

private lemma two_div_floor_add_one_le {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    2 / ((⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1) ≤ 4 / (N : ℝ) ^ c := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hNc0 : (0:ℝ) < (N:ℝ) ^ c := Real.rpow_pos_of_pos hNpos c
  have hNc1 : (1:ℝ) ≤ (N:ℝ) ^ c := Real.one_le_rpow hN1 hc.le
  by_cases h2 : (2:ℝ) ≤ (N:ℝ) ^ c
  · have hPge : (N:ℝ) ^ c / 2 ≤ (⌊(N : ℝ) ^ c⌋₊ : ℝ) := by
      have h1 : (N:ℝ)^c < (⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    calc 2 / ((⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1) ≤ 2 / ((N:ℝ) ^ c / 2) := by
          gcongr
          linarith
      _ = 4 / (N:ℝ) ^ c := by
          field_simp
          ring
  · have hNc2 : (N:ℝ) ^ c ≤ 2 := le_of_lt (lt_of_not_ge h2)
    have hP1 : 1 ≤ ⌊(N : ℝ) ^ c⌋₊ := Nat.le_floor (by exact_mod_cast hNc1)
    have hP1' : (1:ℝ) ≤ (⌊(N : ℝ) ^ c⌋₊ : ℝ) := by exact_mod_cast hP1
    have hleft : 2 / ((⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hright : (1:ℝ) ≤ 4 / (N:ℝ) ^ c := by
      rw [le_div_iff₀ hNc0]
      linarith
    linarith

set_option maxHeartbeats 2000000 in
private lemma count_repeated_prime_Icc {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ)
      ≤ 5 * (N : ℝ) ^ (1 - upperC1 ε) := by
  classical
  set c := upperC1 ε with hcdef
  have hc : 0 < c := upperC1_pos hε hε8
  have hc1 : c ≤ 1 := by
    have := upperC1_le_eighth hε hε8; linarith
  set α : ℝ := 1 / c - 2 with hαdef
  have hα0 : 0 ≤ α := by
    rw [hαdef]
    have hge2 : (2:ℝ) ≤ 1 / c := by
      rw [le_div_iff₀ hc]
      have h2 : c ≤ 1/2 := by
        have h := upperC1_le_eighth hε hε8
        rw [← hcdef] at h
        linarith
      linarith
    linarith
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  set P : ℕ := ⌊(N : ℝ) ^ c⌋₊ with hPdef
  have hNc1 : (1:ℝ) ≤ (N : ℝ) ^ c := Real.one_le_rpow hN1 hc.le
  have hP1 : 1 ≤ P := Nat.le_floor (by exact_mod_cast hNc1)
  have hPle : (P : ℝ) ≤ (N : ℝ) ^ c := Nat.floor_le (by positivity)
  have hPN : P ≤ N := by
    have h1 : (N : ℝ) ^ c ≤ (N : ℝ) := by
      calc (N:ℝ)^c ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hc1
        _ = (N:ℝ) := Real.rpow_one _
    exact_mod_cast le_trans hPle h1
  set Kf : ℕ → ℕ := fun p => min (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊ with hKf
  set g : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 ^ 2 * x.2 with hg
  set pairs : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 N).sigma (fun p => Finset.Icc 1 (Kf p))
    with hpairs
  set S : Finset ℕ := (Finset.Icc 1 N).filter (fun m : ℕ =>
      ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ c) with hS
  have hex : ∀ m ∈ S, ∃ p : ℕ, p ∈ m.primeFactors ∧ p ^ 2 ∣ m ∧ (m : ℝ) ^ c ≤ (p : ℝ) := by
    intro m hm
    rw [hS] at hm
    have hp := (Finset.mem_filter.mp hm).2
    push_neg at hp
    exact hp
  let pw : ℕ → ℕ := fun m =>
    if h : ∃ p : ℕ, p ∈ m.primeFactors ∧ p ^ 2 ∣ m ∧ (m : ℝ) ^ c ≤ (p : ℝ)
      then Classical.choose h else 0
  have hpw : ∀ m ∈ S, pw m ∈ m.primeFactors ∧ (pw m) ^ 2 ∣ m ∧ (m : ℝ) ^ c ≤ (pw m : ℝ) := by
    intro m hm
    have h := hex m hm
    have he : pw m = Classical.choose h := by
      unfold pw
      rw [dif_pos h]
    rw [he]
    exact Classical.choose_spec h
  have hmem : ∀ m ∈ S, ∃ x ∈ pairs, g x = m := by
    intro m hm
    obtain ⟨hp1, hp2, hp3⟩ := hpw m hm
    rw [hS] at hm
    have hmI : m ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hm).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hmI).2
    have hpprime : (pw m).Prime := (Nat.mem_primeFactors.mp hp1).1
    have hpdvd : pw m ∣ m := (Nat.mem_primeFactors.mp hp1).2.1
    have hp0 : 0 < pw m := by have := hpprime.two_le; omega
    have hpN : pw m ≤ N := le_trans (Nat.le_of_dvd (by omega) hpdvd) hmN
    have hpge1 : 1 ≤ pw m := by omega
    set k : ℕ := m / (pw m) ^ 2 with hk
    have hkeq : (pw m) ^ 2 * k = m := by rw [hk]; exact Nat.mul_div_cancel' hp2
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hkeq; omega
      · exact h
    have hkN : k ≤ N / (pw m) ^ 2 := by rw [hk]; exact Nat.div_le_div_right hmN
    have hkα : k ≤ ⌊(pw m : ℝ) ^ α⌋₊ := by
      apply Nat.le_floor
      have hpR : (0:ℝ) < (pw m : ℝ) := by exact_mod_cast hp0
      have hmle : (m : ℝ) ≤ (pw m : ℝ) ^ (1 / c) := by
        have h1 : ((m : ℝ) ^ c) ^ (1 / c) ≤ ((pw m : ℝ)) ^ (1 / c) :=
          Real.rpow_le_rpow (by positivity) hp3 (by positivity)
        have h2 : ((m : ℝ) ^ c) ^ (1 / c) = (m : ℝ) := by
          rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (m:ℝ))]
          have h3 : c * (1 / c) = 1 := by field_simp
          rw [h3, Real.rpow_one]
        rwa [h2] at h1
      have hkR : ((k : ℕ) : ℝ) = (m : ℝ) / ((pw m : ℝ)) ^ (2:ℝ) := by
        rw [hk, eq_div_iff (by positivity)]
        have h : ((pw m : ℝ)) ^ 2 * (k:ℝ) = (m:ℝ) := by exact_mod_cast hkeq
        have h2 : ((pw m : ℝ)) ^ (2:ℝ) = ((pw m : ℝ)) ^ 2 := Real.rpow_natCast _ 2
        rw [h2]; linarith [h]
      rw [hkR]
      calc (m : ℝ) / ((pw m : ℝ)) ^ (2:ℝ) ≤ ((pw m : ℝ)) ^ (1 / c) / ((pw m : ℝ)) ^ (2:ℝ) := by
            gcongr
        _ = ((pw m : ℝ)) ^ (1 / c - 2) := by
            rw [Real.rpow_sub hpR]
        _ = ((pw m : ℝ)) ^ α := by rw [hαdef]
    refine ⟨⟨pw m, k⟩, ?_, ?_⟩
    · rw [hpairs]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpge1, hpN⟩, ?_⟩
      rw [hKf]
      exact Finset.mem_Icc.mpr ⟨hk1, le_min hkN hkα⟩
    · rw [hg]
      exact hkeq
  have hcard1 : S.card ≤ pairs.card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := pairs) (f := g))
    intro m hm
    obtain ⟨x, hx, hgx⟩ := hmem m hm
    exact Finset.mem_image.mpr ⟨x, hx, hgx⟩
  have hcard2 : (pairs.card : ℝ) = ∑ p ∈ Finset.Icc 1 N, (Kf p : ℝ) := by
    rw [hpairs, Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    simp [hKf]
  have hpart1 : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (Kf p : ℝ)
      ≤ (N:ℝ)^(1-c) := by
    have hsub : (Finset.Icc 1 N).filter (fun p => p ≤ P) ⊆ Finset.Icc 1 P := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
    have hKle : ∀ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (Kf p : ℝ) ≤ (p:ℝ)^α := by
      intro p hp
      rw [hKf]
      beta_reduce
      have h1 : ((min (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ ((⌊(p : ℝ) ^ α⌋₊ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (min_le_right (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊)
      exact le_trans h1 (Nat.floor_le (by positivity))
    calc ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (Kf p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (p:ℝ)^α := Finset.sum_le_sum hKle
      _ ≤ ∑ p ∈ Finset.Icc 1 P, (p:ℝ)^α :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Real.rpow_nonneg (by positivity) _)
      _ ≤ ∑ p ∈ Finset.Icc 1 P, (P:ℝ)^α := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hp).2) hα0
      _ = (P:ℝ) * (P:ℝ)^α := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp
      _ = (P:ℝ)^(α+1) := by
          have hPpos : (0:ℝ) < (P:ℝ) := by exact_mod_cast (by omega : 0 < P)
          rw [Real.rpow_add hPpos, Real.rpow_one]; ring
      _ ≤ ((N:ℝ)^c)^(α+1) := Real.rpow_le_rpow (by positivity) hPle (by linarith)
      _ = (N:ℝ)^(1-c) := by
          rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (N:ℝ))]
          have hexp : c * (α + 1) = 1 - c := by
            rw [hαdef]; field_simp; ring
          rw [hexp]
  have hpart2 : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), (Kf p : ℝ)
      ≤ 4 * (N:ℝ)^(1-c) := by
    have hKle : ∀ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P),
        (Kf p : ℝ) ≤ (N:ℝ) * ((p:ℝ)^2)⁻¹ := by
      intro p hp
      rw [hKf]
      beta_reduce
      have h1 : ((min (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ (((N / p ^ 2 : ℕ)) : ℝ) :=
        Nat.cast_le.mpr (min_le_left (N / p ^ 2) ⌊(p : ℝ) ^ α⌋₊)
      refine le_trans h1 (le_trans Nat.cast_div_le ?_)
      rw [div_eq_mul_inv]
      push_cast
      rfl
    calc ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), (Kf p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), (N:ℝ) * ((p:ℝ)^2)⁻¹ :=
          Finset.sum_le_sum hKle
      _ = (N:ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), ((p:ℝ)^2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ (N:ℝ) * ∑ p ∈ Finset.Ioo P (N+1), ((p:ℝ)^2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => by positivity)
          intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
          have hpN : p ≤ N := (Finset.mem_Icc.mp h1).2
          have hpP : P < p := by omega
          exact Finset.mem_Ioo.mpr ⟨hpP, by omega⟩
      _ ≤ (N:ℝ) * (2 / ((P:ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_Ioo_inv_sq_le (α := ℝ) P (N+1)
      _ ≤ 4 * (N:ℝ)^(1-c) := by
          have h2 : 2 / ((P:ℝ) + 1) ≤ 4 / (N:ℝ)^c := by
            have h := two_div_floor_add_one_le hN hc hc1
            rw [← hPdef] at h
            exact h
          calc (N:ℝ) * (2 / ((P:ℝ)+1)) ≤ (N:ℝ) * (4 / (N:ℝ)^c) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 4 * (N:ℝ)^(1-c) := by
                rw [Real.rpow_sub hNpos, Real.rpow_one]
                field_simp
  have hsum : ∑ p ∈ Finset.Icc 1 N, (Kf p : ℝ) ≤ 5 * (N:ℝ)^(1-c) := by
    have hsplit : ∑ p ∈ Finset.Icc 1 N, (Kf p : ℝ)
        = ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p ≤ P), (Kf p : ℝ)
          + ∑ p ∈ (Finset.Icc 1 N).filter (fun p => ¬ p ≤ P), (Kf p : ℝ) := by
      rw [eq_comm]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [hsplit]
    linarith [hpart1, hpart2]
  calc (S.card : ℝ) ≤ (pairs.card : ℝ) := by exact_mod_cast hcard1
    _ = ∑ p ∈ Finset.Icc 1 N, (Kf p : ℝ) := hcard2
    _ ≤ 5 * (N:ℝ)^(1-c) := hsum

set_option maxHeartbeats 1000000 in
private lemma priv_repeated_prime_count {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x →
      (((rightInterval ε x).filter (fun m : ℕ =>
          ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ)
        ≤ C * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by
  classical
  have hc : 0 < upperC1 ε := upperC1_pos hε hε8
  have hc1 : upperC1 ε ≤ 1 := by
    have := upperC1_le_eighth hε hε8; linarith
  refine ⟨16, fun x hx4 => ?_⟩
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY2 : (2:ℝ) ≤ Y := by
    rw [hY]
    have h1 : (4 : ℝ) ^ (11 / 20 : ℝ) ≤ (4:ℝ) ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4 : ℝ) ^ (11 / 20 + ε) ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_le_rpow (by norm_num) hx4 (by linarith)
    exact le_trans four_rpow_ge_two (le_trans h1 h2)
  have hY0 : (0:ℝ) < Y := by linarith
  have hY1 : (1:ℝ) ≤ Y := by linarith
  have hYp1 : (1:ℝ) ≤ Y ^ (1 - upperC1 ε) := Real.one_le_rpow hY1 (by linarith)
  have hN1 : 1 ≤ ⌊2 * Y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hNle : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hsub : (rightInterval ε x).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
      ⊆ (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
    have hmm := Finset.mem_Ioc.mp (by rw [rightInterval] at h1; exact h1)
    have hm1 : 1 ≤ m := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by rw [hY]; exact hmm.2⟩, h2⟩
  have hNpow : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ^ (1 - upperC1 ε) ≤ 2 * Y ^ (1 - upperC1 ε) := by
    calc ((⌊2 * Y⌋₊ : ℕ) : ℝ) ^ (1 - upperC1 ε) ≤ (2 * Y) ^ (1 - upperC1 ε) :=
          Real.rpow_le_rpow (by positivity) hNle (by linarith)
      _ = (2:ℝ) ^ (1 - upperC1 ε) * Y ^ (1 - upperC1 ε) := Real.mul_rpow (by norm_num) hY0.le
      _ ≤ 2 * Y ^ (1 - upperC1 ε) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
          calc (2:ℝ) ^ (1 - upperC1 ε) ≤ (2:ℝ) ^ (1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
  have hbound := count_repeated_prime_Icc hε hε8 ⌊2 * Y⌋₊ hN1
  have hfinal : (((rightInterval ε x).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ)
      ≤ 16 * Y ^ (1 - upperC1 ε) := by
    have h1 : (((rightInterval ε x).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ)
        ≤ (((Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun m : ℕ =>
        ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : 5 * (((⌊2 * Y⌋₊ : ℕ) : ℝ) ^ (1 - upperC1 ε)) ≤ 10 * Y ^ (1 - upperC1 ε) := by
      nlinarith [hNpow]
    linarith [h1, hbound, h2]
  calc _ ≤ 16 * Y ^ (1 - upperC1 ε) := hfinal
    _ = 16 * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by rw [hY]

/-- LEAF: repeated prime factors in the deleted part of k_m, P0069 page 53. MEDIUM, for Open
Math OS: on J, the terms with p^2 ∣ m for a prime p ≥ m^c1, weighted by log m over log Y, have mass
at most C Y^(1-c1). Bounded weight, at most (1/c1)^3 triples, and at most 2Y Σ_{p ≥ Y^c1} p^(-2)
plus (2Y)^(1/2) such m, with c1 about 1/8. Easier than the parent: a counting bound, no density.
Non-vacuity: m = q^2 r in J with q a prime near Y^c1. -/
theorem upper_self_scaled_deleted_repeated_prime_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 0 else 1)) : ℝ) : ℂ))‖ ≤
          C * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by
  obtain ⟨B, hB0, hB⟩ := priv_weight_bounded hε hε8
  obtain ⟨C, hC⟩ := priv_repeated_prime_count hε hε8
  refine ⟨max (max C 4) 0 + |B| * |C| + 1, fun x hx t _ _ => ?_⟩
  have hbase : (max (max C 4) 0 : ℝ) ≤ max (max C 4) 0 + |B| * |C| + 1 := by
    have : (0:ℝ) ≤ |B| * |C| + 1 := by positivity
    linarith
  have hx4 : (4:ℝ) ≤ x :=
    le_trans (le_trans (le_max_right C 4) (le_max_left _ 0)) (le_trans hbase hx)
  have hxC : C ≤ x :=
    le_trans (le_trans (le_max_left C 4) (le_max_left _ 0)) (le_trans hbase hx)
  set P : ℕ → Prop := fun m => ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
  set S := (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)
  set T := (rightInterval ε x).filter (fun m : ℕ => ¬ P m)
  set w : ℕ → ℝ := fun m => Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
          (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m)
  have hY : 0 ≤ (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by positivity
  have hcast : (∑ m ∈ S, (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if P m then 0 else 1)) : ℝ) : ℂ))) =
      (((∑ m ∈ S, w m * (if P m then 0 else 1) : ℝ)) : ℂ) := by
    push_cast [w]; refine Finset.sum_congr rfl (fun m _ => ?_); ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hterm : ∀ m ∈ S, |w m * (if P m then 0 else 1)| ≤
      |B| * (if P m then 0 else 1) := by
    intro m hm
    have hmJ : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
    by_cases h : P m
    · simp [h]
    · simp only [h, if_false, mul_one]
      exact le_trans (hB x hx4 m hmJ) (le_abs_self B)
  calc |∑ m ∈ S, w m * (if P m then 0 else 1)|
      ≤ ∑ m ∈ S, |w m * (if P m then 0 else 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S, |B| * (if P m then 0 else 1) := Finset.sum_le_sum hterm
    _ = |B| * ((S.filter (fun m => ¬ P m)).card : ℝ) := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_one]
    _ ≤ |B| * (T.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact_mod_cast Finset.card_le_card (fun m hm => by
          simp only [S, T, Finset.mem_filter] at hm ⊢; exact ⟨hm.1.1, hm.2⟩)
    _ ≤ |B| * (C * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε)) :=
        mul_le_mul_of_nonneg_left (hC x hx4) (abs_nonneg _)
    _ ≤ |B| * (|C| * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hY) (abs_nonneg _)
    _ ≤ (max (max C 4) 0 + |B| * |C| + 1) * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := by
        have h1 : (0:ℝ) ≤ (max (max C 4) 0) := le_max_right _ _
        have h2 : 0 ≤ (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) := hY
        have h3 : (0:ℝ) ≤ |B| * |C| + 1 := by positivity
        nlinarith [mul_nonneg h1 h2, mul_nonneg h3 h2, mul_nonneg (abs_nonneg B) (abs_nonneg C)]



/-- LEAF: the main part of the deleted density of P0069 page 53, the set E not covered by
Lemma 33. HARD, for Codex: k_m minus its kept part at the self scale, restricted to m with no
repeated prime factor p ≥ m^c1 and weighted by log m over log Y, has on each segment from Y to t,
Y ≤ t ≤ 2Y, mass upperDeletedIntegral over log Y per element up to C Y (log x)^(-A). The prime
number theorem with de la Vallee Poussin error for p1, p2, p3 and the Buchstab asymptotic for the
cofactor n4, then partial summation to the triple integral over E. Easier than the parent: the
repeated prime terms are removed. Non-vacuity: at t = 2Y the segment is the whole interval. -/
theorem upper_self_scaled_deleted_squarefree_centred_prefix_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            ((upperDeletedIntegral ω ε : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  sorry

/-- Proved: the power saving Y^(1-c1) beats every power of log. -/
theorem upper_self_scaled_power_saving {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (A : ℝ) (hA : 0 < A) (C1 : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      C1 * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  set s : ℝ := 11 / 20 + ε with hs
  set c : ℝ := upperC1 ε with hc
  have hc0 : 0 < c := by rw [hc]; unfold upperC1; norm_num; linarith
  have hs0 : 0 < s := by rw [hs]; linarith
  have hlo := (isLittleO_log_rpow_rpow_atTop A (mul_pos hs0 hc0)).bound (c := 1) one_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max (max N 2) |C1|, fun x hx => ?_⟩
  have hx2 : (2:ℝ) ≤ x := le_trans (le_trans (le_max_right N 2) (le_max_left _ _)) hx
  have hxN : N ≤ x := le_trans (le_trans (le_max_left N 2) (le_max_left _ _)) hx
  have hC1 : |C1| ≤ max (max N 2) |C1| := le_max_right _ _
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hb := hN x hxN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hb
  have hlA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hl0 A
  have key : x ^ (-(s * c)) ≤ Real.log x ^ (-A) := by
    rw [Real.rpow_neg hx0.le, Real.rpow_neg hl0.le]
    exact inv_anti₀ hlA hb
  have hpow : (x ^ s) ^ (1 - c) = x ^ s * x ^ (-(s * c)) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; ring_nf
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le _
  rw [hpow]
  calc C1 * (x ^ s * x ^ (-(s * c))) ≤ |C1| * (x ^ s * x ^ (-(s * c))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C1| * (x ^ s * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hxs) (abs_nonneg _)
    _ ≤ max (max N 2) |C1| * (x ^ s * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hC1 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The statement of `upper_self_scaled_deleted_centred_prefix_bound` of the imported file,
verbatim, assembled from the two leaves and the proved power saving lemma: the deleted part splits
as the repeated prime part plus the main part, and the triangle inequality adds the bounds. -/
theorem upper_self_scaled_deleted_centred_prefix_bound_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) : ℝ) : ℂ) -
            ((upperDeletedIntegral ω ε : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := upper_self_scaled_deleted_repeated_prime_bound hε hε8
  obtain ⟨C2, hC2⟩ :=
    upper_self_scaled_deleted_squarefree_centred_prefix_bound h4 h9 hω hz hε hε8 A hA
  obtain ⟨C3, hC3⟩ := upper_self_scaled_power_saving hε hε8 A hA C1
  refine ⟨max (max (max C1 C2) C3) 1 + |C2| + |C3|, fun x hx t htl htu => ?_⟩
  have hab : 0 ≤ |C2| + |C3| := by positivity
  have hmx : max (max (max C1 C2) C3) 1 ≤ x := by linarith
  have hx1 : C1 ≤ x := le_trans (le_trans (le_trans (le_max_left C1 C2) (le_max_left _ C3))
    (le_max_left _ 1)) hmx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_trans (le_max_right C1 C2) (le_max_left _ C3))
    (le_max_left _ 1)) hmx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_right _ C3) (le_max_left _ 1)) hmx
  have hxo : (1 : ℝ) ≤ x := le_trans (le_max_right _ 1) hmx
  set L : ℝ := Real.log (x ^ (11 / 20 + ε)) with hL
  set d : ℝ := upperDeletedIntegral ω ε with hd
  set S := (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) with hS
  have hsum : ∀ m ∈ S, ((((Real.log (m : ℝ) / L *
              (upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / (L : ℂ))) =
      ((((Real.log (m : ℝ) / L *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 0 else 1)) : ℝ) : ℂ))
      + (((Real.log (m : ℝ) / L *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / (L : ℂ))) := by
    intro m _
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg hxo) _)
  refine le_trans (norm_add_le _ _) ?_
  have e1 := hC1 x hx1 t htl htu
  have e2 := hC2 x hx2 t htl htu
  have e3 := hC3 x hx3
  have hc : C3 + C2 ≤ max (max (max C1 C2) C3) 1 + |C2| + |C3| := by
    have : (0:ℝ) ≤ max (max (max C1 C2) C3) 1 := le_trans (by norm_num) (le_max_right _ 1)
    linarith [le_abs_self C2, le_abs_self C3]
  calc _ ≤ C3 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
        C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := add_le_add (le_trans e1 e3) e2
    _ = (C3 + C2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ (max (max (max C1 C2) C3) 1 + |C2| + |C3|) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hc hYL
    _ = _ := by ring

end LeanLab.BHP1997.Upper312Route
