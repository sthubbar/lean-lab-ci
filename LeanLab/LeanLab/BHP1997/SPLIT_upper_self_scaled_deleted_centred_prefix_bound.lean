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

private lemma atom_le_iff {x k u η : ℝ} (hk0 : 0 ≤ k) (hk3 : k ≤ 3) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (hfar : 100 * η < |x - k|) : (x / u ≤ k ↔ x ≤ k) ∧ (x / u < k ↔ x < k) ∧ (k ≤ x / u ↔ k ≤ x) ∧ (k < x / u ↔ k < x) := by
  have hupos : 0 < u := (by linarith); have hkδ : k * (u - 1) ≤ 100 * η := (by have h0 : 0 ≤ u - 1 := (by linarith); nlinarith [hk0, hk3, h0, hδ]); refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h; rw [div_le_iff₀ hupos] at h; by_contra hx; push_neg at hx; have hpos : 0 < x - k := (by linarith); have h1 : |x - k| = x - k := abs_of_pos hpos; have h2 : x - k ≤ k * (u - 1) := (by nlinarith); linarith [hfar, h1, h2, hkδ]
  · intro h
    rw [div_le_iff₀ hupos]; by_cases hx0 : 0 ≤ x
    · nlinarith [hx0, hk0, h, hu]
    · have hxneg : x < 0 := lt_of_not_ge hx0; nlinarith [hxneg, hk0, hu]
  · intro h
    rw [div_lt_iff₀ hupos] at h; by_contra hx; push_neg at hx; rcases lt_or_eq_of_le hx with hlt | heq
    · have hpos : 0 < x - k := (by linarith); have h1 : |x - k| = x - k := abs_of_pos hpos; have h2 : x - k < k * (u - 1) := (by nlinarith); linarith [hfar, h1, h2, hkδ]
    · subst heq; simp only [sub_self, abs_zero] at hfar; linarith
  · intro h
    rw [div_lt_iff₀ hupos]; by_cases hx0 : 0 ≤ x
    · nlinarith [hx0, hk0, h, hu]
    · have hxneg : x < 0 := lt_of_not_ge hx0; nlinarith [hxneg, hk0, hu]
  · intro h; rw [le_div_iff₀ hupos] at h; nlinarith [h, hk0, hu]
  · intro h
    by_contra hx; push_neg at hx; rw [div_lt_iff₀ hupos] at hx; rcases lt_or_eq_of_le h with hlt | heq
    · have hpos : 0 < x - k := (by linarith); have h1 : |x - k| = x - k := abs_of_pos hpos; have h2 : x - k < k * (u - 1) := (by nlinarith); linarith [hfar, h1, h2, hkδ]
    · subst heq; simp only [sub_self, abs_zero] at hfar; linarith
  · intro h; rw [lt_div_iff₀ hupos] at h; nlinarith [h, hk0, hu]
  · intro h; by_contra hx; push_neg at hx; rw [div_le_iff₀ hupos] at hx; have hpos : 0 < x - k := (by linarith); have h1 : |x - k| = x - k := abs_of_pos hpos; have h2 : x - k ≤ k * (u - 1) := (by nlinarith); linarith [hfar, h1, h2, hkδ]
set_option maxHeartbeats 2000000 in
private lemma pairRegion_scale_iff {ε x y u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (h2 : 100 * η < |x - 1/2|) (h3 : 100 * η < |y - ((1+7*(2*(1/16-1/10^5)))/15 - ε)|) (h4 : 100 * η < |y - ((36*(2*(1/16-1/10^5))-2)/11 - ε)|) (h5 : 100 * η < |(2*y - x) - (2*(1/16-1/10^5) - ε)|) (h6 : 100 * η < |x - ((36*(2*(1/16-1/10^5))-2)/11 - ε)|) (h7 : 100 * η < |(4*x + 3*y) - (2 + (2*(1/16-1/10^5) - ε))|) (h8 : 100 * η < |(4*x + 3*y) - (2 - (2*(1/16-1/10^5) - ε))|) (h9 : 100 * η < |(4*x + y) - (2 + (2*(1/16-1/10^5) - ε))|) (h10 : 100 * η < |(4*x + y) - (2 - (2*(1/16-1/10^5) - ε))|) : upperPairRegion ε (x/u) (y/u) ↔ upperPairRegion ε x y := by
  have hupos : 0 < u := (by linarith); have hT0 : (0 : ℝ) ≤ 2*(1/16-1/10^5) := (by norm_num); have hc1 : 0 ≤ (1+7*(2*(1/16-1/10^5)))/15 - ε := (by norm_num; linarith [hε8]); have hc1' : (1+7*(2*(1/16-1/10^5)))/15 - ε ≤ 3 := (by norm_num; linarith [hε]); have hc2 : 0 ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε := (by norm_num; linarith [hε8]); have hc2' : (36*(2*(1/16-1/10^5))-2)/11 - ε ≤ 3 := (by norm_num; linarith [hε]); have hτ : 0 ≤ 2*(1/16-1/10^5) - ε := (by norm_num; linarith [hε8]); have hτ' : 2*(1/16-1/10^5) - ε ≤ 3 := (by norm_num; linarith [hε]); have h2p : 0 ≤ 2 + (2*(1/16-1/10^5) - ε) := (by norm_num; linarith [hε8]); have h2p' : 2 + (2*(1/16-1/10^5) - ε) ≤ 3 := (by norm_num; linarith [hε]); have h2m : 0 ≤ 2 - (2*(1/16-1/10^5) - ε) := (by norm_num; linarith [hε8]); have h2m' : 2 - (2*(1/16-1/10^5) - ε) ≤ 3 := (by norm_num; linarith [hε]); have hh := atom_le_iff (x := x) (k := 1/2) (u := u) (η := η) (by norm_num) (by norm_num) hu hη0 hδ h2; have h3a := atom_le_iff (x := y) (k := (1+7*(2*(1/16-1/10^5)))/15 - ε) (u := u) (η := η) hc1 hc1' hu hη0 hδ h3; have h4a := atom_le_iff (x := y) (k := (36*(2*(1/16-1/10^5))-2)/11 - ε) (u := u) (η := η) hc2 hc2' hu hη0 hδ h4; have h5a := atom_le_iff (x := 2*y - x) (k := 2*(1/16-1/10^5) - ε) (u := u) (η := η) hτ hτ' hu hη0 hδ h5; have h6a := atom_le_iff (x := x) (k := (36*(2*(1/16-1/10^5))-2)/11 - ε) (u := u) (η := η) hc2 hc2' hu hη0 hδ h6; have h7a := atom_le_iff (x := 4*x + 3*y) (k := 2 + (2*(1/16-1/10^5) - ε)) (u := u) (η := η) h2p h2p' hu hη0 hδ h7; have h8a := atom_le_iff (x := 4*x + 3*y) (k := 2 - (2*(1/16-1/10^5) - ε)) (u := u) (η := η) h2m h2m' hu hη0 hδ h8; have h9a := atom_le_iff (x := 4*x + y) (k := 2 + (2*(1/16-1/10^5) - ε)) (u := u) (η := η) h2p h2p' hu hη0 hδ h9; have h10a := atom_le_iff (x := 4*x + y) (k := 2 - (2*(1/16-1/10^5) - ε)) (u := u) (η := η) h2m h2m' hu hη0 hδ h10; have h1a : (y / u ≤ x / u) ↔ (y ≤ x) := (by rw [div_le_div_iff₀ hupos hupos]; constructor <;> intro h <;> nlinarith); have e2 : (x / u ≤ 1/2) ↔ (x ≤ 1/2) := hh.1
  have e3 : ((1+7*(2*(1/16-1/10^5)))/15 - ε ≤ y / u) ↔ ((1+7*(2*(1/16-1/10^5)))/15 - ε ≤ y) := by
    have := h3a.2.2.1; exact this
  have e4 : (y / u ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε) ↔ (y ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε) := h4a.1
  have e5 : (2 * (y / u) - 2*(1/16-1/10^5) + ε ≤ x / u) ↔ (2 * y - 2*(1/16-1/10^5) + ε ≤ x) := by
    have hiff1 : (2 * (y/u) - 2*(1/16-1/10^5) + ε ≤ x/u) ↔ ((2*y - x)/u ≤ 2*(1/16-1/10^5) - ε) := by
      have heq : 2 * (y/u) - 2*(1/16-1/10^5) + ε - x/u = (2*y - x)/u - (2*(1/16-1/10^5) - ε) := (by field_simp; ring)
      constructor <;> intro h <;> linarith [heq]
    have hiff2 : ((2*y - x) ≤ 2*(1/16-1/10^5) - ε) ↔ (2 * y - 2*(1/16-1/10^5) + ε ≤ x) := by
      constructor <;> intro h <;> linarith
    exact hiff1.trans (h5a.1.trans hiff2)
  have e6 : (x / u ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε) ↔ (x ≤ (36*(2*(1/16-1/10^5))-2)/11 - ε) := h6a.1
  have e7 : (|4 * (x / u) + 3 * (y / u) - 2| ≤ 2*(1/16-1/10^5) - ε) ↔ (|4 * x + 3 * y - 2| ≤ 2*(1/16-1/10^5) - ε) := by
    have hL : |4 * (x / u) + 3 * (y / u) - 2| = |(4*x + 3*y)/u - 2| := (by congr 1; field_simp)
    rw [hL, abs_le, abs_le]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1 : 2 - (2*(1/16-1/10^5) - ε) ≤ 4*x + 3*y := h8a.2.2.1.mp (by linarith)
      have h2 : 4*x + 3*y ≤ 2 + (2*(1/16-1/10^5) - ε) := h7a.1.mp (by linarith)
      constructor <;> linarith
    · rintro ⟨hlo, hhi⟩
      have h1 : 2 - (2*(1/16-1/10^5) - ε) ≤ (4*x + 3*y)/u := h8a.2.2.1.mpr (by linarith)
      have h2 : (4*x + 3*y)/u ≤ 2 + (2*(1/16-1/10^5) - ε) := h7a.1.mpr (by linarith)
      constructor <;> linarith
  have e8 : (|4 * (x / u) + (y / u) - 2| ≤ 2*(1/16-1/10^5) - ε) ↔ (|4 * x + y - 2| ≤ 2*(1/16-1/10^5) - ε) := by
    have hL : |4 * (x / u) + (y / u) - 2| = |(4*x + y)/u - 2| := (by congr 1; field_simp)
    rw [hL, abs_le, abs_le]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1 : 2 - (2*(1/16-1/10^5) - ε) ≤ 4*x + y := h10a.2.2.1.mp (by linarith)
      have h2 : 4*x + y ≤ 2 + (2*(1/16-1/10^5) - ε) := h9a.1.mp (by linarith)
      constructor <;> linarith
    · rintro ⟨hlo, hhi⟩
      have h1 : 2 - (2*(1/16-1/10^5) - ε) ≤ (4*x + y)/u := h10a.2.2.1.mpr (by linarith)
      have h2 : (4*x + y)/u ≤ 2 + (2*(1/16-1/10^5) - ε) := h9a.1.mpr (by linarith)
      constructor <;> linarith
  unfold upperPairRegion; constructor
  · rintro ⟨h1, h2', h3', h4', h5'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h1a.mp h1
    · exact e2.mp h2'
    · exact e3.mp h3'
    · exact e4.mp h4'
    · rcases h5' with ⟨ha, hb⟩ | h | h
      · left; exact ⟨e5.mp ha, e6.mp hb⟩
      · right; left; exact e7.mp h
      · right; right; exact e8.mp h
  · rintro ⟨h1, h2', h3', h4', h5'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h1a.mpr h1
    · exact e2.mpr h2'
    · exact e3.mpr h3'
    · exact e4.mpr h4'
    · rcases h5' with ⟨ha, hb⟩ | h | h
      · left; exact ⟨e5.mpr ha, e6.mpr hb⟩
      · right; left; exact e7.mpr h
      · right; right; exact e8.mpr h
set_option maxHeartbeats 2000000 in
private lemma upperPrimeCovered_scale_iff {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (hfar : ∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k|) : upperPrimeCovered ε (a / u) (b / u) (c / u) ↔ upperPrimeCovered ε a b c := by
  unfold upperPrimeCovered; have p1 : upperPairRegion ε ((a/u)) ((b/u)) ↔ upperPairRegion ε (a) (b) := (by have h2 : 100 * η < |a - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |b - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (b) - (a) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (2) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a) + 3 * (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a) + 3 * (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a) + (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a) + (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := a) (y := b) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p2 : upperPairRegion ε ((b/u)) ((a/u)) ↔ upperPairRegion ε (b) (a) := (by have h2 : 100 * η < |b - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a) - (b) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (-1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (b) + 3 * (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (b) + 3 * (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (b) + (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (b) + (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := b) (y := a) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p3 : upperPairRegion ε ((a/u)) ((c/u)) ↔ upperPairRegion ε (a) (c) := (by have h2 : 100 * η < |a - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (c) - (a) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (0) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a) + 3 * (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (0) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a) + 3 * (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (0) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a) + (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a) + (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := a) (y := c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p4 : upperPairRegion ε ((c/u)) ((a/u)) ↔ upperPairRegion ε (c) (a) := (by have h2 : 100 * η < |c - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a) - (c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (0) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (c) + 3 * (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (0) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (c) + 3 * (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (0) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (c) + (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (0) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (c) + (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (0) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := c) (y := a) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p5 : upperPairRegion ε ((b/u)) ((c/u)) ↔ upperPairRegion ε (b) (c) := (by have h2 : 100 * η < |b - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (c) - (b) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (0) (-1) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (b) + 3 * (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (b) + 3 * (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (b) + (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (b) + (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := b) (y := c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p6 : upperPairRegion ε ((c/u)) ((b/u)) ↔ upperPairRegion ε (c) (b) := (by have h2 : 100 * η < |c - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |b - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (b) - (c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (0) (2) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (c) + 3 * (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (c) + 3 * (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (c) + (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (c) + (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (0) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := c) (y := b) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p7 : upperPairRegion ε ((a/u) + (b/u)) ((c/u)) ↔ upperPairRegion ε (a + b) (c) := (by simp only [← add_div]; have h2 : 100 * η < |a + b - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (c) - (a + b) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (-1) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a + b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a + b) + 3 * (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a + b) + 3 * (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a + b) + (c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a + b) + (c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := a + b) (y := c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p8 : upperPairRegion ε ((c/u)) ((a/u) + (b/u)) ↔ upperPairRegion ε (c) (a + b) := (by simp only [← add_div]; have h2 : 100 * η < |c - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a + b - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a + b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a + b) - (c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (2) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (c) + 3 * (a + b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (c) + 3 * (a + b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (c) + (a + b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (c) + (a + b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := c) (y := a + b) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p9 : upperPairRegion ε ((a/u) + (c/u)) ((b/u)) ↔ upperPairRegion ε (a + c) (b) := (by simp only [← add_div]; have h2 : 100 * η < |a + c - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |b - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (b) - (a + c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (2) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a + c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a + c) + 3 * (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a + c) + 3 * (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a + c) + (b) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a + c) + (b) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := a + c) (y := b) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p10 : upperPairRegion ε ((b/u)) ((a/u) + (c/u)) ↔ upperPairRegion ε (b) (a + c) := (by simp only [← add_div]; have h2 : 100 * η < |b - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a + c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a + c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a + c) - (b) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (-1) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |b - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (b) + 3 * (a + c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (b) + 3 * (a + c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (b) + (a + c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (b) + (a + c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := b) (y := a + c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p11 : upperPairRegion ε ((b/u) + (c/u)) ((a/u)) ↔ upperPairRegion ε (b + c) (a) := (by simp only [← add_div]; have h2 : 100 * η < |b + c - (1/2)| := (by have h := hfar (1/2) (by simp) (0) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |a - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (a) - (b + c) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (2) (-1) (-1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |b + c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (b + c) + 3 * (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (b + c) + 3 * (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (3) (4) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (b + c) + (a) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (b + c) + (a) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (1) (4) (4) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := b + c) (y := a) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); have p12 : upperPairRegion ε ((a/u)) ((b/u) + (c/u)) ↔ upperPairRegion ε (a) (b + c) := (by simp only [← add_div]; have h2 : 100 * η < |a - (1/2)| := (by have h := hfar (1/2) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h3 : 100 * η < |b + c - (((1+7*(2*(1/16-1/10^5)))/15 - ε))| := (by have h := hfar (((1+7*(2*(1/16-1/10^5)))/15 - ε)) (by simp) (0) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h4 : 100 * η < |b + c - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (0) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h5 : 100 * η < |2 * (b + c) - (a) - (((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (((2*(1/16-1/10^5)) - ε)) (by simp) (-1) (2) (2) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h6 : 100 * η < |a - (((36*(2*(1/16-1/10^5))-2)/11 - ε))| := (by have h := hfar (((36*(2*(1/16-1/10^5))-2)/11 - ε)) (by simp) (1) (0) (0) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h7 : 100 * η < |4 * (a) + 3 * (b + c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h8 : 100 * η < |4 * (a) + 3 * (b + c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (3) (3) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h9 : 100 * η < |4 * (a) + (b + c) - (2 + ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 + ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); have h10 : 100 * η < |4 * (a) + (b + c) - (2 - ((2*(1/16-1/10^5)) - ε))| := (by have h := hfar (2 - ((2*(1/16-1/10^5)) - ε)) (by simp) (4) (1) (1) (by norm_num) (by norm_num) (by norm_num); convert h using 2 <;> ring); exact pairRegion_scale_iff (ε := ε) (x := a) (y := b + c) (u := u) (η := η) hε hε8 hu hη0 hδ h2 h3 h4 h5 h6 h7 h8 h9 h10); simp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
private lemma upperC1_expr (ε : ℝ) : upperC1 ε = ((1+7*(2*(1/16-1/10^5)))/15 - ε) := (by unfold upperC1; norm_num)
private lemma upperC4_expr (ε : ℝ) : upperC4 ε = (1/4 + (2*(1/16-1/10^5))/8 - ε) := (by unfold upperC4; norm_num)
private lemma deletedCond_scale_iff {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (Hcov : ∀ (ε' a' b' c' u' η' : ℝ), 0 < ε' → ε' ≤ 1 / 10 ^ 8 → 1 ≤ u' → 0 ≤ η' → u' - 1 ≤ η' → (∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε') ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε') ∨ k = ((2*(1/16-1/10^5)) - ε') ∨ k = 2 + ((2*(1/16-1/10^5)) - ε') ∨ k = 2 - ((2*(1/16-1/10^5)) - ε') ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε')) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η' < |(l1:ℝ) * a' + (l2:ℝ) * b' + (l3:ℝ) * c' - k|) → (upperPrimeCovered ε' (a' / u') (b' / u') (c' / u') ↔ upperPrimeCovered ε' a' b' c')) (hfar : ∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k|) : (upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ↔ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c) := by
  have hupos : 0 < u := (by linarith); have hc1n : 0 ≤ ((1+7*(2*(1/16-1/10^5)))/15 - ε) := (by norm_num; linarith [hε8]); have hc1u : ((1+7*(2*(1/16-1/10^5)))/15 - ε) ≤ 3 := (by norm_num; linarith [hε]); have hc2n : 0 ≤ ((36*(2*(1/16-1/10^5))-2)/11 - ε) := (by norm_num; linarith [hε8]); have hc2u : ((36*(2*(1/16-1/10^5))-2)/11 - ε) ≤ 3 := (by norm_num; linarith [hε]); have hc4n : 0 ≤ (1/4 + (2*(1/16-1/10^5))/8 - ε) := (by norm_num; linarith [hε8]); have hc4u : (1/4 + (2*(1/16-1/10^5))/8 - ε) ≤ 3 := (by norm_num; linarith [hε])
  have e1 : (upperC1 ε ≤ c / u) ↔ (upperC1 ε ≤ c) := by
    rw [upperC1_expr]; have h := atom_le_iff (x := c) (k := ((1+7*(2*(1/16-1/10^5)))/15 - ε)) (u := u) (η := η) hc1n hc1u hu hη0 hδ ?_
    · exact h.2.2.1
    · have hh := hfar ((1+7*(2*(1/16-1/10^5)))/15 - ε) (by simp) 0 0 1 (by norm_num) (by norm_num) (by norm_num); convert hh using 2 <;> ring
  have e4 : (a / u < upperC4 ε) ↔ (a < upperC4 ε) := by
    rw [upperC4_expr]; have h := atom_le_iff (x := a) (k := (1/4 + (2*(1/16-1/10^5))/8 - ε)) (u := u) (η := η) hc4n hc4u hu hη0 hδ ?_
    · exact h.2.1
    · have hh := hfar (1/4 + (2*(1/16-1/10^5))/8 - ε) (by simp) 1 0 0 (by norm_num) (by norm_num) (by norm_num); convert hh using 2 <;> ring
  have e2 : (c / u < b / u) ↔ (c < b) := (by rw [div_lt_div_iff₀ hupos hupos]; constructor <;> intro h <;> nlinarith); have e3 : (b / u < a / u) ↔ (b < a) := (by rw [div_lt_div_iff₀ hupos hupos]; constructor <;> intro h <;> nlinarith); have e5 : (¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ↔ ¬ upperPrimeCovered ε a b c := (by exact not_congr (Hcov ε a b c u η hε hε8 hu hη0 hδ hfar)); constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨e1.mp h1, e2.mp h2, e3.mp h3, e4.mp h4, e5.mp h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨e1.mpr h1, e2.mpr h2, e3.mpr h3, e4.mpr h4, e5.mpr h5⟩
private lemma bad_cond_strip {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (Hcov : ∀ (ε' a' b' c' u' η' : ℝ), 0 < ε' → ε' ≤ 1 / 10 ^ 8 → 1 ≤ u' → 0 ≤ η' → u' - 1 ≤ η' → (∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε') ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε') ∨ k = ((2*(1/16-1/10^5)) - ε') ∨ k = 2 + ((2*(1/16-1/10^5)) - ε') ∨ k = 2 - ((2*(1/16-1/10^5)) - ε') ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε')) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η' < |(l1:ℝ) * a' + (l2:ℝ) * b' + (l3:ℝ) * c' - k|) → (upperPrimeCovered ε' (a' / u') (b' / u') (c' / u') ↔ upperPrimeCovered ε' a' b' c')) : ((upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ≠ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c)) → ∃ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) ∧ ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k| ≤ 100 * η := by
  intro hbad; by_contra hno; simp only [not_exists, not_and, not_le] at hno
  have hfar : ∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k| := by
    intro k hk l1 l2 l3 h1 h2 h3
    exact hno k hk l1 l2 l3 h1 h2 h3
  exact hbad (propext (deletedCond_scale_iff hε hε8 hu hη0 hδ Hcov hfar))
private lemma inv_sum_Ioc_le_log {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) : ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) ≤ Real.log (B : ℝ) - Real.log (A : ℝ) := by
  have h := AntitoneOn.sum_le_integral_Ico (a := A) (b := B) (f := fun x : ℝ => x⁻¹) hAB (inv_antitoneOn_Icc_right (by exact_mod_cast hA))
  have hsum : ∑ i ∈ Finset.Ico A B, ((i + 1 : ℕ) : ℝ)⁻¹ = ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_bij (fun i hi => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Ioc]; omega
    · intro i1 h1 i2 h2 h; omega
    · intro k hk
      simp only [Finset.mem_Ioc] at hk
      exact ⟨k - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro i hi; simp only [one_div]
  rw [← hsum]; refine h.trans ?_; have h0 : (0 : ℝ) ∉ Set.uIcc (A : ℝ) (B : ℝ) := (by rw [Set.uIcc_of_le (by exact_mod_cast hAB)]; intro hmem; have := hmem.1; have hApos : (0 : ℝ) < (A : ℝ) := (by exact_mod_cast hA); linarith); rw [integral_inv h0]; rw [Real.log_div (by exact_mod_cast (show B ≠ 0 by omega)) (by exact_mod_cast (show A ≠ 0 by omega))]
private lemma inv_sum_Icc_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) : ∑ k ∈ Finset.Icc A B, (1 : ℝ) / (k : ℝ) ≤ 1 / (A : ℝ) + (Real.log (B : ℝ) - Real.log (A : ℝ)) := by
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hAB]; gcongr; exact inv_sum_Ioc_le_log hA hAB
private lemma inv_sum_Icc_head (X : ℕ) : ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (X : ℝ) := by
  by_cases hX : X = 0
  · simp [hX]
  · have h1 : 1 ≤ X := (by omega); have h := inv_sum_Icc_le (A := 1) (B := X) le_rfl h1; simpa using h
private lemma one_dim_count {lo hi : ℝ} (hlo : lo ≤ hi) (hΔ : hi - lo ≤ 2) (X : ℕ) : (((Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi)).card : ℝ)
      ≤ 2 * (X : ℝ) * (hi - lo) + 1 := by
  by_cases hX0 : X = 0
  · simp [hX0]
  have hX1 : 1 ≤ X := (by omega); have hXpos : (0 : ℝ) < (X : ℝ) := (by exact_mod_cast hX1); by_cases hloX : Real.exp lo ≤ (X : ℝ)
  · set A : ℕ := max 1 ⌈Real.exp lo⌉₊
    set B : ℕ := min X ⌊Real.exp hi⌋₊
    have hsub : (Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi) ⊆ Finset.Icc A B := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨hn1, hnX⟩, hnlo, hnhi⟩ := hn
      have hnpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn1)
      have h1 : Real.exp lo ≤ (n : ℝ) := (Real.le_log_iff_exp_le hnpos).mp hnlo
      have h2 : (n : ℝ) ≤ Real.exp hi := (Real.log_le_iff_le_exp hnpos).mp hnhi
      have hceil : ⌈Real.exp lo⌉₊ ≤ n := Nat.ceil_le.mpr h1
      have hfloor : n ≤ ⌊Real.exp hi⌋₊ := Nat.le_floor h2
      exact ⟨max_le hn1 hceil, le_min hnX hfloor⟩
    by_cases hAB : A ≤ B
    · have hcard : (((Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi)).card : ℝ)
          ≤ (B : ℝ) + 1 - A := by
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; have hc' : ((B + 1 - A : ℕ) : ℝ) = (B : ℝ) + 1 - A := (by rw [Nat.cast_sub (by omega : A ≤ B + 1)]; push_cast; ring)
        have hc2 : ((((Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi)).card : ℕ) : ℝ)
            ≤ ((B + 1 - A : ℕ) : ℝ) := (by exact_mod_cast hc)
        rw [hc'] at hc2; exact hc2
      have hAexp : Real.exp lo ≤ (A : ℝ) := (by have h1 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _; have h2 : (⌈Real.exp lo⌉₊ : ℝ) ≤ (A : ℝ) := (by exact_mod_cast (le_max_right 1 ⌈Real.exp lo⌉₊)); linarith); have hBexp : (B : ℝ) ≤ Real.exp hi := (by have h1 : (B : ℝ) ≤ (⌊Real.exp hi⌋₊ : ℝ) := (by exact_mod_cast (min_le_right X ⌊Real.exp hi⌋₊)); have h2 : (⌊Real.exp hi⌋₊ : ℝ) ≤ Real.exp hi := Nat.floor_le (Real.exp_pos hi).le; linarith); have hΔ0 : 0 ≤ hi - lo := (by linarith); by_cases hΔ1 : hi - lo ≤ 1
      · have hexp : Real.exp (hi - lo) - 1 ≤ 2 * (hi - lo) := by
          have habs := Real.abs_exp_sub_one_sub_id_le (x := hi - lo) (by rw [abs_of_nonneg hΔ0]; linarith); rw [abs_le] at habs; have hsq : (hi - lo) ^ 2 ≤ (hi - lo) := (by nlinarith [hΔ0, hΔ1]); linarith [habs.2, hsq]
        have hratio : Real.exp hi - Real.exp lo = Real.exp lo * (Real.exp (hi - lo) - 1) := (by rw [Real.exp_sub, mul_sub, mul_div_cancel₀ _ (Real.exp_ne_zero lo), mul_one]); have hge1 : 1 ≤ Real.exp (hi - lo) := (by simpa using Real.exp_le_exp.mpr hΔ0); have hexp0 : 0 ≤ Real.exp (hi - lo) - 1 := (by linarith)
        have h1 : Real.exp hi - Real.exp lo ≤ 2 * (X : ℝ) * (hi - lo) := by
          rw [hratio]
          calc Real.exp lo * (Real.exp (hi - lo) - 1)
              ≤ (X : ℝ) * (Real.exp (hi - lo) - 1) := mul_le_mul_of_nonneg_right hloX hexp0
            _ ≤ (X : ℝ) * (2 * (hi - lo)) := mul_le_mul_of_nonneg_left hexp hXpos.le
            _ = 2 * (X : ℝ) * (hi - lo) := (by ring)
        have hfinal : (B : ℝ) + 1 - A ≤ Real.exp hi - Real.exp lo + 1 := (by linarith); linarith
      · push_neg at hΔ1
        have hcardle : (((Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi)).card : ℝ)
            ≤ (X : ℝ) := by
          have h1 := Finset.card_le_card (Finset.filter_subset (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi) (Finset.Icc 1 X))
          have h2 : (Finset.Icc 1 X).card = X := (by rw [Nat.card_Icc]; omega)
          rw [h2] at h1
          exact_mod_cast h1
        have h1 : (X : ℝ) ≤ 2 * (X : ℝ) * (hi - lo) := (by have h2 : (1 : ℝ) ≤ 2 * (hi - lo) := (by linarith); nlinarith [hXpos]); linarith
    · have hemp : (Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem; intro n hn; have hmem := hsub hn; have := (Finset.mem_Icc.mp hmem).1; have := (Finset.mem_Icc.mp hmem).2; omega
      rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; have hΔ0 : 0 ≤ hi - lo := (by linarith); have : 0 ≤ 2 * (X : ℝ) * (hi - lo) := (by positivity); linarith
  · push_neg at hloX; have hemp : (Finset.Icc 1 X).filter (fun n : ℕ => lo ≤ Real.log n ∧ Real.log n ≤ hi) = ∅ := (by apply Finset.eq_empty_of_forall_notMem; intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn; obtain ⟨⟨hn1, hnX⟩, hnlo, -⟩ := hn; have hnpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast hn1); have h1 : (n : ℝ) ≤ (X : ℝ) := (by exact_mod_cast hnX); have h2 : Real.log (n : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hnpos h1; have h3 : Real.log (X : ℝ) < lo := (by have := Real.log_lt_log hXpos hloX; rwa [Real.log_exp] at this); linarith); rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; have : 0 ≤ 2 * (X : ℝ) * (hi - lo) := (by have : 0 ≤ hi - lo := (by linarith); positivity); linarith
private lemma one_dim_harmonic {P X : ℕ} (hP : 1 ≤ P) {lo hi : ℝ} (hlo : lo ≤ hi) (hΔ : hi - lo ≤ 2) : ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi), (1 : ℝ) / (k : ℝ) ≤ 1 / (P : ℝ) + (hi - lo) := by
  set A : ℕ := max P ⌈Real.exp lo⌉₊; set B : ℕ := min X ⌊Real.exp hi⌋₊
  have hsub2 : (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi) ⊆ Finset.Icc A B := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hkX⟩, hkP, hklo, hkhi⟩ := hk
    have hkpos : (0 : ℝ) < (k : ℝ) := (by exact_mod_cast hk1)
    have h1 : Real.exp lo ≤ (k : ℝ) := (Real.le_log_iff_exp_le hkpos).mp hklo
    have h2 : (k : ℝ) ≤ Real.exp hi := (Real.log_le_iff_le_exp hkpos).mp hkhi
    exact ⟨max_le hkP (Nat.ceil_le.mpr h1), le_min hkX (Nat.le_floor h2)⟩
  by_cases hAB : A ≤ B
  · have h1 : ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi),
        (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ Finset.Icc A B, (1 : ℝ) / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun k _ _ => by positivity)
    have hApos : 1 ≤ A := le_trans hP (le_max_left P ⌈Real.exp lo⌉₊); have h2 := inv_sum_Icc_le hApos hAB; have hAexp : Real.exp lo ≤ (A : ℝ) := (by have h1 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _; have h2 : (⌈Real.exp lo⌉₊ : ℝ) ≤ (A : ℝ) := (by exact_mod_cast (le_max_right P ⌈Real.exp lo⌉₊)); linarith); have hBexp : (B : ℝ) ≤ Real.exp hi := (by have h1 : (B : ℝ) ≤ (⌊Real.exp hi⌋₊ : ℝ) := (by exact_mod_cast (min_le_right X ⌊Real.exp hi⌋₊)); have h2 : (⌊Real.exp hi⌋₊ : ℝ) ≤ Real.exp hi := Nat.floor_le (Real.exp_pos hi).le; linarith); have hA0 : (0 : ℝ) < (A : ℝ) := (by exact_mod_cast hApos); have hB0 : (0 : ℝ) < (B : ℝ) := (by have : 1 ≤ B := le_trans hApos hAB; exact_mod_cast this); have hlog : Real.log (B : ℝ) - Real.log (A : ℝ) ≤ hi - lo := (by have hdiv : (B : ℝ) / (A : ℝ) ≤ Real.exp (hi - lo) := (by rw [Real.exp_sub]; exact div_le_div₀ (Real.exp_pos hi).le hBexp (by positivity) hAexp); have := Real.log_le_log (by positivity : (0 : ℝ) < (B : ℝ) / (A : ℝ)) hdiv; rw [Real.log_div (by positivity) (by positivity), Real.log_exp] at this; linarith); have hPA : 1 / (A : ℝ) ≤ 1 / (P : ℝ) := (by apply one_div_le_one_div_of_le (by exact_mod_cast hP); exact_mod_cast (le_max_left P ⌈Real.exp lo⌉₊)); linarith
  · push_neg at hAB; have hemp : (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi) = ∅ := (by apply Finset.eq_empty_of_forall_notMem; intro k hk; have h1 := (Finset.mem_Icc.mp (hsub2 hk)).1; have h2 := (Finset.mem_Icc.mp (hsub2 hk)).2; omega); rw [hemp]; simp only [Finset.sum_empty]; have h1 : 0 < 1 / (P : ℝ) := (by have : (0 : ℝ) < (P : ℝ) := (by exact_mod_cast hP); positivity); have h2 : 0 ≤ hi - lo := (by linarith); linarith
private lemma fibre_count_le {a : ℤ} (ha : a ≠ 0) {c μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (X : ℕ) : (((Finset.Icc 1 X).filter (fun k : ℕ => |(a:ℝ) * Real.log k - c| ≤ μ)).card : ℝ)
      ≤ 10 * (μ * (X : ℝ) + 1) := by
  have haR : (a : ℝ) ≠ 0 := (by exact_mod_cast ha); have hApos : 0 < |(a : ℝ)| := abs_pos.mpr haR; have hA1 : 1 ≤ |(a : ℝ)| := (by have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha; have h2 : (1 : ℝ) ≤ ((|a| : ℤ) : ℝ) := (by exact_mod_cast this); rw [Int.cast_abs] at h2; exact h2); set A : ℝ := |(a : ℝ)| with hA; set lo : ℝ := c / (a : ℝ) - μ / A; set hi : ℝ := c / (a : ℝ) + μ / A
  have hsub : (Finset.Icc 1 X).filter (fun k : ℕ => |(a:ℝ) * Real.log k - c| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun k : ℕ => lo ≤ Real.log k ∧ Real.log k ≤ hi) := by
    intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h1 : |Real.log (k : ℝ) - c / (a : ℝ)| ≤ μ / A := (by rw [le_div_iff₀ hApos]; have hkey : |(a:ℝ) * Real.log (k:ℝ) - c| = |(a:ℝ)| * |Real.log (k:ℝ) - c / (a:ℝ)| := (by rw [← abs_mul]; congr 1; field_simp [haR]); rw [← hA] at hkey; rw [hkey] at hk; rw [mul_comm]; exact hk.2)
    rw [abs_le] at h1
    constructor
    · linarith [h1.1]
    · linarith [h1.2]
  have hcard : (((Finset.Icc 1 X).filter (fun k : ℕ => |(a:ℝ) * Real.log k - c| ≤ μ)).card : ℝ)
      ≤ (((Finset.Icc 1 X).filter (fun k : ℕ => lo ≤ Real.log k ∧ Real.log k ≤ hi)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hΔ : hi - lo ≤ 2 := (by have h1 : hi - lo = 2 * (μ / A) := (by rw [show hi = c/(a:ℝ) + μ/A from rfl]; ring); rw [h1]; have h2 : μ / A ≤ μ := (by rw [div_le_iff₀ hApos]; nlinarith [hμ0, hA1]); linarith); have hlo_le : lo ≤ hi := (by have : 0 ≤ μ / A := div_nonneg hμ0 hApos.le; dsimp only [lo, hi]; linarith); have h := one_dim_count hlo_le hΔ X; refine hcard.trans (h.trans ?_); have h2 : 2 * (X : ℝ) * (hi - lo) + 1 ≤ 10 * (μ * (X : ℝ) + 1) := (by have hΔ' : hi - lo ≤ 2 * μ := (by have h1 : hi - lo = 2 * (μ / A) := (by ring); rw [h1]; have h2 : μ / A ≤ μ := (by rw [div_le_iff₀ hApos]; nlinarith [hμ0, hA1]); linarith); have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X; nlinarith [hμ0, hΔ', hX0]); exact h2
private lemma strip_count {a1 a2 a3 : ℤ} (hnot : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) (ha1 : |a1| ≤ 4) (ha2 : |a2| ≤ 4) (ha3 : |a3| ≤ 4) {M X P : ℕ} (hM : 2 ≤ M) (hX : 1 ≤ X) (hP : 1 ≤ P) {k0 μ : ℝ} (hk0 : 0 ≤ k0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
      ≤ 10 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := by
  classical
  have hXr : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X; have hcardX : (Finset.Icc 1 X).card = X := (by rw [Nat.card_Icc]; omega); by_cases h3 : a3 ≠ 0
  · have hinner : ∀ i ∈ Finset.Icc 1 X, ∀ j ∈ Finset.Icc 1 X,
        ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0) ≤ 10 * (μ * (X : ℝ) + 1) := by
      intro i hi j hj; set c : ℝ := k0 * Real.log (M:ℝ) - (a1:ℝ) * Real.log (i:ℝ) - (a2:ℝ) * Real.log (j:ℝ)
      have hsub : (Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun k3 : ℕ => |(a3:ℝ) * Real.log k3 - c| ≤ μ) := by
        intro k3 hk3
        simp only [Finset.mem_filter] at hk3 ⊢
        refine ⟨hk3.1, ?_⟩
        have := hk3.2.2.2.2
        have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
            = (a3:ℝ) * Real.log (k3:ℝ) - c := by
          simp only [c]; ring
        rwa [heq] at this
      have hle := Finset.card_le_card hsub; have hfib := fibre_count_le h3 (c := c) hμ0 hμ1 X
      have hsum_eq : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
          = (((Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hsum_eq]
      have hle' : (((Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ)).card : ℝ)
          ≤ (((Finset.Icc 1 X).filter (fun k3 : ℕ => |(a3:ℝ) * Real.log k3 - c| ≤ μ)).card : ℝ) := by
        exact_mod_cast hle
      linarith
    calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
          (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
        ≤ ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, (10 * (μ * (X : ℝ) + 1)) := (by refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hinner i hi j hj)
      _ = (X : ℝ) * ((X : ℝ) * (10 * (μ * (X : ℝ) + 1))) := (by simp only [Finset.sum_const, hcardX, nsmul_eq_mul])
      _ ≤ 10 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := (by nlinarith [hμ0, hXr])
  · have h3' : a3 = 0 := not_not.mp h3
    by_cases h2 : a2 ≠ 0
    · have hinner : ∀ i ∈ Finset.Icc 1 X,
          ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0) ≤ (X : ℝ) * (10 * (μ * (X : ℝ) + 1)) := by
        intro i hi; set c : ℝ := k0 * Real.log (M:ℝ) - (a1:ℝ) * Real.log (i:ℝ)
        have hsub : (Finset.Icc 1 X).filter (fun j : ℕ => ∃ k3 : ℕ, k3 ∈ Finset.Icc 1 X ∧ P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun j : ℕ => |(a2:ℝ) * Real.log j - c| ≤ μ) := by
          intro j hj
          simp only [Finset.mem_filter] at hj ⊢
          obtain ⟨hj1, k3, hk3mem, -, -, -, hcond⟩ := hj
          refine ⟨hj1, ?_⟩
          have := hcond
          rw [h3'] at this
          have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + ((0:ℤ):ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
              = (a2:ℝ) * Real.log (j:ℝ) - c := by
            simp only [c]; ring
          rwa [heq] at this
        have hfib := fibre_count_le h2 (c := c) hμ0 hμ1 X; have hcardle := Finset.card_le_card hsub
        have hjk : ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
            ≤ ∑ j ∈ Finset.Icc 1 X, (if |(a2:ℝ) * Real.log j - c| ≤ μ then (X : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j hj => ?_
          by_cases hjc : |(a2:ℝ) * Real.log j - c| ≤ μ
          · rw [if_pos hjc]
            have h1 : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0) ≤ (X : ℝ) := by
              calc _ ≤ ∑ k3 ∈ Finset.Icc 1 X, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun k3 hk3 => ?_; split_ifs <;> norm_num
                _ = (X : ℝ) := (by rw [Finset.sum_const, hcardX, nsmul_eq_mul]; norm_num)
            linarith
          · rw [if_neg hjc]
            have hzero : ∀ k3 ∈ Finset.Icc 1 X, ¬(P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) := by
              intro k3 hk3 hc
              apply hjc
              have := hc.2.2.2
              rw [h3'] at this
              have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + ((0:ℤ):ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
                  = (a2:ℝ) * Real.log (j:ℝ) - c := (by simp only [c]; ring)
              rwa [heq] at this
            rw [Finset.sum_eq_zero (fun k3 hk3 => by rw [if_neg (hzero k3 hk3)])]
        calc ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
              (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
            ≤ ∑ j ∈ Finset.Icc 1 X, (if |(a2:ℝ) * Real.log j - c| ≤ μ then (X : ℝ) else 0) := hjk
          _ = (X : ℝ) * (((Finset.Icc 1 X).filter (fun j : ℕ => |(a2:ℝ) * Real.log j - c| ≤ μ)).card : ℝ) := (by congr 1; rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_; split_ifs <;> ring)
          _ ≤ (X : ℝ) * (10 * (μ * (X : ℝ) + 1)) := (by apply mul_le_mul_of_nonneg_left hfib hXr)
      calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
            (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
          ≤ ∑ i ∈ Finset.Icc 1 X, ((X : ℝ) * (10 * (μ * (X : ℝ) + 1))) := Finset.sum_le_sum fun i hi => hinner i hi
        _ = (X : ℝ) * ((X : ℝ) * (10 * (μ * (X : ℝ) + 1))) := (by simp only [Finset.sum_const, hcardX, nsmul_eq_mul])
        _ ≤ 10 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := (by nlinarith [hμ0, hXr])
    · have h2' : a2 = 0 := not_not.mp h2
      have h1' : a1 ≠ 0 := by
        rcases hnot with h | h | h
        · exact h
        · exact absurd h h2
        · exact absurd h h3
      set c : ℝ := k0 * Real.log (M:ℝ); have hfib := fibre_count_le h1' (c := c) hμ0 hμ1 X
      calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
            (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0)
          ≤ ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if |(a1:ℝ) * Real.log (i:ℝ) - c| ≤ μ then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k3 hk3 => ?_
            by_cases hc : |(a1:ℝ) * Real.log (i:ℝ) - c| ≤ μ
            · rw [if_pos hc]; split_ifs <;> norm_num
            · rw [if_neg hc]
              have hfalse : ¬ (P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) := by
                intro hcon
                apply hc
                have := hcon.2.2.2
                rw [h2', h3'] at this
                simpa only [c, Int.cast_zero, zero_mul, add_zero] using this
              rw [if_neg hfalse]
        _ = (X : ℝ) ^ 2 * (((Finset.Icc 1 X).filter (fun i : ℕ => |(a1:ℝ) * Real.log i - c| ≤ μ)).card : ℝ) := by
            have hstep : ∀ i : ℕ, (∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if |(a1:ℝ) * Real.log (i:ℝ) - c| ≤ μ then (1 : ℝ) else 0))
                = (X : ℝ) ^ 2 * (if |(a1:ℝ) * Real.log (i:ℝ) - c| ≤ μ then (1 : ℝ) else 0) := by
              intro i
              simp only [Finset.sum_const, hcardX, nsmul_eq_mul]
              ring
            simp only [hstep]
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.card_filter]
            push_cast
            rfl
        _ ≤ (X : ℝ) ^ 2 * (10 * (μ * (X : ℝ) + 1)) := (by apply mul_le_mul_of_nonneg_left hfib (by positivity))
        _ ≤ 10 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := (by nlinarith [hμ0, hXr])
private lemma strip_sum {a1 a2 a3 : ℤ} (hnot : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) (ha1 : |a1| ≤ 4) (ha2 : |a2| ≤ 4) (ha3 : |a3| ≤ 4) {M X P : ℕ} (hM : 2 ≤ M) (hX : 1 ≤ X) (hP : 1 ≤ P) {k0 μ : ℝ} (hk0 : 0 ≤ k0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
      ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := by
  classical
  have hXr : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X; have hPr : (1 : ℝ) ≤ (P : ℝ) := (by exact_mod_cast hP); have hPpos : (0 : ℝ) < (P : ℝ) := (by linarith); have hPinv : 0 ≤ 1 / (P : ℝ) := (by positivity); have hlX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX); have hhead := inv_sum_Icc_head X; have hhead0 : 0 ≤ 1 + Real.log (X : ℝ) := (by linarith)
  have hfibre : ∀ (a : ℤ), a ≠ 0 → ∀ (c : ℝ), ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ |(a:ℝ) * Real.log k - c| ≤ μ), (1 : ℝ) / (k : ℝ) ≤ 1 / (P : ℝ) + 2 * μ := by
    intro a ha c
    have haR : (a : ℝ) ≠ 0 := (by exact_mod_cast ha)
    have hApos : 0 < |(a : ℝ)| := abs_pos.mpr haR
    have hA1 : 1 ≤ |(a : ℝ)| := (by have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha; have h2 : (1 : ℝ) ≤ ((|a| : ℤ) : ℝ) := (by exact_mod_cast this); rwa [Int.cast_abs] at h2)
    set A : ℝ := |(a : ℝ)| with hA
    set lo : ℝ := c / (a : ℝ) - μ / A
    set hi : ℝ := c / (a : ℝ) + μ / A
    have hsub : (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ |(a:ℝ) * Real.log k - c| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi) := by
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, hk.2.1, ?_⟩
      have h1 : |Real.log (k : ℝ) - c / (a : ℝ)| ≤ μ / A := (by rw [le_div_iff₀ hApos]; have hkey : |(a:ℝ) * Real.log (k:ℝ) - c| = |(a:ℝ)| * |Real.log (k:ℝ) - c / (a:ℝ)| := (by rw [← abs_mul]; congr 1; field_simp [haR]); rw [← hA] at hkey; rw [hkey] at hk; rw [mul_comm]; exact hk.2.2)
      rw [abs_le] at h1
      constructor <;> linarith [h1.1, h1.2]
    have hΔ : hi - lo ≤ 2 := (by have h1 : hi - lo = 2 * (μ / A) := (by ring); rw [h1]; have h2 : μ / A ≤ μ := (by rw [div_le_iff₀ hApos]; nlinarith [hμ0, hA1]); linarith)
    have hlo_le : lo ≤ hi := (by have : 0 ≤ μ / A := div_nonneg hμ0 hApos.le; dsimp only [lo, hi]; linarith)
    have h1 := one_dim_harmonic (P := P) (X := X) hP hlo_le hΔ
    have h2 : ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ |(a:ℝ) * Real.log k - c| ≤ μ), (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ (Finset.Icc 1 X).filter (fun k : ℕ => P ≤ k ∧ lo ≤ Real.log k ∧ Real.log k ≤ hi), (1 : ℝ) / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    have h3 : μ / A ≤ μ := (by rw [div_le_iff₀ hApos]; nlinarith [hμ0, hA1])
    have h4 : hi - lo = 2 * (μ / A) := (by ring)
    have h5 : 1 / (P : ℝ) + (hi - lo) ≤ 1 / (P : ℝ) + 2 * μ := (by rw [h4]; linarith)
    linarith
  by_cases h3 : a3 ≠ 0
  ·
    have hinner : ∀ i ∈ Finset.Icc 1 X, ∀ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ (1 / ((i:ℝ) * (j:ℝ))) * (1 / (P : ℝ) + 2 * μ) := by
      intro i hi j hj
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hi0 : (0 : ℝ) < (i:ℝ) := (by exact_mod_cast hi1)
      have hj0 : (0 : ℝ) < (j:ℝ) := (by exact_mod_cast hj1)
      set c : ℝ := k0 * Real.log (M:ℝ) - (a1:ℝ) * Real.log (i:ℝ) - (a2:ℝ) * Real.log (j:ℝ)
      have hfac : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          = (1 / ((i:ℝ) * (j:ℝ))) * ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k3 hk3 => ?_
        split_ifs
        · field_simp
        · ring
      rw [hfac]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsub : (Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) ⊆ (Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ |(a3:ℝ) * Real.log k3 - c| ≤ μ) := by
        intro k3 hk3
        simp only [Finset.mem_filter] at hk3 ⊢
        refine ⟨hk3.1, hk3.2.1, ?_⟩
        have := hk3.2.2.2.2
        have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
            = (a3:ℝ) * Real.log (k3:ℝ) - c := (by simp only [c]; ring)
        rwa [heq] at this
      have hle : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0)
          = ∑ k3 ∈ (Finset.Icc 1 X).filter (fun k3 : ℕ => P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ), (1 : ℝ) / (k3:ℝ) := by
        rw [Finset.sum_filter]
      rw [hle]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)).trans (hfibre a3 h3 c)
    calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
          (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
        ≤ ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ((1 / ((i:ℝ) * (j:ℝ))) * (1 / (P : ℝ) + 2 * μ)) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hinner i hi j hj
      _ = (∑ i ∈ Finset.Icc 1 X, (1 : ℝ) / (i:ℝ)) * (∑ j ∈ Finset.Icc 1 X, (1 : ℝ) / (j:ℝ)) * (1 / (P : ℝ) + 2 * μ) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          ring
      _ ≤ (1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ) := by
          have hq : 0 ≤ 1 / (P : ℝ) + 2 * μ := (by positivity)
          have hS0 : 0 ≤ ∑ j ∈ Finset.Icc 1 X, (1 : ℝ) / (j:ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hhead hhead hS0 hhead0) hq
      _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := by
          have h2 : 1 / (P : ℝ) + 2 * μ ≤ 2 * (1 / (P : ℝ) + μ) := (by linarith [hPinv]); have h3 : 0 ≤ 1 / (P : ℝ) + μ := (by positivity); have h4 : 0 ≤ (1 + Real.log (X:ℝ)) ^ 2 := (by positivity)
          calc (1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)
              = (1 + Real.log (X:ℝ)) ^ 2 * (1 / (P : ℝ) + 2 * μ) := (by ring)
            _ ≤ (1 + Real.log (X:ℝ)) ^ 2 * (2 * (1 / (P : ℝ) + μ)) := mul_le_mul_of_nonneg_left h2 h4
            _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := (by nlinarith [h4, h3])
  · have h3' : a3 = 0 := not_not.mp h3
    by_cases h2 : a2 ≠ 0
    ·
      have hinner : ∀ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi0 : (0 : ℝ) < (i:ℝ) := (by exact_mod_cast hi1)
        set c : ℝ := k0 * Real.log (M:ℝ) - (a1:ℝ) * Real.log (i:ℝ)
        have hstep : ∀ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
            ≤ (if P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ then (1 + Real.log (X:ℝ)) / ((i:ℝ) * (j:ℝ)) else 0) := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hj0 : (0 : ℝ) < (j:ℝ) := (by exact_mod_cast hj1)
          by_cases hjc : P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ
          · rw [if_pos hjc]
            have hfac : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
                = (1 / ((i:ℝ) * (j:ℝ))) * ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k3 hk3 => ?_
              split_ifs <;> field_simp <;> ring
            rw [hfac]
            have hsumk : ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0) ≤ 1 + Real.log (X:ℝ) := by
              have h1 : ∀ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0) ≤ (1 : ℝ) / (k3:ℝ) := by
                intro k3 hk3; split_ifs <;> [exact le_rfl; positivity]
              exact (Finset.sum_le_sum h1).trans hhead
            have h2 := mul_le_mul_of_nonneg_left hsumk (by positivity : (0:ℝ) ≤ 1 / ((i:ℝ) * (j:ℝ)))
            calc (1 / ((i:ℝ) * (j:ℝ))) * ∑ k3 ∈ Finset.Icc 1 X,
                    (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / (k3:ℝ) else 0)
                ≤ (1 / ((i:ℝ) * (j:ℝ))) * (1 + Real.log (X:ℝ)) := h2
              _ = (1 + Real.log (X:ℝ)) / ((i:ℝ) * (j:ℝ)) := (by ring)
          · rw [if_neg hjc]
            have hzero : ∀ k3 ∈ Finset.Icc 1 X, ¬ (P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) := by
              intro k3 hk3 hc
              apply hjc
              constructor
              · exact le_trans hc.1 hc.2.1
              · have := hc.2.2.2
                rw [h3'] at this
                have heq : (a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + ((0:ℤ):ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)
                    = (a2:ℝ) * Real.log (j:ℝ) - c := (by simp only [c]; ring)
                rwa [heq] at this
            rw [Finset.sum_eq_zero (fun k3 hk3 => by rw [if_neg (hzero k3 hk3)])]
        calc ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
              (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
            ≤ ∑ j ∈ Finset.Icc 1 X, (if P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ then (1 + Real.log (X:ℝ)) / ((i:ℝ) * (j:ℝ)) else 0) := Finset.sum_le_sum fun j hj => hstep j hj
          _ = (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * ∑ j ∈ (Finset.Icc 1 X).filter (fun j : ℕ => P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ), (1 : ℝ) / (j:ℝ)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j hj => ?_
              by_cases hjc : P ≤ j ∧ |(a2:ℝ) * Real.log j - c| ≤ μ
              · rw [if_pos hjc, if_pos hjc]; field_simp
              · rw [if_neg hjc, if_neg hjc]
          _ ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := by
              apply mul_le_mul_of_nonneg_left
              · exact mul_le_mul_of_nonneg_left (hfibre a2 h2 c) (by linarith)
              · positivity
      calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
            (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ ∑ i ∈ Finset.Icc 1 X, (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := Finset.sum_le_sum fun i hi => hinner i hi
        _ = (∑ i ∈ Finset.Icc 1 X, (1 : ℝ) / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := (by rw [Finset.sum_mul])
        _ ≤ (1 + Real.log (X:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ)) := (by exact mul_le_mul_of_nonneg_right hhead (by positivity))
        _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := by
            have h2 : 1 / (P : ℝ) + 2 * μ ≤ 2 * (1 / (P : ℝ) + μ) := (by linarith [hPinv]); have h3 : 0 ≤ 1 / (P : ℝ) + μ := (by positivity); have h4 : 0 ≤ (1 + Real.log (X:ℝ)) ^ 2 := (by positivity)
            calc (1 + Real.log (X:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 / (P : ℝ) + 2 * μ))
                = (1 + Real.log (X:ℝ)) ^ 2 * (1 / (P : ℝ) + 2 * μ) := (by ring)
              _ ≤ (1 + Real.log (X:ℝ)) ^ 2 * (2 * (1 / (P : ℝ) + μ)) := mul_le_mul_of_nonneg_left h2 h4
              _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := (by nlinarith [h4, h3])
    ·
      have h2' : a2 = 0 := not_not.mp h2
      have h1' : a1 ≠ 0 := by
        rcases hnot with h | h | h
        · exact h
        · exact absurd h h2
        · exact absurd h h3
      set c : ℝ := k0 * Real.log (M:ℝ)
      have hinner : ∀ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ (if P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ then (1 / (i:ℝ)) * (1 + Real.log (X:ℝ)) ^ 2 else 0) := by
        intro i hi
        by_cases hic : P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ
        · rw [if_pos hic]
          have hijk : ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
              ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ))) := by
            calc ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
                  (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
                ≤ ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X, (1 / (i:ℝ)) * ((1 : ℝ) / (j:ℝ)) * ((1 : ℝ) / (k3:ℝ)) := by
                  refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k3 hk3 => ?_
                  split_ifs
                  · field_simp; exact le_rfl
                  · positivity
              _ = (1 / (i:ℝ)) * ((∑ j ∈ Finset.Icc 1 X, (1 : ℝ) / (j:ℝ)) * (∑ k3 ∈ Finset.Icc 1 X, (1 : ℝ) / (k3:ℝ))) := by
                  rw [Finset.sum_mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j hj => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k3 hk3 => ?_
                  ring
              _ ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ))) := (by apply mul_le_mul_of_nonneg_left _ (by positivity); exact mul_le_mul hhead hhead (Finset.sum_nonneg (fun j _ => by positivity)) hhead0)
          calc ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
                (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
              ≤ (1 / (i:ℝ)) * ((1 + Real.log (X:ℝ)) * (1 + Real.log (X:ℝ))) := hijk
            _ = (1 / (i:ℝ)) * (1 + Real.log (X:ℝ)) ^ 2 := (by ring)
        · rw [if_neg hic]
          have hzero : ∀ j ∈ Finset.Icc 1 X, ∀ k3 ∈ Finset.Icc 1 X, ¬ (P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ) := by
            intro j hj k3 hk3 hc
            apply hic
            constructor
            · exact le_trans hc.1 (le_trans hc.2.1 hc.2.2.1)
            · have := hc.2.2.2; rw [h2', h3'] at this; simpa only [c, Int.cast_zero, zero_mul, add_zero] using this
          rw [Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun k3 hk3 => by rw [if_neg (hzero j hj k3 hk3)]))]
      calc ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k3 ∈ Finset.Icc 1 X,
            (if P ≤ k3 ∧ k3 ≤ j ∧ j ≤ i ∧ |(a1:ℝ) * Real.log (i:ℝ) + (a2:ℝ) * Real.log (j:ℝ) + (a3:ℝ) * Real.log (k3:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) / ((i:ℝ) * (j:ℝ) * (k3:ℝ)) else 0)
          ≤ ∑ i ∈ Finset.Icc 1 X, (if P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ then (1 / (i:ℝ)) * (1 + Real.log (X:ℝ)) ^ 2 else 0) := Finset.sum_le_sum fun i hi => hinner i hi
        _ = (1 + Real.log (X:ℝ)) ^ 2 * ∑ i ∈ (Finset.Icc 1 X).filter (fun i : ℕ => P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ), (1 : ℝ) / (i:ℝ) := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i hi => ?_
            by_cases hic : P ≤ i ∧ |(a1:ℝ) * Real.log i - c| ≤ μ
            · rw [if_pos hic, if_pos hic]; ring
            · rw [if_neg hic, if_neg hic]
        _ ≤ (1 + Real.log (X:ℝ)) ^ 2 * (1 / (P : ℝ) + 2 * μ) := (by apply mul_le_mul_of_nonneg_left (hfibre a1 h1' c) (by positivity))
        _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := by
            have h2 : 1 / (P : ℝ) + 2 * μ ≤ 2 * (1 / (P : ℝ) + μ) := (by linarith [hPinv]); have h3 : 0 ≤ 1 / (P : ℝ) + μ := (by positivity); have h4 : 0 ≤ (1 + Real.log (X:ℝ)) ^ 2 := (by positivity)
            calc (1 + Real.log (X:ℝ)) ^ 2 * (1 / (P : ℝ) + 2 * μ)
                ≤ (1 + Real.log (X:ℝ)) ^ 2 * (2 * (1 / (P : ℝ) + μ)) := mul_le_mul_of_nonneg_left h2 h4
              _ ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (X : ℝ)) ^ 2 := (by nlinarith [h4, h3])
set_option maxHeartbeats 2000000 in
private lemma sum7_swap (I : Finset ℕ) (Ks : Finset ℝ) (C : Finset ℤ) (F : ℕ → ℕ → ℕ → ℝ → ℤ → ℤ → ℤ → ℝ) : (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3)
    = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, F i j k k0 l1 l2 l3) := by
  calc (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3)
    _ = (∑ i ∈ I, ∑ j ∈ I, ∑ k0 ∈ Ks, ∑ k ∈ I, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun i hi => ?_; refine Finset.sum_congr rfl fun j hj => ?_; exact Finset.sum_comm)
    _ = (∑ i ∈ I, ∑ k0 ∈ Ks, ∑ j ∈ I, ∑ k ∈ I, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun i hi => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ i ∈ I, ∑ j ∈ I, ∑ l1 ∈ C, ∑ k ∈ I, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; refine Finset.sum_congr rfl fun j hj => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ i ∈ I, ∑ l1 ∈ C, ∑ j ∈ I, ∑ k ∈ I, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l2 ∈ C, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ l2 ∈ C, ∑ k ∈ I, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; refine Finset.sum_congr rfl fun j hj => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ i ∈ I, ∑ l2 ∈ C, ∑ j ∈ I, ∑ k ∈ I, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, ∑ l3 ∈ C, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ l3 ∈ C, ∑ k ∈ I, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun l2 hl2 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; refine Finset.sum_congr rfl fun j hj => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ i ∈ I, ∑ l3 ∈ C, ∑ j ∈ I, ∑ k ∈ I, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun l2 hl2 => ?_; refine Finset.sum_congr rfl fun i hi => ?_; exact Finset.sum_comm)
    _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, F i j k k0 l1 l2 l3) := (by refine Finset.sum_congr rfl fun k0 hk0 => ?_; refine Finset.sum_congr rfl fun l1 hl1 => ?_; refine Finset.sum_congr rfl fun l2 hl2 => ?_; exact Finset.sum_comm)
set_option maxHeartbeats 4000000 in
private lemma strip_union_count {M N P : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) (hP : 1 ≤ P) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hMbig : 20 * μ < Real.log (M : ℝ)) (Ks : Finset ℝ) (hKs_card : Ks.card ≤ 7) (hKs_bounds : ∀ k ∈ Ks, (1 : ℝ) / 20 ≤ k ∧ k ≤ 3) : ((∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0))
      ≤ 60000 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := by
  classical
  let C : Finset ℤ := Finset.Icc (-4) 4; have hCcard : C.card = 9 := (by simp [C]); have hCmem : ∀ l : ℤ, |l| ≤ 4 → l ∈ C := (by intro l hl; simp only [C, Finset.mem_Icc]; rw [abs_le] at hl; exact hl); have hCbound : ∀ l ∈ C, |l| ≤ 4 := (by intro l hl; simp only [C, Finset.mem_Icc] at hl; rw [abs_le]; exact hl)
  let strip : ℝ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → Prop := fun k0 l1 l2 l3 i j k => |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ
  let stripO : ℝ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → Prop := fun k0 l1 l2 l3 i j k => P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ strip k0 l1 l2 l3 i j k
  have hpoint : ∀ i j k : ℕ, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0)
      ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := by
    intro i j k
    by_cases hc : ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k
    · rw [if_pos hc]
      obtain ⟨k0, hk0, l1, l2, l3, h1, h2, h3, hs⟩ := hc; have hs1 := hCmem l1 h1; have hs2 := hCmem l2 h2; have hs3 := hCmem l3 h3
      have hsingle1 : (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) ≤ ∑ l3' ∈ C, (if stripO k0 l1 l2 l3' i j k then (1 : ℝ) else 0) := Finset.single_le_sum (s := C) (f := fun l3' => if stripO k0 l1 l2 l3' i j k then (1 : ℝ) else 0) (fun l3' hl3' => by split_ifs <;> norm_num) hs3
      have hsingle2 : (∑ l3' ∈ C, (if stripO k0 l1 l2 l3' i j k then (1 : ℝ) else 0)) ≤ ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then (1 : ℝ) else 0) := Finset.single_le_sum (s := C) (f := fun l2' => ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then (1 : ℝ) else 0)) (fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> norm_num) hs2
      have hsingle3 : (∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then (1 : ℝ) else 0)) ≤ ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then (1 : ℝ) else 0) := Finset.single_le_sum (s := C) (f := fun l1' => ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then (1 : ℝ) else 0)) (fun l1' hl1' => Finset.sum_nonneg fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> norm_num) hs1
      have hsingle4 : (∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then (1 : ℝ) else 0)) ≤ ∑ k0' ∈ Ks, ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0' l1' l2' l3' i j k then (1 : ℝ) else 0) := Finset.single_le_sum (s := Ks) (f := fun k0' => ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0' l1' l2' l3' i j k then (1 : ℝ) else 0)) (fun k0' hk0' => Finset.sum_nonneg fun l1' hl1' => Finset.sum_nonneg fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> norm_num) hk0
      have hsingle0 : ((1 : ℝ)) ≤ (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := (by rw [if_pos hs]); linarith
    · rw [if_neg hc]
      exact Finset.sum_nonneg fun k0 _ => Finset.sum_nonneg fun l1 _ => Finset.sum_nonneg fun l2 _ => Finset.sum_nonneg fun l3 _ => by split_ifs <;> norm_num
  have hswap : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0))
      ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := by
    calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0))
        ≤ ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hpoint i j k
      _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0)) := sum7_swap (Finset.Icc 1 N) Ks C (fun i j k k0 l1 l2 l3 => if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0)
  have htuple : ∀ k0 ∈ Ks, ∀ l1 ∈ C, ∀ l2 ∈ C, ∀ l3 ∈ C, (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0))
        ≤ 10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2) := by
    intro k0 hk0 l1 hl1 l2 hl2 l3 hl3
    have hb := hKs_bounds k0 hk0
    by_cases hzero : l1 = 0 ∧ l2 = 0 ∧ l3 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hzero
      have hfalse : ∀ i j k : ℕ, ¬ strip k0 0 0 0 i j k := by
        intro i j k hs; simp only [strip, Int.cast_zero, zero_mul, add_zero, zero_sub, abs_neg] at hs; have hM1 : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast (show 1 ≤ M by omega)); have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1; have hnonneg : 0 ≤ k0 * Real.log (M : ℝ) := mul_nonneg (by linarith [hb.1]) hlog; have habs : k0 * Real.log (M : ℝ) ≤ μ := (by simpa [abs_of_nonneg hnonneg] using hs)
        have h1 : (1 / 20 : ℝ) * Real.log (M : ℝ) ≤ k0 * Real.log (M : ℝ) := mul_le_mul_of_nonneg_right hb.1 hlog
        linarith [hMbig, habs, h1]
      have hfalseO : ∀ i j k : ℕ, ¬ stripO k0 0 0 0 i j k := fun i j k h => hfalse i j k h.2.2.2
      have hsum0 : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 0 0 0 i j k then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
        rw [if_neg (hfalseO i j k)]
      rw [hsum0]; have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; positivity
    · have hnot : l1 ≠ 0 ∨ l2 ≠ 0 ∨ l3 ≠ 0 := (by tauto); have h1 := hCbound l1 hl1; have h2 := hCbound l2 hl2; have h3 := hCbound l3 hl3; simpa only [stripO, strip] using strip_count hnot h1 h2 h3 hM hN hP (le_trans (by norm_num) hb.1) hμ0 hμ1
  calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k then (1 : ℝ) else 0))
      = (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
        have hiff : (P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k) ↔ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k := by
          constructor
          · rintro ⟨h1, h2, h3, k0, hk0, l1, l2, l3, a, b, c, hs⟩; exact ⟨k0, hk0, l1, l2, l3, a, b, c, h1, h2, h3, hs⟩
          · rintro ⟨k0, hk0, l1, l2, l3, a, b, c, hs⟩; exact ⟨hs.1, hs.2.1, hs.2.2.1, k0, hk0, l1, l2, l3, a, b, c, hs.2.2.2⟩
        by_cases h : (P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k)
        · have h' := hiff.mp h; simp only [if_pos h, if_pos h']
        · have h' : ¬ (∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧
               stripO k0 l1 l2 l3 i j k) := fun hh => h (hiff.mpr hh)
          simp only [if_neg h, if_neg h']
    _ ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then (1 : ℝ) else 0) := hswap
    _ ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun k0 hk0 => Finset.sum_le_sum fun l1 hl1 => Finset.sum_le_sum fun l2 hl2 => Finset.sum_le_sum fun l3 hl3 => htuple k0 hk0 l1 hl1 l2 hl2 l3 hl3
    _ = (((Ks.card * C.card) * C.card) * C.card : ℕ) * (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := (by simp only [Finset.sum_const, nsmul_eq_mul]; push_cast; ring)
    _ ≤ 60000 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2) := by
        have hc : (((Ks.card * C.card) * C.card) * C.card : ℕ) ≤ 6000 := (by rw [hCcard]; nlinarith [hKs_card]); have hcR : ((((Ks.card * C.card) * C.card) * C.card : ℕ) : ℝ) ≤ 6000 := (by exact_mod_cast hc); have hcoef : 0 ≤ (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := (by have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; positivity)
        calc ((((Ks.card * C.card) * C.card) * C.card : ℕ) : ℝ) * (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2))
            ≤ 6000 * (10 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hcR hcoef
          _ = 60000 * (μ * (N : ℝ) ^ 3 + (N : ℝ) ^ 2) := (by ring)
set_option maxHeartbeats 4000000 in
private lemma strip_union_sum {M N P : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) (hP : 1 ≤ P) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hMbig : 20 * μ < Real.log (M : ℝ)) (Ks : Finset ℝ) (hKs_card : Ks.card ≤ 7) (hKs_bounds : ∀ k ∈ Ks, (1 : ℝ) / 20 ≤ k ∧ k ≤ 3) : ((∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
      ≤ 60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := by
  classical
  let C : Finset ℤ := Finset.Icc (-4) 4; have hCcard : C.card = 9 := (by simp [C]); have hCmem : ∀ l : ℤ, |l| ≤ 4 → l ∈ C := (by intro l hl; simp only [C, Finset.mem_Icc]; rw [abs_le] at hl; exact hl); have hCbound : ∀ l ∈ C, |l| ≤ 4 := (by intro l hl; simp only [C, Finset.mem_Icc] at hl; rw [abs_le]; exact hl)
  let strip : ℝ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → Prop := fun k0 l1 l2 l3 i j k => |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ
  let stripO : ℝ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → Prop := fun k0 l1 l2 l3 i j k => P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ strip k0 l1 l2 l3 i j k
  have hpoint : ∀ i j k : ℕ, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)
      ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := by
    intro i j k
    by_cases hc : ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k
    · rw [if_pos hc]
      obtain ⟨k0, hk0, l1, l2, l3, h1, h2, h3, hs⟩ := hc; have hs1 := hCmem l1 h1; have hs2 := hCmem l2 h2; have hs3 := hCmem l3 h3
      have hsingle1 : (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) ≤ ∑ l3' ∈ C, (if stripO k0 l1 l2 l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.single_le_sum (s := C) (f := fun l3' => if stripO k0 l1 l2 l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) (fun l3' hl3' => by split_ifs <;> [positivity; exact le_rfl]) hs3
      have hsingle2 : (∑ l3' ∈ C, (if stripO k0 l1 l2 l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) ≤ ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.single_le_sum (s := C) (f := fun l2' => ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) (fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> [positivity; exact le_rfl]) hs2
      have hsingle3 : (∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1 l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) ≤ ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.single_le_sum (s := C) (f := fun l1' => ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) (fun l1' hl1' => Finset.sum_nonneg fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> [positivity; exact le_rfl]) hs1
      have hsingle4 : (∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0 l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) ≤ ∑ k0' ∈ Ks, ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0' l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.single_le_sum (s := Ks) (f := fun k0' => ∑ l1' ∈ C, ∑ l2' ∈ C, ∑ l3' ∈ C, (if stripO k0' l1' l2' l3' i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) (fun k0' hk0' => Finset.sum_nonneg fun l1' hl1' => Finset.sum_nonneg fun l2' hl2' => Finset.sum_nonneg fun l3' hl3' => by split_ifs <;> [positivity; exact le_rfl]) hk0
      have hsingle0 : (1 / ((i:ℝ) * (j:ℝ) * (k:ℝ))) ≤ (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := by
        rw [if_pos hs]
      linarith
    · rw [if_neg hc]
      exact Finset.sum_nonneg fun k0 _ => Finset.sum_nonneg fun l1 _ => Finset.sum_nonneg fun l2 _ => Finset.sum_nonneg fun l3 _ => by split_ifs <;> [positivity; exact le_rfl]
  have hswap : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
      ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := by
    calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
            (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
        ≤ ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hpoint i j k
      _ = (∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) := sum7_swap (Finset.Icc 1 N) Ks C (fun i j k k0 l1 l2 l3 => if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)
  have htuple : ∀ k0 ∈ Ks, ∀ l1 ∈ C, ∀ l2 ∈ C, ∀ l3 ∈ C, (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
        ≤ 10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2 := by
    intro k0 hk0 l1 hl1 l2 hl2 l3 hl3
    have hb := hKs_bounds k0 hk0
    by_cases hzero : l1 = 0 ∧ l2 = 0 ∧ l3 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hzero
      have hfalse : ∀ i j k : ℕ, ¬ strip k0 0 0 0 i j k := by
        intro i j k hs; simp only [strip, Int.cast_zero, zero_mul, add_zero, zero_sub, abs_neg] at hs; have hM1 : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast (show 1 ≤ M by omega)); have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1; have hnonneg : 0 ≤ k0 * Real.log (M : ℝ) := mul_nonneg (by linarith [hb.1]) hlog; have habs : k0 * Real.log (M : ℝ) ≤ μ := (by simpa [abs_of_nonneg hnonneg] using hs)
        have h1 : (1 / 20 : ℝ) * Real.log (M : ℝ) ≤ k0 * Real.log (M : ℝ) := mul_le_mul_of_nonneg_right hb.1 hlog
        linarith [hMbig, habs, h1]
      have hfalseO : ∀ i j k : ℕ, ¬ stripO k0 0 0 0 i j k := fun i j k h => hfalse i j k h.2.2.2
      have hsum0 : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 0 0 0 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_
        rw [if_neg (hfalseO i j k)]
      rw [hsum0]; have hPpos : (0 : ℝ) < 1 / (P : ℝ) := (by have : (0 : ℝ) < (P : ℝ) := (by exact_mod_cast hP); positivity); have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN); positivity
    · have hnot : l1 ≠ 0 ∨ l2 ≠ 0 ∨ l3 ≠ 0 := (by tauto); have h1 := hCbound l1 hl1; have h2 := hCbound l2 hl2; have h3 := hCbound l3 hl3; simpa only [stripO, strip] using strip_sum hnot h1 h2 h3 hM hN hP (le_trans (by norm_num) hb.1) hμ0 hμ1
  calc (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0))
      = (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0)) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
        have hiff : (P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k) ↔ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ stripO k0 l1 l2 l3 i j k := by
          constructor
          · rintro ⟨h1, h2, h3, k0, hk0, l1, l2, l3, a, b, c, hs⟩; exact ⟨k0, hk0, l1, l2, l3, a, b, c, h1, h2, h3, hs⟩
          · rintro ⟨k0, hk0, l1, l2, l3, a, b, c, hs⟩; exact ⟨hs.1, hs.2.1, hs.2.2.1, k0, hk0, l1, l2, l3, a, b, c, hs.2.2.2⟩
        by_cases h : (P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ strip k0 l1 l2 l3 i j k)
        · have h' := hiff.mp h; simp only [if_pos h, if_pos h']
        · have h' : ¬ (∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧
               stripO k0 l1 l2 l3 i j k) := fun hh => h (hiff.mpr hh)
          simp only [if_neg h, if_neg h']
    _ ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if stripO k0 l1 l2 l3 i j k then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := hswap
    _ ≤ ∑ k0 ∈ Ks, ∑ l1 ∈ C, ∑ l2 ∈ C, ∑ l3 ∈ C, (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum fun k0 hk0 => Finset.sum_le_sum fun l1 hl1 => Finset.sum_le_sum fun l2 hl2 => Finset.sum_le_sum fun l3 hl3 => htuple k0 hk0 l1 hl1 l2 hl2 l3 hl3
    _ = (((Ks.card * C.card) * C.card) * C.card : ℕ) * (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := (by simp only [Finset.sum_const, nsmul_eq_mul]; push_cast; ring)
    _ ≤ 60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2 := by
        have hc : (((Ks.card * C.card) * C.card) * C.card : ℕ) ≤ 6000 := (by rw [hCcard]; nlinarith [hKs_card]); have hcR : ((((Ks.card * C.card) * C.card) * C.card : ℕ) : ℝ) ≤ 6000 := (by exact_mod_cast hc); have hcoef : 0 ≤ (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := (by have hPpos : (0 : ℝ) < 1 / (P : ℝ) := (by have : (0 : ℝ) < (P : ℝ) := (by exact_mod_cast hP); positivity); have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN); positivity)
        calc ((((Ks.card * C.card) * C.card) * C.card : ℕ) : ℝ) * (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2)
            ≤ 6000 * (10 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hcR hcoef
          _ = 60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2 := (by ring)
private lemma upperC1_eq_512 (ε : ℝ) : upperC1 ε = ((1+7*(2*(1/16-1/10^5)))/15 - ε) := (by unfold upperC1; norm_num)
private lemma upperC4_eq_512 (ε : ℝ) : upperC4 ε = (1/4 + (2*(1/16-1/10^5))/8 - ε) := (by unfold upperC4; norm_num)
private lemma upperC1_pos_512 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  rw [upperC1_eq_512]; norm_num; linarith [hε8]
private lemma upperC1_le_one_512 {ε : ℝ} (hε : 0 < ε) : upperC1 ε ≤ 1 := by
  rw [upperC1_eq_512]; norm_num; linarith [hε]
private lemma upperC4_le_one_512 {ε : ℝ} (hε : 0 < ε) : upperC4 ε ≤ 1 := by
  rw [upperC4_eq_512]; norm_num; linarith [hε]
private lemma roughIndicator_bounds_512 (n z : ℕ) : 0 ≤ Task308.roughIndicator n z ∧ Task308.roughIndicator n z ≤ 1 := by
  unfold Task308.roughIndicator; split_ifs <;> norm_num
private lemma Hcov_proof : ∀ (ε a b c u η : ℝ), 0 < ε → ε ≤ 1 / 10 ^ 8 → 1 ≤ u → 0 ≤ η → u - 1 ≤ η → (∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k|) → (upperPrimeCovered ε (a / u) (b / u) (c / u) ↔ upperPrimeCovered ε a b c) := by
  intro ε a b c u η hε hε8 hu hη0 hδ hfar; exact upperPrimeCovered_scale_iff (ε := ε) (a := a) (b := b) (c := c) (u := u) (η := η) hε hε8 hu hη0 hδ hfar
private lemma deletedCond_scale_iff_512 {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) (hfar : ∀ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) → ∀ l1 l2 l3 : ℤ, |l1| ≤ 4 → |l2| ≤ 4 → |l3| ≤ 4 → 100 * η < |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k|) : (upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ↔ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c) := deletedCond_scale_iff hε hε8 hu hη0 hδ Hcov_proof hfar
private lemma bad_cond_strip_512 {ε a b c u η : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hu : 1 ≤ u) (hη0 : 0 ≤ η) (hδ : u - 1 ≤ η) : ((upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ≠ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c)) → ∃ k : ℝ, (k = 1/2 ∨ k = ((1+7*(2*(1/16-1/10^5)))/15 - ε) ∨ k = ((36*(2*(1/16-1/10^5))-2)/11 - ε) ∨ k = ((2*(1/16-1/10^5)) - ε) ∨ k = 2 + ((2*(1/16-1/10^5)) - ε) ∨ k = 2 - ((2*(1/16-1/10^5)) - ε) ∨ k = (1/4 + (2*(1/16-1/10^5))/8 - ε)) ∧ ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * a + (l2:ℝ) * b + (l3:ℝ) * c - k| ≤ 100 * η := bad_cond_strip hε hε8 hu hη0 hδ Hcov_proof
private lemma hcut_self_512 {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) : ∀ p : ℕ, (p : ℝ) < (m : ℝ) ^ upperC4 ε → p ≤ m := by
  intro p hp; have hc4 := upperC4_le_one_512 hε; have hmR : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm)
  have hpow : (m : ℝ) ^ upperC4 ε ≤ (m : ℝ) := by
    calc (m : ℝ) ^ upperC4 ε ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmR hc4
      _ = (m : ℝ) := Real.rpow_one _
  exact le_of_lt (by exact_mod_cast lt_of_lt_of_le hp hpow)
private lemma hcut_ext_512 {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 1 ≤ M) : ∀ p : ℕ, (p : ℝ) < (M : ℝ) ^ upperC4 ε → p ≤ M := by
  intro p hp; have hc4 := upperC4_le_one_512 hε; have hMR : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM)
  have hpow : (M : ℝ) ^ upperC4 ε ≤ (M : ℝ) := by
    calc (M : ℝ) ^ upperC4 ε ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMR hc4
      _ = (M : ℝ) := Real.rpow_one _
  exact le_of_lt (by exact_mod_cast lt_of_lt_of_le hp hpow)
private lemma upperDeletedTriples_eq_ambient_512 {ε W : ℝ} {N' N : ℕ} (hWN' : W ≤ (N':ℝ)) (hN'N : N' ≤ N) (hWc4 : W ^ upperC4 ε ≤ W) : upperDeletedTriples ε W N' = (((Finset.Icc 1 N).sigma (fun _ => (Finset.Icc 1 N).sigma (fun _ => Finset.Icc 1 N))).filter (fun p : Σ _ : ℕ, Σ _ : ℕ, ℕ => p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧ W ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ (p.1 : ℝ) < W ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log p.1 / Real.log W) (Real.log p.2.1 / Real.log W) (Real.log p.2.2 / Real.log W))) := by
  classical
  ext p; simp only [upperDeletedTriples, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]; constructor
  · rintro ⟨⟨hp1, hp2, hp3⟩, hcond⟩
    exact ⟨⟨⟨hp1.1, le_trans hp1.2 hN'N⟩, ⟨hp2.1, le_trans hp2.2 hN'N⟩, ⟨hp3.1, le_trans hp3.2 hN'N⟩⟩, hcond⟩
  · rintro ⟨⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩, ⟨hp3a, hp3b⟩⟩, hcond⟩
    rcases hcond with ⟨hpr1, hpr2, hpr3, hge, h32, h21, hlt, hnc⟩; have hq1 : p.1 ≤ N' := (by have hle : (p.1 : ℝ) ≤ (N' : ℝ) := le_trans (le_of_lt hlt) (le_trans hWc4 hWN'); exact_mod_cast hle); have hq2 : p.2.1 ≤ N' := le_trans (le_of_lt h21) hq1; have hq3 : p.2.2 ≤ N' := le_trans (le_of_lt h32) hq2
    exact ⟨⟨⟨hp1a, hq1⟩, ⟨hp2a, hq2⟩, ⟨hp3a, hq3⟩⟩, ⟨hpr1, hpr2, hpr3, hge, h32, h21, hlt, hnc⟩⟩
private lemma weight_self_eq_sum_512 {ε : ℝ} (hε : 0 < ε) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) : upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m = ∑ p ∈ (((Finset.Icc 1 N).sigma (fun _ => (Finset.Icc 1 N).sigma (fun _ => Finset.Icc 1 N)))), (if p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧ (m:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ (p.1 : ℝ) < (m:ℝ) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log p.1 / Real.log (m:ℝ)) (Real.log p.2.1 / Real.log (m:ℝ)) (Real.log p.2.2 / Real.log (m:ℝ)) then (if p.1 * p.2.1 * p.2.2 ∣ m then Task308.roughIndicator (m / (p.1 * p.2.1 * p.2.2)) p.2.2 else 0) else 0) := by
  classical
  have hm0 : m ≠ 0 := (by omega); have hm1 : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm); have hcut := hcut_self_512 hε hm; rw [upper_deleted_eq_rough_family ε (m:ℝ) hm0 hcut]; have hc4 := upperC4_le_one_512 hε
  have hpow : (m:ℝ) ^ upperC4 ε ≤ (m:ℝ) := by
    calc (m:ℝ) ^ upperC4 ε ≤ (m:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hc4
      _ = (m:ℝ) := Real.rpow_one _
  rw [upperDeletedTriples_eq_ambient_512 le_rfl hmN hpow, Finset.sum_filter]
private lemma weight_ext_eq_sum_512 {ε : ℝ} (hε : 0 < ε) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (m : ℕ) (hm : 1 ≤ m) : upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m = ∑ p ∈ (((Finset.Icc 1 N).sigma (fun _ => (Finset.Icc 1 N).sigma (fun _ => Finset.Icc 1 N)))), (if p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧ (M:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ (p.1 : ℝ) < (M:ℝ) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log p.1 / Real.log (M:ℝ)) (Real.log p.2.1 / Real.log (M:ℝ)) (Real.log p.2.2 / Real.log (M:ℝ)) then (if p.1 * p.2.1 * p.2.2 ∣ m then Task308.roughIndicator (m / (p.1 * p.2.1 * p.2.2)) p.2.2 else 0) else 0) := by
  classical
  have hcut := hcut_ext_512 hε hM; rw [upper_deleted_eq_rough_family ε (M:ℝ) (by omega : m ≠ 0) hcut]; have hM1 : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); have hc4 := upperC4_le_one_512 hε
  have hpow : (M:ℝ) ^ upperC4 ε ≤ (M:ℝ) := by
    calc (M:ℝ) ^ upperC4 ε ≤ (M:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hc4
      _ = (M:ℝ) := Real.rpow_one _
  rw [upperDeletedTriples_eq_ambient_512 le_rfl hMN hpow, Finset.sum_filter]
private lemma card_multiples_Ioc_le_512 (M N d : ℕ) (hd : 0 < d) : ((((Finset.Ioc M N).filter (fun m : ℕ => d ∣ m)).card : ℝ) ≤ ((N - M : ℕ) : ℝ) / (d : ℝ) + 1) := by
  classical
  by_cases hMN : M ≤ N
  · have hc : ((Finset.Ioc M N).filter (fun m : ℕ => d ∣ m)).card ≤
        (Finset.Ioc (M / d) (N / d)).card := by
      refine Finset.card_le_card_of_injOn (fun m : ℕ => m / d) ?_ ?_
      · intro m hm; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm ⊢; refine ⟨?_, Nat.div_le_div_right hm.1.2⟩; have hdm : d * (m / d) = m := Nat.mul_div_cancel' hm.2; have hle : d * (M / d) ≤ M := (by rw [mul_comm]; exact Nat.div_mul_le_self M d); have hlt : d * (M / d) < d * (m / d) := (by rw [hdm]; exact lt_of_le_of_lt hle hm.1.1); exact Nat.lt_of_mul_lt_mul_left hlt
      · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_coe, Finset.mem_filter] at hm1 hm2; have h1 : d * (m1 / d) = m1 := Nat.mul_div_cancel' hm1.2; have h2 : d * (m2 / d) = m2 := Nat.mul_div_cancel' hm2.2; rw [← h1, ← h2]; exact congrArg (fun x => d * x) heq
    rw [Nat.card_Ioc] at hc
    have hsub : (N / d - M / d : ℕ) ≤ (N - M) / d + 1 := by
      have h := Nat.add_div_le_div_add_div_add_one M (N - M) d; have hMN' : M + (N - M) = N := (by omega); rw [hMN'] at h; by_cases hle : N / d ≤ M / d
      · have hzero : N / d - M / d = 0 := Nat.sub_eq_zero_of_le hle; rw [hzero]; exact Nat.zero_le _
      · have hlt : M / d ≤ N / d := le_of_not_ge hle; omega
    have hleR : ((N / d - M / d : ℕ) : ℝ) ≤ (((N - M) / d + 1 : ℕ) : ℝ) := (by exact_mod_cast hsub); have hdiv : (((N - M) / d : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) / (d : ℝ) := (by rw [le_div_iff₀ (by exact_mod_cast hd)]; have hmul : ((N - M) / d) * d ≤ N - M := Nat.div_mul_le_self (N - M) d; exact_mod_cast hmul); have h4 : (((N - M) / d + 1 : ℕ) : ℝ) = (((N - M) / d : ℕ) : ℝ) + 1 := (by push_cast; ring); rw [h4] at hleR
    have hcR : ((((Finset.Ioc M N).filter (fun m : ℕ => d ∣ m)).card : ℕ) : ℝ) ≤ ((N / d - M / d : ℕ) : ℝ) := (by exact_mod_cast hc)
    linarith
  · push_neg at hMN
    have hemp : (Finset.Ioc M N).filter (fun m : ℕ => d ∣ m) = ∅ := (by apply Finset.eq_empty_of_forall_notMem; intro m hm; have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1; omega); rw [hemp]; simp only [Finset.card_empty, Nat.cast_zero]; have hdR : (0 : ℝ) < (d : ℝ) := (by exact_mod_cast hd); have hnonneg : 0 ≤ ((N - M : ℕ) : ℝ) / (d : ℝ) := (by positivity)
    linarith [show (0:ℝ) ≤ 1 by norm_num]
private lemma rpow_le_iff_log_div_512 {W c x : ℝ} (hW : 1 < W) (hx : 0 < x) : W ^ c ≤ x ↔ c ≤ Real.log x / Real.log W := by
  have hlogW : 0 < Real.log W := Real.log_pos hW; have hWpos : 0 < W := (by linarith)
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hWpos c) hx, Real.log_rpow hWpos, le_div_iff₀ hlogW]
private lemma lt_rpow_iff_log_div_512 {W c x : ℝ} (hW : 1 < W) (hx : 0 < x) : x < W ^ c ↔ Real.log x / Real.log W < c := by
  have hlogW : 0 < Real.log W := Real.log_pos hW; have hWpos : 0 < W := (by linarith)
  rw [← Real.log_lt_log_iff hx (Real.rpow_pos_of_pos hWpos c), Real.log_rpow hWpos, div_lt_iff₀ hlogW]
private lemma logdiv_lt_logdiv_iff_512 {x y W : ℝ} (hx : 0 < x) (hy : 0 < y) (hW : 0 < Real.log W) : x < y ↔ Real.log x / Real.log W < Real.log y / Real.log W := by
  rw [div_lt_div_iff₀ hW hW]; constructor
  · intro h; have := Real.log_lt_log hx h; nlinarith
  · intro h; by_contra hge; push_neg at hge; have := Real.log_le_log hy hge; nlinarith
set_option maxHeartbeats 16000000 in
private lemma weight_diff_window_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {η : ℝ} (hη0 : 0 ≤ η) (hηupper : ∀ m ∈ Finset.Ioc M N, Real.log (m:ℝ) / Real.log (M:ℝ) ≤ 1 + η) (hη2 : 100 * η * Real.log (M:ℝ) ≤ 1) (hη3 : 20 * (100 * η * Real.log (M:ℝ)) < Real.log (M:ℝ)) :
    let X := ⌊(N:ℝ) ^ upperC4 ε⌋₊
    let P := ⌊(M:ℝ) ^ upperC1 ε⌋₊
    let μ := 100 * η * Real.log (M:ℝ)
    (∑ m ∈ Finset.Ioc M N, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
      ≤ ((N - M : ℕ) : ℝ) * (60000 * (1 / (P:ℝ) + μ) * (1 + Real.log (N:ℝ)) ^ 2) + 60000 * (μ * (X:ℝ) ^ 3 + (X:ℝ) ^ 2) := by
  intro X P μ
  classical
  have hN1 : 1 ≤ N := (by omega); have hM1 : 1 ≤ M := (by omega); have hM1R : (1 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM1); have hM2R : (2 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM); have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith); have hc1pos : 0 < upperC1 ε := upperC1_pos_512 hε hε8; have hc4le : upperC4 ε ≤ 1 := upperC4_le_one_512 hε; have hc4pos : 0 < upperC4 ε := (by unfold upperC4; norm_num; linarith [hε]); have hc4third : upperC4 ε ≤ 1 / 3 := (by unfold upperC4; norm_num; linarith [hε]); have hNposR : (0 : ℝ) < (N : ℝ) := (by exact_mod_cast (show 0 < N by omega)); have hX1 : 1 ≤ X := (by apply Nat.le_floor; have h2 : (1 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hN1); simpa using Real.one_le_rpow h2 hc4pos.le)
  have hXleN : X ≤ N := by
    have hXr : (X : ℝ) ≤ (N : ℝ) ^ upperC4 ε := Nat.floor_le (Real.rpow_pos_of_pos hNposR _).le
    have hpow : (N : ℝ) ^ upperC4 ε ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hc4le
    rw [Real.rpow_one] at hpow; exact_mod_cast le_trans hXr hpow
  have hP1 : 1 ≤ P := (by apply Nat.le_floor; simpa using Real.one_le_rpow hM1R hc1pos.le); have hμ0 : 0 ≤ μ := (by have : 0 ≤ 100 * η := (by norm_num; linarith); exact mul_nonneg this hlogM.le); have hμ1 : μ ≤ 1 := hη2; let c1e : ℝ := (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε; let c2e : ℝ := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε; let te : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5) - ε; let c4e : ℝ := 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε; let Ks : Finset ℝ := ([1/2, c1e, c2e, te, 2 + te, 2 - te, c4e] : List ℝ).toFinset; have hKs_card : Ks.card ≤ 7 := (by have h := List.toFinset_card_le ([1/2, c1e, c2e, te, 2 + te, 2 - te, c4e] : List ℝ); simpa [Ks] using h); have hc1e : c1e = ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) := rfl; have hc2e : c2e = ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) := rfl; have hte : te = (2 * (1 / 16 - 1 / 10 ^ 5) - ε) := rfl; have hc4e : c4e = (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) := rfl
  have hKs_bounds : ∀ k ∈ Ks, (1 : ℝ) / 20 ≤ k ∧ k ≤ 3 := by
    have h12 : (1 : ℝ) / 20 ≤ (1/2 : ℝ) ∧ (1/2 : ℝ) ≤ 3 := (by norm_num); have hb0 : ∀ x : ℝ, 1 / 20 + 1 / 10 ^ 8 ≤ x ∧ x ≤ 3 → (1 : ℝ) / 20 ≤ x - ε ∧ x - ε ≤ 3 := (by intro x hx; constructor <;> linarith [hx.1, hx.2, hε, hε8])
    have hc1b : (1 : ℝ) / 20 ≤ c1e ∧ c1e ≤ 3 := by
      have h := hb0 ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 ≤ 3 := (by norm_num); linarith)
      simpa [c1e] using h
    have hc2b : (1 : ℝ) / 20 ≤ c2e ∧ c2e ≤ 3 := by
      have h := hb0 ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 ≤ 3 := (by norm_num); linarith)
      simpa [c2e] using h
    have hteb : (1 : ℝ) / 20 ≤ te ∧ te ≤ 3 := by
      have h := hb0 (2 * (1 / 16 - 1 / 10 ^ 5)) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : 2 * (1 / 16 - 1 / 10 ^ 5) ≤ 3 := (by norm_num); linarith)
      simpa [te] using h
    have h2pb : (1 : ℝ) / 20 ≤ 2 + te ∧ 2 + te ≤ 3 := by
      have h := hb0 (2 + 2 * (1 / 16 - 1 / 10 ^ 5)) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ 2 + 2 * (1 / 16 - 1 / 10 ^ 5) - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : 2 + 2 * (1 / 16 - 1 / 10 ^ 5) ≤ 3 := (by norm_num); linarith)
      dsimp only [te]; constructor <;> linarith [h.1, h.2]
    have h2mb : (1 : ℝ) / 20 ≤ 2 - te ∧ 2 - te ≤ 3 := by
      have h := hb0 (2 - 2 * (1 / 16 - 1 / 10 ^ 5)) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ 2 - 2 * (1 / 16 - 1 / 10 ^ 5) - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : 2 - 2 * (1 / 16 - 1 / 10 ^ 5) ≤ 3 := (by norm_num); linarith)
      dsimp only [te]; constructor <;> linarith [h.1, h.2]
    have hc4b : (1 : ℝ) / 20 ≤ c4e ∧ c4e ≤ 3 := by
      have h := hb0 (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8) (by
        constructor
        · have h1 : (1 : ℝ) / 20 ≤ 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - 1 / 10 ^ 8 := (by norm_num); linarith
        · have : 1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 ≤ 3 := (by norm_num); linarith)
      simpa [c4e] using h
    intro k hk; simp only [Ks, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h12
    · exact hc1b
    · exact hc2b
    · exact hteb
    · exact h2pb
    · exact h2mb
    · exact hc4b
  let amb : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) := (Finset.Icc 1 N).sigma (fun _ => (Finset.Icc 1 N).sigma (fun _ => Finset.Icc 1 N))
  let Cond : ℝ → (Σ _ : ℕ, Σ _ : ℕ, ℕ) → Prop := fun W p => p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧ W ^ upperC1 ε ≤ (p.2.2 : ℝ) ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧ (p.1 : ℝ) < W ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log p.1 / Real.log W) (Real.log p.2.1 / Real.log W) (Real.log p.2.2 / Real.log W)
  let d : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun p => p.1 * p.2.1 * p.2.2
  let B : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → Prop := fun p => P ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 ≤ X ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (p.1:ℝ) + (l2:ℝ) * Real.log (p.2.1:ℝ) + (l3:ℝ) * Real.log (p.2.2:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ
  have hbad_subset : ∀ m ∈ Finset.Ioc M N, ∀ p ∈ amb, Cond (m:ℝ) p ≠ Cond (M:ℝ) p → B p := by
    intro m hm p hp hne
    have hMltm : M < m := (Finset.mem_Ioc.mp hm).1
    have hmp : (M:ℝ) < (m:ℝ) := (by exact_mod_cast hMltm)
    have hmlog : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hWm : 1 < (m : ℝ) := (by linarith)
    have hWM : 1 < (M : ℝ) := (by linarith)
    have hu1 : 1 ≤ Real.log (m:ℝ) / Real.log (M:ℝ) := (by rw [le_div_iff₀ hlogM]; simpa using Real.log_le_log (by linarith : (0:ℝ) < M) hmp.le)
    have hδ : Real.log (m:ℝ) / Real.log (M:ℝ) - 1 ≤ η := (by have := hηupper m hm; linarith)
    have hor : Cond (m:ℝ) p ∨ Cond (M:ℝ) p := (by by_contra h; push_neg at h; exact hne (propext ⟨fun a => absurd a h.1, fun a => absurd a h.2⟩))
    have hprimes : p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime := by
      rcases hor with h | h
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hp1pos : (0 : ℝ) < (p.1 : ℝ) := (by have := hprimes.1.two_le; exact_mod_cast (show (0:ℕ) < p.1 by omega))
    have hp2pos : (0 : ℝ) < (p.2.1 : ℝ) := (by have := hprimes.2.1.two_le; exact_mod_cast (show (0:ℕ) < p.2.1 by omega))
    have hp3pos : (0 : ℝ) < (p.2.2 : ℝ) := (by have := hprimes.2.2.two_le; exact_mod_cast (show (0:ℕ) < p.2.2 by omega))
    have hlogp1 : 0 < Real.log (p.1 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p.1 by exact hprimes.1.one_lt))
    have hlogp2 : 0 < Real.log (p.2.1 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p.2.1 by exact hprimes.2.1.one_lt))
    have hlogp3 : 0 < Real.log (p.2.2 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p.2.2 by exact hprimes.2.2.one_lt))
    let a : ℝ := Real.log (p.1 : ℝ) / Real.log (M : ℝ)
    let b : ℝ := Real.log (p.2.1 : ℝ) / Real.log (M : ℝ)
    let c : ℝ := Real.log (p.2.2 : ℝ) / Real.log (M : ℝ)
    let u : ℝ := Real.log (m : ℝ) / Real.log (M : ℝ)
    have habc_div : ∀ x : ℝ, 0 < x → Real.log x / Real.log (m : ℝ) = (Real.log x / Real.log (M : ℝ)) / u := by
      intro x hx
      simp only [u]
      field_simp [hlogM.ne', hmlog.ne']
    have hm_iff : Cond (m:ℝ) p ↔ (upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) := by
      have hlog1 : Real.log (p.1 : ℝ) / Real.log (m:ℝ) = a / u := habc_div (p.1:ℝ) hp1pos
      have hlog2 : Real.log (p.2.1 : ℝ) / Real.log (m:ℝ) = b / u := habc_div (p.2.1:ℝ) hp2pos
      have hlog3 : Real.log (p.2.2 : ℝ) / Real.log (m:ℝ) = c / u := habc_div (p.2.2:ℝ) hp3pos
      have hge : ((m:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ)) ↔ upperC1 ε ≤ c / u := (by rw [rpow_le_iff_log_div_512 hWm hp3pos, hlog3])
      have hlt1 : ((p.1 : ℝ) < (m:ℝ) ^ upperC4 ε) ↔ a / u < upperC4 ε := (by rw [lt_rpow_iff_log_div_512 hWm hp1pos, hlog1])
      have ho1 : (p.2.2 < p.2.1) ↔ (c / u < b / u) := (by have h1 : ((p.2.2 : ℝ) < (p.2.1 : ℝ)) ↔ p.2.2 < p.2.1 := (by constructor <;> intro h <;> exact_mod_cast h); rw [← h1, logdiv_lt_logdiv_iff_512 hp3pos hp2pos hmlog, hlog3, hlog2])
      have ho2 : (p.2.1 < p.1) ↔ (b / u < a / u) := (by have h2 : ((p.2.1 : ℝ) < (p.1 : ℝ)) ↔ p.2.1 < p.1 := (by constructor <;> intro h <;> exact_mod_cast h); rw [← h2, logdiv_lt_logdiv_iff_512 hp2pos hp1pos hmlog, hlog2, hlog1])
      have hcov : (¬ upperPrimeCovered ε (Real.log p.1 / Real.log (m:ℝ)) (Real.log p.2.1 / Real.log (m:ℝ)) (Real.log p.2.2 / Real.log (m:ℝ))) ↔ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u) := by
        rw [hlog1, hlog2, hlog3]
      simp only [Cond]
      rw [hge, ho1, ho2, hlt1, hcov]
      exact ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, fun h => ⟨hprimes.1, hprimes.2.1, hprimes.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    have hM_iff : Cond (M:ℝ) p ↔ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c) := by
      have hge : ((M:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ)) ↔ upperC1 ε ≤ c := (by rw [rpow_le_iff_log_div_512 hWM hp3pos])
      have hlt1 : ((p.1 : ℝ) < (M:ℝ) ^ upperC4 ε) ↔ a < upperC4 ε := (by rw [lt_rpow_iff_log_div_512 hWM hp1pos])
      have ho1 : (p.2.2 < p.2.1) ↔ c < b := (by have h2 : ((p.2.2 : ℝ) < (p.2.1 : ℝ)) ↔ p.2.2 < p.2.1 := (by constructor <;> intro h <;> exact_mod_cast h); rw [← h2, logdiv_lt_logdiv_iff_512 hp3pos hp2pos hlogM])
      have ho2 : (p.2.1 < p.1) ↔ b < a := (by have h2 : ((p.2.1 : ℝ) < (p.1 : ℝ)) ↔ p.2.1 < p.1 := (by constructor <;> intro h <;> exact_mod_cast h); rw [← h2, logdiv_lt_logdiv_iff_512 hp2pos hp1pos hlogM])
      simp only [Cond]
      rw [hge, ho1, ho2, hlt1]
      exact ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, fun h => ⟨hprimes.1, hprimes.2.1, hprimes.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    have hne_log : ((upperC1 ε ≤ c / u ∧ c / u < b / u ∧ b / u < a / u ∧ a / u < upperC4 ε ∧ ¬ upperPrimeCovered ε (a / u) (b / u) (c / u)) ≠ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c)) := by
      intro heq
      apply hne
      rw [hm_iff, hM_iff, heq]
    have hstrip := bad_cond_strip_512 hε hε8 hu1 hη0 hδ hne_log
    obtain ⟨k0, hk0, l1, l2, l3, hl1, hl2, hl3, hb⟩ := hstrip
    have hgeM : (M:ℝ) ^ upperC1 ε ≤ (p.2.2 : ℝ) := by
      rcases hor with h | h
      · have := h.2.2.2.1
        have hr : (M:ℝ) ^ upperC1 ε ≤ (m:ℝ) ^ upperC1 ε := Real.rpow_le_rpow (by linarith) hmp.le hc1pos.le
        linarith
      · exact h.2.2.2.1
    have hPle : P ≤ p.2.2 := (by have h := le_trans (Nat.floor_le (by positivity : (0:ℝ) ≤ (M:ℝ) ^ upperC1 ε)) hgeM; simpa using (Nat.le_floor h))
    have ho32 : p.2.2 ≤ p.2.1 := by
      rcases hor with h | h
      · exact le_of_lt h.2.2.2.2.1
      · exact le_of_lt h.2.2.2.2.1
    have ho21 : p.2.1 ≤ p.1 := by
      rcases hor with h | h
      · exact le_of_lt h.2.2.2.2.2.1
      · exact le_of_lt h.2.2.2.2.2.1
    have hp1leX : p.1 ≤ X := by
      rcases hor with h | h
      · have hlt : (p.1:ℝ) < (m:ℝ) ^ upperC4 ε := h.2.2.2.2.2.2.1
        have hmN : (m:ℝ) ≤ (N:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2)
        have hpow : (m:ℝ) ^ upperC4 ε ≤ (N:ℝ) ^ upperC4 ε := Real.rpow_le_rpow (by linarith) hmN hc4pos.le
        exact Nat.le_floor (le_of_lt (lt_of_lt_of_le hlt hpow))
      · have hlt : (p.1:ℝ) < (M:ℝ) ^ upperC4 ε := h.2.2.2.2.2.2.1
        have hMN' : (M:ℝ) ≤ (N:ℝ) := (by exact_mod_cast hMN)
        have hpow : (M:ℝ) ^ upperC4 ε ≤ (N:ℝ) ^ upperC4 ε := Real.rpow_le_rpow (by linarith) hMN' hc4pos.le
        exact Nat.le_floor (le_of_lt (lt_of_lt_of_le hlt hpow))
    refine ⟨hPle, ho32, ho21, hp1leX, ?_⟩
    have hbM : |(l1:ℝ) * Real.log (p.1:ℝ) + (l2:ℝ) * Real.log (p.2.1:ℝ) + (l3:ℝ) * Real.log (p.2.2:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ := by
      simp only [a, b, c] at hb
      have hmul := mul_le_mul_of_nonneg_right hb hlogM.le
      have hB : (l1:ℝ) * Real.log (p.1:ℝ) + (l2:ℝ) * Real.log (p.2.1:ℝ) + (l3:ℝ) * Real.log (p.2.2:ℝ) - k0 * Real.log (M:ℝ)
          = ((l1:ℝ) * (Real.log (p.1:ℝ) / Real.log (M:ℝ)) + (l2:ℝ) * (Real.log (p.2.1:ℝ) / Real.log (M:ℝ)) + (l3:ℝ) * (Real.log (p.2.2:ℝ) / Real.log (M:ℝ)) - k0) * Real.log (M:ℝ) := by
        field_simp [hlogM.ne']
      have heq : |(l1:ℝ) * (Real.log (p.1:ℝ) / Real.log (M:ℝ)) + (l2:ℝ) * (Real.log (p.2.1:ℝ) / Real.log (M:ℝ)) + (l3:ℝ) * (Real.log (p.2.2:ℝ) / Real.log (M:ℝ)) - k0| * Real.log (M:ℝ)
          = |(l1:ℝ) * Real.log (p.1:ℝ) + (l2:ℝ) * Real.log (p.2.1:ℝ) + (l3:ℝ) * Real.log (p.2.2:ℝ) - k0 * Real.log (M:ℝ)| := by
        rw [hB, abs_mul, abs_of_pos hlogM]
      rw [heq] at hmul
      simpa [μ] using hmul
    have hk0mem : k0 ∈ Ks := (by simp only [Ks, c1e, c2e, te, c4e, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]; exact hk0)
    exact ⟨k0, hk0mem, l1, l2, l3, hl1, hl2, hl3, hbM⟩
  have hdiff : ∀ m ∈ Finset.Ioc M N, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|
      ≤ ∑ p ∈ amb, (if Cond (m:ℝ) p ≠ Cond (M:ℝ) p then (if d p ∣ m then (1 : ℝ) else 0) else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (by have := (Finset.mem_Ioc.mp hm).1; omega)
    have hmN : m ≤ N := (Finset.mem_Ioc.mp hm).2
    rw [weight_self_eq_sum_512 hε hm1 hmN, weight_ext_eq_sum_512 hε hM1 hMN m hm1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    by_cases hc : Cond (m:ℝ) p = Cond (M:ℝ) p
    · rw [if_neg (not_not.mpr hc)]
      have hpc : Cond (m:ℝ) p ↔ Cond (M:ℝ) p := Iff.of_eq hc; by_cases hA : Cond (m:ℝ) p
      · have hB : Cond (M:ℝ) p := hpc.mp hA; rw [if_pos hA, if_pos hB, sub_self, abs_zero]
      · have hB : ¬ Cond (M:ℝ) p := fun h => hA (hpc.mpr h); rw [if_neg hA, if_neg hB, sub_self, abs_zero]
    · rw [if_pos hc]
      by_cases hdm : d p ∣ m
      · have hratio : (if d p ∣ m then (1:ℝ) else 0) = 1 := if_pos hdm
        have hAb : (if Cond (m:ℝ) p then (if d p ∣ m then Task308.roughIndicator (m / d p) p.2.2 else 0) else 0) ∈ Set.Icc (0:ℝ) 1 := by
          by_cases hA : Cond (m:ℝ) p
          · rw [if_pos hA, if_pos hdm]; exact roughIndicator_bounds_512 _ _
          · rw [if_neg hA]; norm_num
        have hBb : (if Cond (M:ℝ) p then (if d p ∣ m then Task308.roughIndicator (m / d p) p.2.2 else 0) else 0) ∈ Set.Icc (0:ℝ) 1 := by
          by_cases hB : Cond (M:ℝ) p
          · rw [if_pos hB, if_pos hdm]; exact roughIndicator_bounds_512 _ _
          · rw [if_neg hB]; norm_num
        rw [hratio, abs_le]; constructor <;> linarith [hAb.1, hAb.2, hBb.1, hBb.2]
      · have hratio : (if d p ∣ m then (1:ℝ) else 0) = 0 := if_neg hdm
        have hA0 : (if Cond (m:ℝ) p then (if d p ∣ m then Task308.roughIndicator (m / d p) p.2.2 else 0) else 0) = 0 := by
          by_cases hA : Cond (m:ℝ) p
          · rw [if_pos hA, if_neg hdm]
          · rw [if_neg hA]
        have hB0 : (if Cond (M:ℝ) p then (if d p ∣ m then Task308.roughIndicator (m / d p) p.2.2 else 0) else 0) = 0 := by
          by_cases hB : Cond (M:ℝ) p
          · rw [if_pos hB, if_neg hdm]
          · rw [if_neg hB]
        rw [hratio, hA0, hB0, sub_self, abs_zero]
  calc ∑ m ∈ Finset.Ioc M N,
        |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|
      ≤ ∑ m ∈ Finset.Ioc M N, ∑ p ∈ amb, (if Cond (m:ℝ) p ≠ Cond (M:ℝ) p then (if d p ∣ m then (1 : ℝ) else 0) else 0) := Finset.sum_le_sum hdiff
    _ = ∑ p ∈ amb, ∑ m ∈ Finset.Ioc M N, (if Cond (m:ℝ) p ≠ Cond (M:ℝ) p then (if d p ∣ m then (1 : ℝ) else 0) else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ amb, (if B p then ∑ m ∈ Finset.Ioc M N, (if d p ∣ m then (1 : ℝ) else 0) else 0) := by
        refine Finset.sum_le_sum fun p hp => ?_
        by_cases hB : B p
        · rw [if_pos hB]
          refine Finset.sum_le_sum fun m hm => ?_; by_cases hc : Cond (m:ℝ) p ≠ Cond (M:ℝ) p
          · rw [if_pos hc]
          · rw [if_neg hc]; split_ifs <;> norm_num
        · rw [if_neg hB]
          have hz : (∑ m ∈ Finset.Ioc M N, (if Cond (m:ℝ) p ≠ Cond (M:ℝ) p then (if d p ∣ m then (1:ℝ) else 0) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hnc : ¬ (Cond (m:ℝ) p ≠ Cond (M:ℝ) p) := fun hc => hB (hbad_subset m hm p hp hc)
            rw [if_neg hnc]
          rw [hz]
    _ = ∑ p ∈ amb, (if B p then (((Finset.Ioc M N).filter (fun m : ℕ => d p ∣ m)).card : ℝ) else 0) := (by refine Finset.sum_congr rfl fun p hp => ?_; congr 1; rw [Finset.sum_boole])
    _ ≤ ∑ p ∈ amb, (if B p then (((N - M : ℕ) : ℝ) / (d p : ℝ) + 1) else 0) := by
        refine Finset.sum_le_sum fun p hp => ?_; by_cases hB : B p
        · rw [if_pos hB, if_pos hB]; apply card_multiples_Ioc_le_512; have hp' : p ∈ amb := hp; simp only [amb, Finset.mem_sigma, Finset.mem_Icc] at hp'; have h1 : 1 ≤ p.1 := (by rcases hp' with ⟨hp1, -⟩; exact hp1.1); have h2 : 1 ≤ p.2.1 := (by rcases hp' with ⟨-, hp2, -⟩; exact hp2.1); have h3 : 1 ≤ p.2.2 := (by rcases hp' with ⟨-, -, hp3⟩; exact hp3.1); exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        · rw [if_neg hB, if_neg hB]
    _ = ((N - M : ℕ) : ℝ) * (∑ p ∈ amb, (if B p then (1 / (d p : ℝ)) else 0)) + ∑ p ∈ amb, (if B p then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        by_cases hB : B p <;> simp [hB] <;> ring
    _ ≤ ((N - M : ℕ) : ℝ) * (60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2) + 60000 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := by
        have hHnonneg : 0 ≤ ((N - M : ℕ) : ℝ) := Nat.cast_nonneg _
        have hbig : 20 * μ < Real.log (M : ℝ) := hη3
        have hsubX : ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))) ⊆ amb := by
          intro p hp; simp only [amb, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
          exact ⟨⟨hp.1.1, le_trans hp.1.2 hXleN⟩, ⟨hp.2.1.1, le_trans hp.2.1.2 hXleN⟩, ⟨hp.2.2.1, le_trans hp.2.2.2 hXleN⟩⟩
        have hlogXle : Real.log (X : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hX1) (by exact_mod_cast hXleN)
        have hsum1 : (∑ p ∈ amb, (if B p then (1 / (d p : ℝ)) else 0))
            ≤ 60000 * (1 / (P : ℝ) + μ) * (1 + Real.log (N : ℝ)) ^ 2 := by
          have hfilter : ∀ p ∈ amb, p ∉ ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))) → (if B p then (1 / (d p : ℝ)) else 0) = 0 := by
            intro p hp hpn
            have hnotB : ¬ B p := by
              intro hB; apply hpn; have hp' := hp; simp only [amb, Finset.mem_sigma, Finset.mem_Icc] at hp' ⊢
              exact ⟨⟨hp'.1.1, hB.2.2.2.1⟩, ⟨hp'.2.1.1, le_trans hB.2.2.1 hB.2.2.2.1⟩, ⟨hp'.2.2.1, le_trans hB.2.1 (le_trans hB.2.2.1 hB.2.2.2.1)⟩⟩
            simp [hnotB]
          rw [← Finset.sum_subset hsubX hfilter]
          have hstep : (∑ p ∈ ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))), (if B p then (1 / (d p : ℝ)) else 0))
              = ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 X, (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then 1 / ((i:ℝ) * (j:ℝ) * (k:ℝ)) else 0) := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun j hj => ?_
            refine Finset.sum_congr rfl fun k hk => ?_
            have hiX : i ≤ X := (Finset.mem_Icc.mp hi).2
            simp only [B, d, hiX, and_true, true_and]
            split_ifs with hh
            · push_cast; ring
            · rfl
          rw [hstep]
          have hstrip := strip_union_sum hM hX1 hP1 hμ0 hμ1 hbig Ks hKs_card hKs_bounds
          have hcoef : 0 ≤ 60000 * (1 / (P : ℝ) + μ) := (by have : 0 ≤ 1 / (P : ℝ) := (by positivity); positivity)
          have hsq : (1 + Real.log (X : ℝ)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 := (by have h0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1); nlinarith only [hlogXle, h0])
          exact le_trans hstrip (mul_le_mul_of_nonneg_left hsq hcoef)
        have hsum2 : (∑ p ∈ amb, (if B p then (1 : ℝ) else 0))
            ≤ 60000 * (μ * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := by
          have hfilter : ∀ p ∈ amb, p ∉ ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))) → (if B p then (1 : ℝ) else 0) = 0 := by
            intro p hp hpn
            have hnotB : ¬ B p := by
              intro hB; apply hpn; have hp' := hp; simp only [amb, Finset.mem_sigma, Finset.mem_Icc] at hp' ⊢
              exact ⟨⟨hp'.1.1, hB.2.2.2.1⟩, ⟨hp'.2.1.1, le_trans hB.2.2.1 hB.2.2.2.1⟩, ⟨hp'.2.2.1, le_trans hB.2.1 (le_trans hB.2.2.1 hB.2.2.2.1)⟩⟩
            simp [hnotB]
          rw [← Finset.sum_subset hsubX hfilter]
          have hstep : (∑ p ∈ ((Finset.Icc 1 X).sigma (fun _ => (Finset.Icc 1 X).sigma (fun _ => Finset.Icc 1 X))), (if B p then (1 : ℝ) else 0))
              = ∑ i ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 X, (if P ≤ k ∧ k ≤ j ∧ j ≤ i ∧ ∃ k0 ∈ Ks, ∃ l1 l2 l3 : ℤ, |l1| ≤ 4 ∧ |l2| ≤ 4 ∧ |l3| ≤ 4 ∧ |(l1:ℝ) * Real.log (i:ℝ) + (l2:ℝ) * Real.log (j:ℝ) + (l3:ℝ) * Real.log (k:ℝ) - k0 * Real.log (M:ℝ)| ≤ μ then (1 : ℝ) else 0) := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun j hj => ?_
            refine Finset.sum_congr rfl fun k hk => ?_
            have hiX : i ≤ X := (Finset.mem_Icc.mp hi).2
            simp [B, hiX]
          rw [hstep]
          exact strip_union_count hM hX1 hP1 hμ0 hμ1 hbig Ks hKs_card hKs_bounds
        nlinarith only [mul_le_mul_of_nonneg_left hsum1 hHnonneg, hsum2]

private lemma upperC1_le_one_asm {ε : ℝ} (hε : 0 < ε) : upperC1 ε ≤ 1 := by
  unfold upperC1; norm_num; linarith [hε]
private lemma upperC4_pos_asm {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC4 ε := by
  unfold upperC4; norm_num; linarith [hε8]
private lemma upperC4_le_one_asm {ε : ℝ} (hε : 0 < ε) : upperC4 ε ≤ 1 := by
  unfold upperC4; norm_num; linarith [hε]
private lemma three_mul_upperC4_le_asm {ε : ℝ} (hε : 0 < ε) : 3 * upperC4 ε ≤ 1 - upperC1 ε := by
  unfold upperC4 upperC1; norm_num; linarith [hε]
private lemma abs_sum_Ioc_le_blocks (f : ℕ → ℝ) (Mfun : ℕ → ℕ) (T Y0 K : ℕ) (hM0 : Mfun 0 = Y0) (hmono : ∀ i < K, Mfun i < Mfun (i+1)) (hY0T : Y0 ≤ T) (hmin : ∀ i < K, Mfun i < T) (hlast : T ≤ Mfun K) : |∑ m ∈ Finset.Ioc Y0 T, f m|
      ≤ ∑ i ∈ Finset.range K, |∑ m ∈ Finset.Ioc (Mfun i) (min (Mfun (i+1)) T), f m| := by
  induction K generalizing Mfun T with
  | zero =>
      have hTY : T = Y0 := le_antisymm (by simpa [hM0] using hlast) hY0T
      subst hTY
      simp
  | succ K ih =>
      have hmono' : ∀ i < K, Mfun i < Mfun (i+1) := fun i hi => hmono i (by omega)
      have hmin' : ∀ i < K, Mfun i < T := fun i hi => hmin i (by omega)
      have hlastK : Mfun K < T := hmin K (Nat.lt_succ_self K)
      have hchain : ∀ i ≤ K, Mfun 0 ≤ Mfun i := by
        intro i hi; induction i with
        | zero => exact le_rfl
        | succ j hj => exact le_trans (hj (by omega)) (le_of_lt (hmono j (by omega)))
      have hY0MK : Y0 ≤ Mfun K := (by rw [← hM0]; exact hchain K le_rfl)
      have hmon2 : ∀ i j, i ≤ j → j ≤ K → Mfun i ≤ Mfun j := by
        intro i j hij; induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j' hij' ihj =>
            intro hjK
            exact le_trans (ihj (by omega)) (le_of_lt (hmono j' (by omega)))
      have hstrict : ∀ i j, i < j → j ≤ K → Mfun i < Mfun j := by
        intro i j hij hjK; induction j generalizing i with
        | zero => omega
        | succ j' ihs =>
            have hle' : i ≤ j' := Nat.lt_succ_iff.mp hij
            rcases Nat.lt_or_eq_of_le hle' with hlt | heq
            · exact lt_trans (ihs i hlt (by omega)) (hmono j' (by omega))
            · rw [heq]; exact hmono j' (by omega)
      have hminK : ∀ i < K, Mfun i < Mfun K := fun i hi => hstrict i K hi le_rfl
      have hih := ih (Mfun := Mfun) (T := Mfun K) hM0 hmono' hY0MK hminK le_rfl
      have hsplit := Finset.Ioc_union_Ioc_eq_Ioc hY0MK (le_of_lt hlastK)
      have hdisj : Disjoint (Finset.Ioc Y0 (Mfun K)) (Finset.Ioc (Mfun K) T) := Finset.Ioc_disjoint_Ioc_of_le le_rfl
      rw [← hsplit, Finset.sum_union hdisj]
      calc |(∑ m ∈ Finset.Ioc Y0 (Mfun K), f m) + ∑ m ∈ Finset.Ioc (Mfun K) T, f m|
          ≤ |∑ m ∈ Finset.Ioc Y0 (Mfun K), f m| + |∑ m ∈ Finset.Ioc (Mfun K) T, f m| := abs_add_le _ _
        _ ≤ (∑ i ∈ Finset.range K, |∑ m ∈ Finset.Ioc (Mfun i) (min (Mfun (i+1)) (Mfun K)), f m|) + |∑ m ∈ Finset.Ioc (Mfun K) T, f m| := add_le_add hih le_rfl
        _ = ∑ i ∈ Finset.range (K+1), |∑ m ∈ Finset.Ioc (Mfun i) (min (Mfun (i+1)) T), f m| := by
            rw [Finset.sum_range_succ]; congr 1
            · refine Finset.sum_congr rfl fun i hi => ?_; have hiK : i < K := Finset.mem_range.mp hi; have hle : Mfun (i+1) ≤ Mfun K := hmon2 (i+1) K (by omega) le_rfl; have hltT : Mfun (i+1) < T := hmin (i+1) (by omega); rw [min_eq_left hle, min_eq_left (le_of_lt hltT)]
            · have hlast' : T ≤ Mfun (K+1) := hlast; rw [min_eq_right hlast']
private lemma sum_blocks_eq_card (Mfun : ℕ → ℕ) (T Y0 K : ℕ) (hM0 : Mfun 0 = Y0) (hmono : ∀ i < K, Mfun i < Mfun (i+1)) (hY0T : Y0 ≤ T) (hmin : ∀ i < K, Mfun i < T) (hlast : T ≤ Mfun K) : ∑ i ∈ Finset.range K, (min (Mfun (i+1)) T - Mfun i) = T - Y0 := by
  induction K generalizing Mfun T with
  | zero =>
      have hTY : T = Y0 := le_antisymm (by simpa [hM0] using hlast) hY0T
      subst hTY
      simp
  | succ K ih =>
      have hmono' : ∀ i < K, Mfun i < Mfun (i+1) := fun i hi => hmono i (by omega)
      have hmin' : ∀ i < K, Mfun i < T := fun i hi => hmin i (by omega)
      have hlastK : Mfun K < T := hmin K (Nat.lt_succ_self K)
      have hchain : ∀ i ≤ K, Mfun 0 ≤ Mfun i := by
        intro i hi; induction i with
        | zero => exact le_rfl
        | succ j hj => exact le_trans (hj (by omega)) (le_of_lt (hmono j (by omega)))
      have hY0MK : Y0 ≤ Mfun K := (by rw [← hM0]; exact hchain K le_rfl)
      have hmon2 : ∀ i j, i ≤ j → j ≤ K → Mfun i ≤ Mfun j := by
        intro i j hij; induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j' hij' ihj =>
            intro hjK
            exact le_trans (ihj (by omega)) (le_of_lt (hmono j' (by omega)))
      have hstrict : ∀ i j, i < j → j ≤ K → Mfun i < Mfun j := by
        intro i j hij hjK; induction j generalizing i with
        | zero => omega
        | succ j' ihs =>
            have hle' : i ≤ j' := Nat.lt_succ_iff.mp hij
            rcases Nat.lt_or_eq_of_le hle' with hlt | heq
            · exact lt_trans (ihs i hlt (by omega)) (hmono j' (by omega))
            · rw [heq]; exact hmono j' (by omega)
      have hminK : ∀ i < K, Mfun i < Mfun K := fun i hi => hstrict i K hi le_rfl
      have hih := ih (Mfun := Mfun) (T := Mfun K) hM0 hmono' hY0MK hminK le_rfl
      have hsum_eq : ∑ i ∈ Finset.range K, (min (Mfun (i+1)) T - Mfun i)
          = ∑ i ∈ Finset.range K, (min (Mfun (i+1)) (Mfun K) - Mfun i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiK : i < K := Finset.mem_range.mp hi
        have hle : Mfun (i+1) ≤ Mfun K := hmon2 (i+1) K (by omega) le_rfl
        have hltT : Mfun (i+1) < T := hmin (i+1) (by omega)
        rw [min_eq_left (le_of_lt hltT), min_eq_left hle]
      have hlast' : T ≤ Mfun (K+1) := hlast
      rw [Finset.sum_range_succ, min_eq_right hlast', hsum_eq, hih]
      omega
private lemma sum_blocks_card_filter (P : ℕ → Prop) [DecidablePred P] (Mfun : ℕ → ℕ) (T Y0 K : ℕ) (hM0 : Mfun 0 = Y0) (hmono : ∀ i < K, Mfun i < Mfun (i+1)) (hY0T : Y0 ≤ T) (hmin : ∀ i < K, Mfun i < T) (hlast : T ≤ Mfun K) : ∑ i ∈ Finset.range K, (((Finset.Ioc (Mfun i) (min (Mfun (i+1)) T)).filter P).card)
      = (((Finset.Ioc Y0 T).filter P).card) := by
  induction K generalizing Mfun T with
  | zero =>
      have hTY : T = Y0 := le_antisymm (by simpa [hM0] using hlast) hY0T
      subst hTY
      simp
  | succ K ih =>
      have hmono' : ∀ i < K, Mfun i < Mfun (i+1) := fun i hi => hmono i (by omega)
      have hmin' : ∀ i < K, Mfun i < T := fun i hi => hmin i (by omega)
      have hlastK : Mfun K < T := hmin K (Nat.lt_succ_self K)
      have hchain : ∀ i ≤ K, Mfun 0 ≤ Mfun i := by
        intro i hi; induction i with
        | zero => exact le_rfl
        | succ j hj => exact le_trans (hj (by omega)) (le_of_lt (hmono j (by omega)))
      have hY0MK : Y0 ≤ Mfun K := (by rw [← hM0]; exact hchain K le_rfl)
      have hmon2 : ∀ i j, i ≤ j → j ≤ K → Mfun i ≤ Mfun j := by
        intro i j hij; induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j' hij' ihj =>
            intro hjK
            exact le_trans (ihj (by omega)) (le_of_lt (hmono j' (by omega)))
      have hstrict : ∀ i j, i < j → j ≤ K → Mfun i < Mfun j := by
        intro i j hij hjK; induction j generalizing i with
        | zero => omega
        | succ j' ihs =>
            have hle' : i ≤ j' := Nat.lt_succ_iff.mp hij
            rcases Nat.lt_or_eq_of_le hle' with hlt | heq
            · exact lt_trans (ihs i hlt (by omega)) (hmono j' (by omega))
            · rw [heq]; exact hmono j' (by omega)
      have hminK : ∀ i < K, Mfun i < Mfun K := fun i hi => hstrict i K hi le_rfl
      have hih := ih (Mfun := Mfun) (T := Mfun K) hM0 hmono' hY0MK hminK le_rfl
      have hsum_eq : ∑ i ∈ Finset.range K, (((Finset.Ioc (Mfun i) (min (Mfun (i+1)) T)).filter P).card)
          = ∑ i ∈ Finset.range K, (((Finset.Ioc (Mfun i) (min (Mfun (i+1)) (Mfun K))).filter P).card) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiK : i < K := Finset.mem_range.mp hi
        have hle : Mfun (i+1) ≤ Mfun K := hmon2 (i+1) K (by omega) le_rfl
        have hltT : Mfun (i+1) < T := hmin (i+1) (by omega)
        rw [min_eq_left (le_of_lt hltT), min_eq_left hle]
      have hlast' : T ≤ Mfun (K+1) := hlast
      have hdisj0 : Disjoint (Finset.Ioc Y0 (Mfun K)) (Finset.Ioc (Mfun K) T) := Finset.Ioc_disjoint_Ioc_of_le le_rfl
      have hunion : (Finset.Ioc Y0 T).filter P
          = ((Finset.Ioc Y0 (Mfun K)).filter P) ∪ ((Finset.Ioc (Mfun K) T).filter P) := by
        rw [← Finset.Ioc_union_Ioc_eq_Ioc hY0MK (le_of_lt hlastK), Finset.filter_union]
      have hdisj : Disjoint ((Finset.Ioc Y0 (Mfun K)).filter P) ((Finset.Ioc (Mfun K) T).filter P) := Finset.disjoint_filter_filter hdisj0
      rw [Finset.sum_range_succ, min_eq_right hlast', hsum_eq, hih]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
private lemma log_le_sqrt_asm {u : ℝ} (hu : 0 ≤ u) : Real.log u ≤ 2 * Real.sqrt u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
    have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := (by rw [← hsq, Real.log_pow]; norm_num)
    have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
    linarith
private lemma power_saving_asm {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (A : ℝ) (hA : 0 < A) (C1 : ℝ) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → C1 * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  set s : ℝ := 11 / 20 + ε with hs; set c : ℝ := upperC1 ε with hc; have hc0 : 0 < c := (by rw [hc]; unfold upperC1; norm_num; linarith); have hs0 : 0 < s := (by rw [hs]; linarith); have hlo := (isLittleO_log_rpow_rpow_atTop A (mul_pos hs0 hc0)).bound (c := 1) one_pos; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlo; refine ⟨max (max N 2) |C1|, fun x hx => ?_⟩; have hx2 : (2:ℝ) ≤ x := le_trans (le_trans (le_max_right N 2) (le_max_left _ _)) hx; have hxN : N ≤ x := le_trans (le_trans (le_max_left N 2) (le_max_left _ _)) hx; have hC1 : |C1| ≤ max (max N 2) |C1| := le_max_right _ _; have hx0 : 0 < x := (by linarith); have hl0 : 0 < Real.log x := Real.log_pos (by linarith); have hb := hN x hxN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hb
  have hlA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hl0 A; have key : x ^ (-(s * c)) ≤ Real.log x ^ (-A) := (by rw [Real.rpow_neg hx0.le, Real.rpow_neg hl0.le]; exact inv_anti₀ hlA hb); have hpow : (x ^ s) ^ (1 - c) = x ^ s * x ^ (-(s * c)) := (by rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; ring_nf); have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le _; rw [hpow]
  calc C1 * (x ^ s * x ^ (-(s * c))) ≤ |C1| * (x ^ s * x ^ (-(s * c))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C1| * (x ^ s * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hxs) (abs_nonneg _)
    _ ≤ max (max N 2) |C1| * (x ^ s * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right hC1 (by positivity)
    _ = _ := (by ring)
private lemma sum_filter_eq_Ioc_asm (ε x t : ℝ) (hx0 : 0 ≤ x) (hYt : x ^ (11 / 20 + ε) ≤ t) (ht2Y : t ≤ 2 * x ^ (11 / 20 + ε)) : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)
      = Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊t⌋₊ := by
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _; have ht0 : 0 ≤ t := le_trans hY0 hYt; ext m; simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc]; rw [Nat.le_floor_iff ht0]; constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩; refine ⟨⟨h1, ?_⟩, h2⟩; exact Nat.le_floor (le_trans h2 ht2Y)
set_option maxHeartbeats 16000000 in
private theorem main_asm (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) → ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) : ℝ) : ℂ) - ((upperDeletedIntegral ω ε : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA; set s : ℝ := 11 / 20 + ε with hs; have hs_pos : 0 < s := (by rw [hs]; linarith); have hs_half : (1 / 2 : ℝ) < s := (by rw [hs]; linarith); have hs_le_one : s ≤ 1 := (by rw [hs]; linarith); set A' : ℝ := 2 * A + 10 with hA'def; have hA' : 0 < A' := (by rw [hA'def]; linarith); obtain ⟨C_prof_raw, hC_prof_raw⟩ := upslack_deleted_profile_prefix hω hz hε hε8 A' hA'; obtain ⟨K_lip, hK_lip0, hK_lip⟩ := upslack_deleted_profile_lipschitz hω hz hε hε8; obtain ⟨B_w, hB_w0, hB_w⟩ := priv_weight_bounded hε hε8; obtain ⟨C_cnt_raw, hC_cnt_raw⟩ := priv_repeated_prime_count hε hε8; set C_prof : ℝ := max C_prof_raw 0 with hC_profdef; set C_cnt : ℝ := max C_cnt_raw 0 with hC_ntdef; have hC_prof_nonneg : 0 ≤ C_prof := le_max_right _ _; have hC_cnt_nonneg : 0 ≤ C_cnt := le_max_right _ _; have hC_prof0_ge : C_prof_raw ≤ C_prof := le_max_left _ _; have hC_cnt0_ge : C_cnt_raw ≤ C_cnt := le_max_left _ _; set d : ℝ := upperDeletedIntegral ω ε with hddef; let C1_coef : ℝ := 20000000000000 + B_w * C_cnt + 100000000; let C2_coef : ℝ := 20000 + K_lip + 16000000 * C_prof * ((2 : ℝ) ^ A') + 100; have hC1_nonneg : 0 ≤ C1_coef := (by dsimp only [C1_coef]; nlinarith only [hB_w0, hC_cnt_nonneg]); have hC2_nonneg : 0 ≤ C2_coef := (by dsimp only [C2_coef]; have h2A : (0:ℝ) ≤ (2 : ℝ) ^ A' := Real.rpow_nonneg (by norm_num) _; nlinarith only [hK_lip0, hC_prof_nonneg, h2A]); obtain ⟨C_ps_raw, hC_ps_raw⟩ := power_saving_asm hε hε8 (2 * A + 3) (by linarith) C1_coef; set C_ps : ℝ := max C_ps_raw 0 with hC_psdef; have hC_ps_ge : C_ps_raw ≤ C_ps := le_max_left _ _; have hC_ps_nonneg : 0 ≤ C_ps := le_max_right _ _
  let C_final : ℝ := max (Real.exp (20000 * (A + 2) ^ 2)) (max (4 * C_prof + 4) (max (C_ps + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2)))
  refine ⟨C_final, fun x hx t htx htt => ?_⟩; have hx_exp : Real.exp (20000 * (A + 2) ^ 2) ≤ x := le_trans (le_max_left _ _) hx; have hx_4C : 4 * C_prof + 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx_ps : C_ps + 2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx_fin : C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hCfinal_ge : C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 1 ≤ C_final := by
    have h4 : C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2 ≤ C_final := by
      have h1 := le_max_right (Real.exp (20000 * (A + 2) ^ 2)) (max (4 * C_prof + 4) (max (C_ps + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2)))
      have h2 := le_max_right (4 * C_prof + 4) (max (C_ps + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2))
      have h3 := le_max_right (C_ps + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2)
      have h5 := le_max_right (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2) (C_ps * C1_coef + C2_coef * ((2 : ℝ) ^ A) + 2)
      dsimp only [C_final]; linarith
    linarith
  have hx4 : (4 : ℝ) ≤ x := (by have h1000 : (20000 * (A + 2) ^ 2) ≥ 0 := (by positivity); have h1 : (1 : ℝ) ≤ Real.exp (20000 * (A + 2) ^ 2) := Real.one_le_exp h1000; linarith); have hx1 : (1 : ℝ) ≤ x := (by linarith); have hxpos : (0 : ℝ) < x := (by linarith)
  have hxlog_big : 20000 * (A + 2) ^ 2 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx_exp
  have hxlog : 1000 ≤ Real.log x := (by have hA2 : (1:ℝ) ≤ (A + 2) ^ 2 := (by nlinarith only [hA]); nlinarith only [hA2, hxlog_big]); set Y : ℝ := x ^ s with hYdef; have hYpos : 0 < Y := (by rw [hYdef]; positivity); have hY1 : (1 : ℝ) ≤ Y := (by rw [hYdef]; exact Real.one_le_rpow hx1 hs_pos.le)
  have hY2 : (2 : ℝ) ≤ Y := by
    rw [hYdef]; have h1 : (1/2 : ℝ) ≤ s := (by linarith); have h2 : x ^ (1/2 : ℝ) ≤ x ^ s := Real.rpow_le_rpow_of_exponent_le hx1 h1
    have h3 : (2 : ℝ) ≤ x ^ (1/2 : ℝ) := by
      rw [show (x : ℝ) ^ (1/2 : ℝ) = Real.sqrt x by rw [Real.sqrt_eq_rpow]]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc (2 : ℝ) = Real.sqrt 4 := h4.symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
    linarith
  set L : ℝ := Real.log Y with hLdef; have hL_eq : L = s * Real.log x := (by rw [hLdef, hYdef, Real.log_rpow hxpos]); have hLpos : 0 < L := (by rw [hLdef]; exact Real.log_pos (by linarith)); have hL_ge : 500 ≤ L := (by rw [hL_eq]; have : (1/2 : ℝ) * 1000 ≤ s * Real.log x := (by apply mul_le_mul hs_half.le hxlog (by norm_num) (by linarith)); linarith); have hL1 : (1 : ℝ) ≤ L := (by linarith); have hLlogx : L ≤ Real.log x := (by rw [hL_eq]; nlinarith only [hs_le_one, hxlog]); have hlog2_le : Real.log 2 ≤ L := (by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith); set ρ : ℝ := L ^ (-(A + 2)) / 100000 with hρdef; have hLpow_pos : 0 < L ^ (-(A + 2)) := Real.rpow_pos_of_pos hLpos _; have hρ_pos : 0 < ρ := (by rw [hρdef]; positivity)
  have hLpow_le1 : L ^ (-(A + 2)) ≤ 1 := by
    calc L ^ (-(A + 2)) ≤ L ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = 1 := Real.rpow_zero L
  have hρ_le : ρ ≤ 1 / 100000 := (by rw [hρdef]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hLpow_le1]); have hρ_le_one : ρ ≤ 1 := (by linarith)
  have hY0rho : 2 ≤ Y * ρ := by
    have hLbig : 10000 * (A + 2) ^ 2 ≤ L := (by rw [hL_eq]; have h := mul_le_mul hs_half.le hxlog_big (by positivity) (by linarith); linarith); have hA2pos : (0:ℝ) < A + 2 := (by linarith); have hsqrt_ge : 100 * (A + 2) ≤ Real.sqrt L := (by have h1 : (100 * (A + 2)) ^ 2 ≤ L := (by have : (100 * (A + 2)) ^ 2 = 10000 * (A + 2) ^ 2 := (by ring); linarith); have h2 : (100 * (A + 2)) ≤ Real.sqrt ((100 * (A + 2)) ^ 2) := (by rw [Real.sqrt_sq (by positivity)]); exact le_trans h2 (Real.sqrt_le_sqrt h1)); have hlogL : Real.log L ≤ 2 * Real.sqrt L := log_le_sqrt_asm hLpos.le; have hsqrt_nonneg : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L; have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
    have hgap : 20 ≤ L - (A + 2) * Real.log L := by
      have h1 : (A + 2) * Real.log L ≤ (A + 2) * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlogL hA2pos.le
      have hbound : (A + 2) * (2 * Real.sqrt L) ≤ L / 50 := by
        have h2A' : 2 * (A + 2) ≤ Real.sqrt L / 50 := (by linarith [hsqrt_ge])
        calc (A + 2) * (2 * Real.sqrt L) = (2 * (A + 2)) * Real.sqrt L := (by ring)
          _ ≤ (Real.sqrt L / 50) * Real.sqrt L := mul_le_mul_of_nonneg_right h2A' hsqrt_nonneg
          _ = L / 50 := (by rw [div_mul_eq_mul_div, ← sq, hsqL])
      have hLge : 20 ≤ L - L / 50 := (by nlinarith [hLbig, hA2pos]); linarith
    have hYeq : Y = Real.exp L := (by rw [hLdef, Real.exp_log hYpos]); have hrho_eq : ρ = Real.exp (-((A + 2) * Real.log L)) / 100000 := (by rw [hρdef]; congr 1; rw [Real.rpow_def_of_pos hLpos]; congr 1; ring); have hexp20 : 100000 * 2 ≤ Real.exp 20 := (by have h3 : (2:ℝ) ≤ Real.exp 1 := (by have := Real.add_one_le_exp (1:ℝ); norm_num at this; linarith); have h4 : (2:ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h3 20; have h5 : (Real.exp 1) ^ 20 = Real.exp 20 := (by rw [← Real.exp_nat_mul]; norm_num); have h6 : (2:ℝ)^20 = 1048576 := (by norm_num); linarith); have hYe : Y * ρ = Real.exp (L - (A + 2) * Real.log L) / 100000 := (by rw [hYeq, hrho_eq, Real.exp_sub]; field_simp; rw [← Real.exp_add]; norm_num); rw [hYe, le_div_iff₀ (by norm_num)]; have : Real.exp 20 ≤ Real.exp (L - (A + 2) * Real.log L) := Real.exp_le_exp.mpr hgap; linarith
  set Q : ℝ := 1 + ρ with hQdef; have hQ1 : 1 < Q := (by rw [hQdef]; linarith); have hQpos : 0 < Q := (by linarith); have hQ_le_two : Q ≤ 2 := (by rw [hQdef]; linarith); have hlogQ_ge : ρ / 2 ≤ Real.log Q := (by rw [hQdef]; have h := Real.le_log_one_add_of_nonneg hρ_pos.le; have h2 : 2 * ρ / (ρ + 2) ≥ ρ / 2 := (by rw [ge_iff_le, le_div_iff₀ (by linarith)]; nlinarith only [hρ_pos, hρ_le_one]); linarith); have hlogQ_pos : 0 < Real.log Q := (by linarith); set Y0 : ℕ := ⌊Y⌋₊ with hY0def; set T : ℕ := ⌊t⌋₊ with hTdef; have hY0_le_T : Y0 ≤ T := (by rw [hY0def, hTdef]; exact Nat.le_floor (le_trans (Nat.floor_le hYpos.le) htx)); have hY0_2 : 2 ≤ Y0 := (by rw [hY0def]; exact Nat.le_floor (by exact_mod_cast hY2)); have hY0_pos : 0 < Y0 := (by omega); have hY0_ge : Y / 2 ≤ (Y0 : ℝ) := (by have h1 : (Y0 : ℝ) ≤ Y := Nat.floor_le hYpos.le; have h2 : Y - 1 < (Y0 : ℝ) := (by rw [hY0def]; linarith [Nat.lt_floor_add_one Y]); linarith); have htt' : t ≤ 2 * Y := (by simpa [hs, hYdef] using htt); have ht0 : 0 ≤ t := le_trans hYpos.le htx; have hT_le_2Y : (T : ℝ) ≤ 2 * Y := (by rw [hTdef]; exact le_trans (Nat.floor_le ht0) htt'); have hTle2Ynat : T ≤ ⌊2 * Y⌋₊ := (by rw [hTdef]; exact Nat.le_floor (by exact_mod_cast hT_le_2Y)); set Mfun : ℕ → ℕ := fun i => ⌊(Y0 : ℝ) * Q ^ i⌋₊ with hMfundef; set K : ℕ := ⌈Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q⌉₊ with hKdef; have hM0 : Mfun 0 = Y0 := (by rw [hMfundef]; simp); have hMge_Y0 : ∀ i, Y0 ≤ Mfun i := (by intro i; rw [hMfundef]; apply Nat.le_floor; have hq : (1:ℝ) ≤ Q ^ i := one_le_pow₀ (le_of_lt hQ1); have hY0R : (0:ℝ) ≤ (Y0:ℝ) := (by positivity); nlinarith only [hq, hY0R]); have hTY0_pos : 0 < (T : ℝ) / (Y0 : ℝ) := (by have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hTR : (1:ℝ) ≤ (T:ℝ) := (by exact_mod_cast (show 1 ≤ T by omega)); exact div_pos (by linarith) hY0R); have hTY_le4 : (T : ℝ) / (Y0 : ℝ) ≤ 4 := (by have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); rw [div_le_iff₀ hY0R]; nlinarith only [hT_le_2Y, hY0_ge]); have hK_ge : Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q ≤ (K : ℝ) := (by rw [hKdef]; exact Nat.le_ceil _)
  have hK_le : (K : ℝ) ≤ 10 / ρ := by
    have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hTY_ge1 : 1 ≤ (T : ℝ) / (Y0 : ℝ) := (by rw [le_div_iff₀ hY0R, one_mul]; exact_mod_cast hY0_le_T)
    have hz0 : 0 ≤ Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q := div_nonneg (Real.log_nonneg hTY_ge1) hlogQ_pos.le
    have h1 : Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q ≤ 6 / ρ := by
      rw [div_le_div_iff₀ hlogQ_pos (by positivity)]
      have hlog_le : Real.log ((T : ℝ) / (Y0 : ℝ)) ≤ 3 := by
        calc Real.log ((T : ℝ) / (Y0 : ℝ)) ≤ (T : ℝ) / (Y0 : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos hTY0_pos
          _ ≤ 3 := (by linarith)
      nlinarith only [hρ_pos, hlog_le, hlogQ_ge]
    have h2 : (K : ℝ) < Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q + 1 := Nat.ceil_lt_add_one hz0
    have h3 : (1:ℝ) ≤ 4 / ρ := (by rw [le_div_iff₀ hρ_pos]; linarith); have hsum : (6:ℝ) / ρ + 1 ≤ 10 / ρ := (by have heq : (10:ℝ) / ρ = 6 / ρ + 4 / ρ := (by field_simp; ring); linarith); linarith
  have hMK : T ≤ Mfun K := (by have hz_mul : Real.log ((T : ℝ) / (Y0 : ℝ)) ≤ (K : ℝ) * Real.log Q := (by have := (div_le_iff₀ hlogQ_pos).mp hK_ge; linarith); have hexp_le : (T : ℝ) / (Y0 : ℝ) ≤ Q ^ K := (by have h1 : (T : ℝ) / (Y0 : ℝ) ≤ Real.exp ((K : ℝ) * Real.log Q) := (by rw [← Real.log_le_iff_le_exp hTY0_pos]; exact hz_mul); have h2 : Real.exp ((K : ℝ) * Real.log Q) = Q ^ K := (by rw [Real.exp_nat_mul (Real.log Q) K, Real.exp_log hQpos]); linarith [h1, h2]); rw [hMfundef]; apply Nat.le_floor; have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have := (div_le_iff₀ hY0R).mp hexp_le; simpa [mul_comm] using this)
  have hmin : ∀ i < K, Mfun i < T := by
    intro i hi; have hiz : (i : ℝ) < Real.log ((T : ℝ) / (Y0 : ℝ)) / Real.log Q := (by by_contra hge; rw [not_lt] at hge; have := (Nat.ceil_le).mpr hge; rw [← hKdef] at this; omega); have hmul : (i : ℝ) * Real.log Q < Real.log ((T : ℝ) / (Y0 : ℝ)) := (by rw [lt_div_iff₀ hlogQ_pos] at hiz; linarith); have hexp_lt : Q ^ i < (T : ℝ) / (Y0 : ℝ) := (by have h1 : Real.exp ((i : ℝ) * Real.log Q) < (T : ℝ) / (Y0 : ℝ) := (by rw [← Real.lt_log_iff_exp_lt hTY0_pos]; exact hmul); have h2 : Real.exp ((i : ℝ) * Real.log Q) = Q ^ i := (by rw [Real.exp_nat_mul (Real.log Q) i, Real.exp_log hQpos]); linarith [h1, h2]); have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hprod : (Y0:ℝ) * Q ^ i < (T:ℝ) := (by have h := mul_lt_mul_of_pos_left hexp_lt hY0R; have hsimp : (Y0:ℝ) * ((T:ℝ)/(Y0:ℝ)) = (T:ℝ) := (by field_simp); linarith [h, hsimp])
    have hfloor_le : ((⌊(Y0:ℝ) * Q ^ i⌋₊ : ℕ) : ℝ) ≤ (Y0:ℝ) * Q ^ i := Nat.floor_le (by positivity)
    have hfloor_lt : ⌊(Y0:ℝ) * Q ^ i⌋₊ < T := (by have hltR : ((⌊(Y0:ℝ) * Q ^ i⌋₊ : ℕ) : ℝ) < (T:ℝ) := lt_of_le_of_lt hfloor_le hprod; exact_mod_cast hltR); simpa [hMfundef] using hfloor_lt
  have hmono : ∀ i < K, Mfun i < Mfun (i+1) := (by intro i hi; rw [hMfundef]; have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); have hz1 : 1 ≤ (Y0:ℝ) * Q ^ i := (by have hq : (1:ℝ) ≤ Q ^ i := one_le_pow₀ (le_of_lt hQ1); have hY0r : 1 ≤ (Y0:ℝ) := (by exact_mod_cast hY0_pos); nlinarith only [hq, hY0r]); have hstep : (Y0:ℝ) * Q ^ i + 1 ≤ (Y0:ℝ) * Q ^ (i+1) := (by rw [pow_succ]; have hq : (1:ℝ) ≤ Q ^ i := one_le_pow₀ (le_of_lt hQ1); have hρY0 : 1 ≤ ρ * (Y0:ℝ) := (by nlinarith only [hY0rho, hY0_ge, hρ_pos, hYpos]); have hQeq : Q = 1 + ρ := hQdef; nlinarith only [hY0R, hρY0, hq, hQeq, hρ_pos]); have h1 : ((⌊(Y0:ℝ) * Q ^ i⌋₊ + 1 : ℕ) : ℝ) ≤ (Y0:ℝ) * Q ^ (i+1) := (by have hfl := Nat.floor_le (by positivity : (0:ℝ) ≤ (Y0:ℝ) * Q ^ i); push_cast; linarith [hfl, hstep]); exact Nat.lt_of_succ_le (Nat.le_floor h1))
  have hratio : ∀ i < K, ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := by
    intro i hi
    have h1 : (Mfun (i+1) : ℝ) ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := by
      have hfl : (Mfun (i+1) : ℝ) ≤ (Y0:ℝ) * Q ^ (i+1) := (by rw [hMfundef]; exact Nat.floor_le (by positivity)); have hlt : (Y0:ℝ) * Q ^ i < (Mfun i : ℝ) + 1 := (by rw [hMfundef]; exact Nat.lt_floor_add_one _); have hMi_ge : 1 / ρ ≤ (Mfun i : ℝ) := (by have hY0R : (1/ρ : ℝ) ≤ (Y0:ℝ) := (by rw [div_le_iff₀ hρ_pos]; nlinarith only [hY0rho, hY0_ge, hρ_pos, hYpos]); have hmi : (Y0:ℝ) ≤ (Mfun i : ℝ) := (by exact_mod_cast hMge_Y0 i); linarith); have hz_le : (Y0:ℝ) * Q ^ i ≤ (Mfun i : ℝ) * (1 + ρ) := (by have hρMi : 1 ≤ (Mfun i : ℝ) * ρ := (div_le_iff₀ hρ_pos).mp hMi_ge; nlinarith only [hlt, hρMi]); have hstep : (Y0:ℝ) * Q ^ (i+1) = Q * ((Y0:ℝ) * Q ^ i) := (by rw [pow_succ]; ring)
      calc (Mfun (i+1) : ℝ) ≤ (Y0:ℝ) * Q ^ (i+1) := hfl
        _ = Q * ((Y0:ℝ) * Q ^ i) := hstep
        _ ≤ (1 + ρ) * ((Mfun i : ℝ) * (1 + ρ)) := (by apply mul_le_mul (le_of_eq hQdef) hz_le (by positivity) hQpos.le)
        _ = (1 + ρ)^2 * (Mfun i : ℝ) := (by ring)
        _ ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := (by apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _); nlinarith only [hρ_pos, hρ_le_one])
    have h2 : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (Mfun (i+1) : ℝ) := (by exact_mod_cast Nat.min_le_left (Mfun (i+1)) T); linarith
  let E1 : ℕ → ℕ → ℝ := fun M Nb => ((Nb - M : ℕ) : ℝ) * (13000000 * (1 / (M : ℝ) ^ upperC1 ε) + 1000000000 * ρ) * L ^ 2
  let E2 : ℕ → ℝ := fun M => 1800000 * (M : ℝ) ^ (3 * upperC4 ε)
  let E3 : ℕ → ℕ → ℝ := fun M Nb => B_w * ((((Finset.Ioc M Nb).filter (fun m : ℕ => ¬ ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)).card : ℕ) : ℝ)
  let E4 : ℕ → ℝ := fun M => 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2; let E5 : ℕ → ℝ := fun M => 2 * C_prof * ((2 : ℝ) ^ A') * (M : ℝ) * L ^ (-A'); let E6 : ℕ → ℕ → ℝ := fun M Nb => 2187 * ρ * ((Nb - M : ℕ) : ℝ) / L; have hY4 : 4 ≤ Y0 := (by rw [hY0def]; apply Nat.le_floor; have hY8 : (4 : ℝ) ≤ Y := (by have h1 : (4 : ℝ) ≤ Real.exp 500 := (by have := Real.add_one_le_exp (500 : ℝ); norm_num at this ⊢; linarith); have h2 : Real.exp 500 ≤ Real.exp L := Real.exp_le_exp.mpr hL_ge; have h3 : Real.exp L = Y := (by rw [hLdef, Real.exp_log hYpos]); linarith); exact_mod_cast hY8)
  have hblock : ∀ (M Nb : ℕ), 4 ≤ M → Y0 ≤ M → M ≤ Nb → (Nb : ℝ) ≤ (1 + 3 * ρ) * (M : ℝ) → Y / 2 ≤ (M : ℝ) → (Nb : ℝ) ≤ 2 * Y → (Nb : ℝ) ≤ (T : ℝ) → |∑ m ∈ Finset.Ioc M Nb, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)|
        ≤ E1 M Nb + E2 M + E3 M Nb + E4 M + E5 M + E6 M Nb := by
    intro M Nb hM4 hMY0 hMNb hNbM hMY hNb2Y hNbT
    have hM2 : 2 ≤ M := (by omega)
    have hM4R : (4 : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hM4)
    have hMNbR : (M : ℝ) ≤ (Nb : ℝ) := (by exact_mod_cast hMNb)
    have hMpos : (0 : ℝ) < (M : ℝ) := (by linarith)
    have hNbpos : (0 : ℝ) < (Nb : ℝ) := (by linarith)
    have hlogMpos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
    have hlogM_ge : L / 2 ≤ Real.log (M : ℝ) := (by have h1 : Real.log (Y / 2) ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) hMY; have h2 : Real.log (Y / 2) = L - Real.log 2 := (by rw [Real.log_div hYpos.ne' (by norm_num), hLdef]); have hlog2_le1 : Real.log 2 ≤ 1 := (by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith); have hlog2half : Real.log 2 ≤ L / 2 := (by linarith [hlog2_le1, hL_ge]); linarith)
    have hlogMleL : Real.log (M : ℝ) ≤ 2 * L := (by have h1 : (M : ℝ) ≤ 2 * Y := (by have hmT : (M : ℝ) ≤ (T : ℝ) := (by exact_mod_cast (le_trans hMNb (by exact_mod_cast hNbT))); linarith [hT_le_2Y]); have h2 : Real.log (M : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log hMpos h1; rw [Real.log_mul (by norm_num) hYpos.ne'] at h2; linarith)
    let g : ℕ → ℝ := fun m => Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L
    let Um : ℕ → ℝ := fun m => upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m
    let Vm : ℕ → ℝ := fun m => upperK ε (M : ℝ) m - upperKept ε (M : ℝ) m
    let η : ℝ := Real.log (Nb : ℝ) / Real.log (M : ℝ) - 1
    have hη0 : 0 ≤ η := (by dsimp only [η]; rw [sub_nonneg, le_div_iff₀ hlogMpos]; have h := Real.log_le_log hMpos (by exact_mod_cast hMNb : (M:ℝ) ≤ (Nb:ℝ)); have h0 := Real.log_pos (by linarith [hM4R]); linarith)
    have hηupper : ∀ m ∈ Finset.Ioc M Nb, Real.log (m : ℝ) / Real.log (M : ℝ) ≤ 1 + η := by
      intro m hm; have hmle : (m : ℝ) ≤ (Nb : ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2); have hmpos : (0 : ℝ) < (m : ℝ) := (by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)); have h1 : Real.log (m : ℝ) ≤ Real.log (Nb : ℝ) := Real.log_le_log hmpos hmle; dsimp only [η]
      rw [show (1 : ℝ) + (Real.log (Nb : ℝ) / Real.log (M : ℝ) - 1) = Real.log (Nb : ℝ) / Real.log (M : ℝ) by ring]
      exact div_le_div_of_nonneg_right h1 hlogMpos.le
    have hμ_le : 100 * η * Real.log (M : ℝ) ≤ 300 * ρ := by
      have h1 : η * Real.log (M : ℝ) = Real.log ((Nb : ℝ) / (M : ℝ)) := (by rw [Real.log_div hNbpos.ne' hMpos.ne']; dsimp only [η]; field_simp [hlogMpos.ne'])
      have h2 : Real.log ((Nb : ℝ) / (M : ℝ)) ≤ 3 * ρ := by
        have hpos : 0 < (Nb : ℝ) / (M : ℝ) := (by positivity)
        calc Real.log ((Nb : ℝ) / (M : ℝ)) ≤ (Nb : ℝ) / (M : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos hpos
          _ ≤ 3 * ρ := (by rw [div_sub_one hMpos.ne']; rw [div_le_iff₀ hMpos]; nlinarith only [hNbM])
      calc 100 * η * Real.log (M : ℝ) = 100 * (η * Real.log (M : ℝ)) := (by ring)
        _ = 100 * Real.log ((Nb : ℝ) / (M : ℝ)) := (by rw [h1])
        _ ≤ 100 * (3 * ρ) := (by linarith)
        _ = 300 * ρ := (by ring)
    have hη2 : 100 * η * Real.log (M : ℝ) ≤ 1 := (by have : 300 * ρ ≤ 1 := (by linarith [hρ_le]); linarith)
    have hη3 : 20 * (100 * η * Real.log (M : ℝ)) < Real.log (M : ℝ) := (by have h1 : 20 * (100 * η * Real.log (M : ℝ)) ≤ 6000 * ρ := (by linarith [hμ_le]); have h2 : 6000 * ρ ≤ 1 := (by linarith [hρ_le]); linarith [hlogM_ge, hL_ge])
    have hwd := weight_diff_window_bound hε hε8 hM2 hMNb hη0 hηupper hη2 hη3
    dsimp only at hwd
    set X : ℕ := ⌊(Nb : ℝ) ^ upperC4 ε⌋₊ with hXdef
    set Pm : ℕ := ⌊(M : ℝ) ^ upperC1 ε⌋₊ with hPmdef
    have hc1pos : 0 < upperC1 ε := upperC1_pos hε hε8
    have hc1le1 : upperC1 ε ≤ 1 := upperC1_le_one_asm hε
    have hc4pos : 0 < upperC4 ε := upperC4_pos_asm hε hε8
    have hc4le1 : upperC4 ε ≤ 1 := upperC4_le_one_asm hε
    have hPm1 : 1 ≤ Pm := (by rw [hPmdef]; have hM1R : (1:ℝ) ≤ (M:ℝ) := (by linarith [hM4R]); exact Nat.le_floor (by simpa using Real.one_le_rpow hM1R hc1pos.le))
    have hPm_pos : (0 : ℝ) < (Pm : ℝ) := (by exact_mod_cast hPm1)
    have hinvP : 1 / (Pm : ℝ) ≤ 4 / (M : ℝ) ^ upperC1 ε := (by have h2 := two_div_floor_add_one_le (N := M) (by omega) hc1pos hc1le1; rw [← hPmdef] at h2; have hPm1R : (1 : ℝ) ≤ (Pm : ℝ) := (by exact_mod_cast hPm1); have h1 : (1 : ℝ) / (Pm : ℝ) ≤ 2 / ((Pm : ℝ) + 1) := (by rw [div_le_div_iff₀ hPm_pos (by positivity)]; nlinarith only [hPm_pos, hPm1R]); linarith)
    have hX_nonneg : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    have hX_le : (X : ℝ) ≤ 2 * (M : ℝ) ^ upperC4 ε := by
      have h1 : (X : ℝ) ≤ (Nb : ℝ) ^ upperC4 ε := (by rw [hXdef]; exact Nat.floor_le (Real.rpow_pos_of_pos hNbpos _).le); have hfac : 1 + 3 * ρ ≤ 2 := (by linarith [hρ_le_one]); have hle2M : (Nb : ℝ) ≤ 2 * (M : ℝ) := (by nlinarith only [hNbM, hfac, hMpos])
      have h2 : (Nb : ℝ) ^ upperC4 ε ≤ (2 * (M : ℝ)) ^ upperC4 ε := Real.rpow_le_rpow hNbpos.le hle2M hc4pos.le
      have h3 : (2 * (M : ℝ)) ^ upperC4 ε = (2 : ℝ) ^ upperC4 ε * (M : ℝ) ^ upperC4 ε := Real.mul_rpow (by norm_num) hMpos.le
      have h4 : (2 : ℝ) ^ upperC4 ε ≤ 2 := by
        calc (2 : ℝ) ^ upperC4 ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hc4le1
          _ = 2 := Real.rpow_one 2
      have h5 : 0 ≤ (M : ℝ) ^ upperC4 ε := Real.rpow_nonneg hMpos.le _; nlinarith only [h1, h2, h3, h4, h5]
    have hX3 : (X : ℝ) ^ 3 ≤ 8 * (M : ℝ) ^ (3 * upperC4 ε) := by
      have h1 : (X : ℝ) ^ 3 ≤ (2 * (M : ℝ) ^ upperC4 ε) ^ 3 := pow_le_pow_left₀ hX_nonneg hX_le 3
      have h2 : (2 * (M : ℝ) ^ upperC4 ε) ^ 3 = 8 * ((M : ℝ) ^ upperC4 ε) ^ 3 := (by ring); have h3 : ((M : ℝ) ^ upperC4 ε) ^ 3 = (M : ℝ) ^ (3 * upperC4 ε) := (by rw [← Real.rpow_natCast ((M : ℝ) ^ upperC4 ε) 3, ← Real.rpow_mul hMpos.le]; congr 1; ring); linarith [h1, h2, h3]
    have hX2 : (X : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ (3 * upperC4 ε) := by
      have h1 : (X : ℝ) ^ 2 ≤ (2 * (M : ℝ) ^ upperC4 ε) ^ 2 := pow_le_pow_left₀ hX_nonneg hX_le 2
      have h2 : (2 * (M : ℝ) ^ upperC4 ε) ^ 2 = 4 * ((M : ℝ) ^ upperC4 ε) ^ 2 := (by ring); have hbase : (1:ℝ) ≤ (M : ℝ) ^ upperC4 ε := Real.one_le_rpow (by linarith) hc4pos.le; have h3 : ((M : ℝ) ^ upperC4 ε) ^ 2 ≤ ((M : ℝ) ^ upperC4 ε) ^ 3 := (by nlinarith only [pow_nonneg (by linarith : (0:ℝ) ≤ (M : ℝ) ^ upperC4 ε) 2, hbase]); have h4 : ((M : ℝ) ^ upperC4 ε) ^ 3 = (M : ℝ) ^ (3 * upperC4 ε) := (by rw [← Real.rpow_natCast ((M : ℝ) ^ upperC4 ε) 3, ← Real.rpow_mul hMpos.le]; congr 1; ring); nlinarith only [h1, h2, h3, h4, Real.rpow_nonneg hMpos.le (3 * upperC4 ε)]
    have hsq_le : (1 + Real.log (Nb : ℝ)) ^ 2 ≤ 9 * L ^ 2 := (by have h1 : Real.log (Nb : ℝ) ≤ 2 * L := (by have := Real.log_le_log hNbpos hNb2Y; rw [Real.log_mul (by norm_num) hYpos.ne'] at this; linarith); have h2 : 0 ≤ Real.log (Nb : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nb by omega)); nlinarith [h1, h2, hL_ge])
    have hwdbound : (∑ m ∈ Finset.Ioc M Nb, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
        ≤ ((Nb - M : ℕ) : ℝ) * (2160000 * (1 / (M : ℝ) ^ upperC1 ε) + 162000000 * ρ) * L ^ 2 + 300000 * (M : ℝ) ^ (3 * upperC4 ε) := by
      have hXterm : 100 * η * Real.log (M : ℝ) * (X : ℝ) ^ 3 + (X : ℝ) ^ 2
          ≤ 300 * ρ * (8 * (M : ℝ) ^ (3 * upperC4 ε)) + 4 * (M : ℝ) ^ (3 * upperC4 ε) := by
        have h1 : 100 * η * Real.log (M : ℝ) * (X : ℝ) ^ 3 ≤ (300 * ρ) * (8 * (M : ℝ) ^ (3 * upperC4 ε)) := mul_le_mul hμ_le hX3 (by positivity) (by positivity)
        linarith [h1, hX2]
      have hXterm2 : 300 * ρ * (8 * (M : ℝ) ^ (3 * upperC4 ε)) + 4 * (M : ℝ) ^ (3 * upperC4 ε)
          ≤ 5 * (M : ℝ) ^ (3 * upperC4 ε) := by
        have hMpow : 0 ≤ (M : ℝ) ^ (3 * upperC4 ε) := Real.rpow_nonneg hMpos.le _
        nlinarith only [hMpow, hρ_le]
      have hfirst : ((Nb - M : ℕ) : ℝ) * (60000 * (1 / (Pm : ℝ) + 100 * η * Real.log (M : ℝ)) * (1 + Real.log (Nb : ℝ)) ^ 2)
          ≤ ((Nb - M : ℕ) : ℝ) * (60000 * (4 / (M : ℝ) ^ upperC1 ε + 300 * ρ) * (9 * L ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have h1 : 1 / (Pm : ℝ) + 100 * η * Real.log (M : ℝ) ≤ 4 / (M : ℝ) ^ upperC1 ε + 300 * ρ := (by linarith [hinvP, hμ_le])
        have h2 : 60000 * (1 / (Pm : ℝ) + 100 * η * Real.log (M : ℝ)) ≤ 60000 * (4 / (M : ℝ) ^ upperC1 ε + 300 * ρ) := by
          nlinarith only [h1]
        have hBnonneg : 0 ≤ 60000 * (4 / (M : ℝ) ^ upperC1 ε + 300 * ρ) := (by positivity)
        exact mul_le_mul h2 hsq_le (by positivity) hBnonneg
      have hsecond : 60000 * (100 * η * Real.log (M : ℝ) * (X : ℝ) ^ 3 + (X : ℝ) ^ 2)
          ≤ 300000 * (M : ℝ) ^ (3 * upperC4 ε) := by
        have h := le_trans hXterm hXterm2
        nlinarith only [h]
      calc (∑ m ∈ Finset.Ioc M Nb,
            |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
          ≤ ((Nb - M : ℕ) : ℝ) * (60000 * (1 / (Pm : ℝ) + 100 * η * Real.log (M : ℝ)) * (1 + Real.log (Nb : ℝ)) ^ 2) + 60000 * (100 * η * Real.log (M : ℝ) * (X : ℝ) ^ 3 + (X : ℝ) ^ 2) := hwd
        _ ≤ ((Nb - M : ℕ) : ℝ) * (60000 * (4 / (M : ℝ) ^ upperC1 ε + 300 * ρ) * (9 * L ^ 2)) + 300000 * (M : ℝ) ^ (3 * upperC4 ε) := add_le_add hfirst hsecond
        _ = ((Nb - M : ℕ) : ℝ) * (2160000 * (1 / (M : ℝ) ^ upperC1 ε) + 162000000 * ρ) * L ^ 2 + 300000 * (M : ℝ) ^ (3 * upperC4 ε) := (by ring)
    have hW6 : 6 * (∑ m ∈ Finset.Ioc M Nb, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
        ≤ ((Nb - M : ℕ) : ℝ) * (13000000 * (1 / (M : ℝ) ^ upperC1 ε) + 1000000000 * ρ) * L ^ 2 + 1800000 * (M : ℝ) ^ (3 * upperC4 ε) := by
      have h : 6 * (∑ m ∈ Finset.Ioc M Nb, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
          ≤ 6 * (((Nb - M : ℕ) : ℝ) * (2160000 * (1 / (M : ℝ) ^ upperC1 ε) + 162000000 * ρ) * L ^ 2 + 300000 * (M : ℝ) ^ (3 * upperC4 ε)) := (by linarith [hwdbound])
      have h2 : 0 ≤ ((Nb - M : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ (M : ℝ) ^ (3 * upperC4 ε) := Real.rpow_nonneg hMpos.le _
      have h4 : 0 ≤ L ^ 2 := (by positivity)
      have h1 : 0 ≤ (1 / (M : ℝ) ^ upperC1 ε) := (by positivity)
      calc 6 * (∑ m ∈ Finset.Ioc M Nb,
            |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|)
          ≤ 6 * (((Nb - M : ℕ) : ℝ) * (2160000 * (1 / (M : ℝ) ^ upperC1 ε) + 162000000 * ρ) * L ^ 2 + 300000 * (M : ℝ) ^ (3 * upperC4 ε)) := h
        _ ≤ ((Nb - M : ℕ) : ℝ) * (13000000 * (1 / (M : ℝ) ^ upperC1 ε) + 1000000000 * ρ) * L ^ 2 + 1800000 * (M : ℝ) ^ (3 * upperC4 ε) := (by have hρ0 : 0 ≤ ρ := hρ_pos.le; have hA : 0 ≤ ((Nb - M : ℕ) : ℝ) * L ^ 2 := mul_nonneg h2 h4; have hB : 0 ≤ ((Nb - M : ℕ) : ℝ) * L ^ 2 * (1 / (M : ℝ) ^ upperC1 ε) := mul_nonneg hA h1; have hC : 0 ≤ ((Nb - M : ℕ) : ℝ) * L ^ 2 * ρ := mul_nonneg hA hρ0; nlinarith only [h2, h3, h4, hρ_pos, h1, hA, hB, hC])
    have hx'ge : C_prof ≤ (M : ℝ) ^ (1 / s) := by
      have hpow : C_prof ^ s ≤ Y / 2 := by
        have hx4C : 4 * C_prof ≤ x := (by linarith); have h1 : (4 * C_prof) ^ s ≤ Y := (by rw [hYdef]; exact Real.rpow_le_rpow (by positivity) hx4C hs_pos.le)
        have h4s : (2 : ℝ) ≤ (4 : ℝ) ^ s := by
          have h4eq : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
            congr 1
          have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * s) := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ (2 * s) := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (by linarith)
          linarith [h4eq]
        have h2 : (4 * C_prof) ^ s = (4 : ℝ) ^ s * C_prof ^ s := Real.mul_rpow (by norm_num) hC_prof_nonneg
        have h3 : 2 * C_prof ^ s ≤ (4 : ℝ) ^ s * C_prof ^ s := mul_le_mul_of_nonneg_right h4s (Real.rpow_nonneg hC_prof_nonneg s)
        linarith
      have h1 : (C_prof ^ s) ^ (1 / s) ≤ (Y / 2) ^ (1 / s) := Real.rpow_le_rpow (Real.rpow_nonneg hC_prof_nonneg s) hpow (by positivity)
      have h2 : (C_prof ^ s) ^ (1 / s) = C_prof := (by rw [← Real.rpow_mul hC_prof_nonneg]; have : s * (1 / s) = 1 := (by field_simp [hs_pos.ne']); rw [this, Real.rpow_one])
      have h3 : (Y / 2) ^ (1 / s) ≤ (M : ℝ) ^ (1 / s) := Real.rpow_le_rpow (by positivity) hMY (by positivity)
      linarith [h1, h2, h3]
    have hMpow : ((M : ℝ) ^ (1 / s)) ^ s = (M : ℝ) := (by rw [← Real.rpow_mul hMpos.le]; have : (1 / s) * s = 1 := (by field_simp [hs_pos.ne']); rw [this, Real.rpow_one])
    have hNb2M : (Nb : ℝ) ≤ 2 * (M : ℝ) := (by nlinarith only [hNbM, hρ_le, hMpos])
    have hprof := hC_prof_raw ((M : ℝ) ^ (1 / s)) (le_trans hC_prof0_ge hx'ge) (Nb : ℝ) (by rw [← hs, hMpow]; exact hNb2M)
    rw [← hs, hMpow] at hprof
    have hxeq : ((M : ℝ) ^ (1 / s)) ^ (11 / 20 + ε) = (M : ℝ) := (by rw [← hs]; exact hMpow)
    have hfilter_prof : (rightInterval ε ((M : ℝ) ^ (1 / s))).filter (fun m : ℕ => (m : ℝ) ≤ (Nb : ℝ))
        = Finset.Ioc M Nb := by
      have h1 := sum_filter_eq_Ioc_asm ε ((M : ℝ) ^ (1 / s)) (Nb : ℝ) (by positivity) (by rw [hxeq]; exact_mod_cast hMNb) (by rw [hxeq]; exact hNb2M)
      refine h1.trans ?_
      simp only [hxeq, Nat.floor_natCast]
    rw [hfilter_prof] at hprof
    have hlogx' : L / 2 ≤ Real.log ((M : ℝ) ^ (1 / s)) := (by rw [Real.log_rpow hMpos]; have h1 : (1 : ℝ) ≤ 1 / s := (by rw [le_div_iff₀ hs_pos]; linarith); have h2 : 0 ≤ Real.log (M : ℝ) := hlogMpos.le; nlinarith only [hlogM_ge, h1, h2])
    have hLhalfpos : (0 : ℝ) < L / 2 := (by linarith)
    have hpow_neg : (Real.log ((M : ℝ) ^ (1 / s))) ^ (-A') ≤ ((2 : ℝ) ^ A') * L ^ (-A') := by
      have h1 : (Real.log ((M : ℝ) ^ (1 / s))) ^ (-A') ≤ (L / 2) ^ (-A') := Real.rpow_le_rpow_of_nonpos hLhalfpos hlogx' (by linarith)
      have h2 : (L / 2) ^ (-A') = ((2 : ℝ) ^ A') * L ^ (-A') := by
        rw [show L / 2 = L * (1 / 2) by ring, Real.mul_rpow hLpos.le (by norm_num : (0:ℝ) ≤ 1/2)]
        have hhalf : ((1 / 2 : ℝ) ^ (-A')) = (2 : ℝ) ^ A' := by
          have h2 : (0:ℝ) ≤ 2 := (by norm_num)
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow h2 (-A'), Real.rpow_neg h2 A', inv_inv]
        rw [hhalf]; ring
      linarith [h1, h2]
    have hprof_bound : |∑ m ∈ Finset.Ioc M Nb, ((upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m) - upperDeletedProfile ω ε (Real.log (m:ℝ) / Real.log (M:ℝ)) / Real.log (M:ℝ))|
        ≤ C_prof * (M : ℝ) * (((2 : ℝ) ^ A') * L ^ (-A')) := by
      refine le_trans hprof ?_
      have hpow_nonneg : 0 ≤ Real.log ((M : ℝ) ^ (1 / s)) ^ (-A') := Real.rpow_nonneg (by have := hlogx' ; linarith) _
      have hMnonneg : 0 ≤ (M : ℝ) := hMpos.le
      calc C_prof_raw * (M : ℝ) * Real.log ((M : ℝ) ^ (1 / s)) ^ (-A')
          ≤ C_prof * (M : ℝ) * Real.log ((M : ℝ) ^ (1 / s)) ^ (-A') := (by apply mul_le_mul_of_nonneg_right _ hpow_nonneg; exact mul_le_mul_of_nonneg_right hC_prof0_ge hMnonneg)
        _ ≤ C_prof * (M : ℝ) * (((2 : ℝ) ^ A') * L ^ (-A')) := (by exact mul_le_mul_of_nonneg_left hpow_neg (mul_nonneg hC_prof_nonneg hMnonneg))
    let Prf : ℕ → ℝ := fun m => upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (M : ℝ)) / Real.log (M : ℝ)
    let T1 : ℕ → ℝ := fun m => (Real.log (m:ℝ) / L) * ((Um m - Vm m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0))
    let T2 : ℕ → ℝ := fun m => (Real.log (M:ℝ) / L) * (Vm m - Prf m)
    let T3 : ℕ → ℝ := fun m => - (Real.log (m:ℝ) / L) * (Vm m * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1))
    let T4 : ℕ → ℝ := fun m => (1/L) * (upperDeletedProfile ω ε (Real.log (m:ℝ) / Real.log (M:ℝ)) - d)
    let T5 : ℕ → ℝ := fun m => ((Real.log (m:ℝ) - Real.log (M:ℝ)) / L) * Vm m
    have hg_eq : ∀ m ∈ Finset.Ioc M Nb, g m = T1 m + T2 m + T3 m + T4 m + T5 m := by
      intro m hm
      have hP : (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1)
          = 1 - (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0) := by
        by_cases h : (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
        · rw [if_pos h, if_pos h]; norm_num
        · rw [if_neg h, if_neg h]; norm_num
      simp only [g, T1, T2, T3, T4, T5, Um, Vm, Prf]; rw [hP]; have hlogMne : Real.log (M:ℝ) ≠ 0 := hlogMpos.ne'; have hLne : L ≠ 0 := hLpos.ne'; field_simp [hlogMne, hLne]; ring
    have hmlog_nonneg : ∀ m ∈ Finset.Ioc M Nb, 0 ≤ Real.log (m:ℝ) / L := (by intro m hm; have hm1 : (1:ℝ) ≤ (m:ℝ) := (by exact_mod_cast (show 1 ≤ m by have := (Finset.mem_Ioc.mp hm).1; omega)); exact div_nonneg (Real.log_nonneg hm1) hLpos.le)
    have hmlog_le2 : ∀ m ∈ Finset.Ioc M Nb, Real.log (m:ℝ) / L ≤ 2 := (by intro m hm; have hmpos : (0:ℝ) < (m:ℝ) := (by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)); have hmle : (m:ℝ) ≤ 2 * Y := (by have : (m:ℝ) ≤ (Nb:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2); linarith [hNb2Y]); have h1 : Real.log (m:ℝ) ≤ Real.log (2 * Y) := Real.log_le_log hmpos hmle; rw [Real.log_mul (by norm_num) hYpos.ne'] at h1; rw [div_le_iff₀ hLpos]; linarith [h1, hlog2_le])
    have hright_eq : rightInterval ε x = Finset.Ioc Y0 ⌊2 * Y⌋₊ := (by rw [rightInterval, ← hs, ← hYdef, ← hY0def])
    have hU_le : ∀ m ∈ Finset.Ioc M Nb, |Um m| ≤ 729 := (by intro m hm; have hm2 : 2 ≤ m := (by have := (Finset.mem_Ioc.mp hm).1; omega); have hUle := upperK_le hε hε8 hm2; have hc1p := upperC1_pos hε hε8; have hc1g := upperC1_ge_ninth hε hε8; have hinv : 1 / upperC1 ε ≤ 9 := (by rw [div_le_iff₀ hc1p]; nlinarith only [hc1g]); have hcube : (1 / upperC1 ε) * ((1 / upperC1 ε) * (1 / upperC1 ε)) ≤ 729 := (by have h1 : 0 ≤ 1 / upperC1 ε := (by positivity); nlinarith only [h1, hinv]); have hUK : upperK ε (m:ℝ) m ≤ 729 := le_trans hUle hcube; have hkept : 0 ≤ upperKept ε (m:ℝ) m := upperKept_nonneg _ _ _; have hkle : upperKept ε (m:ℝ) m ≤ upperK ε (m:ℝ) m := upperKept_le_upperK _ _ _; have h0 : 0 ≤ Um m := (by dsimp only [Um]; linarith); have hle : Um m ≤ 729 := (by dsimp only [Um]; linarith); rw [abs_of_nonneg h0]; exact hle)
    have hT1sum : |∑ m ∈ Finset.Ioc M Nb, T1 m| ≤ 2 * (∑ m ∈ Finset.Ioc M Nb, |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)|) := by
      calc |∑ m ∈ Finset.Ioc M Nb, T1 m| ≤ ∑ m ∈ Finset.Ioc M Nb, |T1 m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc M Nb, 2 * |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)| := by
            refine Finset.sum_le_sum fun m hm => ?_; have h1 := hmlog_nonneg m hm; have h2 := hmlog_le2 m hm
            have h3 : |(if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0)| ≤ 1 := by
              by_cases h : (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
              · rw [if_pos h]; norm_num
              · rw [if_neg h]; norm_num
            have h4 : |Um m - Vm m| = |(upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m) - (upperK ε (M:ℝ) m - upperKept ε (M:ℝ) m)| := rfl; rw [← h4]; dsimp only [T1]
            calc |Real.log (m:ℝ) / L * ((Um m - Vm m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0))|
                = |Real.log (m:ℝ) / L| * |((Um m - Vm m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0))| := abs_mul _ _
              _ = |Real.log (m:ℝ) / L| * (|Um m - Vm m| * |(if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (1:ℝ) else 0)|) := (by rw [abs_mul])
              _ ≤ 2 * (|Um m - Vm m| * 1) := (by rw [abs_of_nonneg h1]; exact mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (by positivity) (by norm_num))
              _ = 2 * |Um m - Vm m| := (by ring)
        _ = 2 * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by rw [Finset.mul_sum])
    have hT2sum : |∑ m ∈ Finset.Ioc M Nb, T2 m| ≤ 2 * C_prof * (M : ℝ) * (((2 : ℝ) ^ A') * L ^ (-A')) := by
      have h1 : ∑ m ∈ Finset.Ioc M Nb, T2 m = (Real.log (M:ℝ) / L) * ∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m) := (by rw [Finset.mul_sum]); rw [h1, abs_mul, abs_of_nonneg (div_nonneg hlogMpos.le hLpos.le)]; have hle2 : Real.log (M:ℝ) / L ≤ 2 := (by rw [div_le_iff₀ hLpos]; linarith [hlogMleL]); have h2 : 0 ≤ |∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m)| := abs_nonneg _
      have hprof' : |∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m)|
          ≤ C_prof * (M:ℝ) * (((2:ℝ) ^ A') * L ^ (-A')) := by
        simpa only [Vm, Prf] using hprof_bound
      calc Real.log (M:ℝ) / L * |∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m)|
          ≤ 2 * |∑ m ∈ Finset.Ioc M Nb, (Vm m - Prf m)| := (by apply mul_le_mul_of_nonneg_right hle2 h2)
        _ ≤ 2 * (C_prof * (M:ℝ) * (((2:ℝ) ^ A') * L ^ (-A'))) := (by linarith [hprof'])
        _ = 2 * C_prof * (M:ℝ) * (((2:ℝ) ^ A') * L ^ (-A')) := (by ring)
    have hT3sum : |∑ m ∈ Finset.Ioc M Nb, T3 m| ≤ B_w * ((((Finset.Ioc M Nb).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℕ) : ℝ) + 2 * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := by
      have hpt : ∀ m ∈ Finset.Ioc M Nb, |T3 m| ≤ B_w * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) + 2 * |Um m - Vm m| := by
        intro m hm
        have h1 := hmlog_nonneg m hm
        have h2 := hmlog_le2 m hm
        have hmY0 : Y0 < m := lt_of_le_of_lt hMY0 (Finset.mem_Ioc.mp hm).1
        have hmT : m ≤ T := le_trans (Finset.mem_Ioc.mp hm).2 (by exact_mod_cast hNbT)
        have hmright : m ∈ rightInterval ε x := (by rw [hright_eq]; exact Finset.mem_Ioc.mpr ⟨hmY0, le_trans hmT hTle2Ynat⟩)
        have hBm : (Real.log (m:ℝ)/L) * |Um m| ≤ B_w := (by have hb := hB_w x hx4 m hmright; have hb' : |Real.log (m:ℝ) / L * (upperK ε (m:ℝ) m - upperKept ε (m:ℝ) m)| ≤ B_w := (by simpa [hYdef] using hb); have habs : |Real.log (m:ℝ) / L * Um m| = (Real.log (m:ℝ)/L) * |Um m| := (by rw [abs_mul, abs_of_nonneg h1]); rwa [habs] at hb')
        have hVle : |Vm m| ≤ |Um m| + |Um m - Vm m| := (by have hthis : Vm m = Um m - (Um m - Vm m) := (by dsimp only [Um, Vm]; ring); rw [show |Vm m| = |Um m - (Um m - Vm m)| from congrArg abs hthis]; exact abs_sub _ _)
        have hqdef : |(if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1)|
            = (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := by
          by_cases h : (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
          · rw [if_pos h, if_neg (not_not.mpr h)]; norm_num
          · rw [if_neg h, if_pos h]; norm_num
        have hqle : (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) ≤ 1 := by
          by_cases h : ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
          · rw [if_pos h]
          · rw [if_neg h]; norm_num
        have hqnonneg : 0 ≤ (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := by
          by_cases h : ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)
          · rw [if_pos h]; norm_num
          · rw [if_neg h]
        dsimp only [T3]
        have hT3eq : - (Real.log (m:ℝ) / L) * (Vm m * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1))
            = - ((Real.log (m:ℝ) / L) * (Vm m * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then (0:ℝ) else 1))) := (by ring)
        rw [hT3eq, abs_neg, abs_mul, abs_mul, abs_of_nonneg h1, hqdef]
        have hVprod : (Real.log (m:ℝ) / L) * |Vm m| ≤ B_w + 2 * |Um m - Vm m| := by
          calc (Real.log (m:ℝ) / L) * |Vm m|
              ≤ (Real.log (m:ℝ) / L) * (|Um m| + |Um m - Vm m|) := (by apply mul_le_mul_of_nonneg_left hVle h1)
            _ = (Real.log (m:ℝ)/L) * |Um m| + (Real.log (m:ℝ)/L) * |Um m - Vm m| := (by ring)
            _ ≤ B_w + 2 * |Um m - Vm m| := by
                have h3 : (Real.log (m:ℝ)/L) * |Um m - Vm m| ≤ 2 * |Um m - Vm m| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
                linarith [hBm, h3]
        have hqexpr : (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0)
            = (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := rfl
        calc (Real.log (m:ℝ)/L) * (|Vm m| * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0))
            = ((Real.log (m:ℝ)/L) * |Vm m|) * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := (by ring)
          _ ≤ (B_w + 2 * |Um m - Vm m|) * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := mul_le_mul_of_nonneg_right hVprod hqnonneg
          _ = B_w * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) + 2 * |Um m - Vm m| * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) := (by ring)
          _ ≤ B_w * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) + 2 * |Um m - Vm m| := (by have := mul_le_mul_of_nonneg_left hqle (by positivity : 0 ≤ 2 * |Um m - Vm m|); linarith [this])
      calc |∑ m ∈ Finset.Ioc M Nb, T3 m| ≤ ∑ m ∈ Finset.Ioc M Nb, |T3 m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc M Nb, (B_w * (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0) + 2 * |Um m - Vm m|) := Finset.sum_le_sum hpt
        _ = B_w * (∑ m ∈ Finset.Ioc M Nb, (if ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε) then (1:ℝ) else 0)) + 2 * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum])
        _ = B_w * ((((Finset.Ioc M Nb).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℕ) : ℝ) + 2 * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := by
            congr 1
            rw [Finset.sum_boole]
    have hT4sum : |∑ m ∈ Finset.Ioc M Nb, T4 m| ≤ 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2 := by
      have hpt : ∀ m ∈ Finset.Ioc M Nb, |T4 m| ≤ (K_lip / L) * (6 * ρ / L) := by
        intro m hm; have h1 := hmlog_nonneg m hm; have hmpos : (0:ℝ) < (m:ℝ) := (by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)); have hm_gt_M : (M:ℝ) < (m:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).1); have hu_ge1 : (1:ℝ) ≤ Real.log (m:ℝ) / Real.log (M:ℝ) := (by rw [le_div_iff₀ hlogMpos]; simpa using Real.log_le_log hMpos hm_gt_M.le); have hmle : (m:ℝ) ≤ (Nb:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2)
        have hu_le2 : Real.log (m:ℝ) / Real.log (M:ℝ) ≤ 2 := by
          have h1 : Real.log (m:ℝ) ≤ Real.log (Nb:ℝ) := Real.log_le_log hmpos hmle
          have h2 : Real.log (Nb:ℝ) ≤ Real.log (M:ℝ) + 3 * ρ := by
            have hratio : (Nb:ℝ)/(M:ℝ) ≤ 1 + 3*ρ := (by rw [div_le_iff₀ hMpos]; linarith); have hlog := Real.log_le_log (by positivity : (0:ℝ) < (Nb:ℝ)/(M:ℝ)) hratio; rw [Real.log_div hNbpos.ne' hMpos.ne'] at hlog
            have hlog1 : Real.log (1 + 3*ρ) ≤ 3*ρ := by
              calc Real.log (1 + 3*ρ) ≤ (1 + 3*ρ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
                _ = 3*ρ := (by ring)
            linarith
          rw [div_le_iff₀ hlogMpos]; nlinarith only [h1, h2, hlogM_ge, hρ_le_one, hL_ge]
        have hliple := hK_lip (Real.log (m:ℝ)/Real.log (M:ℝ)) hu_ge1 hu_le2 1 le_rfl (by norm_num); have hd1 : upperDeletedProfile ω ε 1 = d := (by rw [upperDeletedProfile_one])
        have hdiff : |upperDeletedProfile ω ε (Real.log (m:ℝ)/Real.log (M:ℝ)) - d|
            ≤ K_lip * |Real.log (m:ℝ)/Real.log (M:ℝ) - 1| := by
          rw [← hd1]; exact hliple
        have hub : |Real.log (m:ℝ)/Real.log (M:ℝ) - 1| ≤ 6 * ρ / L := (by have hnnu : 0 ≤ Real.log (m:ℝ)/Real.log (M:ℝ) - 1 := (by linarith); rw [abs_of_nonneg hnnu]; have heq : Real.log (m:ℝ)/Real.log (M:ℝ) - 1 = (Real.log (m:ℝ) - Real.log (M:ℝ))/Real.log (M:ℝ) := (by field_simp); rw [heq, div_le_div_iff₀ hlogMpos (by positivity)]; have hratio : (m:ℝ)/(M:ℝ) ≤ 1 + 3*ρ := (by rw [div_le_iff₀ hMpos]; nlinarith only [hNbM, hmle]); have hlog := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/(M:ℝ) by positivity); have hlog2 : Real.log (m:ℝ) - Real.log (M:ℝ) ≤ 3*ρ := (by have hlog' := hlog; rw [Real.log_div hmpos.ne' hMpos.ne'] at hlog'; have hsub : (m:ℝ)/(M:ℝ) - 1 ≤ 3*ρ := (by linarith [hratio]); linarith); have hlogMge := hlogM_ge; nlinarith only [hlog2, hlogMge, hρ_pos, hLpos]); have hT4eq : T4 m = (1/L) * (upperDeletedProfile ω ε (Real.log (m:ℝ)/Real.log (M:ℝ)) - d) := rfl; rw [hT4eq, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/L)]; have hLpos' : 0 < L := hLpos; have h1' : 0 ≤ 1 / L := (by positivity)
        calc (1/L) * |upperDeletedProfile ω ε (Real.log (m:ℝ)/Real.log (M:ℝ)) - d|
            ≤ (1/L) * (K_lip * |Real.log (m:ℝ)/Real.log (M:ℝ) - 1|) := mul_le_mul_of_nonneg_left hdiff h1'
          _ ≤ (1/L) * (K_lip * (6 * ρ / L)) := (by apply mul_le_mul_of_nonneg_left _ h1'; exact mul_le_mul_of_nonneg_left hub hK_lip0)
          _ = (K_lip / L) * (6 * ρ / L) := (by ring)
      have hNM_eq : ((Nb - M : ℕ) : ℝ) = (Nb:ℝ) - (M:ℝ) := (by rw [Nat.cast_sub hMNb]); have hNM_le : ((Nb - M : ℕ) : ℝ) ≤ 3 * ρ * (M:ℝ) := (by rw [hNM_eq]; linarith)
      calc |∑ m ∈ Finset.Ioc M Nb, T4 m| ≤ ∑ m ∈ Finset.Ioc M Nb, |T4 m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc M Nb, (K_lip / L) * (6 * ρ / L) := Finset.sum_le_sum hpt
        _ = ((Nb - M : ℕ) : ℝ) * ((K_lip / L) * (6 * ρ / L)) := (by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc])
        _ ≤ 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2 := by
              have hcoef : 0 ≤ (K_lip / L) * (6 * ρ / L) := (by positivity); have := mul_le_mul_of_nonneg_right hNM_le hcoef
              calc ((Nb - M : ℕ) : ℝ) * ((K_lip / L) * (6 * ρ / L))
                  ≤ (3 * ρ * (M:ℝ)) * ((K_lip / L) * (6 * ρ / L)) := this
                _ = 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2 := (by field_simp; ring)
    have hT5sum : |∑ m ∈ Finset.Ioc M Nb, T5 m| ≤ E6 M Nb + (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := by
      have hpt : ∀ m ∈ Finset.Ioc M Nb, |T5 m| ≤ (3*ρ/L) * (729 + |Um m - Vm m|) := by
        intro m hm; have hmpos : (0:ℝ) < (m:ℝ) := (by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)); have hmle : (m:ℝ) ≤ (Nb:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).2); have hm_gt_M : (M:ℝ) < (m:ℝ) := (by exact_mod_cast (Finset.mem_Ioc.mp hm).1); have h1 : |Real.log (m:ℝ) - Real.log (M:ℝ)| ≤ 3*ρ := (by have hpos : 0 < (m:ℝ)/(M:ℝ) := div_pos (by linarith) hMpos; have hratio : (m:ℝ)/(M:ℝ) ≤ 1 + 3*ρ := (by rw [div_le_iff₀ hMpos]; nlinarith only [hNbM, hmle]); have hlog := Real.log_le_sub_one_of_pos hpos; have hlog2 : Real.log ((m:ℝ)/(M:ℝ)) ≤ 3*ρ := (by linarith); rw [Real.log_div hmpos.ne' hMpos.ne'] at hlog2; have hnn : 0 ≤ Real.log (m:ℝ) - Real.log (M:ℝ) := (by have := Real.log_le_log hMpos hm_gt_M.le; linarith); rw [abs_of_nonneg hnn]; exact hlog2); have hUle := hU_le m hm
        have hVle : |Vm m| ≤ 729 + |Um m - Vm m| := by
          have hthis : Vm m = Um m - (Um m - Vm m) := (by dsimp only [Um, Vm]; ring)
          calc |Vm m| = |Um m - (Um m - Vm m)| := congrArg abs hthis
            _ ≤ |Um m| + |Um m - Vm m| := abs_sub _ _
            _ ≤ 729 + |Um m - Vm m| := (by linarith [hUle])
        dsimp only [T5]
        calc |((Real.log (m:ℝ) - Real.log (M:ℝ)) / L) * Vm m|
            = |(Real.log (m:ℝ) - Real.log (M:ℝ)) / L| * |Vm m| := abs_mul _ _
          _ = (|Real.log (m:ℝ) - Real.log (M:ℝ)| / L) * |Vm m| := (by rw [abs_div, abs_of_pos hLpos])
          _ ≤ (3*ρ / L) * (729 + |Um m - Vm m|) := (by apply mul_le_mul (div_le_div_of_nonneg_right h1 hLpos.le) hVle (abs_nonneg _) (by positivity))
      calc |∑ m ∈ Finset.Ioc M Nb, T5 m| ≤ ∑ m ∈ Finset.Ioc M Nb, |T5 m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ioc M Nb, ((3*ρ/L) * (729 + |Um m - Vm m|)) := Finset.sum_le_sum hpt
        _ = (3*ρ/L) * ∑ m ∈ Finset.Ioc M Nb, (729 + |Um m - Vm m|) := (by rw [Finset.mul_sum])
        _ = (3*ρ/L) * (729 * ((Nb - M : ℕ) : ℝ) + ∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by congr 1; rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc]; push_cast; ring)
        _ = E6 M Nb + (3*ρ/L) * (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by dsimp only [E6]; field_simp; ring)
        _ ≤ E6 M Nb + (∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m|) := (by have hWn : 0 ≤ ∑ m ∈ Finset.Ioc M Nb, |Um m - Vm m| := Finset.sum_nonneg fun _ _ => abs_nonneg _; have h3 : 3*ρ/L ≤ 1 := (by rw [div_le_one hLpos]; linarith [hρ_le_one, hL1]); nlinarith only [mul_le_mul_of_nonneg_right h3 hWn])
    have hsplit : |∑ m ∈ Finset.Ioc M Nb, g m|
        ≤ |∑ m ∈ Finset.Ioc M Nb, T1 m| + |∑ m ∈ Finset.Ioc M Nb, T2 m| + |∑ m ∈ Finset.Ioc M Nb, T3 m| + |∑ m ∈ Finset.Ioc M Nb, T4 m| + |∑ m ∈ Finset.Ioc M Nb, T5 m| := by
      have hsum_eq2 : ∑ m ∈ Finset.Ioc M Nb, g m
          = (∑ m ∈ Finset.Ioc M Nb, T1 m) + (∑ m ∈ Finset.Ioc M Nb, T2 m) + (∑ m ∈ Finset.Ioc M Nb, T3 m) + (∑ m ∈ Finset.Ioc M Nb, T4 m) + (∑ m ∈ Finset.Ioc M Nb, T5 m) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m hm => hg_eq m hm
      rw [hsum_eq2]
      have a1 := abs_add_le ((∑ m ∈ Finset.Ioc M Nb, T1 m) + (∑ m ∈ Finset.Ioc M Nb, T2 m) + (∑ m ∈ Finset.Ioc M Nb, T3 m) + (∑ m ∈ Finset.Ioc M Nb, T4 m)) (∑ m ∈ Finset.Ioc M Nb, T5 m)
      have a2 := abs_add_le ((∑ m ∈ Finset.Ioc M Nb, T1 m) + (∑ m ∈ Finset.Ioc M Nb, T2 m) + (∑ m ∈ Finset.Ioc M Nb, T3 m)) (∑ m ∈ Finset.Ioc M Nb, T4 m)
      have a3 := abs_add_le ((∑ m ∈ Finset.Ioc M Nb, T1 m) + (∑ m ∈ Finset.Ioc M Nb, T2 m)) (∑ m ∈ Finset.Ioc M Nb, T3 m)
      have a4 := abs_add_le (∑ m ∈ Finset.Ioc M Nb, T1 m) (∑ m ∈ Finset.Ioc M Nb, T2 m)
      linarith
    have hE1n : 0 ≤ E1 M Nb := (by dsimp only [E1]; have h2 : 0 ≤ ((Nb - M : ℕ) : ℝ) := Nat.cast_nonneg _; have h3 : 0 ≤ 1 / (M : ℝ) ^ upperC1 ε := (by positivity); positivity)
    have hE2n : 0 ≤ E2 M := (by dsimp only [E2]; positivity)
    have hE3n : 0 ≤ E3 M Nb := (by dsimp only [E3]; positivity)
    have hE4n : 0 ≤ E4 M := (by dsimp only [E4]; positivity)
    have hE5n : 0 ≤ E5 M := (by dsimp only [E5]; positivity)
    have hE6n : 0 ≤ E6 M Nb := (by dsimp only [E6]; positivity)
    have hT1_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T1 m| ≤ 2 * (E1 M Nb + E2 M) := (by dsimp only [E1, E2]; have h1 := hT1sum; nlinarith only [h1, hW6])
    have hT3_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T3 m| ≤ 6 * E3 M Nb + 2 * (E1 M Nb + E2 M) := (by dsimp only [E3, E1, E2]; have h1 := hT3sum; nlinarith only [h1, hW6])
    have hT5_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T5 m| ≤ 6 * E6 M Nb + (E1 M Nb + E2 M) := (by dsimp only [E6, E1, E2]; have h1 := hT5sum; nlinarith only [h1, hW6])
    have hT2_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T2 m| ≤ 6 * E5 M := by
      have h1 := hT2sum; have e5 : E5 M = 2 * C_prof * ((2 : ℝ) ^ A') * (M : ℝ) * L ^ (-A') := rfl; rw [e5]
      calc 6 * |∑ m ∈ Finset.Ioc M Nb, T2 m|
          ≤ 6 * (2 * C_prof * (M : ℝ) * (((2 : ℝ) ^ A') * L ^ (-A'))) := (by linarith [h1])
        _ = 6 * (2 * C_prof * ((2 : ℝ) ^ A') * (M : ℝ) * L ^ (-A')) := (by ring)
    have hT4_6 : 6 * |∑ m ∈ Finset.Ioc M Nb, T4 m| ≤ 6 * E4 M := (by have h1 := hT4sum; have e4 : E4 M = 18 * K_lip * ρ ^ 2 * (M : ℝ) / L ^ 2 := rfl; rw [e4]; linarith)
    have h6 : 6 * |∑ m ∈ Finset.Ioc M Nb, g m| ≤ 6 * (E1 M Nb + E2 M + E3 M Nb + E4 M + E5 M + E6 M Nb) := by
      have := mul_le_mul_of_nonneg_left hsplit (by norm_num : (0:ℝ) ≤ 6)
      have hsplit6 : 6 * |∑ m ∈ Finset.Ioc M Nb, g m|
          ≤ 6 * |∑ m ∈ Finset.Ioc M Nb, T1 m| + 6 * |∑ m ∈ Finset.Ioc M Nb, T2 m| + 6 * |∑ m ∈ Finset.Ioc M Nb, T3 m| + 6 * |∑ m ∈ Finset.Ioc M Nb, T4 m| + 6 * |∑ m ∈ Finset.Ioc M Nb, T5 m| := by
        have := mul_le_mul_of_nonneg_left hsplit (by norm_num : (0:ℝ) ≤ 6)
        linarith
      linarith [hsplit6, hT1_6, hT2_6, hT3_6, hT4_6, hT5_6]
    have hnonneg : 0 ≤ E1 M Nb + E2 M + E3 M Nb + E4 M + E5 M + E6 M Nb := (by linarith [hE1n, hE2n, hE3n, hE4n, hE5n, hE6n])
    nlinarith only [h6, hnonneg]
  have hpart := abs_sum_Ioc_le_blocks (f := fun m => Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L) (Mfun := Mfun) (T := T) (Y0 := Y0) (K := K) hM0 hmono hY0_le_T hmin hMK
  have hblocksum : |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)|
      ≤ ∑ i ∈ Finset.range K, (E1 (Mfun i) (min (Mfun (i+1)) T) + E2 (Mfun i) + E3 (Mfun i) (min (Mfun (i+1)) T) + E4 (Mfun i) + E5 (Mfun i) + E6 (Mfun i) (min (Mfun (i+1)) T)) := by
    refine le_trans hpart (Finset.sum_le_sum fun i hi => ?_)
    have hiK : i < K := Finset.mem_range.mp hi
    have hM4 : 4 ≤ Mfun i := le_trans hY4 (hMge_Y0 i)
    have hMNb : Mfun i ≤ min (Mfun (i+1)) T := (by have h1 : Mfun i ≤ Mfun (i+1) := le_of_lt (hmono i hiK); have h2 : Mfun i ≤ T := le_of_lt (hmin i hiK); exact le_min h1 h2)
    have hNbM : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (1 + 3 * ρ) * (Mfun i : ℝ) := hratio i hiK
    have hMYi : Y / 2 ≤ (Mfun i : ℝ) := (by have h1 : (Y0 : ℝ) ≤ (Mfun i : ℝ) := (by exact_mod_cast hMge_Y0 i); linarith [hY0_ge])
    have hNb2Y : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ 2 * Y := (by have h1 : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (T : ℝ) := (by exact_mod_cast Nat.min_le_right (Mfun (i+1)) T); linarith [hT_le_2Y])
    have hNbT : ((min (Mfun (i+1)) T : ℕ) : ℝ) ≤ (T : ℝ) := (by exact_mod_cast Nat.min_le_right (Mfun (i+1)) T)
    exact hblock (Mfun i) (min (Mfun (i+1)) T) hM4 (hMge_Y0 i) hMNb hNbM hMYi hNb2Y hNbT
  have hsumE1 : ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)
      ≤ 52000000 * Y ^ (1 - upperC1 ε) * L ^ 2 + 20000 * Y * L ^ (-A) := by
    have hcard := sum_blocks_eq_card Mfun T Y0 K hM0 hmono hY0_le_T hmin hMK
    have hcardR : ∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) = (T : ℝ) - (Y0 : ℝ) := (by have := congrArg (fun n : ℕ => (n : ℝ)) hcard; simpa [Nat.cast_sum, Nat.cast_sub hY0_le_T] using this)
    have hsumNM_le : ∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) ≤ 2 * Y := (by rw [hcardR]; have h1 : (Y0 : ℝ) ≤ Y := Nat.floor_le hYpos.le; have h2 : (T : ℝ) ≤ 2 * Y := hT_le_2Y; have h0 : (0 : ℝ) ≤ Y0 := Nat.cast_nonneg _; linarith)
    have hsumNM_nonneg : ∀ i ∈ Finset.range K, 0 ≤ ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) := fun i _ => Nat.cast_nonneg _
    have hE1split : ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)
        = ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (1 / (Mfun i : ℝ) ^ upperC1 ε)) * L ^ 2) + ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (1000000000 * ρ) * L ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [E1]; ring
    have hpartA : ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (1 / (Mfun i : ℝ) ^ upperC1 ε)) * L ^ 2)
        ≤ 52000000 * Y ^ (1 - upperC1 ε) * L ^ 2 := by
      have hminv : ∀ i, 1 / (Mfun i : ℝ) ^ upperC1 ε ≤ 2 * Y ^ (-(upperC1 ε)) := by
        intro i; have hMY : Y / 2 ≤ (Mfun i : ℝ) := (by have h1 : (Y0 : ℝ) ≤ (Mfun i : ℝ) := (by exact_mod_cast hMge_Y0 i); linarith [hY0_ge]); have hpos : 0 < (Mfun i : ℝ) := (by linarith)
        have h1 : ((Y / 2) : ℝ) ^ upperC1 ε ≤ (Mfun i : ℝ) ^ upperC1 ε := Real.rpow_le_rpow (by positivity) hMY (upperC1_pos hε hε8).le
        have h2 : 1 / (Mfun i : ℝ) ^ upperC1 ε ≤ 1 / ((Y / 2) ^ upperC1 ε) := (by rw [one_div, one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h1)
        have h3 : 1 / ((Y / 2) ^ upperC1 ε) = 2 ^ upperC1 ε * Y ^ (-(upperC1 ε)) := by
          rw [show (Y / 2 : ℝ) = Y * (1/2) by ring, Real.mul_rpow hYpos.le (by norm_num : (0:ℝ) ≤ 1/2)]
          rw [Real.rpow_neg hYpos.le]
          have hhalf : ((1/2 : ℝ) ^ upperC1 ε)⁻¹ = (2 : ℝ) ^ upperC1 ε := by
            have h2 : (0:ℝ) ≤ 2 := (by norm_num)
            rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow h2 (upperC1 ε), inv_inv]
          rw [div_eq_mul_inv, mul_inv, hhalf]; ring
        have h4 : (2 : ℝ) ^ upperC1 ε ≤ 2 := by
          calc (2 : ℝ) ^ upperC1 ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (upperC1_le_one_asm hε)
            _ = 2 := Real.rpow_one 2
        have h5 : 0 ≤ Y ^ (-(upperC1 ε)) := Real.rpow_nonneg hYpos.le _
        calc 1 / (Mfun i : ℝ) ^ upperC1 ε ≤ 2 ^ upperC1 ε * Y ^ (-(upperC1 ε)) := (by linarith [h2, h3])
          _ ≤ 2 * Y ^ (-(upperC1 ε)) := (by exact mul_le_mul_of_nonneg_right h4 h5)
      have hterm : ∀ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (1 / (Mfun i : ℝ) ^ upperC1 ε)) * L ^ 2)
          ≤ (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2) := by
        intro i hi
        have h1 := hminv i
        have h2 : 0 ≤ ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) := Nat.cast_nonneg _
        have h3 : 0 ≤ L ^ 2 := (by positivity)
        have h23 : 0 ≤ ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * L ^ 2 := mul_nonneg h2 h3
        nlinarith only [h1, h2, h3, h23]
      calc ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
            (13000000 * (1 / (Mfun i : ℝ) ^ upperC1 ε)) * L ^ 2)
          ≤ ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ (2 * Y) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2 := by
            have hcoef : 0 ≤ (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2 := (by positivity); have hsum_le := mul_le_mul_of_nonneg_right hsumNM_le hcoef
            have hlhs : (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2
                = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * ((13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2) := (by ring)
            have hrhs : (2 * Y) * ((13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2)
                = (2 * Y) * (13000000 * (2 * Y ^ (-(upperC1 ε)))) * L ^ 2 := (by ring)
            rw [hlhs, ← hrhs]; exact hsum_le
        _ = 52000000 * Y ^ (1 - upperC1 ε) * L ^ 2 := by
            rw [show Y ^ (1 - upperC1 ε) = Y * Y ^ (-(upperC1 ε)) by
              rw [show Y ^ (1 - (upperC1 ε)) = Y ^ ((1:ℝ) + (-(upperC1 ε))) by ring]
              rw [Real.rpow_add hYpos]; rw [Real.rpow_one]]
            ring
    have hpartB : ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (1000000000 * ρ) * L ^ 2)
        ≤ 20000 * Y * L ^ (-A) := by
      have h1 : ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) * (1000000000 * ρ) * L ^ 2)
          = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (1000000000 * ρ) * L ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      have h2 : (1000000000 * ρ) * L ^ 2 = 10000 * L ^ (-A) := by
        rw [hρdef]
        rw [show L ^ (-(A + 2)) = L ^ (-A) * L ^ (-2 : ℝ) by
          rw [← Real.rpow_add hLpos (-A) (-2)]; congr 1; ring]
        have hL2 : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := (by rw [Real.rpow_neg hLpos.le]; norm_cast); rw [hL2]; field_simp; ring
      calc ∑ i ∈ Finset.range K, (((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) *
            (1000000000 * ρ) * L ^ 2)
          = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (1000000000 * ρ) * L ^ 2 := h1
        _ = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * ((1000000000 * ρ) * L ^ 2) := (by ring)
        _ = (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) * (10000 * L ^ (-A)) := (by rw [h2])
        _ ≤ (2 * Y) * (10000 * L ^ (-A)) := (by apply mul_le_mul_of_nonneg_right hsumNM_le (by positivity))
        _ = 20000 * Y * L ^ (-A) := (by ring)
    rw [hE1split]
    linarith [hpartA, hpartB]
  have hQK_le8 : Q ^ K ≤ 8 := by
    have hQKexp : Q ^ K = Real.exp ((K:ℝ) * Real.log Q) := (by rw [Real.exp_nat_mul (Real.log Q) K, Real.exp_log hQpos]); rw [hQKexp]; have hTY_ge1' : 1 ≤ (T : ℝ) / (Y0 : ℝ) := (by have hY0R : (0:ℝ) < (Y0:ℝ) := (by exact_mod_cast hY0_pos); rw [le_div_iff₀ hY0R, one_mul]; exact_mod_cast hY0_le_T); have h2 := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hTY_ge1') hlogQ_pos.le)
    have h3 : (K:ℝ) * Real.log Q < (Real.log ((T:ℝ)/(Y0:ℝ)) / Real.log Q + 1) * Real.log Q := mul_lt_mul_of_pos_right h2 hlogQ_pos
    rw [add_mul, div_mul_cancel₀ _ hlogQ_pos.ne', one_mul] at h3
    have hexp_le : Real.exp ((K:ℝ) * Real.log Q) ≤ Real.exp (Real.log ((T:ℝ)/(Y0:ℝ)) + Real.log Q) := Real.exp_le_exp.mpr (by linarith)
    have hsimp : Real.exp (Real.log ((T:ℝ)/(Y0:ℝ)) + Real.log Q) = ((T:ℝ)/(Y0:ℝ)) * Q := (by rw [Real.exp_add, Real.exp_log hTY0_pos, Real.exp_log hQpos]); rw [hsimp] at hexp_le; nlinarith only [hexp_le, hTY_le4, hQ_le_two, hQpos]
  have hMi_le8 : ∀ i < K, (Mfun i : ℝ) ≤ 8 * Y := (by intro i hi; have h1 : (Mfun i : ℝ) ≤ (Y0:ℝ) * Q ^ i := (by rw [hMfundef]; exact Nat.floor_le (by positivity)); have h2 : Q ^ i ≤ Q ^ K := pow_le_pow_right₀ hQ1.le (le_of_lt hi); have hY0le : (Y0:ℝ) ≤ Y := Nat.floor_le hYpos.le; nlinarith only [h1, h2, hQK_le8, hQpos, hY0le, hYpos]); have hcinv : 1 / ρ = 100000 * L ^ (A + 2) := (by rw [hρdef]; have hLne : L ^ (-(A + 2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hLpos _); rw [one_div_div]; rw [Real.rpow_neg hLpos.le]; field_simp)
  have h3c4le : Y ^ (3 * upperC4 ε) ≤ Y ^ (1 - upperC1 ε) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [three_mul_upperC4_le_asm hε])
  have hfilter_eq : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = Finset.Ioc Y0 T := by
    have h := sum_filter_eq_Ioc_asm ε x t hxpos.le (by simpa [hs, hYdef] using htx) (by simpa [hs, hYdef] using htt)
    simpa [hs, hYdef, hY0def, hTdef] using h
  have hsumE2 : ∑ i ∈ Finset.range K, E2 (Mfun i) ≤ 14400000000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) := by
    have hterm : ∀ i ∈ Finset.range K, E2 (Mfun i) ≤ 14400000 * Y ^ (3 * upperC4 ε) := by
      intro i hi; have hiK := Finset.mem_range.mp hi; have hMi := hMi_le8 i hiK; have h0 : 0 ≤ (Mfun i : ℝ) := (by positivity)
      have h1 : (Mfun i : ℝ) ^ (3 * upperC4 ε) ≤ (8 * Y) ^ (3 * upperC4 ε) := Real.rpow_le_rpow h0 hMi (by have := upperC4_pos_asm hε hε8; linarith)
      have h2 : (8 * Y) ^ (3 * upperC4 ε) = (8:ℝ) ^ (3 * upperC4 ε) * Y ^ (3 * upperC4 ε) := Real.mul_rpow (by norm_num) hYpos.le
      have h3 : (8:ℝ) ^ (3 * upperC4 ε) ≤ 8 := by
        calc (8:ℝ) ^ (3 * upperC4 ε) ≤ (8:ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [three_mul_upperC4_le_asm hε, upperC1_pos hε hε8])
          _ = 8 := Real.rpow_one 8
      have h4 : 0 ≤ Y ^ (3 * upperC4 ε) := Real.rpow_nonneg hYpos.le _; dsimp only [E2]; nlinarith only [h1, h2, h3, h4]
    calc ∑ i ∈ Finset.range K, E2 (Mfun i)
        ≤ ∑ i ∈ Finset.range K, (14400000 * Y ^ (3 * upperC4 ε)) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (14400000 * Y ^ (3 * upperC4 ε)) := (by simp)
      _ ≤ (10 / ρ) * (14400000 * Y ^ (3 * upperC4 ε)) := (by apply mul_le_mul_of_nonneg_right hK_le (by positivity))
      _ ≤ (10 / ρ) * (14400000 * Y ^ (1 - upperC1 ε)) := (by apply mul_le_mul_of_nonneg_left _ (by positivity); exact mul_le_mul_of_nonneg_left h3c4le (by positivity))
      _ = 14400000000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) := by
          rw [show (10 / ρ) = 10 * (1 / ρ) by ring, hcinv]
          ring
  have hsumE3 : ∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)
      ≤ B_w * C_cnt * Y ^ (1 - upperC1 ε) := by
    have hcard := sum_blocks_card_filter (P := fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε)) Mfun T Y0 K hM0 hmono hY0_le_T hmin hMK
    have hcardR : ∑ i ∈ Finset.range K, ((((Finset.Ioc (Mfun i) (min (Mfun (i+1)) T)).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℕ) : ℝ)
        = (((Finset.Ioc Y0 T).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hcard
      simpa using this
    have hle_card : (((Finset.Ioc Y0 T).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ)
        ≤ (((rightInterval ε x).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hmright : m ∈ rightInterval ε x := (by have hmem : m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) := (by rw [hfilter_eq]; exact hm'.1); exact (Finset.mem_filter.mp hmem).1)
      exact Finset.mem_filter.mpr ⟨hmright, hm'.2⟩
    have hcnt := hC_cnt_raw x hx4
    have hcnt' : (((rightInterval ε x).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ)
        ≤ C_cnt * Y ^ (1 - upperC1 ε) := by
      have h1 : C_cnt_raw ≤ C_cnt := hC_cnt0_ge
      have h2 : 0 ≤ Y ^ (1 - upperC1 ε) := Real.rpow_nonneg hYpos.le _
      have := le_trans hcnt (mul_le_mul_of_nonneg_right h1 h2)
      have hYeq : (x ^ (11 / 20 + ε)) = Y := (by rw [← hs, hYdef])
      rwa [hYeq] at this
    have hE3eq : ∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)
        = B_w * ∑ i ∈ Finset.range K, ((((Finset.Ioc (Mfun i) (min (Mfun (i+1)) T)).filter (fun m : ℕ => ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℕ) : ℝ) := by
      simp only [E3, Finset.mul_sum]
    rw [hE3eq, hcardR]
    calc B_w * (((Finset.Ioc Y0 T).filter (fun m : ℕ =>
          ¬ (∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε))).card : ℝ)
        ≤ B_w * (C_cnt * Y ^ (1 - upperC1 ε)) := (by apply mul_le_mul_of_nonneg_left _ hB_w0; exact le_trans hle_card hcnt')
      _ = B_w * C_cnt * Y ^ (1 - upperC1 ε) := (by ring)
  have hsumE4 : ∑ i ∈ Finset.range K, E4 (Mfun i) ≤ K_lip * Y * L ^ (-A) := by
    have hterm : ∀ i ∈ Finset.range K, E4 (Mfun i) ≤ 18 * K_lip * ρ ^ 2 * (8 * Y) / L ^ 2 := (by intro i hi; have hiK := Finset.mem_range.mp hi; have hMi := hMi_le8 i hiK; dsimp only [E4]; have hρ2 : 0 ≤ ρ ^ 2 := (by positivity); have hL2 : 0 ≤ L ^ 2 := (by positivity); have hK0 : 0 ≤ K_lip := hK_lip0; have h1 : 18 * K_lip * ρ ^ 2 * (Mfun i : ℝ) ≤ 18 * K_lip * ρ ^ 2 * (8 * Y) := (by apply mul_le_mul_of_nonneg_left hMi (by positivity)); exact div_le_div_of_nonneg_right h1 hL2); have hL4 : L ^ (-(A + 2)) / L ^ 2 = L ^ (-(A + 4)) := (by have hsplit : L ^ (-(A + 4)) = L ^ (-(A + 2)) * L ^ (-2 : ℝ) := (by rw [← Real.rpow_add hLpos]; congr 1; ring); rw [hsplit]; have hL2inv : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := (by rw [Real.rpow_neg hLpos.le]; norm_cast); rw [hL2inv, div_eq_mul_inv])
    calc ∑ i ∈ Finset.range K, E4 (Mfun i)
        ≤ ∑ i ∈ Finset.range K, (18 * K_lip * ρ ^ 2 * (8 * Y) / L ^ 2) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (18 * K_lip * ρ ^ 2 * (8 * Y) / L ^ 2) := (by simp)
      _ ≤ (10 / ρ) * (18 * K_lip * ρ ^ 2 * (8 * Y) / L ^ 2) := (by apply mul_le_mul_of_nonneg_right hK_le (by positivity))
      _ = 1440 * K_lip * Y * ((L ^ (-(A + 2)) / 100000) / L ^ 2) := (by rw [hρdef]; have hLpow_ne : L ^ (-(A + 2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hLpos _); field_simp [hLpow_ne, hLpos.ne']; ring)
      _ = (1440 / 100000) * K_lip * Y * L ^ (-(A + 4)) := (by have hL4' : (L ^ (-(A + 2)) / 100000) / L ^ 2 = L ^ (-(A + 4)) / 100000 := (by rw [div_div, mul_comm (100000 : ℝ) (L ^ 2), ← div_div, hL4]); rw [hL4']; ring)
      _ ≤ K_lip * Y * L ^ (-A) := by
          have hratio : L ^ (-(A + 4)) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hKY : 0 ≤ K_lip * Y := mul_nonneg hK_lip0 hYpos.le
          have hstep : (1440 / 100000 : ℝ) * K_lip * Y * L ^ (-(A + 4)) ≤ K_lip * Y * L ^ (-A) := by
            have h1 : (1440 / 100000 : ℝ) * (K_lip * Y) ≤ 1 * (K_lip * Y) := mul_le_mul_of_nonneg_right (by norm_num) hKY
            calc (1440 / 100000 : ℝ) * K_lip * Y * L ^ (-(A + 4))
                = ((1440 / 100000 : ℝ) * (K_lip * Y)) * L ^ (-(A + 4)) := (by ring)
              _ ≤ (1 * (K_lip * Y)) * L ^ (-A) := mul_le_mul h1 hratio (Real.rpow_nonneg hLpos.le _) (by positivity)
              _ = K_lip * Y * L ^ (-A) := (by ring)
          linarith [hstep]
  have hsumE5 : ∑ i ∈ Finset.range K, E5 (Mfun i)
      ≤ 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A) := by
    have hterm : ∀ i ∈ Finset.range K, E5 (Mfun i)
        ≤ 2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A') := by
      intro i hi
      have hiK := Finset.mem_range.mp hi
      have hMi := hMi_le8 i hiK
      dsimp only [E5]
      have h1 : 2 * C_prof * ((2 : ℝ) ^ A') * (Mfun i : ℝ) ≤ 2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) := (by apply mul_le_mul_of_nonneg_left hMi; positivity)
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le _)
    have hLpow : L ^ (-A - 8) ≤ L ^ (-A) := (by apply Real.rpow_le_rpow_of_exponent_le hL1; linarith)
    calc ∑ i ∈ Finset.range K, E5 (Mfun i)
        ≤ ∑ i ∈ Finset.range K, (2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A')) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A')) := (by simp)
      _ ≤ (10 / ρ) * (2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A')) := (by apply mul_le_mul_of_nonneg_right hK_le (by positivity))
      _ = 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A - 8) := by
          rw [show (10 / ρ) = 10 * (1 / ρ) by ring, hcinv]
          have hLmul : L ^ (A + 2) * L ^ (-A') = L ^ (-A - 8) := (by rw [← Real.rpow_add hLpos]; congr 1; rw [hA'def]; ring)
          calc 10 * (100000 * L ^ (A + 2)) * (2 * C_prof * ((2 : ℝ) ^ A') * (8 * Y) * L ^ (-A'))
              = 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * (L ^ (A + 2) * L ^ (-A')) := (by ring)
            _ = 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A - 8) := (by rw [hLmul])
      _ ≤ 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A) := (by apply mul_le_mul_of_nonneg_left hLpow (by positivity))
  have hsumE6 : ∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T) ≤ 1 * Y * L ^ (-A) := by
    have hcard := sum_blocks_eq_card Mfun T Y0 K hM0 hmono hY0_le_T hmin hMK; have hcardR : ∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ) = (T : ℝ) - (Y0 : ℝ) := (by have := congrArg (fun n : ℕ => (n : ℝ)) hcard; simpa [Nat.cast_sum, Nat.cast_sub hY0_le_T] using this)
    have hE6eq : ∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T)
        = (2187 * ρ / L) * (∑ i ∈ Finset.range K, ((min (Mfun (i+1)) T - Mfun i : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [E6]; ring
    have h1 : (T : ℝ) - (Y0 : ℝ) ≤ 2 * Y := (by have h0 : (0 : ℝ) ≤ (Y0 : ℝ) := Nat.cast_nonneg _; linarith [hT_le_2Y]); have hnonneg : 0 ≤ 2187 * ρ / L := (by positivity)
    have h2 : (2187 * ρ / L) * ((T : ℝ) - (Y0 : ℝ)) ≤ (2187 * ρ / L) * (2 * Y) := mul_le_mul_of_nonneg_left h1 hnonneg
    have h3 : (2187 * ρ / L) * (2 * Y) = (4374 / 100000 : ℝ) * Y * L ^ (-(A + 3)) := by
      rw [hρdef]; have hL3 : L ^ (-(A + 2)) / L = L ^ (-(A + 3)) := (by have hsplit : L ^ (-(A + 3)) = L ^ (-(A + 2)) * L ^ (-1 : ℝ) := (by rw [← Real.rpow_add hLpos]; congr 1; ring); rw [hsplit]; have hinv : L ^ (-1 : ℝ) = L⁻¹ := (by rw [Real.rpow_neg_one]); rw [hinv, div_eq_mul_inv]); have hL3' : (L ^ (-(A + 2)) / 100000) / L = L ^ (-(A + 3)) / 100000 := (by rw [div_div, mul_comm (100000 : ℝ) L, ← div_div, hL3])
      calc (2187 * (L ^ (-(A + 2)) / 100000) / L) * (2 * Y)
          = 4374 * Y * ((L ^ (-(A + 2))) / 100000 / L) := (by ring)
        _ = 4374 * Y * ((L ^ (-(A + 3))) / 100000) := (by rw [hL3'])
        _ = (4374 / 100000 : ℝ) * Y * L ^ (-(A + 3)) := (by ring)
    have hpowle : L ^ (-(A + 3)) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hcoef : (4374 / 100000 : ℝ) ≤ 1 := (by norm_num)
    calc ∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T)
        = (2187 * ρ / L) * ((T : ℝ) - (Y0 : ℝ)) := (by rw [hE6eq, hcardR])
      _ ≤ (2187 * ρ / L) * (2 * Y) := h2
      _ = (4374 / 100000 : ℝ) * Y * L ^ (-(A + 3)) := h3
      _ ≤ 1 * Y * L ^ (-A) := by
          have h1' : (4374 / 100000 : ℝ) * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right hcoef hYpos.le
          calc (4374 / 100000 : ℝ) * Y * L ^ (-(A + 3))
              ≤ (1 * Y) * L ^ (-A) := mul_le_mul h1' hpowle (Real.rpow_nonneg hLpos.le _) (by positivity)
            _ = 1 * Y * L ^ (-A) := (by ring)
  have hsum_all : |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)|
      ≤ C1_coef * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + C2_coef * Y * L ^ (-A) := by
    have hsplit_sum : ∑ i ∈ Finset.range K, (E1 (Mfun i) (min (Mfun (i+1)) T) + E2 (Mfun i) + E3 (Mfun i) (min (Mfun (i+1)) T) + E4 (Mfun i) + E5 (Mfun i) + E6 (Mfun i) (min (Mfun (i+1)) T))
        = (∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)) + (∑ i ∈ Finset.range K, E2 (Mfun i)) + (∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)) + (∑ i ∈ Finset.range K, E4 (Mfun i)) + (∑ i ∈ Finset.range K, E5 (Mfun i)) + (∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T)) := by
      simp only [Finset.sum_add_distrib]
    have hsum_bound : ∑ i ∈ Finset.range K, (E1 (Mfun i) (min (Mfun (i+1)) T) + E2 (Mfun i) + E3 (Mfun i) (min (Mfun (i+1)) T) + E4 (Mfun i) + E5 (Mfun i) + E6 (Mfun i) (min (Mfun (i+1)) T))
        ≤ (52000000 + 14400000000000 + B_w * C_cnt) * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + (20000 + K_lip + 16000000 * C_prof * ((2 : ℝ) ^ A') + 1) * Y * L ^ (-A) := by
      rw [hsplit_sum]
      have h1 := hsumE1
      have h2 := hsumE2
      have h3 := hsumE3
      have h4 := hsumE4
      have h5 := hsumE5
      have h6 := hsumE6
      have hYc1 : 0 ≤ Y ^ (1 - upperC1 ε) := Real.rpow_nonneg hYpos.le _
      have hY0 : 0 ≤ Y := hYpos.le
      have hLA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
      have hLA2 : 0 ≤ L ^ (A + 2) := Real.rpow_nonneg hLpos.le _
      have hL2le : L ^ 2 ≤ L ^ (A + 2) := (by have h := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (2:ℝ) ≤ A + 2); simpa [Real.rpow_two] using h)
      have h1' : ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)
          ≤ 52000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + 20000 * Y * L ^ (-A) := by
        have hmul : 52000000 * Y ^ (1 - upperC1 ε) * L ^ 2
            ≤ 52000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) :=
          mul_le_mul_of_nonneg_left hL2le (by positivity)
        linarith [h1, hmul]
      have hLge1 : (1:ℝ) ≤ L ^ (A + 2) := (by have h := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (0:ℝ) ≤ A + 2); simpa using h)
      have h3' : ∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)
          ≤ B_w * C_cnt * Y ^ (1 - upperC1 ε) * L ^ (A + 2) := by
        have hnonneg : 0 ≤ B_w * C_cnt * Y ^ (1 - upperC1 ε) := mul_nonneg (mul_nonneg hB_w0 hC_cnt_nonneg) hYc1
        have h := mul_le_mul_of_nonneg_left hLge1 hnonneg
        rw [mul_one] at h
        exact le_trans h3 h
      have hsum_le : ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T) + (∑ i ∈ Finset.range K, E2 (Mfun i)) + (∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T)) + (∑ i ∈ Finset.range K, E4 (Mfun i)) + (∑ i ∈ Finset.range K, E5 (Mfun i)) + (∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T))
          ≤ (52000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + 20000 * Y * L ^ (-A)) + 14400000000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + B_w * C_cnt * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + K_lip * Y * L ^ (-A) + 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A) + 1 * Y * L ^ (-A) := by
        linarith [h1', h2, h3', h4, h5, h6]
      calc ∑ i ∈ Finset.range K, E1 (Mfun i) (min (Mfun (i+1)) T)
          + (∑ i ∈ Finset.range K, E2 (Mfun i))
          + (∑ i ∈ Finset.range K, E3 (Mfun i) (min (Mfun (i+1)) T))
          + (∑ i ∈ Finset.range K, E4 (Mfun i))
          + (∑ i ∈ Finset.range K, E5 (Mfun i))
          + (∑ i ∈ Finset.range K, E6 (Mfun i) (min (Mfun (i+1)) T))
          ≤ (52000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + 20000 * Y * L ^ (-A)) + 14400000000000 * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + B_w * C_cnt * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + K_lip * Y * L ^ (-A) + 16000000 * C_prof * ((2 : ℝ) ^ A') * Y * L ^ (-A) + 1 * Y * L ^ (-A) := hsum_le
        _ = (52000000 + 14400000000000 + B_w * C_cnt) * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + (20000 + K_lip + 16000000 * C_prof * ((2 : ℝ) ^ A') + 1) * Y * L ^ (-A) := (by ring)
    refine le_trans hblocksum ?_
    refine le_trans hsum_bound ?_
    have hYc1 : 0 ≤ Y ^ (1 - upperC1 ε) := Real.rpow_nonneg hYpos.le _
    have hY0 : 0 ≤ Y := hYpos.le
    have hLA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
    have hLA2 : 0 ≤ L ^ (A + 2) := Real.rpow_nonneg hLpos.le _
    have hC1 : 52000000 + 14400000000000 + B_w * C_cnt ≤ C1_coef := (by dsimp only [C1_coef]; nlinarith only [hB_w0, hC_cnt_nonneg])
    have hC2 : 20000 + K_lip + 16000000 * C_prof * ((2 : ℝ) ^ A') + 1 ≤ C2_coef := (by dsimp only [C2_coef]; nlinarith only [hK_lip0, hC_prof_nonneg, Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) A'])
    have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hYc1) hLA2
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hY0) hLA
    linarith [e1, e2]
  have hcomplex_eq : (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (((Real.log (m : ℝ) / Real.log (x ^ s) * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / Real.log (x ^ s)))
      = ((∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← hYdef, ← hLdef]
    push_cast
    ring
  have hnorm : ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (((Real.log (m : ℝ) / Real.log (x ^ s) * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / Real.log (x ^ s))‖
      = |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)| := by
    rw [hcomplex_eq, Complex.norm_real, Real.norm_eq_abs, hfilter_eq]
  have hxps : C_ps_raw ≤ x := le_trans hC_ps_ge (le_trans (by linarith : C_ps ≤ C_ps + 2) hx_ps)
  have hps_raw := hC_ps_raw x hxps; have hps : Y ^ (1 - upperC1 ε) ≤ C_ps * Y * Real.log x ^ (-(2 * A + 3)) := (by have h1 := hps_raw; rw [← hs, ← hYdef] at h1; have hcoef1 : (1 : ℝ) ≤ C1_coef := (by dsimp only [C1_coef]; nlinarith only [hB_w0, hC_cnt_nonneg]); have hYc1 : 0 ≤ Y ^ (1 - upperC1 ε) := Real.rpow_nonneg hYpos.le _; have h2 : C1_coef * Y ^ (1 - upperC1 ε) ≤ C_ps_raw * Y * Real.log x ^ (-(2 * A + 3)) := (by simpa [mul_assoc] using h1); have h3 : Y ^ (1 - upperC1 ε) ≤ C1_coef * Y ^ (1 - upperC1 ε) := (by nlinarith only [hcoef1, hYc1]); have hRHSn : 0 ≤ Y * Real.log x ^ (-(2 * A + 3)) := (by positivity); have h4 : C_ps_raw * Y * Real.log x ^ (-(2 * A + 3)) ≤ C_ps * Y * Real.log x ^ (-(2 * A + 3)) := (by apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ps_ge hYpos.le) (Real.rpow_nonneg (by linarith) _)); linarith)
  have hC1final : C1_coef * Y ^ (1 - upperC1 ε) * L ^ (A + 2)
      ≤ (C_ps * C1_coef) * Y * Real.log x ^ (-A) := by
    have h1 : C1_coef * Y ^ (1 - upperC1 ε) ≤ C1_coef * (C_ps * Y * Real.log x ^ (-(2 * A + 3))) := mul_le_mul_of_nonneg_left hps hC1_nonneg
    have h2 : L ^ (A + 2) ≤ Real.log x ^ (A + 2) := Real.rpow_le_rpow (by linarith) hLlogx (by linarith)
    have hlx1 : (1 : ℝ) ≤ Real.log x := (by linarith)
    have hpos1 : 0 ≤ C1_coef * Y ^ (1 - upperC1 ε) := (by positivity)
    calc C1_coef * Y ^ (1 - upperC1 ε) * L ^ (A + 2)
        ≤ (C1_coef * (C_ps * Y * Real.log x ^ (-(2 * A + 3)))) * Real.log x ^ (A + 2) := mul_le_mul h1 h2 (Real.rpow_nonneg hLpos.le _) (by positivity)
      _ = (C_ps * C1_coef) * Y * (Real.log x ^ (-(2 * A + 3)) * Real.log x ^ (A + 2)) := (by ring)
      _ = (C_ps * C1_coef) * Y * Real.log x ^ (-(A + 1)) := (by rw [← Real.rpow_add (by linarith : 0 < Real.log x)]; congr 2; ring)
      _ ≤ (C_ps * C1_coef) * Y * Real.log x ^ (-A) := (by apply mul_le_mul_of_nonneg_left _ (by positivity); exact Real.rpow_le_rpow_of_exponent_le hlx1 (by linarith))
  have hC2final : C2_coef * Y * L ^ (-A) ≤ (C2_coef * ((2 : ℝ) ^ A)) * Y * Real.log x ^ (-A) := by
    have h1 : L ^ (-A) ≤ ((2 : ℝ) ^ A) * Real.log x ^ (-A) := by
      have hL2 : (1 / 2) * Real.log x ≤ L := (by rw [hL_eq]; nlinarith only [hs_half, hxlog]); have h0 : (0 : ℝ) < (1 / 2) * Real.log x := (by linarith)
      have h2 : L ^ (-A) ≤ ((1 / 2) * Real.log x) ^ (-A) := Real.rpow_le_rpow_of_nonpos h0 hL2 (by linarith)
      have h3 : ((1 / 2) * Real.log x) ^ (-A) = ((2 : ℝ) ^ A) * Real.log x ^ (-A) := by
        rw [show (1 / 2) * Real.log x = Real.log x / 2 by ring, Real.div_rpow (by linarith) (by norm_num) (-A)]
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; rw [div_eq_mul_inv, inv_inv]; ring
      linarith [h2, h3]
    calc C2_coef * Y * L ^ (-A) ≤ C2_coef * Y * (((2 : ℝ) ^ A) * Real.log x ^ (-A)) := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (C2_coef * ((2 : ℝ) ^ A)) * Y * Real.log x ^ (-A) := (by ring)
  have hfinal : |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)|
      ≤ C_final * Y * Real.log x ^ (-A) := by
    calc _ ≤ C1_coef * Y ^ (1 - upperC1 ε) * L ^ (A + 2) + C2_coef * Y * L ^ (-A) := hsum_all
      _ ≤ (C_ps * C1_coef) * Y * Real.log x ^ (-A) + (C2_coef * ((2 : ℝ) ^ A)) * Y * Real.log x ^ (-A) := add_le_add hC1final hC2final
      _ ≤ C_final * Y * Real.log x ^ (-A) := (by have hnonneg : 0 ≤ Y * Real.log x ^ (-A) := (by positivity); nlinarith only [hCfinal_ge, hnonneg])
  calc ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ s) * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / Real.log (x ^ s))‖
      = |∑ m ∈ Finset.Ioc Y0 T, (Real.log (m : ℝ) / L * ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) * (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε then 1 else 0)) - d / L)| := hnorm
    _ ≤ C_final * Y * Real.log x ^ (-A) := hfinal
    _ = C_final * x ^ s * Real.log x ^ (-A) := (by rw [hYdef])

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
  exact main_asm h4 h9 hω hz hε hε8 A hA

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
