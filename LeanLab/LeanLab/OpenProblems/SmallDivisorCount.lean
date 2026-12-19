import LeanLab.OpenProblems.P2M_leaf_candidate_count_small

/-!
# Short certificate for the divisor pairing in the small Erdős 273 band

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.

The count of positive divisors below 50000 is at most 100. The pairing test drops the
divisor one, so it counts at most 99. The finite verification uses the factor bounds
from the existing Prove2Me port.
-/

namespace LeanLab.OpenProblems.SmallDivisorCount

open scoped Pointwise
open LeanLab.P2M.LeafCandidateCountSmall.LL_Erdos273Count_Work

private theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul, Finset.mul_def, ← Finset.card_product]
  exact Finset.card_image_le

private def checkDivisorCount : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | p :: ps, c, t =>
    decide (t * 2 ^ Nat.log p (49999 / c) ≤ 100) ||
      (List.range (Nat.log p (49999 / c) + 1)).all fun e =>
        checkDivisorCount ps (c * p ^ e) (t * (e + 1))

private theorem checkDivisorCount_sound {ps : List ℕ} {c r t : ℕ}
    (hPrimes : ∀ q ∈ ps, q.Prime ∧ q ≤ 193) (horder : ps.Pairwise (· < ·))
    (hc : 0 < c) (hr : 0 < r) (hbound : c * r ≤ 49999)
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ r → q ∈ ps ∨ 193 ≤ q)
    (ht : c.divisors.card ≤ t) (hcheck : checkDivisorCount ps c t = true) :
    (c * r).divisors.card ≤ 100 := by
  induction ps generalizing c r t with
  | nil => simp [checkDivisorCount] at hcheck
  | cons p ps ih =>
    obtain ⟨hp, hple⟩ := hPrimes p (by simp)
    have hrough : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q := by
      intro q hq hd
      rcases hfactors q hq hd with hmem | hlarge
      · rcases List.mem_cons.mp hmem with rfl | htail
        · exact le_rfl
        · exact ((List.pairwise_cons.mp horder).1 q htail).le
      · exact hple.trans hlarge
    have hrdiv : r ≤ 49999 / c :=
      (Nat.le_div_iff_mul_le hc).mpr (by simpa [mul_comm] using hbound)
    simp only [checkDivisorCount, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with hsmall | hsplit
    · obtain ⟨k, hpk, hcount⟩ := exists_pow_and_divisors_le r hr hrough
      have hk := Nat.le_log_of_pow_le hp.one_lt (hpk.trans hrdiv)
      exact (card_divisors_mul_le c r).trans
        ((Nat.mul_le_mul ht (hcount.trans (Nat.pow_le_pow_right (by decide) hk))).trans hsmall)
    · obtain ⟨e, u, hnot, hru⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr.ne' p hp.ne_one
      have hupos : 0 < u := by
        by_contra hu
        have hu0 : u = 0 := by omega
        simp [hu0, hr.ne'] at hru
      have hpow : p ^ e ≤ r := by rw [hru]; exact Nat.le_mul_of_pos_right _ hupos
      have he : e ∈ List.range (Nat.log p (49999 / c) + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (hpow.trans hrdiv)))
      have hchild := List.all_eq_true.mp hsplit e he
      have hcu : c * p ^ e * u = c * r := by rw [hru, mul_assoc]
      have hpowCard : (p ^ e).divisors.card = e + 1 := by
        simp [Nat.divisors_prime_pow hp]
      rw [← hcu] at hbound ⊢
      apply ih (fun q hq => hPrimes q (by simp [hq])) (List.pairwise_cons.mp horder).2
        (Nat.mul_pos hc (pow_pos hp.pos _)) hupos hbound _
        ((card_divisors_mul_le c (p ^ e)).trans (by rw [hpowCard]; exact Nat.mul_le_mul_right _ ht))
        hchild
      intro q hq hqu
      have hqr : q ∣ r := by
        rw [hru]
        exact hqu.trans (dvd_mul_left u (p ^ e))
      rcases hfactors q hq hqr with hmem | hlarge
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact (hnot hqu).elim
        · exact Or.inl hmem
      · exact Or.inr hlarge

set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem small_divisors_card_le (n : ℕ) (hn : 0 < n) (hnmax : n < 50000) :
    n.divisors.card ≤ 100 := by
  have hmaxPrime : ∀ q ∈ primes193, q ≤ 193 := by decide +kernel
  have hPrimes : ∀ q ∈ primes193, q.Prime ∧ q ≤ 193 :=
    fun q hq => ⟨primes193_prime q hq, hmaxPrime q hq⟩
  have hfactors : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ primes193 ∨ 193 ≤ q := by
    intro q hq _
    by_cases h : q < 197
    · exact Or.inl (mem_primes193_of_le q (Finset.mem_range.mpr h) hq)
    · exact Or.inr (by omega)
  have hcheck : checkDivisorCount primes193 1 1 = true := by decide +kernel
  have h := checkDivisorCount_sound hPrimes primes193_sorted (by decide : 0 < 1) hn
    (by simpa using Nat.le_of_lt_succ hnmax) hfactors (by simp) hcheck
  simpa using h

theorem divisor_pair_mod_three_bound (N : ℕ) (hN : 0 < N) (hNhi : N < 50000) :
    (let t := Nat.sqrt N
     ∑ m ∈ Finset.Ico 1 (t + 1),
       (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
          + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  let t := Nat.sqrt N
  let range := Finset.Ico 1 (t + 1)
  let A := range.filter (fun m => m ∣ N ∧ m % 3 ≠ 1)
  let B := range.filter (fun m => m ∣ N ∧ t < N / m ∧ (N / m) % 3 ≠ 1)
  let f := fun m : ℕ => N / m
  have hsum :
      (∑ m ∈ range, (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
          + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) = A.card + B.card := by
    dsimp only [A, B]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m ∣ N <;>
      by_cases hresidue : m % 3 ≠ 1 <;>
      by_cases hhigh : t < N / m ∧ (N / m) % 3 ≠ 1 <;>
      simp [hm, hresidue, hhigh]
  have hdisj : Disjoint A (B.image f) := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).2
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd'
    have hgt := (Finset.mem_filter.mp hm).2.2.1
    change N / m < t + 1 at hlt
    omega
  have hinj : Set.InjOn f (B : Set ℕ) := by
    intro d hd e he hde
    have hdvd := (Finset.mem_filter.mp hd).2.1
    have hevd := (Finset.mem_filter.mp he).2.1
    change N / d = N / e at hde
    rw [← Nat.div_div_self hdvd hN.ne', ← Nat.div_div_self hevd hN.ne', hde]
  have hsub : A ∪ B.image f ⊆ N.divisors.erase 1 := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨_, hdiv, hresidue⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hresidue (by decide),
        Nat.mem_divisors.mpr ⟨hdiv, hN.ne'⟩⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨_, hdiv, _, hresidue⟩ := Finset.mem_filter.mp hm
      have hfdvd : f m ∣ N := ⟨m, (Nat.div_mul_cancel hdiv).symm⟩
      exact Finset.mem_erase.mpr ⟨fun h => hresidue (by change f m % 3 = 1; rw [h]),
        Nat.mem_divisors.mpr ⟨hfdvd, hN.ne'⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
    Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hN.ne')] at hcard
  have h100 := small_divisors_card_le N hN hNhi
  change (∑ m ∈ range, _) ≤ 99
  rw [hsum]
  omega

end LeanLab.OpenProblems.SmallDivisorCount
