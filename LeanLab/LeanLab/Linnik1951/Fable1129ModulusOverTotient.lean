/-
Proved twin of the leaf modulus_over_totient491 of
Linnik1951/SPLIT_mixed_pair_repair491, the factor q over phi of q in P0093 page 160
equation 5.5, audit P1122-0033.

Elementary route without Mertens. The ratio q over phi of q is the product of p over
p minus one over the primes p dividing q. The prime 2 gives a factor 2. A finite set of
w odd numbers that are at least 3 has largest element at least 2 w + 1, so by induction
on the largest element the square of the product of p over p minus one over the odd
primes is at most 2 w + 1. Since 2 to the power w is at most q, which is at most N,
w is at most 2 log N, and the bound q at most 5 phi of q times the square root of log N
follows for N above 3.

This file imports only Mathlib. No statement on main is changed.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib

open Finset

/-- Product step for the factor q over phi of q in P0093 page 160 equation 5.5. For a
finite set of odd natural numbers that are at least 3, the square of the product of the
elements is at most 2 w + 1 times the square of the product of the elements less one,
where w is the size of the set. -/
theorem odd_set_prod_sq_le1129 (s : Finset ℕ) :
    (∀ x ∈ s, Odd x ∧ 3 ≤ x) →
      (∏ x ∈ s, (x : ℝ)) ^ 2 ≤ (2 * (s.card : ℝ) + 1) * (∏ x ∈ s, ((x : ℝ) - 1)) ^ 2 := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro h
    have hnot : a ∉ s := fun ha => lt_irrefl a (hlt a ha)
    have hs : ∀ x ∈ s, Odd x ∧ 3 ≤ x := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have ha := h a (Finset.mem_insert_self a s)
    have ih' := ih hs
    -- the size bound: halving is injective on odd numbers
    have hcard : (insert a s).card ≤ (Finset.Icc 1 (a / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun x => x / 2)
      · intro x hx
        have hx' := h x hx
        have hxa : x ≤ a := by
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact le_refl _
          · exact (hlt x hx2).le
        have h3 := hx'.2
        simp only [Finset.coe_Icc, Set.mem_Icc]
        constructor <;> omega
      · intro x hx y hy hxy
        have hx' := (h x hx).1
        have hy' := (h y hy).1
        rcases hx' with ⟨k, hk⟩
        rcases hy' with ⟨l, hl⟩
        simp only at hxy
        omega
    rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc] at hcard
    have hodd := ha.1
    have hbig : 2 * s.card + 3 ≤ a := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hbigR : 2 * (s.card : ℝ) + 3 ≤ (a : ℝ) := by exact_mod_cast hbig
    have hc0 : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    push_cast
    set P : ℝ := ∏ x ∈ s, (x : ℝ) with hP
    set R : ℝ := ∏ x ∈ s, ((x : ℝ) - 1) with hR
    set c : ℝ := (s.card : ℝ) with hc
    -- key scalar inequality
    have key : (a : ℝ) ^ 2 * (2 * c + 1) ≤ (2 * (c + 1) + 1) * ((a : ℝ) - 1) ^ 2 := by
      have ht : 2 * c + 2 ≤ (a : ℝ) - 1 := by linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - 1 - (2 * c + 2))
        (by linarith : (0 : ℝ) ≤ 2 * ((a : ℝ) - 1) + 1), sq_nonneg ((a : ℝ) - 1)]
    have hR2 : (0 : ℝ) ≤ R ^ 2 := sq_nonneg R
    have ha2 : (0 : ℝ) ≤ (a : ℝ) ^ 2 := sq_nonneg _
    calc ((a : ℝ) * P) ^ 2 = (a : ℝ) ^ 2 * P ^ 2 := by ring
      _ ≤ (a : ℝ) ^ 2 * ((2 * c + 1) * R ^ 2) := mul_le_mul_of_nonneg_left ih' ha2
      _ = ((a : ℝ) ^ 2 * (2 * c + 1)) * R ^ 2 := by ring
      _ ≤ ((2 * (c + 1) + 1) * ((a : ℝ) - 1) ^ 2) * R ^ 2 :=
          mul_le_mul_of_nonneg_right key hR2
      _ = (2 * (c + 1) + 1) * (((a : ℝ) - 1) * R) ^ 2 := by ring

/-- Square form of the factor q over phi of q in P0093 page 160 equation 5.5. For every
positive q, the square of q is at most 4 times 2 w + 1 times the square of the totient
of q, where w is the number of odd primes dividing q. -/
theorem modulus_sq_le_totient_sq1129 (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) ^ 2 ≤
      4 * (2 * (((q.primeFactors).erase 2).card : ℝ) + 1) * (q.totient : ℝ) ^ 2 := by
  set S := q.primeFactors with hS
  set s := S.erase 2 with hs
  have hsprop : ∀ x ∈ s, Odd x ∧ 3 ≤ x := by
    intro x hx
    have hx2 : x ≠ 2 := Finset.ne_of_mem_erase hx
    have hxS : x ∈ S := Finset.mem_of_mem_erase hx
    have hp : x.Prime := Nat.prime_of_mem_primeFactors hxS
    have h2 := hp.two_le
    refine ⟨hp.odd_of_ne_two hx2, ?_⟩
    omega
  have hmain := odd_set_prod_sq_le1129 s hsprop
  set P : ℝ := ∏ x ∈ s, (x : ℝ) with hP
  set R : ℝ := ∏ x ∈ s, ((x : ℝ) - 1) with hR
  have hRpos : 0 < R := by
    apply Finset.prod_pos
    intro x hx
    have h3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (hsprop x hx).2
    linarith
  have hPpos : 0 < P := by
    apply Finset.prod_pos
    intro x hx
    have h3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (hsprop x hx).2
    linarith
  -- the totient identity over the reals
  have hid : (q.totient : ℝ) * ∏ p ∈ S, (p : ℝ) = (q : ℝ) * ∏ p ∈ S, ((p : ℝ) - 1) := by
    have h := Nat.totient_mul_prod_primeFactors q
    have h' : ((q.totient * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) =
        ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by rw [h]
    push_cast at h'
    rw [h']
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub hp1]
    simp
  -- split off the prime 2
  have hsplit : (∏ p ∈ S, (p : ℝ)) ≤ 2 * P ∧ (∏ p ∈ S, ((p : ℝ) - 1)) = R := by
    by_cases h2 : 2 ∈ S
    · have e1 := Finset.mul_prod_erase S (fun p : ℕ => (p : ℝ)) h2
      have e2 := Finset.mul_prod_erase S (fun p : ℕ => (p : ℝ) - 1) h2
      constructor
      · rw [← e1]; simp [hP, hs]
      · rw [← e2]; simp only [hR, hs]; norm_num
    · have e : s = S := by rw [hs]; exact Finset.erase_eq_of_notMem h2
      constructor
      · rw [hP, e]; linarith [Finset.prod_nonneg (s := S) (f := fun p : ℕ => (p : ℝ))
          (fun i _ => Nat.cast_nonneg i)]
      · rw [hR, e]
  obtain ⟨h1, h2⟩ := hsplit
  rw [h2] at hid
  have hphi : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hqR : (q : ℝ) * R ≤ 2 * (q.totient : ℝ) * P := by
    rw [← hid]
    calc (q.totient : ℝ) * ∏ p ∈ S, (p : ℝ) ≤ (q.totient : ℝ) * (2 * P) :=
          mul_le_mul_of_nonneg_left h1 hphi
      _ = 2 * (q.totient : ℝ) * P := by ring
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hsq : ((q : ℝ) * R) ^ 2 ≤ (2 * (q.totient : ℝ) * P) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hq0 hRpos.le) hqR 2
  have hR2 : 0 < R ^ 2 := by positivity
  have hfin : (q : ℝ) ^ 2 * R ^ 2 ≤
      (4 * (2 * (s.card : ℝ) + 1) * (q.totient : ℝ) ^ 2) * R ^ 2 := by
    calc (q : ℝ) ^ 2 * R ^ 2 = ((q : ℝ) * R) ^ 2 := by ring
      _ ≤ (2 * (q.totient : ℝ) * P) ^ 2 := hsq
      _ = 4 * (q.totient : ℝ) ^ 2 * P ^ 2 := by ring
      _ ≤ 4 * (q.totient : ℝ) ^ 2 * ((2 * (s.card : ℝ) + 1) * R ^ 2) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = (4 * (2 * (s.card : ℝ) + 1) * (q.totient : ℝ) ^ 2) * R ^ 2 := by ring
  exact le_of_mul_le_mul_right hfin hR2

/-- Size step for the factor q over phi of q in P0093 page 160 equation 5.5. Two to the
power of the number of odd primes dividing q is at most q. -/
theorem two_pow_odd_prime_count_le1129 (q : ℕ) (hq : 1 ≤ q) :
    2 ^ ((q.primeFactors).erase 2).card ≤ q := by
  have h1 : 2 ^ ((q.primeFactors).erase 2).card ≤ 2 ^ (q.primeFactors).card :=
    Nat.pow_le_pow_right (by norm_num) (Finset.card_erase_le)
  have h2 : 2 ^ (q.primeFactors).card ≤ ∏ p ∈ q.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h3 : ∏ p ∈ q.primeFactors, p ≤ q :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  omega

/-- Proved twin of the leaf modulus_over_totient491, audit P1122-0033 of the factor q
over phi of q in P0093 page 160 equation 5.5. For q up to N to the one tenth, q is at
most a constant times the totient of q times the square root of log N. Here the
constant is 5 and N is above 3. -/
theorem modulus_over_totient491_proved :
    ∃ D : ℝ, 0 < D ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        (q : ℝ) ≤ D * (q.totient : ℝ) * Real.sqrt (Real.log N) := by
  refine ⟨5, by norm_num, 3, ?_⟩
  intro N hN q hq hqN
  have hNr : (3 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : (1 : ℝ) < Real.log N := by
    rw [Real.lt_log_iff_exp_lt hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hqle : (q : ℝ) ≤ (N : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (N : ℝ))
      (by norm_num : (1 / 10 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact hqN.trans h
  set w := ((q.primeFactors).erase 2).card with hw
  have hpow : ((2 : ℝ) ^ w) ≤ (N : ℝ) := by
    have h := two_pow_odd_prime_count_le1129 q hq
    have h' : ((2 ^ w : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'.trans hqle
  have hwlog : (w : ℝ) * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ w) hpow
    rwa [Real.log_pow] at h
  have hl2 := Real.log_two_gt_d9
  have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
  have hw2 : (w : ℝ) ≤ 2 * Real.log N := by nlinarith
  have hsq := modulus_sq_le_totient_sq1129 q hq
  have hphi2 : (0 : ℝ) ≤ (q.totient : ℝ) ^ 2 := sq_nonneg _
  have hbound : (q : ℝ) ^ 2 ≤
      (5 * (q.totient : ℝ) * Real.sqrt (Real.log N)) ^ 2 := by
    have e : (5 * (q.totient : ℝ) * Real.sqrt (Real.log N)) ^ 2 =
        25 * Real.log N * (q.totient : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rw [e]
    refine hsq.trans ?_
    apply mul_le_mul_of_nonneg_right _ hphi2
    linarith
  have hrhs : (0 : ℝ) ≤ 5 * (q.totient : ℝ) * Real.sqrt (Real.log N) := by positivity
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg q) hrhs (by norm_num)).mp hbound

#print axioms odd_set_prod_sq_le1129
#print axioms modulus_sq_le_totient_sq1129
#print axioms two_pow_odd_prime_count_le1129
#print axioms modulus_over_totient491_proved
