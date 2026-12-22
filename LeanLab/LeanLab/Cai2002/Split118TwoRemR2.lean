/-
Cai 2002 (P0044), page 603, display 4.11: the elementary bound of R2, the part of the total
remainder of Lemma 1 over the e of E with (e, d) > 1. Burst-20261209, session S2, KEEP GOING
after unit S2-01. AI wrote the Lean code, Claude. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwo
import LeanLab.Cai2002.Split118SieveTwoHuxley

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Every e in E satisfies e < N^{2/3}, for N at least 1. Proved, copied from the endpoint
proof of Split118SieveTwoHuxley. -/
theorem twoR2_e_lt (N : ℕ) (hN1 : (1 : ℝ) ≤ N) (e : ℕ) (he : e ∈ caiE118Two N) :
    0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  simp only [caiE118Two, Finset.mem_filter] at he
  rcases he with ⟨_, p1, _, p2, _, hp1, hp2, heq, _, hp1lt, _, hp2ub, _⟩
  have hp1pos : 0 < p1 := hp1.pos
  have hepos : 0 < e := by
    rw [heq]
    exact Nat.mul_pos hp1pos hp2.pos
  refine ⟨hepos, ?_⟩
  have hNpos : (0 : ℝ) < N := by linarith
  have hp1R : (0 : ℝ) < p1 := by exact_mod_cast hp1pos
  rw [z2] at hp1lt
  have hp1_lt_third : (p1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
    lt_of_lt_of_le hp1lt
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 3.29 : ℝ) ≤ 1 / 3))
  have hmul : (p1 : ℝ) * (N : ℝ) < (N : ℝ) ^ (4 / 3 : ℝ) := by
    have hlt : (p1 : ℝ) * (N : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) :=
      mul_lt_mul_of_pos_right hp1_lt_third hNpos
    have hpow : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add_one hNpos.ne']
      congr 1
      norm_num
    exact hlt.trans_eq hpow
  have hhalf : (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) =
      ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) / p1 := div_nonneg hNpos.le hp1R.le
    have hsq : ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = p1 := by
      rw [← Real.rpow_mul hp1R.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hprod : ((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1) = (p1 : ℝ) * (N : ℝ) := by
      rw [Real.rpow_two]
      field_simp [hp1R.ne']
    calc (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ))
        = ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) := by rw [hsq]
      _ = (((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1)) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (Real.rpow_nonneg hp1R.le _) hnn]
      _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [hprod]
  have hpow : ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul hNpos.le]
    congr 1
    norm_num
  calc (e : ℝ) = (p1 : ℝ) * (p2 : ℝ) := by rw [heq, Nat.cast_mul]
    _ < (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_left hp2ub hp1R
    _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := hhalf
    _ < ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow (mul_nonneg hp1R.le hNpos.le) hmul (by norm_num)
    _ = (N : ℝ) ^ (2 / 3 : ℝ) := hpow

/-- The Li increment of one e in E is at most 4 N^θ / (e log N), by the proved bound
li118_inc_le_H and e below N^{2/3}. Proved. -/
theorem twoR2_inc :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ e ∈ caiE118Two N,
      li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) ≤
        4 * (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log N) := by
  refine ⟨2 ^ 20, fun N hN e he => ?_⟩
  have hNnat : (1 : ℕ) ≤ N := le_trans (by norm_num : 1 ≤ 2 ^ 20) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
  have hNpos : (0 : ℝ) < N := by linarith
  have h2pow : (2 : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) := by
    simp only [Real.rpow_ofNat]
    norm_cast
  obtain ⟨hepos, heN⟩ := twoR2_e_lt N hN1 e he
  have heR : (0 : ℝ) < e := by exact_mod_cast hepos
  have h120eq : ((2 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (20 : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one]
  have h120 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← h120eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow (by norm_num)
  have h95 : (0.95 : ℝ) = 19 / 20 := by norm_num
  rw [h95]
  have hNN : (N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) = N := by
    rw [← Real.rpow_add hNpos, show (19 / 20 : ℝ) + 1 / 20 = 1 by norm_num, Real.rpow_one]
  have hP0 : 0 ≤ (N : ℝ) ^ (19 / 20 : ℝ) := Real.rpow_nonneg hNpos.le _
  have hhalfN : (N : ℝ) ^ (19 / 20 : ℝ) ≤ (N : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have h112 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) :=
    le_trans h120 (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hsplit : (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_add hNpos, show (1 / 4 : ℝ) + 1 / 12 = 1 / 3 by norm_num]
  have h14pos : 0 < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have h23pos : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hN13 : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = N := by
    rw [← Real.rpow_add hNpos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
  -- a ≥ N^{1/4}
  have ha14 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - (N : ℝ) ^ (19 / 20 : ℝ)) / e := by
    rw [le_div_iff₀ heR]
    have h1 : (N : ℝ) ^ (1 / 4 : ℝ) * (e : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left heN.le h14pos.le
    have h2 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) * 2 ≤ N := by
      have h3 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) * 2 ≤
          (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_left h112 (by positivity)
      calc _ ≤ _ := h3
        _ = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by rw [hsplit]; ring
        _ = N := hN13
    nlinarith
  have ha2 : (2 : ℝ) ≤ ((N : ℝ) - (N : ℝ) ^ (19 / 20 : ℝ)) / e := by
    refine le_trans ?_ ha14
    exact le_trans h120 (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hab : ((N : ℝ) - (N : ℝ) ^ (19 / 20 : ℝ)) / e ≤ (N : ℝ) / e :=
    div_le_div_of_nonneg_right (by linarith) heR.le
  have hI := li118_inc_le_H _ _ ha2 hab
  have hlog : Real.log N / 4 ≤ Real.log (((N : ℝ) - (N : ℝ) ^ (19 / 20 : ℝ)) / e) := by
    have := Real.log_le_log h14pos ha14
    rw [Real.log_rpow hNpos] at this
    linarith
  have hN1' : (1 : ℝ) < N := lt_of_lt_of_le (Real.one_lt_rpow (by norm_num) (by norm_num)) h2pow
  have hL : 0 < Real.log N := Real.log_pos hN1'
  have hdiff : (N : ℝ) / e - ((N : ℝ) - (N : ℝ) ^ (19 / 20 : ℝ)) / e =
      (N : ℝ) ^ (19 / 20 : ℝ) / e := by ring
  rw [hdiff] at hI
  refine le_trans hI ?_
  have hq := div_le_div_of_nonneg_left (div_nonneg hP0 heR.le) (by positivity : 0 < Real.log N / 4) hlog
  refine le_trans hq (le_of_eq ?_)
  field_simp

/-- The sum of 1/φ of d over the divisors d of a b, for coprime a and b, is the product of the two
divisor sums. Proved. -/
theorem twoR2_f_mul (a b : ℕ) (hab : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, (1 / (Nat.totient d : ℝ)) =
      (∑ d ∈ a.divisors, (1 / (Nat.totient d : ℝ))) * ∑ d ∈ b.divisors, (1 / (Nat.totient d : ℝ)) := by
  classical
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hab.mul_injOn_divisors,
    Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
  have hdc : Nat.Coprime d e :=
    (hab.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors he)
  simp only
  rw [Nat.totient_mul hdc]
  push_cast
  rw [one_div_mul_one_div]

/-- m over φ of m is at most the sum of 1/φ of d over the divisors d of m. Proved, by induction on
prime powers and coprime products. -/
theorem twoR2_phi_div (m : ℕ) (hm : 0 < m) :
    (m : ℝ) / (Nat.totient m : ℝ) ≤ ∑ d ∈ m.divisors, (1 / (Nat.totient d : ℝ)) := by
  classical
  revert hm
  refine Nat.recOnPosPrimePosCoprime (motive := fun m => 0 < m →
    (m : ℝ) / (Nat.totient m : ℝ) ≤ ∑ d ∈ m.divisors, (1 / (Nat.totient d : ℝ)))
    ?_ ?_ ?_ ?_ m
  · intro p n hp hn _
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [Nat.totient_prime_pow_succ hp, Nat.sum_divisors_prime_pow hp]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1 + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    have hge := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => (1 / (Nat.totient (p ^ i) : ℝ))) hsub (fun i _ _ => by positivity)
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hge
    simp only [pow_zero, pow_one, Nat.totient_one, Nat.totient_prime hp] at hge
    have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_pred hp.pos
    rw [hc] at hge
    refine le_trans (le_of_eq ?_) hge
    push_cast [Nat.cast_pred hp.pos]
    rw [pow_succ]
    field_simp
    ring
  · intro h; exact absurd h (lt_irrefl 0)
  · intro _; simp
  · intro a b ha hb hab iha ihb _
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [Nat.totient_mul hab, twoR2_f_mul a b hab]
    push_cast
    rw [← div_mul_div_comm]
    exact mul_le_mul (iha ha0) (ihb hb0) (by positivity)
      (Finset.sum_nonneg (fun i _ => by positivity))

/-- 1/φ of m is at most 1/m times the sum of 1/φ of d over the divisors d of m. Proved. -/
theorem twoR2_phi_inv (m : ℕ) (hm : 0 < m) :
    (1 / (Nat.totient m : ℝ)) ≤ (1 / (m : ℝ)) * ∑ d ∈ m.divisors, (1 / (Nat.totient d : ℝ)) := by
  have h := twoR2_phi_div m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  calc (1 / (Nat.totient m : ℝ)) = (1 / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Swapping a divisor sum, for nonnegative weights. Proved. -/
theorem twoR2_swap (x : ℕ) (g w : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hw : ∀ k, 0 ≤ w k) :
    ∑ m ∈ Finset.Icc 1 x, w m * ∑ k ∈ m.divisors, g k ≤
      ∑ k ∈ Finset.Icc 1 x, g k * ∑ j ∈ Finset.Icc 1 (x / k), w (k * j) := by
  classical
  calc ∑ m ∈ Finset.Icc 1 x, w m * ∑ k ∈ m.divisors, g k
      = ∑ m ∈ Finset.Icc 1 x, ∑ k ∈ m.divisors, w m * g k := by
        simp_rw [Finset.mul_sum]
    _ = ∑ k ∈ Finset.Icc 1 x, ∑ m ∈ (Finset.Icc 1 x).filter (fun m => k ∣ m), w m * g k := by
        apply Finset.sum_comm'
        intro m k
        simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨h1, h2⟩, hkm, hm0⟩
          have hk1 : 0 < k := Nat.pos_of_dvd_of_pos hkm (by omega)
          have hkm' : k ≤ m := Nat.le_of_dvd (by omega) hkm
          exact ⟨⟨⟨h1, h2⟩, hkm⟩, hk1, by omega⟩
        · rintro ⟨⟨⟨h1, h2⟩, hkm⟩, _⟩
          exact ⟨⟨h1, h2⟩, hkm, by omega⟩
    _ ≤ ∑ k ∈ Finset.Icc 1 x, g k * ∑ j ∈ Finset.Icc 1 (x / k), w (k * j) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 0 < k := (Finset.mem_Icc.mp hk).1
        have hsub : (Finset.Icc 1 x).filter (fun m => k ∣ m) ⊆
            (Finset.Icc 1 (x / k)).image (fun j => k * j) := by
          intro d hd
          rw [Finset.mem_filter, Finset.mem_Icc] at hd
          obtain ⟨⟨h1, h2⟩, j, hj⟩ := hd
          rw [Finset.mem_image]
          refine ⟨j, ?_, hj.symm⟩
          rw [Finset.mem_Icc]
          have hjpos : 0 < j := by
            rcases Nat.eq_zero_or_pos j with h | h
            · subst h; simp at hj; omega
            · exact h
          refine ⟨hjpos, ?_⟩
          rw [Nat.le_div_iff_mul_le hk1]
          calc j * k = d := by rw [hj, mul_comm]
            _ ≤ x := h2
        have hinj : Set.InjOn (fun j => k * j) (↑(Finset.Icc 1 (x / k)) : Set ℕ) := by
          intro a _ b _ h
          exact Nat.eq_of_mul_eq_mul_left hk1 h
        have h1 : ∑ m ∈ (Finset.Icc 1 x).filter (fun m => k ∣ m), w m ≤
            ∑ j ∈ Finset.Icc 1 (x / k), w (k * j) := by
          calc _ ≤ ∑ m ∈ (Finset.Icc 1 (x / k)).image (fun j => k * j), w m :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
            _ = _ := Finset.sum_image hinj
        calc ∑ m ∈ (Finset.Icc 1 x).filter (fun m => k ∣ m), w m * g k
            = g k * ∑ m ∈ (Finset.Icc 1 x).filter (fun m => k ∣ m), w m := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun m _ => mul_comm _ _)
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (hg k)

/-- The harmonic sum up to x is at most 1 plus log x. Proved. -/
theorem twoR2_harm (x : ℕ) : ∑ j ∈ Finset.Icc 1 x, (1 / (j : ℝ)) ≤ 1 + Real.log x := by
  have h2 : ∑ e ∈ Finset.Icc 1 x, (1 / (e : ℝ)) = ((harmonic x : ℚ) : ℝ) := by
    have : Finset.Icc 1 x = Finset.Ico 1 (x + 1) := rfl
    rw [this, Finset.sum_Ico_eq_sum_range]
    simp [harmonic]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm]
  have h3 := harmonic_le_one_add_log x
  have h4 : ((harmonic x : ℚ) : ℝ) ≤ 1 + Real.log x := by exact_mod_cast h3
  linarith

/-- The sum of 1/j squared over j up to n is at most 2. Proved, from the Mathlib bound. -/
theorem twoR2_sq (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, (1 / ((j : ℝ) ^ 2)) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
  have hI : Finset.Icc 1 n = Finset.Ioo 0 (n + 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [hI]
  simp only [one_div]
  norm_num at h
  exact h

/-- The sum of 1 over k times φ of k, over k up to x, is at most 4. Proved. -/
theorem twoR2_A (x : ℕ) : ∑ k ∈ Finset.Icc 1 x, (1 / ((k : ℝ) * (Nat.totient k : ℝ))) ≤ 4 := by
  classical
  have s1 : ∑ k ∈ Finset.Icc 1 x, (1 / ((k : ℝ) * (Nat.totient k : ℝ))) ≤
      ∑ k ∈ Finset.Icc 1 x, (1 / ((k : ℝ) ^ 2)) * ∑ d ∈ k.divisors, (1 / (Nat.totient d : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    have h := twoR2_phi_inv k hk1
    calc 1 / ((k : ℝ) * (Nat.totient k : ℝ)) = (1 / (k : ℝ)) * (1 / (Nat.totient k : ℝ)) := by
          rw [one_div_mul_one_div]
      _ ≤ (1 / (k : ℝ)) * ((1 / (k : ℝ)) * ∑ d ∈ k.divisors, (1 / (Nat.totient d : ℝ))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  refine le_trans s1 (le_trans (twoR2_swap x (fun k => 1 / (Nat.totient k : ℝ))
    (fun m => 1 / ((m : ℝ) ^ 2)) (fun k => by positivity) (fun m => by positivity)) ?_)
  have s2 : ∀ j ∈ Finset.Icc 1 x, (1 / (Nat.totient j : ℝ)) *
      ∑ t ∈ Finset.Icc 1 (x / j), (1 / (((j * t : ℕ) : ℝ) ^ 2)) ≤ 2 * (1 / ((j : ℝ) ^ 2)) := by
    intro j hj
    have hj1 : 0 < j := (Finset.mem_Icc.mp hj).1
    have hphi : (1 : ℝ) ≤ (Nat.totient j : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hj1
    have hle1 : (1 / (Nat.totient j : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hphi
    have hT : ∑ t ∈ Finset.Icc 1 (x / j), (1 / (((j * t : ℕ) : ℝ) ^ 2)) =
        (1 / ((j : ℝ) ^ 2)) * ∑ t ∈ Finset.Icc 1 (x / j), (1 / ((t : ℝ) ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast
      rw [mul_pow, one_div_mul_one_div]
    have hT0 : 0 ≤ ∑ t ∈ Finset.Icc 1 (x / j), (1 / (((j * t : ℕ) : ℝ) ^ 2)) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    calc (1 / (Nat.totient j : ℝ)) * ∑ t ∈ Finset.Icc 1 (x / j), (1 / (((j * t : ℕ) : ℝ) ^ 2))
        ≤ 1 * ∑ t ∈ Finset.Icc 1 (x / j), (1 / (((j * t : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hle1 hT0
      _ = (1 / ((j : ℝ) ^ 2)) * ∑ t ∈ Finset.Icc 1 (x / j), (1 / ((t : ℝ) ^ 2)) := by
          rw [one_mul, hT]
      _ ≤ (1 / ((j : ℝ) ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left (twoR2_sq _) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ j ∈ Finset.Icc 1 x, 2 * (1 / ((j : ℝ) ^ 2)) := Finset.sum_le_sum s2
    _ = 2 * ∑ j ∈ Finset.Icc 1 x, (1 / ((j : ℝ) ^ 2)) := by rw [Finset.mul_sum]
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (twoR2_sq x) (by norm_num)
    _ = 4 := by norm_num

/-- The harmonic type bound for the totient: the sum of 1/φ of m over m up to x is at most
4 times 1 plus log x. Elementary, via m over φ of m at most the sum of 1/φ of d over the
divisors d of m. Proved by an AI, Claude. -/
theorem leaf118Two_R2_phisum :
    ∃ C : ℝ, ∀ x : ℕ, ∑ m ∈ Finset.Icc 1 x, (1 / (Nat.totient m : ℝ)) ≤
      C * (1 + Real.log x) := by
  classical
  refine ⟨4, fun x => ?_⟩
  have hlog : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have s1 : ∑ m ∈ Finset.Icc 1 x, (1 / (Nat.totient m : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 x, (1 / (m : ℝ)) * ∑ k ∈ m.divisors, (1 / (Nat.totient k : ℝ)) :=
    Finset.sum_le_sum fun m hm => twoR2_phi_inv m (Finset.mem_Icc.mp hm).1
  refine le_trans s1 (le_trans (twoR2_swap x (fun k => 1 / (Nat.totient k : ℝ))
    (fun m => 1 / (m : ℝ)) (fun k => by positivity) (fun m => by positivity)) ?_)
  have s3 : ∀ k ∈ Finset.Icc 1 x, (1 / (Nat.totient k : ℝ)) *
      ∑ j ∈ Finset.Icc 1 (x / k), (1 / (((k * j : ℕ) : ℝ))) ≤
      (1 / ((k : ℝ) * (Nat.totient k : ℝ))) * (1 + Real.log x) := by
    intro k hk
    have hk1 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    have hH : ∑ j ∈ Finset.Icc 1 (x / k), (1 / (j : ℝ)) ≤ 1 + Real.log x :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.div_le_self x k)) (fun i _ _ => by positivity))
        (twoR2_harm x)
    have hE : ∑ j ∈ Finset.Icc 1 (x / k), (1 / (((k * j : ℕ) : ℝ))) =
        (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (x / k), (1 / (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [one_div_mul_one_div]
    rw [hE]
    calc (1 / (Nat.totient k : ℝ)) * ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (x / k), (1 / (j : ℝ)))
        ≤ (1 / (Nat.totient k : ℝ)) * ((1 / (k : ℝ)) * (1 + Real.log x)) := by
          gcongr
      _ = _ := by
          field_simp
  calc _ ≤ ∑ k ∈ Finset.Icc 1 x, (1 / ((k : ℝ) * (Nat.totient k : ℝ))) * (1 + Real.log x) :=
        Finset.sum_le_sum s3
    _ = (∑ k ∈ Finset.Icc 1 x, (1 / ((k : ℝ) * (Nat.totient k : ℝ)))) * (1 + Real.log x) := by
        rw [Finset.sum_mul]
    _ ≤ 4 * (1 + Real.log x) := mul_le_mul_of_nonneg_right (twoR2_A x) (by linarith)

/-- For a prime p, the sum of 1/φ of d over d up to x divisible by p is at most 1/(p-1) times
the sum of 1/φ of m over m up to x. Proved, from φ of p m at least p - 1 times φ of m. -/
theorem twoR2_dvd_sum (p : ℕ) (hp : p.Prime) (x : ℕ) :
    ∑ d ∈ (Finset.Icc 1 x).filter (fun d => p ∣ d), (1 / (Nat.totient d : ℝ)) ≤
      (1 / ((p - 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc 1 x, (1 / (Nat.totient m : ℝ)) := by
  classical
  have hp0 : 0 < p := hp.pos
  have hsub : (Finset.Icc 1 x).filter (fun d => p ∣ d) ⊆
      (Finset.Icc 1 x).image (fun m => p * m) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨h1, h2⟩, k, hk⟩ := hd
    rw [Finset.mem_image]
    refine ⟨k, ?_, hk.symm⟩
    rw [Finset.mem_Icc]
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hk; omega
      · exact h
    refine ⟨hkpos, ?_⟩
    calc k ≤ p * k := Nat.le_mul_of_pos_left k hp0
      _ = d := hk.symm
      _ ≤ x := h2
  have hinj : Set.InjOn (fun m => p * m) (↑(Finset.Icc 1 x) : Set ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp0 h
  calc ∑ d ∈ (Finset.Icc 1 x).filter (fun d => p ∣ d), (1 / (Nat.totient d : ℝ))
      ≤ ∑ d ∈ (Finset.Icc 1 x).image (fun m => p * m), (1 / (Nat.totient d : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = ∑ m ∈ Finset.Icc 1 x, (1 / (Nat.totient (p * m) : ℝ)) :=
        Finset.sum_image hinj
    _ ≤ ∑ m ∈ Finset.Icc 1 x, (1 / ((p - 1 : ℕ) : ℝ)) * (1 / (Nat.totient m : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hphim : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
        have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
        have hge : (p - 1) * Nat.totient m ≤ Nat.totient (p * m) := by
          by_cases hd : p ∣ m
          · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
            exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
          · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
        have hgeR : (((p - 1 : ℕ) : ℝ)) * (Nat.totient m : ℝ) ≤ (Nat.totient (p * m) : ℝ) := by
          exact_mod_cast hge
        have hpos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) * (Nat.totient m : ℝ) := by
          have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp1
          have : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast hphim
          positivity
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le hpos hgeR
    _ = _ := by rw [Finset.mul_sum]

/-- The d side of display 4.11, from the totient sum leaf. For one e in E, the sum over squarefree
d up to D coprime to N with e and d not coprime of 1/φ of d is at most K times 1 plus log N,
divided by N^{1/11}. A prime factor q of e with q at least N^{1/11} divides d. Proved from
leaf118Two_R2_phisum. -/
theorem leaf118Two_R2_dsum (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N → ∀ e ∈ caiE118Two N,
      ∑ d ∈ ((Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
          (fun d => Squarefree d ∧ Nat.Coprime d N)).filter (fun d => ¬ Nat.Coprime e d),
        (1 / (Nat.totient d : ℝ)) ≤
        K * ((1 + Real.log N) / (N : ℝ) ^ (1 / 11 : ℝ)) := by
  classical
  obtain ⟨C, hC⟩ := leaf118Two_R2_phisum
  refine ⟨4 * max C 0, 3, fun N _ hN e he => ?_⟩
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hP : (0 : ℝ) < (N : ℝ) ^ (1 / 11 : ℝ) := Real.rpow_pos_of_pos hNpos _
  set x := ⌊caiD118Two N 0.95 B⌋₊ with hx
  have hxN : x ≤ N := by
    have hD : caiD118Two N 0.95 B ≤ (N : ℝ) := by
      unfold caiD118Two
      have hlb : (1 : ℝ) ≤ Real.log N ^ B := Real.one_le_rpow hL hB.le
      have h1 : (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h1
      calc _ ≤ (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) := div_le_self (Real.rpow_nonneg hNpos.le _) hlb
        _ ≤ N := h1
    have h2 : (x : ℝ) ≤ N := le_trans (Nat.floor_le (by
      unfold caiD118Two
      have := Real.rpow_nonneg hNpos.le ((0.95 : ℝ) - 1 / 2)
      have : 0 ≤ Real.log N ^ B := Real.rpow_nonneg (by linarith) _
      positivity)) hD
    exact_mod_cast h2
  have hlogx : Real.log x ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · rw [h0]; simp; linarith
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hxN)
  have hT : ∑ m ∈ Finset.Icc 1 x, (1 / (Nat.totient m : ℝ)) ≤ max C 0 * (1 + Real.log N) := by
    refine le_trans (hC x) ?_
    have h1 : C * (1 + Real.log x) ≤ max C 0 * (1 + Real.log x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by
        have : 0 ≤ Real.log x := Real.log_natCast_nonneg x
        linarith)
    have h2 : max C 0 * (1 + Real.log x) ≤ max C 0 * (1 + Real.log N) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    linarith
  have hT0 : 0 ≤ ∑ m ∈ Finset.Icc 1 x, (1 / (Nat.totient m : ℝ)) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  -- primes of e
  have he' := he
  simp only [caiE118Two, Finset.mem_filter] at he'
  obtain ⟨_, p1, _, p2, _, hp1, hp2, heq, h1a, h1b, h2a, h2b, _⟩ := he'
  have hz12 : z1 N ≤ z2 N := by
    unfold z1 z2
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hq1 : (N : ℝ) ^ (1 / 11 : ℝ) ≤ p1 := h1a
  have hq2 : (N : ℝ) ^ (1 / 11 : ℝ) ≤ p2 := le_trans (le_trans hz12 h2a) le_rfl
  -- per prime bound
  have hprime : ∀ p : ℕ, p.Prime → (N : ℝ) ^ (1 / 11 : ℝ) ≤ p →
      ∑ d ∈ (Finset.Icc 1 x).filter (fun d => p ∣ d), (1 / (Nat.totient d : ℝ)) ≤
        2 * max C 0 * ((1 + Real.log N) / (N : ℝ) ^ (1 / 11 : ℝ)) := by
    intro p hpp hpq
    refine le_trans (twoR2_dvd_sum p hpp x) ?_
    have hp2' : 2 ≤ p := hpp.two_le
    have hpR : (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) := hpq
    have hcast : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
      have : p ≤ 2 * (p - 1) := by omega
      exact_mod_cast this
    have hp1pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      have : 1 ≤ p - 1 := by omega
      exact_mod_cast this
    have hinv : 1 / ((p - 1 : ℕ) : ℝ) ≤ 2 / (N : ℝ) ^ (1 / 11 : ℝ) := by
      rw [div_le_div_iff₀ hp1pos hP]
      nlinarith
    calc 1 / ((p - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Icc 1 x, (1 / (Nat.totient m : ℝ))
        ≤ (2 / (N : ℝ) ^ (1 / 11 : ℝ)) * (max C 0 * (1 + Real.log N)) :=
          mul_le_mul hinv hT hT0 (by positivity)
      _ = _ := by field_simp
  have hnc : ((Finset.Icc 1 x).filter (fun d => Squarefree d ∧ Nat.Coprime d N)).filter
      (fun d => ¬ Nat.Coprime e d) ⊆
      (Finset.Icc 1 x).filter (fun d => p1 ∣ d) ∪ (Finset.Icc 1 x).filter (fun d => p2 ∣ d) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_union] at hd ⊢
    obtain ⟨⟨hd1, _⟩, hd2⟩ := hd
    rw [heq, Nat.coprime_mul_iff_left, hp1.coprime_iff_not_dvd, hp2.coprime_iff_not_dvd] at hd2
    by_cases h : p1 ∣ d
    · exact Or.inl ⟨hd1, h⟩
    · right
      refine ⟨hd1, ?_⟩
      by_contra h'
      exact hd2 ⟨h, h'⟩
  have hu := Finset.sum_union_inter (s₁ := (Finset.Icc 1 x).filter (fun d => p1 ∣ d))
    (s₂ := (Finset.Icc 1 x).filter (fun d => p2 ∣ d)) (f := fun d => (1 / (Nat.totient d : ℝ)))
  have hi0 : 0 ≤ ∑ d ∈ (Finset.Icc 1 x).filter (fun d => p1 ∣ d) ∩
      (Finset.Icc 1 x).filter (fun d => p2 ∣ d), (1 / (Nat.totient d : ℝ)) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  have hA := hprime p1 hp1 hq1
  have hB' := hprime p2 hp2 hq2
  calc _ ≤ ∑ d ∈ (Finset.Icc 1 x).filter (fun d => p1 ∣ d) ∪
        (Finset.Icc 1 x).filter (fun d => p2 ∣ d), (1 / (Nat.totient d : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hnc (fun i _ _ => by positivity)
    _ ≤ _ := by linarith

/-- The reciprocal sum over E is at most 1 + log N, since E lies in 1 .. N. Proved. -/
theorem twoR2_recip_sum (N : ℕ) :
    ∑ e ∈ caiE118Two N, (1 / (e : ℝ)) ≤ 1 + Real.log N := by
  classical
  have hsub : caiE118Two N ⊆ Finset.Icc 1 N := by
    intro e he
    simp only [caiE118Two, Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨hlt, p1, _, p2, _, hp1, hp2, heq, _⟩ := he
    have : 0 < e := by rw [heq]; exact Nat.mul_pos hp1.pos hp2.pos
    simp only [Finset.mem_Icc]
    omega
  have h1 : ∑ e ∈ caiE118Two N, (1 / (e : ℝ)) ≤ ∑ e ∈ Finset.Icc 1 N, (1 / (e : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  have h2 : ∑ e ∈ Finset.Icc 1 N, (1 / (e : ℝ)) = ((harmonic N : ℚ) : ℝ) := by
    have : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
    rw [this, Finset.sum_Ico_eq_sum_range]
    simp [harmonic]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm]
  have h3 := harmonic_le_one_add_log N
  have h4 : ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log N := by exact_mod_cast h3
  linarith

/-- LEAF: Cai 2002 page 603, display 4.11. The sum over squarefree d up to D coprime to N of
1/φ(d) times the Li increment mass of the e in E with (e, d) > 1 is at most K N^{10/11} log² N.
Elementary: (e, d) > 1 forces a prime factor of e, at least N^{1/11}, to divide d; then
sum over a of 1/a in blocks and sum of 1/φ(d) over d up to D/m at most log. Class MEDIUM. -/
theorem leaf118Two_R2_bound (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
          (fun d => Squarefree d ∧ Nat.Coprime d N),
        (1 / (Nat.totient d : ℝ)) *
          ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        K * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  classical
  obtain ⟨N1, h1⟩ := twoR2_inc
  obtain ⟨C, N2, h2⟩ := leaf118Two_R2_dsum B hB
  refine ⟨16 * max C 0, max (max N1 N2) 3, fun N hNe hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < Real.log N := by linarith
  have hP : (0 : ℝ) < (N : ℝ) ^ (1 / 11 : ℝ) := Real.rpow_pos_of_pos hNpos _
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set Dset := (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
          (fun d => Squarefree d ∧ Nat.Coprime d N) with hDset
  have step1 : ∑ d ∈ Dset, (1 / (Nat.totient d : ℝ)) *
          ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) =
      ∑ e ∈ caiE118Two N,
        (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) *
          ∑ d ∈ Dset.filter (fun d => ¬ Nat.Coprime e d), (1 / (Nat.totient d : ℝ)) := by
    calc _ = ∑ d ∈ Dset, ∑ e ∈ caiE118Two N, if ¬ Nat.Coprime e d then
              (1 / (Nat.totient d : ℝ)) *
              (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) else 0 := by
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ e ∈ caiE118Two N, ∑ d ∈ Dset, if ¬ Nat.Coprime e d then
              (1 / (Nat.totient d : ℝ)) *
              (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) else 0 :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.mul_sum, Finset.sum_filter (fun d => ¬ Nat.Coprime e d)]
          apply Finset.sum_congr rfl
          intro d _
          split_ifs <;> simp [mul_comm]
  rw [step1]
  set M : ℝ := 4 * C' * ((N : ℝ) ^ (0.95 : ℝ) / (N : ℝ) ^ (1 / 11 : ℝ)) *
    ((1 + Real.log N) / Real.log N) with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg hNpos.le _
    rw [hM]; positivity
  have hterm : ∀ e ∈ caiE118Two N,
      (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) *
        ∑ d ∈ Dset.filter (fun d => ¬ Nat.Coprime e d), (1 / (Nat.totient d : ℝ)) ≤
      M * (1 / (e : ℝ)) := by
    intro e he
    have hepos : (0 : ℝ) < e := by
      simp only [caiE118Two, Finset.mem_filter] at he
      obtain ⟨_, p1, _, p2, _, hp1, hp2, heq, _⟩ := he
      rw [heq]; exact_mod_cast Nat.mul_pos hp1.pos hp2.pos
    have hi := h1 N hN1 e he
    have hs := h2 N hNe hN2 e he
    have hS0 : 0 ≤ ∑ d ∈ Dset.filter (fun d => ¬ Nat.Coprime e d), (1 / (Nat.totient d : ℝ)) :=
      Finset.sum_nonneg (fun d _ => by positivity)
    have hX : 0 ≤ (1 + Real.log N) / (N : ℝ) ^ (1 / 11 : ℝ) := by positivity
    have hs' : ∑ d ∈ Dset.filter (fun d => ¬ Nat.Coprime e d), (1 / (Nat.totient d : ℝ)) ≤
        C' * ((1 + Real.log N) / (N : ℝ) ^ (1 / 11 : ℝ)) :=
      le_trans hs (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
    have hEq : 4 * (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log N) *
        (C' * ((1 + Real.log N) / (N : ℝ) ^ (1 / 11 : ℝ))) = M * (1 / (e : ℝ)) := by
      rw [hM]; field_simp
    have hA0 : 0 ≤ 4 * (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log N) := by
      have : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg hNpos.le _
      positivity
    have hMe : 0 ≤ M * (1 / (e : ℝ)) := by positivity
    rcases le_total (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) 0 with hn | hp
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hn hS0) hMe
    · calc _ ≤ 4 * (N : ℝ) ^ (0.95 : ℝ) / ((e : ℝ) * Real.log N) *
            (C' * ((1 + Real.log N) / (N : ℝ) ^ (1 / 11 : ℝ))) :=
            mul_le_mul hi hs' hS0 hA0
        _ = _ := hEq
  have hsum := twoR2_recip_sum N
  have hT : (N : ℝ) ^ (0.95 : ℝ) / (N : ℝ) ^ (1 / 11 : ℝ) ≤ (N : ℝ) ^ (10 / 11 : ℝ) := by
    rw [div_le_iff₀ hP, ← Real.rpow_add hNpos]
    calc (N : ℝ) ^ (0.95 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := by norm_num
  have hT0 : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / (N : ℝ) ^ (1 / 11 : ℝ) := by
    have : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg hNpos.le _
    positivity
  have hq : (1 + Real.log N) ^ 2 / Real.log N ≤ 4 * Real.log N ^ 2 := by
    rw [div_le_iff₀ hLpos]
    nlinarith [sq_nonneg (Real.log N), mul_pos hLpos hLpos]
  calc _ ≤ ∑ e ∈ caiE118Two N, M * (1 / (e : ℝ)) := Finset.sum_le_sum hterm
    _ = M * ∑ e ∈ caiE118Two N, (1 / (e : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ M * (1 + Real.log N) := mul_le_mul_of_nonneg_left hsum hM0
    _ = 4 * C' * ((N : ℝ) ^ (0.95 : ℝ) / (N : ℝ) ^ (1 / 11 : ℝ)) *
          ((1 + Real.log N) ^ 2 / Real.log N) := by rw [hM]; field_simp
    _ ≤ 4 * C' * ((N : ℝ) ^ (10 / 11 : ℝ)) * (4 * Real.log N ^ 2) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hT (by positivity)
          · exact hq
          · positivity
          · positivity
    _ = 16 * C' * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by ring

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.twoR2_dvd_sum
#print axioms LeanLab.Cai2002.leaf118Two_R2_phisum
#print axioms LeanLab.Cai2002.twoR2_e_lt
#print axioms LeanLab.Cai2002.twoR2_inc
#print axioms LeanLab.Cai2002.leaf118Two_R2_dsum
#print axioms LeanLab.Cai2002.twoR2_recip_sum
#print axioms LeanLab.Cai2002.leaf118Two_R2_bound
