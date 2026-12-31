/-
Johnston and Starichkova, P0019: Proposition 5.6 arithmetic and Theorem 1.4 under GRH, printed
with K = 31. Unit U-0343, run 20261017T1803Z-21479; moved from the arXiv v2 constants to the
journal version, Acta Math. Hungar. 177 (2025) 163-192, 2026-12-31, run 20261231T1124Z-29478.
Journal p. 184, Corollary 5.5: (log X₃, L) = (152, 20), (110, 14) or (104, 12). Journal p. 188,
proof of Theorem 1.4: X₂ = exp exp 5.077, M - 1 = 17, and K by range
  exp 152 ≤ N < X₂, first 21 primes removed: 31, `K21_eq_31`;
  exp 110 ≤ N < exp 152, first 15 removed: 31, `K15_eq_31`;
  exp 104 ≤ N < exp 110, first 13 removed: 24, `K13_eq_24`;
  N < exp 104, Lemma 3.5: 25, `K6_eq_25`.
All four recompute exactly. arXiv v3 p. 18 and 21 prints (149, 20) or (104, 12) instead, with the
same X₂, 31, 31 and 25; those v3 ranges are recomputed in Novelty1602.lean.
Theorem 1.4 is assembled here from cited inputs; it is CONDITIONAL ON those inputs, which carry
GRH, not PROVED. The case (104, 12) is not needed: Lemma 3.5 below exp 110 gives 26.
`K22_eq_32`, `K15_eq_32`, `K6_eq_26` are about the superseded v2 ranges only.
AI-written Lean code, Claude, 2026-10-17 and 2026-12-31. Checked only by the Lean kernel.
-/
import Mathlib
import LeanLab.JohnstonStarichkova.Lemma34

namespace LeanLab.JohnstonStarichkova

open Finset Nat

/-- Primes at least `b`. -/
def Pge (b p : ℕ) : Prop := p.Prime ∧ b ≤ p

instance (b : ℕ) : DecidablePred (Pge b) := fun p => by unfold Pge; infer_instance

theorem Pge_infinite (b : ℕ) : (Set.ofPred (Pge b)).Infinite := by
  refine (Nat.infinite_setOf_prime.diff (Set.finite_lt_nat b)).mono ?_
  intro p hp
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_lt] at hp
  exact ⟨hp.1, hp.2⟩

theorem prod_nth_le_ge (b : ℕ) (S : Finset ℕ) (hS : ∀ s ∈ S, Pge b s) :
    ∏ i ∈ range S.card, nth (Pge b) i ≤ ∏ s ∈ S, s := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [card_insert_of_notMem ha, prod_range_succ, prod_insert ha]
    have ih' := ih (fun x hx => hS x (mem_insert_of_mem hx))
    have hPa : Pge b a := hS a (mem_insert_self a s)
    have hcard : s.card ≤ count (Pge b) a := by
      rw [count_eq_card_filter_range]
      apply card_le_card
      intro x hx
      simp only [mem_filter, mem_range]
      exact ⟨hlt x hx, hS x (mem_insert_of_mem hx)⟩
    have hnth : nth (Pge b) s.card ≤ a :=
      calc nth (Pge b) s.card ≤ nth (Pge b) (count (Pge b) a) :=
            nth_monotone (Pge_infinite b) hcard
        _ = a := nth_count hPa
    rw [mul_comm]
    exact Nat.mul_le_mul hnth ih'

/-- The primes from p_{L+1} on, re-indexed. -/
theorem nth_Pge (L i : ℕ) : nth (Pge (nth Nat.Prime L)) i = nth Nat.Prime (i + L) := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime
  set b := nth Nat.Prime L with hb
  set q := nth Nat.Prime (i + L) with hqdef
  have hq : q.Prime := nth_mem_of_infinite hinf _
  have hbq : b ≤ q := nth_monotone hinf (by omega)
  have hcb : count Nat.Prime b = L := count_nth_of_infinite hinf L
  have hcq : count Nat.Prime q = i + L := count_nth_of_infinite hinf _
  have h0 : count (Pge b) b = 0 := by
    rw [count_eq_card_filter_range, Finset.card_eq_zero, filter_eq_empty_iff]
    intro x hx hp
    simp only [mem_range] at hx
    exact absurd hp.2 (by omega)
  have hs1 := count_add (p := Nat.Prime) b (q - b)
  have hs2 := count_add (p := Pge b) b (q - b)
  have heq : count (fun k => Pge b (b + k)) (q - b) = count (fun k => Nat.Prime (b + k)) (q - b) :=
    count_congr' (fun k => ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩) _
  have hbq' : b + (q - b) = q := by omega
  rw [hbq'] at hs1 hs2
  have hc : count (Pge b) q = i := by omega
  calc nth (Pge b) i = nth (Pge b) (count (Pge b) q) := by rw [hc]
    _ = q := nth_count ⟨hq, hbq⟩

/-- Generic core: square-free η < X coprime to c, every prime below b dividing c. -/
theorem length_le_of_prod_ge {η X k b c : ℕ} (hbc : ∀ s, s.Prime → s < b → s ∣ c)
    (hsq : Squarefree η) (hcop : Nat.Coprime η c) (hηX : η < X)
    (hk : X ≤ ∏ i ∈ range (k + 1), nth (Pge b) i) : η.primeFactorsList.length ≤ k := by
  by_contra hcon
  push_neg at hcon
  have h0 : η ≠ 0 := by rintro rfl; exact not_squarefree_zero hsq
  have hnd := (squarefree_iff_nodup_primeFactorsList h0).mp hsq
  have hcard : η.primeFactorsList.toFinset.card = η.primeFactorsList.length :=
    List.toFinset_card_of_nodup hnd
  have hprod : ∏ s ∈ η.primeFactorsList.toFinset, s = η := by
    rw [List.prod_toFinset _ hnd]; simp [Nat.prod_primeFactorsList h0]
  have hS : ∀ s ∈ η.primeFactorsList.toFinset, Pge b s := by
    intro s hs
    have hs' := List.mem_toFinset.mp hs
    have hp := Nat.prime_of_mem_primeFactorsList hs'
    have hd := Nat.dvd_of_mem_primeFactorsList hs'
    refine ⟨hp, ?_⟩
    by_contra hlt
    push_neg at hlt
    have h1 := Nat.dvd_gcd hd (hbc s hp hlt)
    rw [Nat.Coprime.gcd_eq_one hcop] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have h1 : ∏ i ∈ range (k + 1), nth (Pge b) i ≤
      ∏ i ∈ range η.primeFactorsList.toFinset.card, nth (Pge b) i := by
    apply prod_le_prod_of_subset_of_one_le'
    · exact range_subset_range.mpr (by omega)
    · intro i _ _
      exact (nth_mem_of_infinite (Pge_infinite b) i).1.one_lt.le
  have h2 := prod_nth_le_ge b _ hS
  rw [hprod] at h2
  omega

/-! ### Numbers -/

theorem exp_lt_of_nat {P n : ℕ} (hn : 0 < n) (h : 27182818286 ^ n < P * 10 ^ (10 * n)) :
    Real.exp n < P := by
  have he : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  have h1 : Real.exp 1 ^ n < ((27182818286 : ℝ) / 10 ^ 10) ^ n := by
    apply pow_lt_pow_left₀ _ (Real.exp_pos 1).le hn.ne'
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  rw [he]
  refine h1.trans ?_
  rw [div_pow, div_lt_iff₀ (by positivity), ← pow_mul]
  exact_mod_cast h

theorem lt_exp_of_nat {P n : ℕ} (hn : 0 < n) (h : P * 10 ^ (10 * n) < 27182818283 ^ n) :
    (P : ℝ) < Real.exp n := by
  have he : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  have h1 : ((27182818283 : ℝ) / 10 ^ 10) ^ n < Real.exp 1 ^ n := by
    apply pow_lt_pow_left₀ _ (by positivity) hn.ne'
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  rw [he]
  refine lt_trans ?_ h1
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_mul]
  exact_mod_cast h

/-- The GRH section's X₂ = exp(exp 5.077), proof of Theorem 1.4, v3 p. 21, journal p. 188. -/
noncomputable def X2G : ℝ := Real.exp (Real.exp 5.077)

/-- The superseded X₂ = exp(exp 5.087) of arXiv v2, kept only for `K22_eq_32`. -/
noncomputable def X2Gv2 : ℝ := Real.exp (Real.exp 5.087)

theorem exp_077_le : Real.exp 0.077 ≤ 1.08005 := by
  have h := Real.exp_bound' (x := 0.077) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_077_ge : 1.08004 ≤ Real.exp 0.077 := by
  have h := Real.sum_le_exp_of_nonneg (x := 0.077) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp5077_eq : Real.exp 5.077 = Real.exp 1 ^ 5 * Real.exp 0.077 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num

theorem exp5077_lt : Real.exp 5.077 < 160.6 := by
  rw [exp5077_eq]
  have h3 : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr; exact Real.exp_one_lt_d9
  calc Real.exp 1 ^ 5 * Real.exp 0.077 ≤ 2.7182818286 ^ 5 * 1.08005 :=
        mul_le_mul h3.le exp_077_le (Real.exp_pos _).le (by positivity)
    _ < 160.6 := by norm_num

theorem exp5077_gt : 160 < Real.exp 5.077 := by
  rw [exp5077_eq]
  have h3 : 2.7182818283 ^ 5 < Real.exp 1 ^ 5 := by gcongr; exact Real.exp_one_gt_d9
  calc (160 : ℝ) < 2.7182818283 ^ 5 * 1.08004 := by norm_num
    _ ≤ Real.exp 1 ^ 5 * Real.exp 0.077 :=
        mul_le_mul h3.le exp_077_ge (by norm_num) (by positivity)

theorem exp_087_le : Real.exp 0.087 ≤ 1.0909 := by
  have h := Real.exp_bound' (x := 0.087) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_087_ge : 1.09089 ≤ Real.exp 0.087 := by
  have h := Real.sum_le_exp_of_nonneg (x := 0.087) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exp5087_eq : Real.exp 5.087 = Real.exp 1 ^ 5 * Real.exp 0.087 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num

theorem exp5087_lt : Real.exp 5.087 < 167 := by
  rw [exp5087_eq]
  have h3 : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr; exact Real.exp_one_lt_d9
  calc Real.exp 1 ^ 5 * Real.exp 0.087 ≤ 2.7182818286 ^ 5 * 1.0909 :=
        mul_le_mul h3.le exp_087_le (Real.exp_pos _).le (by positivity)
    _ < 167 := by norm_num

theorem exp5087_gt : 161.89 < Real.exp 5.087 := by
  rw [exp5087_eq]
  have h3 : 2.7182818283 ^ 5 < Real.exp 1 ^ 5 := by gcongr; exact Real.exp_one_gt_d9
  calc (161.89 : ℝ) < 2.7182818283 ^ 5 * 1.09089 := by norm_num
    _ ≤ Real.exp 1 ^ 5 * Real.exp 0.087 :=
        mul_le_mul h3.le exp_087_ge (by norm_num) (by positivity)

theorem big21hi :
    27182818286 ^ 1606 < (∏ i ∈ range 32, Q.getD (i + 15) 0) ^ 10 * 10 ^ (10 * 1606) := by
  decide +kernel

theorem big21lo :
    (∏ i ∈ range 31, Q.getD (i + 15) 0) * 10 ^ (10 * 160) < 27182818283 ^ 160 := by
  decide +kernel

theorem big15hi152 :
    27182818286 ^ 152 < (∏ i ∈ range 32, Q.getD (i + 9) 0) * 10 ^ (10 * 152) := by
  decide +kernel

theorem big15lo152 :
    (∏ i ∈ range 31, Q.getD (i + 9) 0) * 10 ^ (10 * 152) < 27182818283 ^ 152 := by
  decide +kernel

theorem big13hi :
    27182818286 ^ 110 < (∏ i ∈ range 25, Q.getD (i + 7) 0) * 10 ^ (10 * 110) := by
  decide +kernel

theorem big13lo :
    (∏ i ∈ range 24, Q.getD (i + 7) 0) * 10 ^ (10 * 110) < 27182818283 ^ 110 := by
  decide +kernel

theorem big6hi104 :
    27182818286 ^ 104 < (∏ i ∈ range 26, Q.getD i 0) * 10 ^ (10 * 104) := by
  decide +kernel

theorem big6lo104 :
    (∏ i ∈ range 25, Q.getD i 0) * 10 ^ (10 * 104) < 27182818283 ^ 104 := by
  decide +kernel

theorem big6hi110 :
    27182818286 ^ 110 < (∏ i ∈ range 27, Q.getD i 0) * 10 ^ (10 * 110) := by
  decide +kernel

/-! The next six comparisons are for the superseded v2 ranges. -/

theorem big22hi : 27182818286 ^ 167 < (∏ i ∈ range 33, Q.getD (i + 16) 0) * 10 ^ (10 * 167) := by
  decide +kernel

theorem big22lo : (∏ i ∈ range 32, Q.getD (i + 16) 0) ^ 100 * 10 ^ (10 * 16189) <
    27182818283 ^ 16189 := by
  decide +kernel

theorem big15hi : 27182818286 ^ 158 < (∏ i ∈ range 33, Q.getD (i + 9) 0) * 10 ^ (10 * 158) := by
  decide +kernel

theorem big15lo : (∏ i ∈ range 32, Q.getD (i + 9) 0) * 10 ^ (10 * 158) < 27182818283 ^ 158 := by
  decide +kernel

theorem big6hi : 27182818286 ^ 109 < (∏ i ∈ range 27, Q.getD i 0) * 10 ^ (10 * 109) := by
  decide +kernel

theorem big6lo : (∏ i ∈ range 26, Q.getD i 0) * 10 ^ (10 * 109) < 27182818283 ^ 109 := by
  decide +kernel

theorem prodShift_eq {k s : ℕ} (hk : k + s ≤ 396) :
    ∏ i ∈ range k, nth Nat.Prime (i + (s + 6)) = ∏ i ∈ range k, Q.getD (i + s) 0 :=
  prod_congr rfl (fun i hi => by
    rw [show i + (s + 6) = (i + s) + 6 by ring]
    exact nth_prime_Q (by simp at hi; omega))

theorem nth_prime_21 : nth Nat.Prime 21 = 79 := by
  have := nth_prime_Q (i := 15) (by norm_num)
  rw [show (15 : ℕ) + 6 = 21 from rfl] at this
  rw [this]; decide +kernel

theorem nth_prime_15 : nth Nat.Prime 15 = 53 := by
  have := nth_prime_Q (i := 9) (by norm_num)
  rw [show (9 : ℕ) + 6 = 15 from rfl] at this
  rw [this]; decide +kernel

/-- `exp exp 5.077` is below the product of the 32 primes 79 to 241. -/
theorem X2G_lt_prod : X2G < ((∏ i ∈ range 32, Q.getD (i + 15) 0 : ℕ) : ℝ) := by
  set P := ∏ i ∈ range 32, Q.getD (i + 15) 0
  have h1 : Real.exp (1606 : ℕ) < ((P ^ 10 : ℕ) : ℝ) := exp_lt_of_nat (by norm_num) big21hi
  have h2 : Real.exp (1606 : ℕ) = Real.exp 160.6 ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2] at h1
  push_cast at h1
  have h3 : Real.exp 160.6 < (P : ℝ) :=
    (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by norm_num)).mp h1
  exact (Real.exp_lt_exp.mpr exp5077_lt).trans h3

/-- Proposition 5.6's K, L + 1 = 21, X₂ = exp exp 5.077: K = 31 as printed, journal p. 188. -/
theorem K21_eq_31 :
    ((∏ i ∈ range 31, nth Nat.Prime (i + 21) : ℕ) : ℝ) < X2G ∧
      X2G < ((∏ i ∈ range 32, nth Nat.Prime (i + 21) : ℕ) : ℝ) := by
  rw [prodShift_eq (s := 15) (by norm_num), prodShift_eq (s := 15) (by norm_num)]
  have h1 := lt_exp_of_nat (by norm_num) big21lo
  exact ⟨h1.trans (Real.exp_lt_exp.mpr (by exact_mod_cast exp5077_gt)), X2G_lt_prod⟩

/-- Proposition 5.6's K, L + 1 = 15, cap exp 152: K = 31 as printed, journal p. 188. -/
theorem K15_eq_31 :
    ((∏ i ∈ range 31, nth Nat.Prime (i + 15) : ℕ) : ℝ) < Real.exp 152 ∧
      Real.exp 152 < ((∏ i ∈ range 32, nth Nat.Prime (i + 15) : ℕ) : ℝ) := by
  rw [prodShift_eq (s := 9) (by norm_num), prodShift_eq (s := 9) (by norm_num)]
  have h1 := lt_exp_of_nat (by norm_num) big15lo152
  have h2 := exp_lt_of_nat (by norm_num) big15hi152
  exact ⟨h1, h2⟩

/-- Proposition 5.6's K, L + 1 = 13, cap exp 110: K = 24 as printed, journal p. 188. -/
theorem K13_eq_24 :
    ((∏ i ∈ range 24, nth Nat.Prime (i + 13) : ℕ) : ℝ) < Real.exp 110 ∧
      Real.exp 110 < ((∏ i ∈ range 25, nth Nat.Prime (i + 13) : ℕ) : ℝ) := by
  rw [prodShift_eq (s := 7) (by norm_num), prodShift_eq (s := 7) (by norm_num)]
  have h1 := lt_exp_of_nat (by norm_num) big13lo
  have h2 := exp_lt_of_nat (by norm_num) big13hi
  exact ⟨h1, h2⟩

/-- Lemma 3.5 below exp 104: K = 25 as printed, v3 p. 21, journal p. 188. -/
theorem K6_eq_25 :
    ((∏ i ∈ range 25, nth Nat.Prime (i + 6) : ℕ) : ℝ) < Real.exp 104 ∧
      Real.exp 104 < ((∏ i ∈ range 26, nth Nat.Prime (i + 6) : ℕ) : ℝ) := by
  rw [prodShift_eq (s := 0) (by norm_num), prodShift_eq (s := 0) (by norm_num)]
  simp only [add_zero]
  have h1 := lt_exp_of_nat (by norm_num) big6lo104
  have h2 := exp_lt_of_nat (by norm_num) big6hi104
  exact ⟨h1, h2⟩

/-- SUPERSEDED, arXiv v2 ranges. Proposition 5.6's K, first 22 primes removed, X₂ = exp exp 5.087: K = 32, not 33. -/
theorem K22_eq_32 :
    ((∏ i ∈ range 32, nth Nat.Prime (i + 22) : ℕ) : ℝ) < X2Gv2 ∧
      X2Gv2 < ((∏ i ∈ range 33, nth Nat.Prime (i + 22) : ℕ) : ℝ) := by
  rw [prodShift_eq (s := 16) (by norm_num), prodShift_eq (s := 16) (by norm_num)]
  constructor
  · set P := ∏ i ∈ range 32, Q.getD (i + 16) 0
    have h1 : ((P ^ 100 : ℕ) : ℝ) < Real.exp (16189 : ℕ) := lt_exp_of_nat (by norm_num) big22lo
    have h2 : Real.exp (16189 : ℕ) = Real.exp 161.89 ^ 100 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2] at h1
    push_cast at h1
    have h3 : (P : ℝ) < Real.exp 161.89 :=
      (pow_lt_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp h1
    exact h3.trans (Real.exp_lt_exp.mpr exp5087_gt)
  · have h1 := exp_lt_of_nat (by norm_num) big22hi
    exact (Real.exp_lt_exp.mpr exp5087_lt).trans h1

/-- SUPERSEDED, arXiv v2 ranges. Proposition 5.6's K, first 15 primes removed, X = exp 158: K = 32, not 33. -/
theorem K15_eq_32 :
    ((∏ i ∈ range 32, nth Nat.Prime (i + 15) : ℕ) : ℝ) < Real.exp 158 ∧
      Real.exp 158 < ((∏ i ∈ range 33, nth Nat.Prime (i + 15) : ℕ) : ℝ) := by
  rw [prodShift_eq (s := 9) (by norm_num), prodShift_eq (s := 9) (by norm_num)]
  have h1 := lt_exp_of_nat (by norm_num) big15lo
  have h2 := exp_lt_of_nat (by norm_num) big15hi
  exact ⟨h1, h2⟩

/-- SUPERSEDED, arXiv v2 ranges. Lemma 3.4 below exp 109: K = 26. -/
theorem K6_eq_26 :
    ((∏ i ∈ range 26, nth Nat.Prime (i + 6) : ℕ) : ℝ) < Real.exp 109 ∧
      Real.exp 109 < ((∏ i ∈ range 27, nth Nat.Prime (i + 6) : ℕ) : ℝ) := by
  rw [prodShift_eq (s := 0) (by norm_num), prodShift_eq (s := 0) (by norm_num)]
  simp only [add_zero]
  have h1 := lt_exp_of_nat (by norm_num) big6lo
  have h2 := exp_lt_of_nat (by norm_num) big6hi
  exact ⟨h1, h2⟩

/-- Product of the first 15 primes. -/
def c15 : ℕ := 614889782588491410
/-- Product of the first 21 primes. -/
def c21 : ℕ := 40729680599249024150621323470

theorem dvd_c15 : ∀ s, s.Prime → s < 53 → s ∣ c15 := by
  intro s hs hlt
  interval_cases s <;> first | (exfalso; revert hs; norm_num; done) | (norm_num [c15])

theorem dvd_c21 : ∀ s, s.Prime → s < 79 → s ∣ c21 := by
  intro s hs hlt
  interval_cases s <;> first | (exfalso; revert hs; norm_num; done) | (norm_num [c21])

theorem prod_first_six : ∏ i ∈ range 6, nth Nat.Prime i = 30030 := by
  have h (p : ℕ) (hp : p.Prime) : nth Nat.Prime (count Nat.Prime p) = p := nth_count hp
  have h0 := h 2 (by norm_num)
  have h1 := h 3 (by norm_num)
  have h2 := h 5 (by norm_num)
  have h3 := h 7 (by norm_num)
  have h4 := h 11 (by norm_num)
  have h5 := h 13 (by norm_num)
  rw [show count Nat.Prime 2 = 0 by decide] at h0
  rw [show count Nat.Prime 3 = 1 by decide] at h1
  rw [show count Nat.Prime 5 = 2 by decide] at h2
  rw [show count Nat.Prime 7 = 3 by decide] at h3
  rw [show count Nat.Prime 11 = 4 by decide] at h4
  rw [show count Nat.Prime 13 = 5 by decide] at h5
  simp [prod_range_succ, h0, h1, h2, h3, h4, h5]

/-- `c15` is the product of the first 15 primes, as in Corollary 5.5 with L = 14. -/
theorem c15_eq : c15 = ∏ i ∈ range 15, nth Nat.Prime i := by
  have h : ∏ i ∈ range 9, nth Nat.Prime (6 + i) = ∏ i ∈ range 9, Q.getD i 0 :=
    prod_congr rfl (fun i hi => by rw [add_comm]; exact nth_prime_Q (by simp at hi; omega))
  rw [show (15 : ℕ) = 6 + 9 from rfl, prod_range_add, h, prod_first_six]
  decide +kernel

/-- `c21` is the product of the first 21 primes, as in Corollary 5.5 with L = 20. -/
theorem c21_eq : c21 = ∏ i ∈ range 21, nth Nat.Prime i := by
  have h : ∏ i ∈ range 15, nth Nat.Prime (6 + i) = ∏ i ∈ range 15, Q.getD i 0 :=
    prod_congr rfl (fun i hi => by rw [add_comm]; exact nth_prime_Q (by simp at hi; omega))
  rw [show (21 : ℕ) = 6 + 15 from rfl, prod_range_add, h, prod_first_six]
  decide +kernel

theorem omega21 {η : ℕ} (hsq : Squarefree η) (hcop : Nat.Coprime η c21) (hη : (η : ℝ) < X2G) :
    η.primeFactorsList.length ≤ 31 := by
  apply length_le_of_prod_ge (b := 79) dvd_c21 hsq hcop
    (X := ∏ i ∈ range 32, nth (Pge 79) i) _ le_rfl
  have he : ∏ i ∈ range 32, nth (Pge 79) i = ∏ i ∈ range 32, Q.getD (i + 15) 0 := by
    rw [← nth_prime_21]
    simp only [nth_Pge]
    exact prodShift_eq (s := 15) (by norm_num)
  rw [he]
  exact_mod_cast hη.trans X2G_lt_prod

theorem omega15 {η : ℕ} (hsq : Squarefree η) (hcop : Nat.Coprime η c15)
    (hη : (η : ℝ) < Real.exp 152) : η.primeFactorsList.length ≤ 31 := by
  apply length_le_of_prod_ge (b := 53) dvd_c15 hsq hcop
    (X := ∏ i ∈ range 32, nth (Pge 53) i) _ le_rfl
  have he : ∏ i ∈ range 32, nth (Pge 53) i = ∏ i ∈ range 32, Q.getD (i + 9) 0 := by
    rw [← nth_prime_15]
    simp only [nth_Pge]
    exact prodShift_eq (s := 9) (by norm_num)
  rw [he]
  have h1 := exp_lt_of_nat (by norm_num) big15hi152
  push_cast at h1
  have : (η : ℝ) < ((∏ i ∈ range 32, Q.getD (i + 9) 0 : ℕ) : ℝ) := by
    push_cast
    exact hη.trans h1
  exact_mod_cast this

/-- Lemma 3.5 below exp 104, the printed 25. -/
theorem omega6 {η : ℕ} (hsq : Squarefree η) (hcop : Nat.Coprime η 30030)
    (hη : (η : ℝ) < Real.exp 104) : η.primeFactorsList.length ≤ 25 := by
  apply length_le_of_prod hsq hcop (X := ∏ i ∈ range 26, nth P17 i) _ le_rfl
  rw [prodP17_eq (by norm_num)]
  have h1 := exp_lt_of_nat (by norm_num) big6hi104
  push_cast at h1
  have : (η : ℝ) < ((∏ i ∈ range 26, Q.getD i 0 : ℕ) : ℝ) := by
    push_cast
    exact hη.trans h1
  exact_mod_cast this

/-- Lemma 3.5 below exp 110: at most 26, so the (104, 12) case of Corollary 5.5 is not needed. -/
theorem omega6_110 {η : ℕ} (hsq : Squarefree η) (hcop : Nat.Coprime η 30030)
    (hη : (η : ℝ) < Real.exp 110) : η.primeFactorsList.length ≤ 26 := by
  apply length_le_of_prod hsq hcop (X := ∏ i ∈ range 27, nth P17 i) _ le_rfl
  rw [prodP17_eq (by norm_num)]
  have h1 := exp_lt_of_nat (by norm_num) big6hi110
  push_cast at h1
  have : (η : ℝ) < ((∏ i ∈ range 27, Q.getD i 0 : ℕ) : ℝ) := by
    push_cast
    exact hη.trans h1
  exact_mod_cast this

/-! ### Theorem 1.4 from cited inputs -/

open LeanLab.AlmostPrimes in
/-- Cited, under GRH: the sieve range, every even N ≥ X₂ = exp exp 5.077 is a prime plus a number
with at most M - 1 = 17 prime factors, v3 p. 21, journal p. 188. -/
def SieveRangeGRH : Prop := ∀ N : ℕ, Even N → X2G ≤ N → PrimePlusAlmostPrime 17 N

/-- Cited, under GRH: Corollary 5.5, case (log X₃, L) = (110, 14), journal p. 184: N ≥ exp 110,
the first 15 primes. -/
def Cor55a : Prop := ∀ N : ℕ, Even N → Real.exp 110 ≤ N →
  ∃ p η : ℕ, p.Prime ∧ Squarefree η ∧ Nat.Coprime η c15 ∧ N = p + η

/-- Cited, under GRH: Corollary 5.5, case (log X₃, L) = (152, 20), journal p. 184: N ≥ exp 152,
the first 21 primes. -/
def Cor55b : Prop := ∀ N : ℕ, Even N → Real.exp 152 ≤ N →
  ∃ p η : ℕ, p.Prime ∧ Squarefree η ∧ Nat.Coprime η c21 ∧ N = p + η

theorem exp110_lt_X2 : Real.exp 110 < X2 := by
  unfold X2
  apply Real.exp_lt_exp.mpr
  linarith [exp79_gt]

open LeanLab.AlmostPrimes in
/-- Theorem 1.4 as printed, K = 31, v3 p. 2, journal p. 164, CONDITIONAL ON the cited inputs,
which carry GRH, and on HJ21 and even Goldbach to 4e18. -/
theorem theorem1_4 (hS : SieveRangeGRH) (ha : Cor55a) (hb : Cor55b) (hH : HJ21)
    (hG : EvenGoldbachUpTo (4 * 10 ^ 18)) :
    ∀ N : ℕ, Even N → 4 ≤ N → PrimePlusAlmostPrime 31 N := by
  intro N hN h4
  have pos_of_sq : ∀ η : ℕ, Squarefree η → 0 < η := fun η h =>
    Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero h)
  by_cases hsmall : N ≤ 4 * 10 ^ 18
  · obtain ⟨p, q, hp, hq, hpq⟩ := hG N hN h4 hsmall
    refine ⟨p, q, hp, hq.pos, hpq.symm, ?_⟩
    simp [bigOmega, Nat.primeFactorsList_prime hq]
  push_neg at hsmall
  by_cases h110 : (N : ℝ) < Real.exp 110
  · obtain ⟨p, η, hp, hsq, _, hcop, hpη⟩ := hH N hN hsmall (h110.trans exp110_lt_X2)
    refine ⟨p, η, hp, pos_of_sq η hsq, hpη, ?_⟩
    have : (η : ℝ) < Real.exp 110 := lt_of_le_of_lt (by exact_mod_cast (by omega : η ≤ N)) h110
    exact (omega6_110 hsq hcop this).trans (by norm_num)
  push_neg at h110
  by_cases h152 : (N : ℝ) < Real.exp 152
  · obtain ⟨p, η, hp, hsq, hcop, hpη⟩ := ha N hN h110
    refine ⟨p, η, hp, pos_of_sq η hsq, hpη, ?_⟩
    exact omega15 hsq hcop (lt_of_le_of_lt (by exact_mod_cast (by omega : η ≤ N)) h152)
  push_neg at h152
  by_cases hX : (N : ℝ) < X2G
  · obtain ⟨p, η, hp, hsq, hcop, hpη⟩ := hb N hN h152
    refine ⟨p, η, hp, pos_of_sq η hsq, hpη, ?_⟩
    exact omega21 hsq hcop (lt_of_le_of_lt (by exact_mod_cast (by omega : η ≤ N)) hX)
  push_neg at hX
  exact primePlus_mono (hS N hN hX) (by norm_num)

end LeanLab.JohnstonStarichkova
