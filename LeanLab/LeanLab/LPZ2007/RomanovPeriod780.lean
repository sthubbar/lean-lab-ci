import LeanLab.LPZ2007.Lemma62Port
import LeanLab.LPZ2007.Lemma61Port

/-!
The series of P0045 page 9, display 26, grouped by the order of two.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real
open Classical in
/-- P0045 page 9, display 26. Each fixed period e has a finite divisor list
inside the divisors of two to the e minus one. Group all periods up to M. -/
theorem romanov_period_decomposition780 (M : ℕ) :
    ∑' d, romanovTerm d =
      (∑ e ∈ Icc 1 M, ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
        fd d / e) + ∑' d, if M < xi d then romanovTerm d else 0 := by
  classical
  let D (e : ℕ) := (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e)
  let S := (Icc 1 M).biUnion D
  have hmem {d : ℕ} : d ∈ S ↔ OddSqf d ∧ xi d ≤ M := by
    constructor
    · intro hd
      obtain ⟨e, he, hd⟩ := mem_biUnion.mp hd
      have hp := (mem_filter.mp hd).2
      exact ⟨hp.1, hp.2 ▸ (mem_Icc.mp he).2⟩
    · rintro ⟨hd, he⟩
      obtain ⟨h1, _, hdiv⟩ := Lemma61Port.xi_spec_sqf hd
      have hp : 1 < 2 ^ xi d := Nat.one_lt_pow (by omega) (by decide)
      exact mem_biUnion.mpr ⟨xi d, mem_Icc.mpr ⟨h1, he⟩, mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdiv, by omega⟩, hd, rfl⟩⟩
  have hdj : (↑(Icc 1 M) : Set ℕ).PairwiseDisjoint D := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun d hi hj => hij ?_
    exact (mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2
  have hlow : (∑' d, if xi d ≤ M then romanovTerm d else 0) =
      ∑ e ∈ Icc 1 M, ∑ d ∈ D e, fd d / e := by
    rw [tsum_eq_sum (s := S) (fun d hd => by
      by_cases he : xi d ≤ M
      · have ho : ¬ OddSqf d := fun ho => hd (hmem.2 ⟨ho, he⟩)
        simp [he, romanovTerm, ho]
      · simp [he])]
    rw [show S = (Icc 1 M).biUnion D from rfl, sum_biUnion hdj]
    refine sum_congr rfl fun e he => sum_congr rfl fun d hd => ?_
    obtain ⟨ho, hx⟩ := (mem_filter.mp hd).2
    simp [romanovTerm, ho, hx, (mem_Icc.mp he).2]
  have hs : Summable romanovTerm := Lemma61Port.lemma61_proved
  have h₁ : Summable (fun d => if xi d ≤ M then romanovTerm d else 0) :=
    by
      apply (hs.indicator {d | xi d ≤ M}).congr
      intro d
      by_cases h : xi d ≤ M <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
  have h₂ : Summable (fun d => if M < xi d then romanovTerm d else 0) :=
    by
      apply (hs.indicator {d | M < xi d}).congr
      intro d
      by_cases h : M < xi d <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [← hlow, ← h₁.tsum_add h₂]
  exact tsum_congr fun d => by by_cases hd : xi d ≤ M <;> simp [hd, lt_of_not_ge]

open Classical in
/-- P0045 page 9, display 26. The complete contribution from periods
one to four is exactly 26 over 15, including the composite divisor 15. -/
theorem romanov_four_periods780 :
    (∑ e ∈ Icc (1 : ℕ) 4, ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
      fd d / e) = 26 / 15 := by
  classical
  have horder {d e : ℕ} (he : 0 < e) (hpow : (2 : ZMod d) ^ e = 1)
      (hmin : ∀ j : Fin e, 0 < j.val → (2 : ZMod d) ^ j.val ≠ 1) : xi d = e := by
    unfold xi
    rw [orderOf_eq_iff he]
    exact ⟨hpow, fun m hm hpos => hmin ⟨m, hm⟩ hpos⟩
  have hx3 : xi 3 = 2 := horder (by decide) (by decide) (by decide)
  have hx5 : xi 5 = 4 := horder (by decide) (by decide) (by decide)
  have hx7 : xi 7 = 3 := horder (by decide) (by decide) (by decide)
  have hx15 : xi 15 = 4 := horder (by decide) (by decide) (by decide)
  have ho3 : OddSqf 3 := ⟨by decide, Nat.prime_three.squarefree⟩
  have ho5 : OddSqf 5 := ⟨by decide, (by decide : Nat.Prime 5).squarefree⟩
  have ho7 : OddSqf 7 := ⟨by decide, (by decide : Nat.Prime 7).squarefree⟩
  have ho15 : OddSqf 15 := ⟨by decide, (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).2 ⟨ho3.2, ho5.2⟩⟩
  have hf (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : fd p = 1 / ((p : ℝ) - 2) := by
    simp [fd, hp.primeFactors, filter_singleton, hp2]
  have hf15 : fd 15 = 1 / 3 := by
    have h : (15 : ℕ).primeFactors = {3, 5} := by
      rw [show (15 : ℕ) = 3 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_three.primeFactors, (by decide : Nat.Prime 5).primeFactors]
      decide
    norm_num [fd, h, filter_insert, filter_singleton]
  have he : Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hd1 : (1 : ℕ).divisors = {1} := by decide
  have hd3 : (3 : ℕ).divisors = {1, 3} := by decide
  have hd7 : (7 : ℕ).divisors = {1, 7} := by decide
  have hd15 : (15 : ℕ).divisors = {1, 3, 5, 15} := by decide
  rw [he]
  norm_num [Finset.sum_insert, hd1, hd3, hd7, hd15, filter_singleton, filter_insert, oddSqf_one,
    ho3, ho5, ho7, ho15, xi_one, hx3, hx5, hx7, hx15, fd_one, hf15,
    hf 3 (by decide) (by decide), hf 5 (by decide) (by decide), hf 7 (by decide) (by decide)]

open Classical in
/-- P0045 page 9, display 26, and Khalfalah and Pintz page 133,
Corollary 1. This is the exact tail threshold after all four small periods. -/
theorem kpBound_iff_period_tail780 : KPBound ↔
    (∑' d, if 4 < xi d then romanovTerm d else 0) ≤ 3067 / 15000 := by
  unfold KPBound
  rw [romanov_period_decomposition780 4, romanov_four_periods780]
  constructor <;> intro h <;> linarith

open Classical Filter Topology in
/-- P0045 page 9, Lemma 6.1. The remaining mass tends to zero as the
cutoff on the period tends to infinity. No effective rate is assumed. -/
theorem romanov_period_tail_tendsto_zero780 :
    Tendsto (fun M : ℕ => ∑' d, if M < xi d then romanovTerm d else 0)
      atTop (𝓝 0) := by
  classical
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun (M d : ℕ) => if M < xi d then romanovTerm d else 0)
    (g := fun _ => (0 : ℝ)) Lemma61Port.lemma61_proved.norm
    (fun d => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (xi d)] with M hM
      simp [not_lt.mpr hM]))
    (Eventually.of_forall fun M d => by by_cases hd : M < xi d <;> simp [hd])
  simpa using h

/-- P0045 page 9, Lemma 6.1. The Romanov Euler product bounds one dyadic
block of periods for every finite subset of odd squarefree moduli. -/
theorem romanov_dyadic_block780 (j : ℕ) (F : Finset ℕ)
    (hF : ∀ d ∈ F, OddSqf d ∧ 2 ^ j ≤ xi d ∧ xi d < 2 ^ (j + 1)) :
    ∑ d ∈ F, romanovTerm d ≤
      (2 * Real.log 2 * Real.exp 27) * (((j : ℝ) + 1) / 2 ^ j) := by
  classical
  have hsum : ∑ d ∈ F, fd d ≤
      ∑ s ∈ (Romanov.M j).primeFactors.powerset, ∏ p ∈ s, 1 / ((p : ℝ) - 2) := by
    calc _ = ∑ s ∈ F.image Nat.primeFactors, ∏ p ∈ s, 1 / ((p : ℝ) - 2) := by
             rw [sum_image]
             · exact sum_congr rfl fun d hd => Lemma61Port.fd_eq (hF d hd).1
             · intro a ha b hb hab
               rw [← Nat.prod_primeFactors_of_squarefree (hF a ha).1.2,
                 ← Nat.prod_primeFactors_of_squarefree (hF b hb).1.2, hab]
         _ ≤ _ := by
             apply sum_le_sum_of_subset_of_nonneg
             · intro s hs
               obtain ⟨d, hd, rfl⟩ := mem_image.mp hs
               have hz := Lemma61Port.xi_spec_sqf (hF d hd).1
               exact mem_powerset.mpr (Nat.primeFactors_mono
                 (hz.2.2.trans (Romanov.dvd_M hz.1 (hF d hd).2.2)) (Romanov.M_ne_zero j))
             · intro s hs _
               apply prod_nonneg
               intro p hp
               have hh := Lemma61Port.pf_M_ge_three j p (mem_powerset.mp hs hp)
               have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hh
               exact div_nonneg zero_le_one (by linarith)
  calc _ ≤ ∑ d ∈ F, fd d / 2 ^ j := by
           apply sum_le_sum
           intro d hd
           rw [romanovTerm, ite_eq_left (hF d hd).1]
           apply div_le_div_of_nonneg_left (Lemma61Port.fd_nonneg (hF d hd).1) (by positivity)
           exact_mod_cast (hF d hd).2.1
       _ = (∑ d ∈ F, fd d) / 2 ^ j := (sum_div ..).symm
       _ ≤ (Real.exp 27 * (2 * (j + 1) * Real.log 2)) / 2 ^ j :=
         div_le_div_of_nonneg_right (hsum.trans (Lemma61Port.sumH_M_le j)) (by positivity)
       _ = _ := by ring

open Classical in
/-- P0045 page 9, display 26. The total mass from orders at least two
to the power J has an explicit upper bound tending to zero. -/
theorem romanov_effective_period_tail780 (J : ℕ) :
    (∑' d, if 2 ^ J ≤ xi d then romanovTerm d else 0) ≤
      (2 * Real.log 2 * Real.exp 27) * ((2 * (J : ℝ) + 4) / 2 ^ J) := by
  classical
  let C := 2 * Real.log 2 * Real.exp 27
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htel (n : ℕ) : (∑ j ∈ range n, ((j : ℝ) + 1) / 2 ^ j) +
      (2 * n + 4) / 2 ^ n = 4 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, add_assoc]
      refine Eq.trans ?_ ih
      congr 1
      push_cast
      rw [pow_succ]
      field_simp
      ring
  apply Real.tsum_le_of_sum_range_le
  · intro d
    split_ifs <;> simp [Lemma61Port.romanovTerm_nonneg]
  intro D
  let F := (range D).filter (fun d => OddSqf d ∧ 2 ^ J ≤ xi d)
  have hcut : (∑ d ∈ range D, if 2 ^ J ≤ xi d then romanovTerm d else 0) = ∑ d ∈ F, romanovTerm d := by
    rw [show F = _ from rfl, sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hd : OddSqf d <;> simp [hd, romanovTerm]
  rw [hcut]
  let N := max J (D + 1)
  have hJN : J ≤ N := le_max_left _ _
  have hmaps : ∀ d ∈ F, Nat.log 2 (xi d) ∈ Ico J N := by
    intro d hd
    obtain ⟨hdD, ho, hp⟩ := mem_filter.mp hd
    obtain ⟨_, hxi, _⟩ := Lemma61Port.xi_spec_sqf ho
    have hlog := Nat.log_le_self 2 (xi d)
    exact mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) hp,
      lt_of_lt_of_le (by have := mem_range.mp hdD; omega) (le_max_right J (D + 1))⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ j ∈ Ico J N, C * (((j : ℝ) + 1) / 2 ^ j) := by
           apply sum_le_sum
           intro j _
           apply romanov_dyadic_block780
           intro d hd
           obtain ⟨h, hj⟩ := mem_filter.mp hd
           have ho := (mem_filter.mp h).2.1
           have hz := (Lemma61Port.xi_spec_sqf ho).1
           rw [← hj]
           exact ⟨ho, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩
       _ = C * (∑ j ∈ Ico J N, ((j : ℝ) + 1) / 2 ^ j) := (mul_sum ..).symm
       _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ hC
           rw [sum_Ico_eq_sub _ hJN]
           have hN : 0 ≤ (2 * (N : ℝ) + 4) / 2 ^ N := by positivity
           linarith only [htel J, htel N, hN]

open Classical in
/-- P0045 page 9, display 26, and Khalfalah and Pintz page 133.
A single finite divisor table with the displayed cutoff and precision
certifies the bound 1.9378. The table estimate is an explicit hypothesis. -/
theorem kpBound_of_finite_period_certificate780
    (h : (∑ e ∈ Icc (1 : ℕ) (2 ^ 80 - 1), ∑ d ∈ (2 ^ e - 1).divisors.filter
      (fun d => OddSqf d ∧ xi d = e), fd d / e) ≤ 1937799 / 1000000) : KPBound := by
  have ht := romanov_effective_period_tail780 80
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hex : Real.exp 27 ≤ (3 : ℝ) ^ 27 := by
    calc _ = Real.exp 1 ^ 27 := by rw [← Real.exp_nat_mul]; norm_num
         _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have hsmall : (2 * Real.log 2 * Real.exp 27) * ((2 * (80 : ℝ) + 4) / 2 ^ (80 : ℕ)) ≤
      1 / 1000000 := by
    calc _ ≤ (2 * 1 * (3 : ℝ) ^ 27) * ((2 * (80 : ℝ) + 4) / 2 ^ (80 : ℕ)) := by
                gcongr
         _ ≤ _ := by norm_num
  unfold KPBound
  rw [romanov_period_decomposition780 (2 ^ 80 - 1)]
  have htail : (∑' d, if 2 ^ 80 - 1 < xi d then romanovTerm d else 0) =
      ∑' d, if 2 ^ 80 ≤ xi d then romanovTerm d else 0 := by
    refine tsum_congr fun d => ?_
    by_cases hd : 2 ^ 80 ≤ xi d
    · exact (ite_eq_left (show 2 ^ 80 - 1 < xi d by omega)).trans (ite_eq_left hd).symm
    · exact (ite_eq_right (show ¬ 2 ^ 80 - 1 < xi d by omega)).trans (ite_eq_right hd).symm
  rw [htail]
  have hbound := ht.trans hsmall
  linarith only [h, hbound]

/-- P0045 page 9, display 26. Divisibility by the order of two is exactly
divisibility of the corresponding Mersenne number by the modulus. -/
theorem romanov_period_divides780 (d k : ℕ) : xi d ∣ k ↔ d ∣ 2 ^ k - 1 := by
  rw [xi, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]

open Classical in
/-- P0045 pages 7 to 9, displays 16 and 26. The squarefree divisor sum
for every positive n is a finite Euler product over its odd primes. -/
theorem romanov_divisor_euler780 {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors.filter OddSqf, fd d) =
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
  classical
  rw [prod_one_add]
  refine sum_nbij' (fun d : ℕ => d.primeFactors) (fun T => ∏ p ∈ T, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have h := mem_filter.mp hd
    apply mem_powerset.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr h.2.1) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp h.1).1 hn.ne' hp, by
      have := hprime.two_le; omega⟩
  · intro T hT
    have hsub := mem_powerset.mp hT
    have hP (p) (hp : p ∈ T) : p.Prime ∧ 2 < p :=
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (hsub hp)).1, (mem_filter.mp (hsub hp)).2⟩
    have hs := LeanLab.LPZ2007B.set_facts hP
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _
      (hsub.trans (filter_subset _ _))).trans (Nat.prod_primeFactors_dvd n), hn.ne'⟩, hs.1.2⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.2
  · intro T hT
    exact Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp hT hp)).1
  · intro d hd
    exact Lemma61Port.fd_eq (mem_filter.mp hd).2

open Classical in
/-- P0045 page 9, display 26, and Khalfalah and Pintz page 133.
Summing exact period rows over the divisors of e gives the Euler product
over the odd prime factors of two to the e minus one. -/
theorem romanov_period_divisor_transform780 (e : ℕ) (he : 0 < e) :
    (∑ k ∈ e.divisors, ∑ d ∈ (2 ^ k - 1).divisors.filter (fun d => OddSqf d ∧ xi d = k), fd d) =
      ∏ p ∈ (2 ^ e - 1).primeFactors.filter (fun p : ℕ => 2 < p), (1 + 1 / (((p : ℕ) : ℝ) - 2)) := by
  classical
  have hM {k : ℕ} (hk : 0 < k) : 0 < 2 ^ k - 1 := by
    have hh := Nat.one_lt_pow (Nat.ne_of_gt hk) (by decide : 1 < 2)
    omega
  let F := (2 ^ e - 1).divisors.filter OddSqf
  have hmaps : ∀ d ∈ F, xi d ∈ e.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(romanov_period_divides780 d e).2
      (Nat.mem_divisors.mp (mem_filter.mp hd).1).1, he.ne'⟩
  rw [← romanov_divisor_euler780 (hM he), ← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro k hk
  have hk0 := Nat.pos_of_mem_divisors hk
  have hke := (Nat.mem_divisors.mp hk).1
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [F, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hd, hx⟩
    exact ⟨⟨⟨(romanov_period_divides780 d e).1 (hx ▸ hke), (hM he).ne'⟩, hd⟩, hx⟩
  · rintro ⟨⟨_, hd⟩, hx⟩
    exact ⟨⟨(romanov_period_divides780 d k).1 (hx ▸ dvd_refl k), (hM hk0).ne'⟩, hd, hx⟩

open Classical in
/-- P0045 page 9, display 26. Möbius inversion computes one exact period
row using only prime factorizations of Mersenne numbers at divisor indices. -/
theorem romanov_period_mobius780 (e : ℕ) (he : 0 < e) :
    (∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e), fd d) =
      ∑ x ∈ e.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) *
        ∏ p ∈ (2 ^ x.2 - 1).primeFactors.filter (fun p : ℕ => 2 < p), (1 + 1 / (((p : ℕ) : ℝ) - 2)) :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp romanov_period_divisor_transform780 e he).symm

open Classical in
/-- P0045 page 9, display 26, and Khalfalah and Pintz page 133.
Exact evaluation of the complete first sixteen period rows. -/
theorem romanov_sixteen_periods780 :
    (∑ e ∈ Icc (1 : ℕ) 16, ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
      fd d / e) = 40266771822101606 / 21512031495354855 := by
  classical
  let A (k : ℕ) := ∑ d ∈ (2 ^ k - 1).divisors.filter (fun d => OddSqf d ∧ xi d = k), fd d
  have H (k : ℕ) (hk : 0 < k) : (∑ i ∈ k.divisors, A i) =
      ∏ p ∈ (2 ^ k - 1).primeFactors.filter (fun p : ℕ => 2 < p), (1 + 1 / (((p : ℕ) : ℝ) - 2)) :=
    romanov_period_divisor_transform780 k hk
  have pf {m : ℕ} (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Prime p) (hm : ∏ p ∈ s, p = m) :
      m.primeFactors = s := hm ▸ Nat.primeFactors_prod h
  have h1 := H 1 (by decide)
  have p1 : (2 ^ 1 - 1 : ℕ).primeFactors = ∅ :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p1] at h1
  norm_num [show (1 : ℕ).divisors = {1} by decide, filter_insert, filter_singleton] at h1
  have h2 := H 2 (by decide)
  have p2 : (2 ^ 2 - 1 : ℕ).primeFactors = {3} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p2] at h2
  norm_num [show (2 : ℕ).divisors = {1, 2} by decide, filter_insert, filter_singleton] at h2
  have h3 := H 3 (by decide)
  have p3 : (2 ^ 3 - 1 : ℕ).primeFactors = {7} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p3] at h3
  norm_num [show (3 : ℕ).divisors = {1, 3} by decide, filter_insert, filter_singleton] at h3
  have h4 := H 4 (by decide)
  have p4 : (2 ^ 4 - 1 : ℕ).primeFactors = {3, 5} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p4] at h4
  norm_num [show (4 : ℕ).divisors = {1, 2, 4} by decide, filter_insert, filter_singleton] at h4
  have h5 := H 5 (by decide)
  have p5 : (2 ^ 5 - 1 : ℕ).primeFactors = {31} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p5] at h5
  norm_num [show (5 : ℕ).divisors = {1, 5} by decide, filter_insert, filter_singleton] at h5
  have h6 := H 6 (by decide)
  have b6 : (21 : ℕ).primeFactors = {3, 7} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  have p6 : (2 ^ 6 - 1 : ℕ).primeFactors = {3, 7} := by
    rw [show (2 ^ 6 - 1 : ℕ) = 3 * 21 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors, b6]
    decide
  rw [p6] at h6
  norm_num [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide, filter_insert, filter_singleton] at h6
  have h7 := H 7 (by decide)
  have p7 : (2 ^ 7 - 1 : ℕ).primeFactors = {127} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p7] at h7
  norm_num [show (7 : ℕ).divisors = {1, 7} by decide, filter_insert, filter_singleton] at h7
  have h8 := H 8 (by decide)
  have p8 : (2 ^ 8 - 1 : ℕ).primeFactors = {3, 5, 17} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p8] at h8
  norm_num [show (8 : ℕ).divisors = {1, 2, 4, 8} by decide, filter_insert, filter_singleton] at h8
  have h9 := H 9 (by decide)
  have p9 : (2 ^ 9 - 1 : ℕ).primeFactors = {7, 73} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p9] at h9
  norm_num [show (9 : ℕ).divisors = {1, 3, 9} by decide, filter_insert, filter_singleton] at h9
  have h10 := H 10 (by decide)
  have p10 : (2 ^ 10 - 1 : ℕ).primeFactors = {3, 11, 31} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p10] at h10
  norm_num [show (10 : ℕ).divisors = {1, 2, 5, 10} by decide, filter_insert, filter_singleton] at h10
  have h11 := H 11 (by decide)
  have p11 : (2 ^ 11 - 1 : ℕ).primeFactors = {23, 89} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p11] at h11
  norm_num [show (11 : ℕ).divisors = {1, 11} by decide, filter_insert, filter_singleton] at h11
  have h12 := H 12 (by decide)
  have b12 : (1365 : ℕ).primeFactors = {3, 5, 7, 13} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  have p12 : (2 ^ 12 - 1 : ℕ).primeFactors = {3, 5, 7, 13} := by
    rw [show (2 ^ 12 - 1 : ℕ) = 3 * 1365 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors, b12]
    decide
  rw [p12] at h12
  norm_num [show (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} by decide, filter_insert, filter_singleton] at h12
  have h13 := H 13 (by decide)
  have p13 : (2 ^ 13 - 1 : ℕ).primeFactors = {8191} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p13] at h13
  norm_num [show (13 : ℕ).divisors = {1, 13} by decide, filter_insert, filter_singleton] at h13
  have h14 := H 14 (by decide)
  have p14 : (2 ^ 14 - 1 : ℕ).primeFactors = {3, 43, 127} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p14] at h14
  norm_num [show (14 : ℕ).divisors = {1, 2, 7, 14} by decide, filter_insert, filter_singleton] at h14
  have h15 := H 15 (by decide)
  have p15 : (2 ^ 15 - 1 : ℕ).primeFactors = {7, 31, 151} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p15] at h15
  norm_num [show (15 : ℕ).divisors = {1, 3, 5, 15} by decide, filter_insert, filter_singleton] at h15
  have h16 := H 16 (by decide)
  have p16 : (2 ^ 16 - 1 : ℕ).primeFactors = {3, 5, 17, 257} :=
    pf _ (by norm_num [Finset.forall_mem_insert]) (by norm_num)
  rw [p16] at h16
  norm_num [show (16 : ℕ).divisors = {1, 2, 4, 8, 16} by decide, filter_insert, filter_singleton] at h16
  simp_rw [← sum_div]
  change (∑ k ∈ Icc 1 16, A k / k) = _
  rw [show Icc 1 16 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Finset ℕ) by decide]
  norm_num
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

end LeanLab.LPZ2007
