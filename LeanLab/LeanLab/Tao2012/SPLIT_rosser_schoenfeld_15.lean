import LeanLab.Tao2012.Decomp1555b

namespace LeanLab.Tao2012.Decomp1555

open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

private lemma rs15_card_primesLE_nth_k9x (m : ℕ) :
    (Nat.primesLE (Nat.nth Nat.Prime m)).card = m + 1 := by
  rw [Nat.primesLE_card_eq_primeCounting]
  change Nat.primeCounting' (Nat.nth Nat.Prime m + 1) = m + 1
  exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime m

private lemma rs15_primesLE_nth_zero_k9x :
    Nat.primesLE (Nat.nth Nat.Prime 0) = {2} := by
  rw [Nat.nth_prime_zero_eq_two]
  ext p
  simp only [Nat.mem_primesLE, mem_singleton]
  constructor
  · rintro ⟨hp2, hp⟩
    have h2 := hp.two_le
    omega
  · rintro rfl
    exact ⟨le_rfl, Nat.prime_two⟩

private lemma rs15_primesLE_nth_succ_k9x {m : ℕ} (hm : 1 ≤ m) :
    Nat.primesLE (Nat.nth Nat.Prime m) =
      insert (Nat.nth Nat.Prime m) (Nat.primesLE (Nat.nth Nat.Prime (m - 1))) := by
  ext p
  simp only [Nat.mem_primesLE, mem_insert]
  constructor
  · rintro ⟨hpQ, hpp⟩
    rcases lt_or_eq_of_le hpQ with hlt | heq
    · right
      refine ⟨?_, hpp⟩
      exact Nat.le_nth_of_lt_nth_succ (k := m - 1) (p := Nat.Prime)
        (by simpa [Nat.sub_add_cancel hm] using hlt) hpp
    · left
      exact heq
  · rintro (rfl | ⟨hpP, hpp⟩)
    · exact ⟨le_rfl, Nat.prime_nth_prime m⟩
    · exact ⟨le_trans hpP (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le m 1)), hpp⟩

private lemma rs15_factor_antitone_k9x {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b / (b - 1) ≤ a / (a - 1) := by
  have hb : 2 ≤ b := le_trans ha hab
  have ha0 : 0 < a - 1 := by linarith
  have hb0 : 0 < b - 1 := by linarith
  rw [div_le_div_iff₀ hb0 ha0]
  nlinarith

private lemma rs15_factor_nonneg_k9x (p : ℕ) (hp : 2 ≤ p) :
    0 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < (p : ℝ) - 1 := by linarith
  positivity

private lemma rs15_prod_le_first_k9x :
    ∀ (k : ℕ) (s : Finset ℕ), s.card = k → 1 ≤ k →
      (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (k - 1)),
          (p : ℝ) / ((p : ℝ) - 1) := by
  intro k
  induction k with
  | zero =>
      intro s hs hk
      omega
  | succ m ih =>
      intro s hs hk hprime
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · -- k = 1
        have hcard1 : s.card = 1 := hs
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
        have haprime : a.Prime := hprime a (by simp)
        have ha2 : (2 : ℕ) ≤ a := haprime.two_le
        have hprod : ∏ p ∈ ({a} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1) =
            (a : ℝ) / ((a : ℝ) - 1) := by simp
        rw [hprod]
        have htarget : ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (0 + 1 - 1)),
            (p : ℝ) / ((p : ℝ) - 1) = (2 : ℝ) / ((2 : ℝ) - 1) := by
          have h0 : (0 + 1 - 1 : ℕ) = 0 := by norm_num
          rw [h0, rs15_primesLE_nth_zero_k9x]
          simp
        rw [htarget]
        have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha2
        simpa using rs15_factor_antitone_k9x (a := (2 : ℝ)) (b := (a : ℝ))
          (by norm_num) haR
      · -- k = m + 1 with m ≥ 1
        have hcard : s.card = m + 1 := hs
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        let M := s.max' hne
        have hMmem : M ∈ s := Finset.max'_mem s hne
        have hMle : ∀ p ∈ s, p ≤ M := fun p hp => Finset.le_max' s p hp
        let t := s.erase M
        have htcard : t.card = m := by
          rw [show t = s.erase M from rfl, Finset.card_erase_of_mem hMmem, hcard]
          omega
        have htprime : ∀ p ∈ t, p.Prime := by
          intro p hp
          exact hprime p (Finset.mem_of_mem_erase hp)
        have hQleM : Nat.nth Nat.Prime m ≤ M := by
          by_contra hnot
          have hlt : M < Nat.nth Nat.Prime m := lt_of_not_ge hnot
          have hsub : s ⊆ Nat.primesLE M := by
            intro p hp
            rw [Nat.mem_primesLE]
            exact ⟨hMle p hp, hprime p hp⟩
          have hcard_le : s.card ≤ (Nat.primesLE M).card := Finset.card_le_card hsub
          rw [hcard, Nat.primesLE_card_eq_primeCounting] at hcard_le
          have hpiM : Nat.primeCounting M ≤ m := by
            change Nat.count Nat.Prime (M + 1) ≤ m
            calc Nat.count Nat.Prime (M + 1)
                ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime m) :=
                  Nat.count_monotone Nat.Prime (by omega)
              _ = m := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime m
          omega
        have hIH := ih t htcard (by omega) htprime
        have hMp : 2 ≤ M := (hprime M hMmem).two_le
        have hQMp : 2 ≤ Nat.nth Nat.Prime m := (Nat.prime_nth_prime m).two_le
        have hfM : (M : ℝ) / ((M : ℝ) - 1) ≤
            (Nat.nth Nat.Prime m : ℝ) / ((Nat.nth Nat.Prime m : ℝ) - 1) :=
          rs15_factor_antitone_k9x
            (a := (Nat.nth Nat.Prime m : ℝ)) (b := (M : ℝ))
            (by exact_mod_cast hQMp) (by exact_mod_cast hQleM)
        have hprod_t_nonneg :
            0 ≤ ∏ p ∈ t, (p : ℝ) / ((p : ℝ) - 1) := by
          apply prod_nonneg
          intro p hp
          exact rs15_factor_nonneg_k9x p (htprime p hp).two_le
        have hfQ_nonneg :
            0 ≤ (Nat.nth Nat.Prime m : ℝ) / ((Nat.nth Nat.Prime m : ℝ) - 1) :=
          rs15_factor_nonneg_k9x _ hQMp
        have hstep1 : ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) =
            ((M : ℝ) / ((M : ℝ) - 1)) * ∏ p ∈ t, (p : ℝ) / ((p : ℝ) - 1) := by
          change _ = ((M : ℝ) / ((M : ℝ) - 1)) *
            ∏ p ∈ s.erase M, (p : ℝ) / ((p : ℝ) - 1)
          rw [Finset.mul_prod_erase s (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)) hMmem]
        have hstep2 : ((M : ℝ) / ((M : ℝ) - 1)) *
              ∏ p ∈ t, (p : ℝ) / ((p : ℝ) - 1) ≤
            ((Nat.nth Nat.Prime m : ℝ) / ((Nat.nth Nat.Prime m : ℝ) - 1)) *
              ∏ p ∈ t, (p : ℝ) / ((p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hfM hprod_t_nonneg
        have hstep3 : ((Nat.nth Nat.Prime m : ℝ) / ((Nat.nth Nat.Prime m : ℝ) - 1)) *
              ∏ p ∈ t, (p : ℝ) / ((p : ℝ) - 1) ≤
            ((Nat.nth Nat.Prime m : ℝ) / ((Nat.nth Nat.Prime m : ℝ) - 1)) *
              ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (m - 1)),
                (p : ℝ) / ((p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hIH hfQ_nonneg
        have hEq := rs15_primesLE_nth_succ_k9x (m := m) hm
        have hnotMem : Nat.nth Nat.Prime m ∉
            Nat.primesLE (Nat.nth Nat.Prime (m - 1)) := by
          intro hmem
          rw [Nat.mem_primesLE] at hmem
          have hstrict : Nat.nth Nat.Prime (m - 1) < Nat.nth Nat.Prime m :=
            Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
          omega
        have hprod_eq : ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (m + 1 - 1)),
              (p : ℝ) / ((p : ℝ) - 1) =
            ((Nat.nth Nat.Prime m : ℝ) / ((Nat.nth Nat.Prime m : ℝ) - 1)) *
              ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (m - 1)),
                (p : ℝ) / ((p : ℝ) - 1) := by
          have hm1 : m + 1 - 1 = m := by omega
          rw [hm1, hEq, Finset.prod_insert hnotMem]
        rw [hprod_eq]
        exact le_trans (le_of_eq hstep1) (le_trans hstep2 hstep3)

private lemma rs15_prod_first_le_k9x :
    ∀ (k : ℕ) (s : Finset ℕ), s.card = k → 1 ≤ k →
      (∀ p ∈ s, p.Prime) →
      (∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (k - 1)), p) ≤ ∏ p ∈ s, p := by
  intro k
  induction k with
  | zero =>
      intro s hs hk
      omega
  | succ m ih =>
      intro s hs hk hprime
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hcard1 : s.card = 1 := hs
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
        have ha2 : 2 ≤ a := (hprime a (by simp)).two_le
        have hprod : ∏ p ∈ ({a} : Finset ℕ), p = a := by simp
        rw [hprod]
        have htarget : ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (0 + 1 - 1)), p = 2 := by
          have h0 : (0 + 1 - 1 : ℕ) = 0 := by norm_num
          rw [h0, rs15_primesLE_nth_zero_k9x]
          simp
        rw [htarget]
        exact ha2
      · have hcard : s.card = m + 1 := hs
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        let M := s.max' hne
        have hMmem : M ∈ s := Finset.max'_mem s hne
        have hMle : ∀ p ∈ s, p ≤ M := fun p hp => Finset.le_max' s p hp
        let t := s.erase M
        have htcard : t.card = m := by
          rw [show t = s.erase M from rfl, Finset.card_erase_of_mem hMmem, hcard]
          omega
        have htprime : ∀ p ∈ t, p.Prime := by
          intro p hp
          exact hprime p (Finset.mem_of_mem_erase hp)
        have hQleM : Nat.nth Nat.Prime m ≤ M := by
          by_contra hnot
          have hlt : M < Nat.nth Nat.Prime m := lt_of_not_ge hnot
          have hsub : s ⊆ Nat.primesLE M := by
            intro p hp
            rw [Nat.mem_primesLE]
            exact ⟨hMle p hp, hprime p hp⟩
          have hcard_le : s.card ≤ (Nat.primesLE M).card := Finset.card_le_card hsub
          rw [hcard, Nat.primesLE_card_eq_primeCounting] at hcard_le
          have hpiM : Nat.primeCounting M ≤ m := by
            change Nat.count Nat.Prime (M + 1) ≤ m
            calc Nat.count Nat.Prime (M + 1)
                ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime m) :=
                  Nat.count_monotone Nat.Prime (by omega)
              _ = m := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime m
          omega
        have hIH := ih t htcard (by omega) htprime
        have hprod_t_pos : 0 < ∏ p ∈ t, p := by
          apply prod_pos
          intro p hp
          exact (htprime p hp).pos
        have hstep1 : M * ∏ p ∈ t, p = ∏ p ∈ s, p := by
          change M * ∏ p ∈ s.erase M, p = _
          rw [Finset.mul_prod_erase s (fun p : ℕ => p) hMmem]
        have hstep2 : Nat.nth Nat.Prime m * ∏ p ∈ t, p ≤
            M * ∏ p ∈ t, p := by
          exact mul_le_mul_of_nonneg_right hQleM (le_of_lt hprod_t_pos)
        have hstep3 : Nat.nth Nat.Prime m *
              ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (m - 1)), p ≤
            Nat.nth Nat.Prime m * ∏ p ∈ t, p := by
          exact mul_le_mul_of_nonneg_left hIH (Nat.zero_le _)
        have hEq := rs15_primesLE_nth_succ_k9x (m := m) hm
        have hnotMem : Nat.nth Nat.Prime m ∉
            Nat.primesLE (Nat.nth Nat.Prime (m - 1)) := by
          intro hmem
          rw [Nat.mem_primesLE] at hmem
          have hstrict : Nat.nth Nat.Prime (m - 1) < Nat.nth Nat.Prime m :=
            Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
          omega
        have hprod_eq : ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (m + 1 - 1)), p =
            Nat.nth Nat.Prime m *
              ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (m - 1)), p := by
          have hm1 : m + 1 - 1 = m := by omega
          rw [hm1, hEq, Finset.prod_insert hnotMem]
        rw [hprod_eq]
        exact le_trans hstep3 (le_trans hstep2 (le_of_eq hstep1))

private lemma rs15_primeFactors_card_pos_k9x {n : ℕ} (hn : 2 ≤ n) :
    0 < n.primeFactors.card := by
  by_contra h
  have hzero : n.primeFactors.card = 0 := by omega
  have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hzero
  rw [Nat.primeFactors_eq_empty] at hemp
  omega

/-- LEAF. Step one: the totient factorisation identity, writing n divided by phi n as the product of p over p minus one over the distinct prime factors of n. -/
theorem rs15_totient_product (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) / Nat.totient n =
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hphi : (Nat.totient n : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega : 0 < n)
    exact_mod_cast hpos.ne'
  have hcast : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors n)
    simp only [Nat.cast_mul, Nat.cast_prod] at h
    refine h.trans ?_
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    exact Nat.cast_pred hp1
  have hden : (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  rw [div_eq_iff hphi]
  rw [Finset.prod_div_distrib]
  rw [div_mul_eq_mul_div]
  rw [eq_div_iff hden]
  calc (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1)
      = (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) := hcast.symm
    _ = (∏ p ∈ n.primeFactors, (p : ℝ)) * (Nat.totient n : ℝ) := by ring

/-- LEAF. Step two: the extremal comparison of the prime factor product with the product over the first as many primes, where the count is the number of distinct prime factors of n. -/
theorem rs15_extremal_product (n : ℕ) (hn : 3 ≤ n) :
    (Nat.nth Nat.Prime (n.primeFactors.card - 1)).Prime ∧
      ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
        ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (n.primeFactors.card - 1)),
          (p : ℝ) / ((p : ℝ) - 1) := by
  have hk : 1 ≤ n.primeFactors.card := rs15_primeFactors_card_pos_k9x (by omega)
  constructor
  · exact Nat.prime_nth_prime _
  · exact rs15_prod_le_first_k9x n.primeFactors.card n.primeFactors rfl hk
      (fun p hp => Nat.prime_of_mem_primeFactors hp)

/-- LEAF. Step three: the primorial of the largest selected prime is at most n, and for n at least 56 the real logarithm of n is at least four. -/
theorem rs15_primorial_domain (n : ℕ) (hn : 56 ≤ n) :
    primorial (Nat.nth Nat.Prime (n.primeFactors.card - 1)) ≤ n ∧
      4 ≤ log (n : ℝ) := by
  have hk : 1 ≤ n.primeFactors.card := rs15_primeFactors_card_pos_k9x (by omega)
  constructor
  · have hprim : primorial (Nat.nth Nat.Prime (n.primeFactors.card - 1)) =
        ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (n.primeFactors.card - 1)), p := rfl
    rw [hprim]
    have h1 : ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (n.primeFactors.card - 1)), p ≤
        ∏ p ∈ n.primeFactors, p :=
      rs15_prod_first_le_k9x n.primeFactors.card n.primeFactors rfl hk
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have h2 : ∏ p ∈ n.primeFactors, p ≤ n :=
      Nat.le_of_dvd (by omega : 0 < n) (Nat.prod_primeFactors_dvd n)
    exact le_trans h1 h2
  · have hnR : (56 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : (4 : ℝ) ≤ log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < n)]
      have hexp4 : Real.exp (4 : ℝ) < 56 := by
        have h1 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        have hbase : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
        have hpow : (2.7182818286 : ℝ) ^ 4 < 56 := by norm_num
        exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le hbase.le 4) hpow
      exact le_of_lt (lt_of_lt_of_le hexp4 hnR)
    exact hlog

/-- LEAF. Step four: the analytic Mertens product estimate for the primorial range, bounding the product over primes up to Q by the logarithmic expression for every real y at least four and at least the log primorial. -/
theorem rs15_product_estimate (Q : ℕ) (hQ : Q.Prime) (y : ℝ)
    (hy4 : 4 ≤ y) (hy : log (primorial Q : ℝ) ≤ y) :
    ∏ p ∈ Nat.primesLE Q, (p : ℝ) / ((p : ℝ) - 1) <
      exp eulerMascheroniConstant * log y + 2.50637 / log y := by
  sorry

private lemma rs15_small_totient_le_k9x {n : ℕ} (hn3 : 3 ≤ n) (hn56 : n < 56) :
    (n : ℝ) / Nat.totient n ≤ 15 / 4 := by
  have hnat : 4 * n ≤ 15 * Nat.totient n := by
    interval_cases n <;> decide
  have hpos : (0 : ℝ) < Nat.totient n := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have hcast : (4 : ℝ) * (n : ℝ) ≤ 15 * (Nat.totient n : ℝ) := by
    exact_mod_cast hnat
  rw [div_le_iff₀ hpos]
  nlinarith

private lemma rs15_rhs_gt_k9x (L : ℝ) (hL : 0 < L) :
    (21 / 5 : ℝ) < exp eulerMascheroniConstant * L + 2.50637 / L := by
  have hg : (1.78104 : ℝ) ≤ exp eulerMascheroniConstant := by
    have hs := Real.sum_le_exp_of_nonneg (x := 0.57720) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    have he := Real.exp_le_exp.mpr LeanLab.ChenExplicit.Gamma.gamma_gt.le
    linarith
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have hX : 0 < 1.78104 * L ^ 2 - (21 / 5) * L + 2.50637 := by
    have hid : 4 * 1.78104 * (1.78104 * L ^ 2 - (21 / 5) * L + 2.50637) =
        (2 * 1.78104 * L - 21 / 5) ^ 2 + (4 * 1.78104 * 2.50637 - (21 / 5) ^ 2) := by
      ring
    have hconst : (0 : ℝ) < 4 * 1.78104 * 2.50637 - (21 / 5) ^ 2 := by norm_num
    have hpos : 0 < (2 * 1.78104 * L - 21 / 5) ^ 2 +
        (4 * 1.78104 * 2.50637 - (21 / 5) ^ 2) := by
      nlinarith [sq_nonneg (2 * 1.78104 * L - 21 / 5)]
    rw [← hid] at hpos
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 4 * 1.78104)).mp hpos
  have heL : 1.78104 * L ^ 2 ≤ exp eulerMascheroniConstant * L ^ 2 :=
    mul_le_mul_of_nonneg_right hg hL2
  have hquad : 0 < exp eulerMascheroniConstant * L ^ 2 - (21 / 5) * L + 2.50637 := by
    linarith
  have : 0 < (exp eulerMascheroniConstant * L + 2.50637 / L) - 21 / 5 := by
    have hmul : L * ((exp eulerMascheroniConstant * L + 2.50637 / L) - 21 / 5) =
        exp eulerMascheroniConstant * L ^ 2 - (21 / 5) * L + 2.50637 := by
      field_simp [hL.ne']
      ring
    have hpos : 0 < L * ((exp eulerMascheroniConstant * L + 2.50637 / L) - 21 / 5) := by
      rw [hmul]
      exact hquad
    exact (mul_pos_iff_of_pos_left hL).mp hpos
  linarith

/-- LEAF. Step five: the finite base range, the target bound for every n from three up to 55. -/
theorem rs15_small_range (n : ℕ) (hn3 : 3 ≤ n) (hn56 : n < 56) :
    (n : ℝ) / Nat.totient n <
      exp eulerMascheroniConstant * log (log n) + 2.50637 / log (log n) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlog : (1 : ℝ) < log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith : (0 : ℝ) < n)]
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    exact h1.trans_le hnR
  have hL : 0 < log (log (n : ℝ)) := Real.log_pos hlog
  have hlhs := rs15_small_totient_le_k9x hn3 hn56
  have hrhs := rs15_rhs_gt_k9x (log (log (n : ℝ))) hL
  linarith

/-- The split assembly: the target statement follows from the five leaves. -/
theorem rosser_schoenfeld_15_split {n : ℕ} (hn : 3 ≤ n) (hne : n ≠ 223092870) :
    (n : ℝ) / Nat.totient n <
      exp eulerMascheroniConstant * log (log n) + 2.50637 / log (log n) := by
  by_cases hsmall : n < 56
  · exact rs15_small_range n hn hsmall
  · have hn56 : 56 ≤ n := by omega
    have hid := rs15_totient_product n hn
    obtain ⟨hQprime, hprod_le⟩ := rs15_extremal_product n hn
    obtain ⟨hprima_le, hlog4⟩ := rs15_primorial_domain n hn56
    have hlogprim : log (primorial (Nat.nth Nat.Prime (n.primeFactors.card - 1)) : ℝ) ≤
        log (n : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast (primorial_pos (Nat.nth Nat.Prime (n.primeFactors.card - 1)))
      · exact_mod_cast hprima_le
    have hest := rs15_product_estimate (Nat.nth Nat.Prime (n.primeFactors.card - 1))
      hQprime (log (n : ℝ)) hlog4 hlogprim
    calc
      (n : ℝ) / Nat.totient n
          = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := hid
      _ ≤ ∏ p ∈ Nat.primesLE (Nat.nth Nat.Prime (n.primeFactors.card - 1)),
            (p : ℝ) / ((p : ℝ) - 1) := hprod_le
      _ < exp eulerMascheroniConstant * log (log (n : ℝ)) +
            2.50637 / log (log (n : ℝ)) := hest

end LeanLab.Tao2012.Decomp1555
