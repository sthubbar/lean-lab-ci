import LeanLab.BHP1997.SPLIT_leaf_upper_terminal_schedule

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem not_leaf_prime_cell_model_budget :
    ¬ (type_of% @leaf_prime_cell_model_budget) := by
  intro h
  classical
  obtain ⟨D7, hD7def⟩ : ∃ D : (Fin 7 → ℝ) → Prop, D = fun _ => True :=
    ⟨fun _ => True, rfl⟩
  let z7 : (Fin 8 → ℕ) → Fin 8 → ℝ := fun p i =>
    if (i : ℕ) < 7 then (if p i = 1 then 0 else (p i : ℝ) + 1) else 0
  have hM : ∀ x k, ∀ u ∈ (k : ℕ).divisors,
      (((Fintype.piFinset fun _ : Fin 8 => k.divisors).filter
          (fun n => (∏ i, n i) = k ∧
            D7 (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x))).filter
        (fun p => (∏ i, roughIndicator (p i) ⌈z7 p i⌉₊) ≠ 0 ∧
          (∏ i : Fin 7, p i.castSucc) = u)).card ≤ 1 := by
    intro x k u hu
    rw [Finset.card_le_one]
    intro p hp r hr
    let q : Fin 8 → ℕ := fun i => if (i : ℕ) < 7 then 1 else k
    have hpq : p = q := by
      rw [Finset.mem_filter] at hp
      obtain ⟨hp_in, hp_rough, hp_prefix⟩ := hp
      rw [Finset.mem_filter] at hp_in
      obtain ⟨hp_pi, hp_prod, hp_D⟩ := hp_in
      have hpi : ∀ i : Fin 8, p i ∈ k.divisors := Fintype.mem_piFinset.mp hp_pi
      have hpos : ∀ i : Fin 8, 0 < p i := by
        intro i
        have hdiv : p i ∣ k := (Nat.mem_divisors.mp (hpi i)).1
        have hk0 : k ≠ 0 := (Nat.mem_divisors.mp (hpi i)).2
        exact Nat.pos_of_ne_zero (fun h0 => hk0 (Nat.eq_zero_of_zero_dvd (by simpa [h0] using hdiv)))
      have hfirst : ∀ i : Fin 8, (i : ℕ) < 7 → p i = 1 := by
        intro i hi
        by_contra hne
        have hfac : roughIndicator (p i) ⌈z7 p i⌉₊ ≠ 0 :=
          (Finset.prod_ne_zero_iff.mp hp_rough) i (Finset.mem_univ i)
        have hz : z7 p i = (p i : ℝ) + 1 := by simp [z7, hi, hne]
        have hceil : ⌈z7 p i⌉₊ = p i + 1 := by
          rw [hz, show (p i : ℝ) + 1 = ((p i + 1 : ℕ) : ℝ) by push_cast; ring]
          exact Nat.ceil_natCast _
        have hzero : roughIndicator (p i) ⌈z7 p i⌉₊ = 0 := by
          rw [hceil]
          unfold roughIndicator
          rw [if_neg]
          intro hcond
          rcases hcond with h1 | hle
          · exact hne h1
          · have := Nat.minFac_le (hpos i)
            omega
        exact hfac hzero
      have hprefix1 : (∏ i : Fin 7, p i.castSucc) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        exact hfirst i.castSucc i.isLt
      have hlast : p (Fin.last 7) = k := by
        have hp8 := Fin.prod_univ_castSucc p
        -- hp8 : ∏ i, p i = (∏ i, p i.castSucc) * p (Fin.last 7) ? maybe order
        rw [hp_prod, hprefix1, one_mul] at hp8
        exact hp8.symm
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simpa [q] using hlast
      · intro j
        simp [q, hfirst j.castSucc j.isLt]
    have hrq : r = q := by
      -- same argument for r
      rw [Finset.mem_filter] at hr
      obtain ⟨hr_in, hr_rough, hr_prefix⟩ := hr
      rw [Finset.mem_filter] at hr_in
      obtain ⟨hr_pi, hr_prod, hr_D⟩ := hr_in
      have hri : ∀ i : Fin 8, r i ∈ k.divisors := Fintype.mem_piFinset.mp hr_pi
      have hpos : ∀ i : Fin 8, 0 < r i := by
        intro i
        have hdiv : r i ∣ k := (Nat.mem_divisors.mp (hri i)).1
        have hk0 : k ≠ 0 := (Nat.mem_divisors.mp (hri i)).2
        exact Nat.pos_of_ne_zero (fun h0 => hk0 (Nat.eq_zero_of_zero_dvd (by simpa [h0] using hdiv)))
      have hfirst : ∀ i : Fin 8, (i : ℕ) < 7 → r i = 1 := by
        intro i hi
        by_contra hne
        have hfac : roughIndicator (r i) ⌈z7 r i⌉₊ ≠ 0 :=
          (Finset.prod_ne_zero_iff.mp hr_rough) i (Finset.mem_univ i)
        have hz : z7 r i = (r i : ℝ) + 1 := by simp [z7, hi, hne]
        have hceil : ⌈z7 r i⌉₊ = r i + 1 := by
          rw [hz, show (r i : ℝ) + 1 = ((r i + 1 : ℕ) : ℝ) by push_cast; ring]
          exact Nat.ceil_natCast _
        have hzero : roughIndicator (r i) ⌈z7 r i⌉₊ = 0 := by
          rw [hceil]
          unfold roughIndicator
          rw [if_neg]
          intro hcond
          rcases hcond with h1 | hle
          · exact hne h1
          · have := Nat.minFac_le (hpos i)
            omega
        exact hfac hzero
      have hprefix1 : (∏ i : Fin 7, r i.castSucc) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        exact hfirst i.castSucc i.isLt
      have hlast : r (Fin.last 7) = k := by
        have hr8 := Fin.prod_univ_castSucc r
        rw [hr_prod, hprefix1, one_mul] at hr8
        exact hr8.symm
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simpa [q] using hlast
      · intro j
        simp [q, hfirst j.castSucc j.isLt]
    rw [hpq, hrq]
  obtain ⟨m, d, cell, hcell, hnonneg, hbudget, hmodel⟩ :=
    h D7 z7 1 hM
  rw [Filter.eventually_atTop] at hmodel
  obtain ⟨X, hX⟩ := hmodel
  let N : ℕ := (Finset.univ : Finset (Fin m)).sup (fun i => d i + 1)
  let ee : ℕ := N + 1
  have hle : ∀ i : Fin m, d i + 1 ≤ N := by
    intro i
    exact Finset.le_sup (f := fun i : Fin m => d i + 1) (Finset.mem_univ i)
  have hlt : ∀ i : Fin m, d i + 1 < ee := by
    intro i
    exact Nat.lt_succ_of_le (hle i)
  let B : ℕ := max (Nat.ceil (Real.exp ((ee : ℝ) ^ 9)) + 1) (Nat.ceil X + 1)
  obtain ⟨q, hqB, hqprime⟩ := Nat.exists_infinite_primes B
  have hq_exp : Real.exp ((ee : ℝ) ^ 9) ≤ (q : ℝ) := by
    have h1 : Real.exp ((ee : ℝ) ^ 9) ≤ (Nat.ceil (Real.exp ((ee : ℝ) ^ 9)) : ℝ) :=
      Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp ((ee : ℝ) ^ 9)) ≤ q := by
      have h2' : Nat.ceil (Real.exp ((ee : ℝ) ^ 9)) + 1 ≤ q :=
        le_trans (le_max_left _ _) hqB
      exact le_trans (Nat.le_succ _) h2'
    exact h1.trans (by exact_mod_cast h2)
  have hqX : X < (q : ℝ) := by
    have h2 : Nat.ceil X + 1 ≤ q := le_trans (le_max_right _ _) hqB
    have h2r : (Nat.ceil X : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h2
    have hXle : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
    linarith
  have hq2 : 2 ≤ q := hqprime.two_le
  have hqpos : 0 < q := by omega
  have hqne : q ≠ 0 := by omega
  have hee1 : 1 ≤ ee := Nat.succ_le_succ (Nat.zero_le N)
  have hpow_ge_q : q ≤ q ^ ee := by
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left q (pow_pos hqpos N) -- maybe wrong orientation
  let x : ℝ := ((q ^ ee : ℕ) : ℝ)
  have hxX : X ≤ x := by
    have hqle : (q : ℝ) ≤ x := by
      change (q : ℝ) ≤ ((q ^ ee : ℕ) : ℝ)
      exact_mod_cast hpow_ge_q
    linarith
  have hxpos : 0 < x := by
    have : 0 < q ^ ee := pow_pos hqpos ee
    change 0 < ((q ^ ee : ℕ) : ℝ)
    exact_mod_cast this
  have hmem : q ^ ee ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ := by
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · rw [Nat.floor_lt' (pow_ne_zero ee hqne)]
      have hw := referenceWidth_pos hxpos
      have hxeq : x = ((q ^ ee : ℕ) : ℝ) := rfl
      linarith
    · change q ^ ee ≤ ⌊((q ^ ee : ℕ) : ℝ)⌋₊
      rw [Nat.floor_natCast]
  have hmod := hX x hxX (q ^ ee) hmem
  have hbuch : ∀ (y : ℝ) (n : ℕ), 0 < n → buchstabSum 7 D7 z7 y n = -1 := by
    intro y n hn
    classical
    let q0 : Fin 8 → ℕ := fun i => if (i : ℕ) < 7 then 1 else n
    have hq0mem : q0 ∈ (Fintype.piFinset fun _ : Fin 8 => n.divisors).filter
        (fun m' => (∏ i, m' i) = n ∧
          D7 (fun i : Fin 7 => Real.log (m' i.castSucc : ℝ) / Real.log y)) := by
      rw [Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
      · intro i
        by_cases hi : (i : ℕ) < 7
        · have : q0 i = 1 := by simp [q0, hi]
          rw [this]
          exact Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
        · have : q0 i = n := by simp [q0, hi]
          rw [this]
          exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
      · have hprod8 := Fin.prod_univ_castSucc q0
        have hfirst : (∏ i : Fin 7, q0 i.castSucc) = 1 := by
          apply Finset.prod_eq_one
          intro i _
          simp [q0, i.isLt]
        rw [hprod8, hfirst, one_mul]
        simp [q0]
      · rw [hD7def]
        trivial
    unfold buchstabSum
    rw [Finset.sum_eq_single q0]
    · have hrough : (∏ i, roughIndicator (q0 i) ⌈z7 q0 i⌉₊) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        by_cases hi : (i : ℕ) < 7
        · have hqi : q0 i = 1 := by simp [q0, hi]
          have hz : z7 q0 i = 0 := by simp [z7, hi, hqi]
          rw [hqi, hz]
          unfold roughIndicator
          simp
        · have hqi : q0 i = n := by simp [q0, hi]
          have hz : z7 q0 i = 0 := by simp [z7, hi]
          rw [hqi, hz]
          unfold roughIndicator
          simp
      rw [hrough]
      norm_num
    · intro m' hm hneq
      rw [Finset.mem_filter] at hm
      obtain ⟨hm_pi, hm_prod, hm_D⟩ := hm
      have hmdiv : ∀ i : Fin 8, m' i ∈ n.divisors := Fintype.mem_piFinset.mp hm_pi
      have hmpos : ∀ i : Fin 8, 0 < m' i := by
        intro i
        have hdiv : m' i ∣ n := (Nat.mem_divisors.mp (hmdiv i)).1
        have hn0 : n ≠ 0 := (Nat.mem_divisors.mp (hmdiv i)).2
        exact Nat.pos_of_ne_zero (fun h0 => hn0 (Nat.eq_zero_of_zero_dvd (by simpa [h0] using hdiv)))
      have hex : ∃ i : Fin 8, (i : ℕ) < 7 ∧ m' i ≠ 1 := by
        by_contra hnone
        apply hneq
        push_neg at hnone
        have hfirst : ∀ i : Fin 8, (i : ℕ) < 7 → m' i = 1 := fun i hi => hnone i hi
        have hlast : m' (Fin.last 7) = n := by
          have hprod8 := Fin.prod_univ_castSucc m'
          have hpre1 : (∏ i : Fin 7, m' i.castSucc) = 1 := by
            apply Finset.prod_eq_one
            intro i _
            exact hfirst i.castSucc i.isLt
          rw [hm_prod, hpre1, one_mul] at hprod8
          exact hprod8.symm
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simpa [q0] using hlast
        · intro j
          simp [q0, hfirst j.castSucc j.isLt]
      obtain ⟨i, hi7, hne⟩ := hex
      have hz : z7 m' i = (m' i : ℝ) + 1 := by simp [z7, hi7, hne]
      have hceil : ⌈z7 m' i⌉₊ = m' i + 1 := by
        rw [hz, show (m' i : ℝ) + 1 = ((m' i + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Nat.ceil_natCast _
      have hzero : roughIndicator (m' i) ⌈z7 m' i⌉₊ = 0 := by
        rw [hceil]
        unfold roughIndicator
        rw [if_neg]
        intro hcond
        rcases hcond with h1 | hle
        · exact hne h1
        · have := Nat.minFac_le (hmpos i)
          omega
      have hprodzero : (∏ i, roughIndicator (m' i) ⌈z7 m' i⌉₊) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      rw [hprodzero]
      norm_num
    · intro hnot
      exact False.elim (hnot hq0mem)
  have hsec : section4SiftedFamily (fun y l => -buchstabSum 7 D7 z7 y l) x (q ^ ee) = 1 := by
    unfold section4SiftedFamily
    change (-buchstabSum 7 D7 z7 x (q ^ ee)) *
      siftedWeight (q ^ ee) ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ = 1
    rw [hbuch x (q ^ ee) (pow_pos hqpos ee)]
    have heepos : (0 : ℝ) < (ee : ℝ) := by exact_mod_cast (Nat.succ_pos N)
    have hLlog : (ee : ℝ) ^ 9 ≤ Real.log (q : ℝ) := by
      have hlog := Real.log_le_log (Real.exp_pos ((ee : ℝ) ^ 9)) hq_exp
      rwa [Real.log_exp] at hlog
    have hLpos : 0 < Real.log (q : ℝ) :=
      lt_of_lt_of_le (pow_pos heepos 9) hLlog
    have hlogineq : 9 * Real.log (ee : ℝ) ≤ Real.log (Real.log (q : ℝ)) := by
      have hepow : 0 < (ee : ℝ) ^ 9 := pow_pos heepos 9
      have hlog := Real.log_le_log hepow hLlog
      rw [Real.log_pow] at hlog
      simpa [mul_comm] using hlog
    have hlogx : Real.log x = (ee : ℝ) * Real.log (q : ℝ) := by
      simp [x, Real.log_pow, Nat.cast_pow]
    have hrealcut : (Real.log x) ^ (9 / 10 : ℝ) ≤ Real.log (q : ℝ) := by
      rw [hlogx]
      have heL : 0 < (ee : ℝ) * Real.log (q : ℝ) := mul_pos heepos hLpos
      rw [Real.rpow_le_iff_le_log heL hLpos]
      rw [Real.log_mul (ne_of_gt heepos) (ne_of_gt hLpos)]
      nlinarith [hlogineq]
    have hzq : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (q : ℝ) := by
      calc Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ Real.exp (Real.log (q : ℝ)) :=
            Real.exp_le_exp.mpr hrealcut
        _ = (q : ℝ) := Real.exp_log (by exact_mod_cast hqpos)
    have hcut : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ (q ^ ee).minFac := by
      rw [hqprime.pow_minFac (Nat.succ_ne_zero N)]
      exact Nat.ceil_le.mpr hzq
    have hsw : siftedWeight (q ^ ee) ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ = 1 := by
      unfold siftedWeight
      rw [if_pos]
      right
      exact hcut
    rw [hsw]
    norm_num
  have hnoTuple : ∀ (L : ℕ), L < ee → ∀ (t : Fin L → ℕ),
      (∀ j, (t j).Prime) → (∏ j, t j) ≠ q ^ ee := by
    intro L hL t ht hprod
    let l : List ℕ := List.ofFn t
    have hlprod : l.prod = q ^ ee := by
      rw [List.prod_ofFn] -- maybe
      exact hprod
    have hlprime : ∀ p ∈ l, p.Prime := by
      intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      exact ht j
    have hperm := Nat.primeFactorsList_unique hlprod hlprime
    have hlen := hperm.length_eq
    have hlenl : l.length = L := List.length_ofFn
    have hlenq : (q ^ ee).primeFactorsList.length = ee := by
      rw [hqprime.primeFactorsList_pow]
      exact List.length_replicate
    omega
  have hcellzero : ∀ i : Fin m,
      (((Fintype.piFinset fun _ : Fin (d i + 1) => (q ^ ee).divisors).filter
        (fun p : Fin (d i + 1) → ℕ => (∏ j, p j) = q ^ ee ∧ (∀ j, (p j).Prime) ∧ Monotone p ∧
          cell i (fun j => Real.log (p j : ℝ) / Real.log x))).card : ℝ) = 0 := by
    intro i
    have hempty : ((Fintype.piFinset fun _ : Fin (d i + 1) => (q ^ ee).divisors).filter
        (fun p : Fin (d i + 1) → ℕ => (∏ j, p j) = q ^ ee ∧ (∀ j, (p j).Prime) ∧ Monotone p ∧
          cell i (fun j => Real.log (p j : ℝ) / Real.log x))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      exact hnoTuple (d i + 1) (hlt i) p hp.2.1 hp.1
    rw [hempty, Finset.card_empty]
    norm_num
  have hRHS : (∑ i : Fin m,
      (((Fintype.piFinset fun _ : Fin (d i + 1) => (q ^ ee).divisors).filter
        (fun p : Fin (d i + 1) → ℕ => (∏ j, p j) = q ^ ee ∧ (∀ j, (p j).Prime) ∧ Monotone p ∧
          cell i (fun j => Real.log (p j : ℝ) / Real.log x))).card : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact hcellzero i
  rw [hsec, hRHS] at hmod
  norm_num at hmod

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208
