import LeanLab.HeathBrownPuchta.DecompJ417LeavesC2

/-!
Split of `rosser_schoenfeld_342`: the totient ratio is written as its Euler
product over prime factors, reduced to a primorial, and the primorial case is
separated from the finitely many small and low-omega cases.
-/

open Real

namespace LeanLab.HeathBrownPuchta.DecompJ417LeavesC2

open LeanLab.HeathBrownPuchta.SReduction

/-- Helper: `d/φ(d)` as the Euler product over `d.primeFactors`, for `d ≥ 3`. -/
private theorem ratio_eq_prod_k7q2 (d : ℕ) (hd : 3 ≤ d) :
    (d : ℝ) / (Nat.totient d : ℝ) =
      ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have htot : (Nat.totient d : ℝ) =
      (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors d)
    push_cast at this
    exact this
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hne : ∀ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hd1 : (1 : ℝ) - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp
    rw [hd1]
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity
  rw [htot]
  have hquot : (d : ℝ) / ((d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)) =
      ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [div_mul_cancel_left₀ hdpos.ne', Finset.prod_inv_distrib]
  rw [hquot]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hd1 : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp
  rw [hd1, inv_div]

/-- Helper: `3 < uRS t` whenever `log t > 1`. -/
private theorem three_lt_uRS_k7q2 (t : ℝ) (ht : 1 < Real.log t) :
    (3 : ℝ) < uRS t := by
  unfold uRS
  set s := Real.log (Real.log t)
  have hs : 0 < s := Real.log_pos ht
  have he := exp_gamma_gt
  have hsq := sq_nonneg ((17735 / 10000 : ℝ) * s - 3 / 2)
  have key : (3 : ℝ) * s < (17735 / 10000 : ℝ) * s ^ 2 + 25064 / 10000 := by
    nlinarith
  have hlin : (3 : ℝ) < (17735 / 10000 : ℝ) * s + (25064 : ℝ) / 10000 / s := by
    have hform : (17735 / 10000 : ℝ) * s + (25064 : ℝ) / 10000 / s - 3 =
        ((17735 / 10000 : ℝ) * s ^ 2 + 25064 / 10000 - 3 * s) / s := by
      field_simp
    have hpos : 0 < (17735 / 10000 : ℝ) * s + (25064 : ℝ) / 10000 / s - 3 := by
      rw [hform]
      exact div_pos (by linarith) hs
    linarith
  have hge : (17735 / 10000 : ℝ) * s ≤ Real.exp eulerMascheroniConstant * s :=
    mul_le_mul_of_nonneg_right he hs.le
  linarith

/-- Helper: if `d ≥ 3` has at most two distinct prime factors then `d/φ(d) ≤ 3`. -/
private theorem ratio_le_three_of_card_le_two_k7q2 (d : ℕ) (hd : 3 ≤ d)
    (hcard : d.primeFactors.card ≤ 2) :
    (d : ℝ) / (Nat.totient d : ℝ) ≤ 3 := by
  rw [ratio_eq_prod_k7q2 d hd]
  set S := d.primeFactors
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfpos : ∀ p ∈ S, 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    have hden : 0 < (p : ℝ) - 1 := by linarith
    have : 0 ≤ (p : ℝ) := by linarith
    exact div_nonneg this hden.le
  have hbound3 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (p : ℝ) / ((p : ℝ) - 1) ≤ 3 / 2 := by
    intro p hp hne
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have h3r : (3 : ℝ) ≤ p := by exact_mod_cast h3
    have hden : 0 < (p : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hden]
    linarith
  by_cases h2 : (2 : ℕ) ∈ S
  · have hdis : S = insert 2 (S.erase 2) := (Finset.insert_erase h2).symm
    rw [hdis, Finset.prod_insert (Finset.notMem_erase 2 S)]
    have h2val : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
    rw [h2val]
    have hcardE : (S.erase 2).card ≤ 1 := by
      have hc := Finset.card_erase_of_mem h2
      omega
    have hno2 : ∀ p ∈ S.erase 2, p ≠ 2 := by
      intro p hp
      exact (Finset.mem_erase.mp hp).1
    have hle : ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1) ≤
        (3 / 2 : ℝ) ^ (S.erase 2).card := by
      calc ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∏ _p ∈ S.erase 2, (3 / 2 : ℝ) := by
            apply Finset.prod_le_prod₀
            · intro p hp
              exact hfpos p (Finset.mem_of_mem_erase hp)
            · intro p hp
              exact hbound3 p (hprime p (Finset.mem_of_mem_erase hp)) (hno2 p hp)
        _ = (3 / 2 : ℝ) ^ (S.erase 2).card := by rw [Finset.prod_const]
    have hpow : (3 / 2 : ℝ) ^ (S.erase 2).card ≤ 3 / 2 := by
      have hcases : (S.erase 2).card = 0 ∨ (S.erase 2).card = 1 := by omega
      rcases hcases with h | h
      · simp [h]; norm_num
      · simp [h]
    have hnn : 0 ≤ ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1) :=
      Finset.prod_nonneg fun p hp => hfpos p (Finset.mem_of_mem_erase hp)
    have hprod : ∏ p ∈ S.erase 2, (p : ℝ) / ((p : ℝ) - 1) ≤ 3 / 2 := hle.trans hpow
    nlinarith
  · have hno2 : ∀ p ∈ S, p ≠ 2 := by
      intro p hp h
      exact h2 (h ▸ hp)
    have hle : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤ (3 / 2 : ℝ) ^ S.card := by
      calc ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∏ _p ∈ S, (3 / 2 : ℝ) := by
            apply Finset.prod_le_prod₀
            · intro p hp; exact hfpos p hp
            · intro p hp; exact hbound3 p (hprime p hp) (hno2 p hp)
        _ = (3 / 2 : ℝ) ^ S.card := by rw [Finset.prod_const]
    have hpow : (3 / 2 : ℝ) ^ S.card ≤ 9 / 4 := by
      have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases hcases with h | h | h <;> simp [h] <;> norm_num
    have hprod : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤ 9 / 4 := hle.trans hpow
    nlinarith

/-- Helper: a number below `30` has at most two distinct prime factors. -/
private theorem card_primeFactors_le_two_of_lt_thirty_k7q2 (d : ℕ) (hlt : d < 30) :
    d.primeFactors.card ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ d.primeFactors.card := by omega
  set S := d.primeFactors
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  have he_mem : ∀ i : Fin S.card, e i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hmono : ∀ i j : Fin S.card, i < j → e i < e j :=
    fun i j hij => (S.orderEmbOfFin rfl).strictMono hij
  have he0 : 2 ≤ e ⟨0, by omega⟩ := (hprime _ (he_mem ⟨0, by omega⟩)).two_le
  have he1 : 3 ≤ e ⟨1, by omega⟩ := by
    have hp := hprime _ (he_mem ⟨1, by omega⟩)
    have hlt : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ :=
      hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])
    have hne : e ⟨1, by omega⟩ ≠ 2 := by omega
    omega
  have he2 : 5 ≤ e ⟨2, by omega⟩ := by
    have hp := hprime _ (he_mem ⟨2, by omega⟩)
    have hlt : e ⟨1, by omega⟩ < e ⟨2, by omega⟩ :=
      hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def])
    have hne4 : e ⟨2, by omega⟩ ≠ 4 := by intro h; rw [h] at hp; norm_num at hp
    omega
  set e0 := e ⟨0, by omega⟩
  set e1 := e ⟨1, by omega⟩
  set e2 := e ⟨2, by omega⟩
  have hlt01 : e0 < e1 := hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])
  have hlt12 : e1 < e2 := hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.lt_def])
  have hmem0 : e0 ∈ S := he_mem ⟨0, by omega⟩
  have hmem1 : e1 ∈ S := he_mem ⟨1, by omega⟩
  have hmem2 : e2 ∈ S := he_mem ⟨2, by omega⟩
  have hTsub : ({e0, e1, e2} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hmem0
    · exact hmem1
    · exact hmem2
  have hTprod : (∏ p ∈ ({e0, e1, e2} : Finset ℕ), p) = e0 * e1 * e2 := by
    have hne01 : e0 ≠ e1 := by omega
    have hne02 : e0 ≠ e2 := by omega
    have hne12 : e1 ≠ e2 := by omega
    rw [Finset.prod_insert (by simp [hne01, hne02]),
      Finset.prod_insert (by simp [hne12]), Finset.prod_singleton]
    ring
  have hprod_le : (∏ p ∈ ({e0, e1, e2} : Finset ℕ), p) ≤ ∏ p ∈ S, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le hTsub
    intro p hpS hpT
    have := (hprime p hpS).two_le
    omega
  have h30le : 30 ≤ ∏ p ∈ S, p := by
    calc (30 : ℕ) = 2 * 3 * 5 := by norm_num
      _ ≤ e0 * e1 * e2 := Nat.mul_le_mul (Nat.mul_le_mul he0 he1) he2
      _ = ∏ p ∈ ({e0, e1, e2} : Finset ℕ), p := hTprod.symm
      _ ≤ ∏ p ∈ S, p := hprod_le
  have hdpos : 0 < d := by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨p, hp⟩ := hne
    have hp' : p ∈ d.primeFactors := by simpa [S] using hp
    exact Nat.pos_of_ne_zero (Nat.mem_primeFactors.1 hp').2.2
  have hrad : ∏ p ∈ S, p ≤ d := by
    have hdvd : (∏ p ∈ S, p) ∣ d := by
      have hS : S = d.primeFactors := rfl
      rw [hS]
      exact Nat.prod_primeFactors_dvd d
    exact Nat.le_of_dvd hdpos hdvd
  have h30d : 30 ≤ d := h30le.trans hrad
  omega

/-- Helper: the `i`-th prime is at most the `i`-th smallest element of a set of primes. -/
private theorem nth_prime_le_orderEmb_k7q2 (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∀ (i : ℕ) (hi : i < S.card),
      Nat.nth Nat.Prime i ≤ S.orderEmbOfFin rfl ⟨i, hi⟩ := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [Nat.nth_prime_zero_eq_two]
      have hmem := S.orderEmbOfFin_mem rfl (⟨0, hi⟩ : Fin S.card)
      exact (hS _ hmem).two_le
  | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hmem := S.orderEmbOfFin_mem rfl (⟨i + 1, hi⟩ : Fin S.card)
      have hp := hS _ hmem
      have hlt : Nat.nth Nat.Prime i < S.orderEmbOfFin rfl ⟨i + 1, hi⟩ := by
        refine lt_of_le_of_lt hprev ?_
        exact (S.orderEmbOfFin rfl).strictMono (by
          exact Fin.mk_lt_mk.mpr (by omega))
      have := (Nat.nth_add_one_le_iff (p := Nat.Prime) Nat.infinite_setOfPred_prime hp).mpr hlt
      simpa using this

/-- Helper: the primes up to the `r`-th prime are the first `r` primes. -/
private theorem primesLE_nth_k7q2 (r : ℕ) (hr : 1 ≤ r) :
    Nat.primesLE (Nat.nth Nat.Prime (r - 1)) =
      Finset.univ.image (fun i : Fin r => Nat.nth Nat.Prime i.val) := by
  ext p
  constructor
  · intro hp
    rw [Nat.mem_primesLE] at hp
    obtain ⟨hpk, hpprime⟩ := hp
    have hmem : p ∈ Set.range (Nat.nth Nat.Prime) := by
      rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
      exact hpprime
    obtain ⟨j, rfl⟩ := hmem
    rw [Finset.mem_image]
    refine ⟨⟨j, ?_⟩, Finset.mem_univ _, rfl⟩
    have hle : j ≤ r - 1 := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp hpk
    omega
  · intro hp
    rw [Finset.mem_image] at hp
    obtain ⟨i, -, rfl⟩ := hp
    rw [Nat.mem_primesLE]
    refine ⟨?_, Nat.prime_nth_prime i.val⟩
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)

/-- Helper: the primorial of the `r`-th prime is the product of the first `r` primes. -/
private theorem primorial_nth_eq_prod_k7q2 (r : ℕ) (hr : 1 ≤ r) :
    primorial (Nat.nth Nat.Prime (r - 1)) =
      ∏ i : Fin r, Nat.nth Nat.Prime i.val := by
  have hset := primesLE_nth_k7q2 r hr
  have hinjall : Function.Injective (fun i : Fin r => Nat.nth Nat.Prime i.val) := by
    intro i j hij
    exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij)
  rw [primorial_eq_prod_primesLE, hset, Finset.prod_image hinjall.injOn]

/-- Helper: the primorial at the `r`-th prime is at most the product of any
`r` distinct primes. -/
private theorem primorial_le_prod_primeFactors_k7q2 (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hcard : 1 ≤ S.card) :
    primorial (Nat.nth Nat.Prime (S.card - 1)) ≤ ∏ p ∈ S, p := by
  rw [primorial_nth_eq_prod_k7q2 S.card hcard]
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  have hstep : ∏ i : Fin S.card, Nat.nth Nat.Prime i.val ≤
      ∏ i : Fin S.card, e i := by
    exact Finset.prod_le_prod (fun i _ =>
      nth_prime_le_orderEmb_k7q2 S hS i.val i.isLt)
  have heq : (∏ i : Fin S.card, e i) = ∏ p ∈ S, p := by
    have hinj : Set.InjOn e (Finset.univ : Finset (Fin S.card)) :=
      (S.orderEmbOfFin (rfl : S.card = S.card)).injective.injOn
    have h := Finset.prod_image (s := (Finset.univ : Finset (Fin S.card)))
      (g := e) (f := fun p : ℕ => p) hinj
    rw [Finset.image_orderEmbOfFin_univ] at h
    exact h.symm
  exact hstep.trans_eq heq

/-- Helper: `x ↦ x/(x-1)` is antitone on integers at least `2`. -/
private theorem div_sub_one_anti_k7q2 {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast (le_trans ha hab)
  have hda : 0 < (a : ℝ) - 1 := by linarith
  have hdb : 0 < (b : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ hdb hda]
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  nlinarith

/-- LEAF: finite check of the target inequality on the range `3 ≤ d < 30`. -/
theorem rosser_schoenfeld_342_split_small_case (d : ℕ) (hd : 3 ≤ d) (hlt : d < 30) :
    (d : ℝ) / (Nat.totient d : ℝ) < uRS d := by
  have hcard : d.primeFactors.card ≤ 2 :=
    card_primeFactors_le_two_of_lt_thirty_k7q2 d hlt
  have hratio := ratio_le_three_of_card_le_two_k7q2 d hd hcard
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog : (1 : ℝ) < Real.log d := by
    rw [Real.lt_log_iff_exp_lt hdpos]
    have he1 := Real.exp_one_lt_d9
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    norm_num at he1
    linarith
  have hu := three_lt_uRS_k7q2 (d : ℝ) hlog
  exact lt_of_le_of_lt hratio hu

/-- LEAF: identity expressing `d / φ(d)` as the product of `p / (p - 1)` over
the distinct prime factors of `d`, for `d ≥ 3`. -/
theorem rosser_schoenfeld_342_split_ratio_eq_product (d : ℕ) (hd : 3 ≤ d) :
    (d : ℝ) / (Nat.totient d : ℝ) =
      ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  exact ratio_eq_prod_k7q2 d hd

/-- LEAF: reduction estimate to a primorial when `d ≥ 30` has at least three
distinct prime factors. There is a primorial between `30` and `d` whose
totient ratio dominates the Euler product of `d`. -/
theorem rosser_schoenfeld_342_split_prod_le_primorial (d : ℕ) (hd : 30 ≤ d)
    (hcard : 3 ≤ d.primeFactors.card) :
    ∃ k : ℕ, 30 ≤ primorial k ∧ primorial k ≤ d ∧
      (∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤
        (primorial k : ℝ) / (Nat.totient (primorial k) : ℝ) := by
  set S := d.primeFactors with hSdef
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hr3 : 1 ≤ S.card := by omega
  set k := Nat.nth Nat.Prime (S.card - 1) with hkdef
  have hk5 : 5 ≤ k := by
    have h2 : (2 : ℕ) ≤ S.card - 1 := by omega
    have hle := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr h2
    rwa [Nat.nth_prime_two_eq_five] at hle
  have hk30 : 30 ≤ primorial k := by
    have hmono := primorial_mono hk5
    have h5 : primorial 5 = 30 := by decide
    rwa [h5] at hmono
  have hprim_le_reg : primorial k ≤ ∏ p ∈ S, p :=
    primorial_le_prod_primeFactors_k7q2 S hSprime hr3
  have hrad_dvd : (∏ p ∈ S, p) ∣ d := by
    rw [hSdef]
    exact Nat.prod_primeFactors_dvd d
  have hprim_le_d : primorial k ≤ d := by
    have hrad_le : ∏ p ∈ S, p ≤ d := Nat.le_of_dvd (by omega : 0 < d) hrad_dvd
    exact hprim_le_reg.trans hrad_le
  refine ⟨k, hk30, hprim_le_d, ?_⟩
  have hset : Nat.primesLE k =
      Finset.univ.image (fun i : Fin S.card => Nat.nth Nat.Prime i.val) := by
    rw [hkdef]
    exact primesLE_nth_k7q2 S.card hr3
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  have hLHS_eq : (∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1)) =
      ∏ i : Fin S.card, (e i : ℝ) / ((e i : ℝ) - 1) := by
    have hinjall : Function.Injective e :=
      (S.orderEmbOfFin (rfl : S.card = S.card)).injective
    have h := Finset.prod_image (s := (Finset.univ : Finset (Fin S.card)))
      (g := e) (f := fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)) hinjall.injOn
    rw [Finset.image_orderEmbOfFin_univ] at h
    exact h
  have hRHS_eq : (∏ q ∈ Nat.primesLE k, (q : ℝ) / ((q : ℝ) - 1)) =
      ∏ i : Fin S.card,
        (Nat.nth Nat.Prime i.val : ℝ) / ((Nat.nth Nat.Prime i.val : ℝ) - 1) := by
    have hinjall : Function.Injective (fun i : Fin S.card => Nat.nth Nat.Prime i.val) := by
      intro i j hij
      exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij)
    rw [hset]
    exact Finset.prod_image hinjall.injOn
  have hpt : ∀ i : Fin S.card,
      (e i : ℝ) / ((e i : ℝ) - 1) ≤
        (Nat.nth Nat.Prime i.val : ℝ) / ((Nat.nth Nat.Prime i.val : ℝ) - 1) := by
    intro i
    have hle : Nat.nth Nat.Prime i.val ≤ e i :=
      nth_prime_le_orderEmb_k7q2 S hSprime i.val i.isLt
    have h2 : 2 ≤ Nat.nth Nat.Prime i.val := (Nat.prime_nth_prime i.val).two_le
    exact div_sub_one_anti_k7q2 h2 hle
  have hprod_le :
      (∏ i : Fin S.card, (e i : ℝ) / ((e i : ℝ) - 1)) ≤
        ∏ i : Fin S.card,
          (Nat.nth Nat.Prime i.val : ℝ) / ((Nat.nth Nat.Prime i.val : ℝ) - 1) := by
    apply Finset.prod_le_prod₀
    · intro i _
      have h2 : (2 : ℝ) ≤ (e i : ℕ) := by
        exact_mod_cast (hSprime (e i) (S.orderEmbOfFin_mem rfl i)).two_le
      have hden : 0 < (e i : ℝ) - 1 := by linarith
      have : 0 ≤ (e i : ℝ) := by linarith
      exact div_nonneg this hden.le
    · intro i _; exact hpt i
  rw [ratio_eq_prod_k7q2 (primorial k) (by omega), primeFactors_primorial,
    hRHS_eq, hLHS_eq]
  exact hprod_le

/-- LEAF: the primorial estimate, the totient ratio of any primorial at least
`30` is bounded by `uRS` at that primorial. -/
theorem rosser_schoenfeld_342_split_primorial_ratio (k : ℕ)
    (hk : 30 ≤ primorial k) :
    (primorial k : ℝ) / (Nat.totient (primorial k) : ℝ) <
      uRS (primorial k) := by
  sorry

/-- LEAF: when `d ≥ 30` has at most two distinct prime factors its totient
ratio is at most `3`. -/
theorem rosser_schoenfeld_342_split_low_omega_ratio (d : ℕ) (hd : 30 ≤ d)
    (hcard : d.primeFactors.card ≤ 2) :
    (d : ℝ) / (Nat.totient d : ℝ) ≤ 3 := by
  exact ratio_le_three_of_card_le_two_k7q2 d (by omega) hcard

/-- LEAF: scalar lower estimate `uRS d > 3` for every `d ≥ 30`. -/
theorem rosser_schoenfeld_342_split_uRS_gt_three (d : ℕ) (hd : 30 ≤ d) :
    (3 : ℝ) < uRS (d : ℝ) := by
  have hmono := uRS_mono 30 (d : ℝ) (by norm_num) (by exact_mod_cast hd)
  have hlog : (1 : ℝ) < Real.log 30 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he1 := Real.exp_one_lt_d9
    norm_num at he1
    linarith
  have h30 := three_lt_uRS_k7q2 30 hlog
  exact h30.trans_le hmono

/-- Assembly of the split target from the six leaves above. -/
theorem rosser_schoenfeld_342_split (d : ℕ) (hd : 3 ≤ d) :
    (d : ℝ) / (Nat.totient d : ℝ) < uRS d := by
  by_cases hsmall : d < 30
  · exact rosser_schoenfeld_342_split_small_case d hd hsmall
  · have h30 : 30 ≤ d := by omega
    by_cases hcard : d.primeFactors.card ≤ 2
    · have hr := rosser_schoenfeld_342_split_low_omega_ratio d h30 hcard
      have hu := rosser_schoenfeld_342_split_uRS_gt_three d h30
      linarith
    · have hcard3 : 3 ≤ d.primeFactors.card := by omega
      have heq := rosser_schoenfeld_342_split_ratio_eq_product d hd
      obtain ⟨k, hk30, hkd, hprod⟩ :=
        rosser_schoenfeld_342_split_prod_le_primorial d h30 hcard3
      set m := primorial k with hm
      have hm30 : (30 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk30
      have hmd : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
      have hratio : (d : ℝ) / (Nat.totient d : ℝ) ≤
          (m : ℝ) / (Nat.totient m : ℝ) := by
        rw [heq]
        exact hprod
      have hprim := rosser_schoenfeld_342_split_primorial_ratio k hk30
      have hmono := uRS_mono (m : ℝ) (d : ℝ) hm30 hmd
      linarith

end LeanLab.HeathBrownPuchta.DecompJ417LeavesC2
