import LeanLab.BakerHarmanPintz1997.FgmBoundAux

namespace LeanLab.BakerHarmanPintz1997.DecompJ883
open Finset Real MeasureTheory intervalIntegral
attribute [local instance] Classical.propDecidable


lemma base_discrepancy_small (t : ℝ) {M V : ℝ} (hM0 : 0 < M) (hMV : M ≤ V)
    (hV2 : V ≤ 2 * M) (hMlt : M < 1) :
    ‖(∑ n ∈ Finset.Ioc ⌊M⌋₊ ⌊V⌋₊, (n : ℂ) ^ (-(t : ℂ) * Complex.I)) -
       ∫ y in M..V, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖
      ≤ 100000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
  have hA0 : ⌊M⌋₊ = 0 := by
    have hle : ((⌊M⌋₊ : ℕ) : ℝ) ≤ M := Nat.floor_le hM0.le
    have hlt : ((⌊M⌋₊ : ℕ) : ℝ) < 1 := lt_of_le_of_lt hle hMlt
    have hlt' : ⌊M⌋₊ < 1 := by exact_mod_cast hlt
    omega
  have hBle1 : ⌊V⌋₊ ≤ 1 := by
    have hle : ((⌊V⌋₊ : ℕ) : ℝ) ≤ V := Nat.floor_le (by linarith)
    have hltV : V < 2 := by nlinarith
    have hlt : ((⌊V⌋₊ : ℕ) : ℝ) < 2 := lt_of_le_of_lt hle hltV
    have hlt' : ⌊V⌋₊ < 2 := by exact_mod_cast hlt
    omega
  have hsum_bound : ‖∑ n ∈ Finset.Ioc ⌊M⌋₊ ⌊V⌋₊, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [hA0]
    have hcard : (Finset.Ioc 0 ⌊V⌋₊).card ≤ 1 := by
      rw [Nat.card_Ioc]; omega
    calc ‖∑ n ∈ Finset.Ioc 0 ⌊V⌋₊, (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊V⌋₊, ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ioc 0 ⌊V⌋₊, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hnpos : 0 < n := (Finset.mem_Ioc.mp hn).1
          have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
          exact norm_cpow_it t hnreal
      _ = ((Finset.Ioc 0 ⌊V⌋₊).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have hint_bound : ‖∫ y in M..V, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
    have h := norm_integral_cpow_it_le t hM0 hMV
    have : V - M ≤ M := by linarith
    linarith
  have htri := norm_sub_le
    (∑ n ∈ Finset.Ioc ⌊M⌋₊ ⌊V⌋₊, (n : ℂ) ^ (-(t : ℂ) * Complex.I))
    (∫ y in M..V, (y : ℂ) ^ (-(t : ℂ) * Complex.I))
  have hlow := rhs_lower_half t
  have hKnn : (0 : ℝ) ≤ Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by linarith
  nlinarith [htri, hsum_bound, hint_bound, hlow, hKnn]

lemma sum_moebius_divisors_eq (q : ℕ) :
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) = if q = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f q)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

lemma sum_moebius_mul_div_eq_totient (q : ℕ) (hq : 0 < q) :
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ((q / d : ℕ) : ℂ) =
      (Nat.totient q : ℂ) := by
  have hsum : ∀ n : ℕ, 0 < n → ∑ i ∈ n.divisors, (Nat.totient i : ℂ) = (n : ℂ) := by
    intro n hn
    have h := congrArg (fun x : ℕ => (x : ℂ)) (Nat.sum_totient n)
    push_cast at h
    exact h
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)).mp hsum
  have h := hinv q hq
  rw [Nat.sum_divisorsAntidiagonal (fun i j : ℕ =>
    (ArithmeticFunction.moebius i : ℂ) * (j : ℂ))] at h
  exact h

lemma totient_div_eq_sum_moebius_div (q : ℕ) (hq : 0 < q) :
    ((Nat.totient q : ℂ) / (q : ℂ)) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := sum_moebius_mul_div_eq_totient q hq
  have hdiv : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ((q / d : ℕ) : ℂ)) /
      (q : ℂ) = (Nat.totient q : ℂ) / (q : ℂ) := by rw [h]
  rw [← hdiv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hcast : ((q / d : ℕ) : ℂ) = (q : ℂ) / (d : ℂ) := Nat.cast_div_charZero hdvd
  rw [hcast]
  field_simp

lemma principal_char_eq_sum (q : ℕ) [NeZero q] {n : ℕ} (hn : 0 < n) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * (if d ∣ n then 1 else 0) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hchi : (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      if Nat.Coprime n q then (1 : ℂ) else 0 := by
    by_cases h : Nat.Coprime n q
    · rw [if_pos h]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 h)
    · rw [if_neg h]
      exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n q).1 hu))
  rw [hchi]
  have hgcd : Nat.gcd n q ≠ 0 := by
    have : 0 < Nat.gcd n q := Nat.gcd_pos_of_pos_left q hn
    omega
  have hfilter : q.divisors.filter (fun d => d ∣ n) = (Nat.gcd n q).divisors := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdq, hqne⟩, hdn⟩
      exact ⟨Nat.dvd_gcd hdn hdq, hgcd⟩
    · rintro ⟨hgd, hgne⟩
      exact ⟨⟨hgd.trans (Nat.gcd_dvd_right n q), Nat.ne_of_gt hq0⟩,
        hgd.trans (Nat.gcd_dvd_left n q)⟩
  have hsum : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * (if d ∣ n then 1 else 0)
      = ∑ d ∈ q.divisors.filter (fun d => d ∣ n), (ArithmeticFunction.moebius d : ℂ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> ring
  rw [hsum, hfilter]
  by_cases hcop : Nat.Coprime n q
  · have hg1 : Nat.gcd n q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [if_pos hcop, hg1]
    simp [ArithmeticFunction.moebius_apply_one]
  · rw [if_neg hcop]
    have hgne : Nat.gcd n q ≠ 1 := fun h1 => hcop (Nat.coprime_iff_gcd_eq_one.mpr h1)
    have h := sum_moebius_divisors_eq (Nat.gcd n q)
    rw [if_neg hgne] at h
    exact h.symm

lemma sum_filter_dvd_eq (f : ℕ → ℂ) {N u : ℝ} (hN : 1 ≤ N) (hNu : N ≤ u) (d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n => d ∣ n), f n
      = ∑ m ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊, f (d * m) := by
  have hdposR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNge0 : (0 : ℝ) ≤ N := by linarith
  refine Finset.sum_nbij' (fun n : ℕ => n / d) (fun m : ℕ => d * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hAn, hnu⟩, hdvd⟩ := hn
    have hdm : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hNlt_n : N < (n : ℝ) := by
      have hNfloor : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
      have hAnR : (⌊N⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        have : ⌊N⌋₊ + 1 ≤ n := by omega
        exact_mod_cast this
      linarith
    have hdmr : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
      have h := congrArg (fun z : ℕ => (z : ℝ)) hdm
      push_cast at h
      rw [mul_comm (d : ℝ)] at h
      exact h
    rw [Finset.mem_Ioc]
    constructor
    · apply (Nat.floor_lt (div_nonneg (by linarith) hdposR.le : (0 : ℝ) ≤ N / (d : ℝ))).mpr
      rw [div_lt_iff₀ hdposR]
      linarith
    · apply Nat.le_floor
      rw [le_div_iff₀ hdposR]
      have hnuR : (n : ℝ) ≤ u := by
        have h1 : (n : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hnu
        have h2 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
        linarith
      linarith
  · intro m hm
    rw [Finset.mem_Ioc] at hm
    obtain ⟨hAm, hmu⟩ := hm
    rw [Finset.mem_filter, Finset.mem_Ioc]
    have hmu_le : (m : ℝ) ≤ u / (d : ℝ) :=
      (Nat.le_floor_iff (div_nonneg (by linarith) hdposR.le : (0 : ℝ) ≤ u / (d : ℝ))).mp hmu
    have hAm_lt : N / (d : ℝ) < (m : ℝ) :=
      (Nat.floor_lt (div_nonneg (by linarith) hdposR.le : (0 : ℝ) ≤ N / (d : ℝ))).mp hAm
    constructor
    · constructor
      · apply (Nat.floor_lt hNge0).mpr
        have h1 : N < (d : ℝ) * (m : ℝ) := by
          have h := (div_lt_iff₀ hdposR).mp hAm_lt
          rwa [mul_comm (m : ℝ) (d : ℝ)] at h
        push_cast
        linarith
      · apply Nat.le_floor
        have h2 : (d : ℝ) * (m : ℝ) ≤ u := by
          have h := (le_div_iff₀ hdposR).mp hmu_le
          rwa [mul_comm (m : ℝ) (d : ℝ)] at h
        push_cast
        linarith
    · exact ⟨m, rfl⟩
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m hm
    exact Nat.mul_div_cancel_left m hd
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

lemma complex_cpow_mul_pos (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (c : ℂ) :
    (((r : ℝ) : ℂ) * ((s : ℝ) : ℂ)) ^ c = ((r : ℂ) ^ c) * ((s : ℂ) ^ c) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hrs0 : ((r : ℝ) : ℂ) * ((s : ℝ) : ℂ) ≠ 0 := mul_ne_zero hr0 hs0
  rw [Complex.cpow_def_of_ne_zero hrs0, Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hs0]
  rw [Complex.log_ofReal_mul hr hs0, ← Complex.ofReal_log hr.le]
  rw [add_mul, Complex.exp_add]

lemma integral_div_identity (t : ℝ) (d : ℕ) (hd : 0 < d) {N u : ℝ}
    (hN : 0 < N) (hNu : N ≤ u) :
    (1 / (d : ℂ)) * ∫ y in N..u, (y : ℂ) ^ (-(t : ℂ) * Complex.I)
      = (d : ℂ) ^ (-(t : ℂ) * Complex.I) *
        ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  let c : ℂ := -(t : ℂ) * Complex.I
  have hdposR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdRne : (d : ℝ) ≠ 0 := hdposR.ne'
  have hNdpos : (0 : ℝ) < N / (d : ℝ) := by positivity
  have hle : N / (d : ℝ) ≤ u / (d : ℝ) := by
    apply div_le_div_of_nonneg_right hNu hdposR.le
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun y : ℝ => (y : ℂ) ^ c)
    (a := N / (d : ℝ)) (b := u / (d : ℝ)) (c := (d : ℝ)) (hc := hdRne)
  rw [show (d : ℝ) * (N / (d : ℝ)) = N by field_simp,
      show (d : ℝ) * (u / (d : ℝ)) = u by field_simp] at hcomp
  have hcongr : ∫ x in N / (d : ℝ)..u / (d : ℝ), (((d : ℝ) * x : ℝ) : ℂ) ^ c =
      ∫ x in N / (d : ℝ)..u / (d : ℝ), (d : ℂ) ^ c * (x : ℂ) ^ c := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hNdpos hx.1
    have hcast : (((d : ℝ) * x : ℝ) : ℂ) = (d : ℂ) * (x : ℂ) := by push_cast; ring
    dsimp only
    rw [hcast]
    simpa only [Complex.ofReal_natCast] using
      complex_cpow_mul_pos (d : ℝ) x hdposR hxpos c
  rw [hcongr, intervalIntegral.integral_const_mul] at hcomp
  have hsmul : (d : ℝ)⁻¹ • (∫ y in N..u, (y : ℂ) ^ c : ℂ) =
      (1 / (d : ℂ)) * ∫ y in N..u, (y : ℂ) ^ c := by
    rw [Complex.real_smul]
    congr 1
    push_cast
    rw [one_div]
  rw [hsmul] at hcomp
  change (1 / (d : ℂ)) * ∫ y in N..u, (y : ℂ) ^ c =
    (d : ℂ) ^ c * ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c
  exact hcomp.symm

lemma card_divisors_le_two_sqrt (q : ℕ) (hq : 1 ≤ q) :
    ((q.divisors.card : ℕ) : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
  let m : ℕ := ⌊Real.sqrt (q : ℝ)⌋₊
  let g : ℕ → ℕ := fun d => min d (q / d)
  let S : Finset ℕ := q.divisors
  have hgmem : ∀ d ∈ S, g d ∈ Finset.Icc 1 m := by
    intro d hd
    have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hqpos : 0 < q := by omega
    have hdq_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hqpos hdvd) hdpos
    have hprod : d * (q / d) = q := Nat.mul_div_cancel' hdvd
    rw [Finset.mem_Icc]
    constructor
    · change 1 ≤ min d (q / d)
      have : 0 < min d (q / d) := Nat.lt_min.mpr ⟨hdpos, hdq_pos⟩
      omega
    · apply Nat.le_floor
      by_contra hcon
      push_neg at hcon
      have hsqrt_sq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
      have hgt1 : Real.sqrt (q : ℝ) < (d : ℝ) := lt_of_lt_of_le hcon (by
        have hle : (g d : ℝ) ≤ (d : ℝ) := by
          dsimp [g]
          exact_mod_cast Nat.min_le_left d (q / d)
        exact hle)
      have hgt2 : Real.sqrt (q : ℝ) < ((q / d : ℕ) : ℝ) := lt_of_lt_of_le hcon (by
        have hle : (g d : ℝ) ≤ ((q / d : ℕ) : ℝ) := by
          dsimp [g]
          exact_mod_cast Nat.min_le_right d (q / d)
        exact hle)
      have hboth_nonneg : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
      have hmul_gt : (q : ℝ) < (d : ℝ) * ((q / d : ℕ) : ℝ) := by
        nlinarith [hgt1, hgt2, hboth_nonneg]
      have hcast : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by
        have := congrArg (fun z : ℕ => (z : ℝ)) hprod
        push_cast at this; linarith
      linarith
  have hfib : ∀ k ∈ S.image g, (S.filter (fun d => g d = k)).card ≤ 2 := by
    intro k hk
    have hsub : S.filter (fun d => g d = k) ⊆ ({k, q / k} : Finset ℕ) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hgd : min d (q / d) = k := hd.2
      have hcases : d = k ∨ q / d = k := by
        rcases le_or_gt d (q / d) with hle | hgt
        · left; rw [min_eq_left hle] at hgd; exact hgd
        · right; rw [min_eq_right hgt.le] at hgd; exact hgd
      rcases hcases with hdk | hqdk
      · simp [hdk]
      · have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd.1
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd.1
        have hkpos : 0 < k := by
          rw [← hgd]
          exact Nat.lt_min.mpr ⟨hdpos, Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos⟩
        have hdm := Nat.mul_div_cancel' hdvd
        have hmul : d * k = q := by
          rw [← hqdk, hdm]
        have hqk : q / k = d := by rw [← hmul, Nat.mul_div_cancel d hkpos]
        simp [hqk]
    calc (S.filter (fun d => g d = k)).card ≤ ({k, q / k} : Finset ℕ).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := by
          have h := Finset.card_insert_le k ({q / k} : Finset ℕ)
          rw [Finset.card_singleton] at h
          exact h
  have hcard_eq := Finset.card_eq_sum_card_fiberwise (f := g) (t := S.image g)
    (fun d hd => Finset.mem_image_of_mem g hd)
  have himcard : (S.image g).card ≤ m := by
    have hsub : S.image g ⊆ Finset.Icc 1 m := by
      intro k hk
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
      exact hgmem d hd
    calc (S.image g).card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
      _ = m := by rw [Nat.card_Icc]; omega
  calc ((S.card : ℕ) : ℝ)
      = ((∑ k ∈ S.image g, (S.filter (fun d => g d = k)).card : ℕ) : ℝ) := by
        rw [hcard_eq]
    _ = ∑ k ∈ S.image g, ((S.filter (fun d => g d = k)).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _k ∈ S.image g, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk; exact_mod_cast hfib k hk
    _ = ((S.image g).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * 2 := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast himcard) (by norm_num)
    _ = 2 * (m : ℝ) := by ring
    _ ≤ 2 * Real.sqrt (q : ℝ) := by
        have hm : (m : ℝ) ≤ Real.sqrt (q : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
        linarith

lemma principal_sum_bound {q : ℕ} (hq : 1 ≤ q)
    (t : ℝ) {N u : ℝ} (hN : 1 ≤ N) (hNu : N ≤ u) (huN : u ≤ 2 * N) :
    ‖(∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        (1 : DirichletCharacter ℂ q) (n : ZMod q) *
          (n : ℂ) ^ (-(t : ℂ) * Complex.I)) -
      ((Nat.totient q : ℂ) / (q : ℂ)) *
        ∫ y in N..u, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖
      ≤ 400000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) *
        Real.log ((q : ℝ) * (|t| + 2)) := by
  haveI : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let c : ℂ := -(t : ℂ) * Complex.I
  have hsum_expand : (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        (1 : DirichletCharacter ℂ q) (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
      = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n => d ∣ n),
            (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    have hpt : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        (1 : DirichletCharacter ℂ q) (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ((if d ∣ n then (1 : ℂ) else 0) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
      intro n hn
      have hnpos : 0 < n := by
        have hA1 : 1 ≤ ⌊N⌋₊ :=
          (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ N)).mpr (by simpa using hN)
        have := (Finset.mem_Ioc.mp hn).1
        omega
      rw [principal_char_eq_sum q hnpos, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d _; ring
    calc ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
          (1 : DirichletCharacter ℂ q) (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
        = ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊, ∑ d ∈ q.divisors,
            (ArithmeticFunction.moebius d : ℂ) *
              ((if d ∣ n then (1 : ℂ) else 0) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) :=
          Finset.sum_congr rfl hpt
      _ = ∑ d ∈ q.divisors, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
            (ArithmeticFunction.moebius d : ℂ) *
              ((if d ∣ n then (1 : ℂ) else 0) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) :=
          Finset.sum_comm
      _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
              ((if d ∣ n then (1 : ℂ) else 0) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
          apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
      _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n => d ∣ n),
              (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
          apply Finset.sum_congr rfl
          intro d _
          congr 1
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n _
          split_ifs <;> ring
  have hsum_d : ∀ d ∈ q.divisors,
      ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n => d ∣ n),
          (n : ℂ) ^ (-(t : ℂ) * Complex.I)
        = (d : ℂ) ^ c *
          ∑ m ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊, (m : ℂ) ^ c := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdRpos : (0 : ℝ) < d := by exact_mod_cast hdpos
    rw [sum_filter_dvd_eq (fun n => (n : ℂ) ^ (-(t : ℂ) * Complex.I)) hN hNu d hdpos]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hM0 : (0 : ℝ) ≤ N / (d : ℝ) := by positivity
    have hmpos : 0 < m := by
      have hAm : ⌊N / (d : ℝ)⌋₊ < m := (Finset.mem_Ioc.mp hm).1
      omega
    have hmRpos : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hpow : ((d * m : ℕ) : ℂ) ^ c = (d : ℂ) ^ c * (m : ℂ) ^ c := by
      have hcast : ((d * m : ℕ) : ℂ) = (d : ℂ) * (m : ℂ) := by push_cast; ring
      rw [hcast]
      simpa only [Complex.ofReal_natCast] using
        complex_cpow_mul_pos (d : ℝ) (m : ℝ) hdRpos hmRpos c
    exact hpow
  have hint_decomp : ((Nat.totient q : ℂ) / (q : ℂ)) *
        ∫ y in N..u, (y : ℂ) ^ (-(t : ℂ) * Complex.I)
      = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ c *
          ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c := by
    rw [totient_div_eq_sum_moebius_div q (by omega)]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have h := integral_div_identity t d hdpos (by linarith) hNu
    calc (ArithmeticFunction.moebius d : ℂ) / (d : ℂ) *
          ∫ y in N..u, (y : ℂ) ^ (-(t : ℂ) * Complex.I)
        = (ArithmeticFunction.moebius d : ℂ) *
            ((1 / (d : ℂ)) * ∫ y in N..u, (y : ℂ) ^ (-(t : ℂ) * Complex.I)) := by ring
      _ = (ArithmeticFunction.moebius d : ℂ) *
            ((d : ℂ) ^ (-(t : ℂ) * Complex.I) *
              ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
          rw [h]
      _ = (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ c *
            ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c := by ring
  have hdecomp : (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        (1 : DirichletCharacter ℂ q) (n : ZMod q) *
          (n : ℂ) ^ (-(t : ℂ) * Complex.I)) -
      ((Nat.totient q : ℂ) / (q : ℂ)) *
        ∫ y in N..u, (y : ℂ) ^ (-(t : ℂ) * Complex.I)
      = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ c *
          ((∑ m ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊, (m : ℂ) ^ c) -
            ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c) := by
    rw [hsum_expand, hint_decomp, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hsum_d d hd]
    ring
  rw [hdecomp]
  have hterm : ∀ d ∈ q.divisors,
      ‖(ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ c *
          ((∑ m ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊, (m : ℂ) ^ c) -
            ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c)‖
      ≤ 100000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdRpos : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hM0 : 0 < N / (d : ℝ) := by positivity
    have hMV : N / (d : ℝ) ≤ u / (d : ℝ) :=
      div_le_div_of_nonneg_right hNu hdRpos.le
    have hV2 : u / (d : ℝ) ≤ 2 * (N / (d : ℝ)) := by
      rw [show 2 * (N / (d : ℝ)) = 2 * N / (d : ℝ) by ring]
      exact div_le_div_of_nonneg_right huN hdRpos.le
    have hcoef : ‖(ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ c‖ ≤ 1 := by
      rw [norm_mul]
      have h1 : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        have h := ArithmeticFunction.abs_moebius_le_one (n := d)
        calc ‖(ArithmeticFunction.moebius d : ℂ)‖ = ((|(ArithmeticFunction.moebius d : ℤ)| : ℤ) : ℝ) := by
              rw [Complex.norm_intCast, ← Int.cast_abs]
          _ ≤ 1 := by exact_mod_cast h
      have h2 : ‖(d : ℂ) ^ c‖ = 1 := by
        dsimp [c]
        exact norm_cpow_it t hdRpos
      calc ‖(ArithmeticFunction.moebius d : ℂ)‖ * ‖(d : ℂ) ^ c‖ ≤ 1 * 1 :=
            mul_le_mul h1 (le_of_eq h2) (norm_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hD : ‖(∑ m ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊, (m : ℂ) ^ c) -
          ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c‖
        ≤ 100000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by
      by_cases hMge : 1 ≤ N / (d : ℝ)
      · dsimp [c]
        exact base_discrepancy t hMge hMV hV2
      · dsimp [c]
        exact base_discrepancy_small t hM0 hMV hV2 (lt_of_not_ge hMge)
    calc ‖((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ c) *
            ((∑ m ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊, (m : ℂ) ^ c) -
              ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c)‖
        = ‖(ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ c‖ *
            ‖(∑ m ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊, (m : ℂ) ^ c) -
              ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c‖ := norm_mul _ _
      _ ≤ 1 * (100000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2)) :=
          mul_le_mul hcoef hD (norm_nonneg _) (by norm_num)
      _ = 100000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := one_mul _
  calc ‖∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ c *
        ((∑ m ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊, (m : ℂ) ^ c) -
          ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c)‖
      ≤ ∑ d ∈ q.divisors, ‖(ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ c *
          ((∑ m ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊, (m : ℂ) ^ c) -
            ∫ x in (N / (d : ℝ))..(u / (d : ℝ)), (x : ℂ) ^ c)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ q.divisors, (100000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2)) :=
        Finset.sum_le_sum hterm
    _ = ((q.divisors.card : ℕ) : ℝ) *
          (100000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.sqrt (q : ℝ)) * (100000 * Real.sqrt (|t| + 1) * Real.log (|t| + 2)) := by
        apply mul_le_mul_of_nonneg_right (card_divisors_le_two_sqrt q hq)
        exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg t]))
    _ = 200000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) * Real.log (|t| + 2) := by ring
    _ ≤ 400000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) *
          Real.log ((q : ℝ) * (|t| + 2)) := by
        have hlog_le : Real.log (|t| + 2) ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
          apply Real.log_le_log (by linarith [abs_nonneg t])
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
          have harg : (0 : ℝ) < |t| + 2 := by linarith [abs_nonneg t]
          have h := mul_le_mul_of_nonneg_right hq1 harg.le
          simpa using h
        have hposstuff : 0 ≤ 200000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hlog_le hposstuff
        have hlog_nonneg : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
          apply Real.log_nonneg
          have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
          have h2 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
          have h := mul_le_mul hq1R h2 (by norm_num) (by linarith)
          simpa using h
        have hposlog : 0 ≤ 200000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) *
            Real.log ((q : ℝ) * (|t| + 2)) := mul_nonneg hposstuff hlog_nonneg
        linarith [hmul, hposlog]


lemma primitiveCharacter_apply_of_coprime {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {n : ℕ} (h : Nat.Coprime n q) :
    χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
  have hnunit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).2 h
  have hm := DirichletCharacter.conductor_dvd_level χ
  rw [DirichletCharacter.toUnitHom_eq_char' χ hnunit]
  have hu : (((hnunit.unit : (ZMod q)ˣ) : ZMod q)) = (n : ZMod q) := hnunit.unit_spec
  calc ((χ.toUnitHom hnunit.unit : ℂˣ) : ℂ)
      = ((((DirichletCharacter.changeLevel hm χ.primitiveCharacter).toUnitHom hnunit.unit : ℂˣ) : ℂ)) := by
          simp [DirichletCharacter.changeLevel_primitiveCharacter]
    _ = ((((χ.primitiveCharacter).toUnitHom (ZMod.unitsMap hm hnunit.unit) : ℂˣ) : ℂ)) := by
          exact congrArg (fun u : ℂˣ => (u : ℂ))
            (by
              simp only [DirichletCharacter.changeLevel_toUnitHom (χ := χ.primitiveCharacter) hm,
                MonoidHom.comp_apply])
    _ = χ.primitiveCharacter (ZMod.unitsMap hm hnunit.unit : ZMod χ.conductor) := by
          symm
          simpa only [IsUnit.unit_of_val_units] using
            (DirichletCharacter.toUnitHom_eq_char' χ.primitiveCharacter
              (ZMod.unitsMap hm hnunit.unit).isUnit)
    _ = χ.primitiveCharacter (n : ZMod χ.conductor) := by
          congr 1
          rw [ZMod.unitsMap_val hm hnunit.unit, hu]
          exact ZMod.cast_natCast hm n

lemma imprimitive_char_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∀ n : ℕ, χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) *
      (if Nat.Coprime n (q / χ.conductor) then (1 : ℂ) else 0) := by
  intro n
  have hm_dvd : χ.conductor ∣ q := DirichletCharacter.conductor_dvd_level χ
  have hqeq : q = χ.conductor * (q / χ.conductor) := (Nat.mul_div_cancel' hm_dvd).symm
  have hm_dvd_q : q / χ.conductor ∣ q :=
    ⟨χ.conductor, by rw [mul_comm]; exact hqeq⟩
  by_cases hcopq : Nat.Coprime n q
  · have hcopm : Nat.Coprime n (q / χ.conductor) := by
      rw [Nat.coprime_iff_gcd_eq_one] at hcopq ⊢
      have hdiv : Nat.gcd n (q / χ.conductor) ∣ Nat.gcd n q :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hm_dvd_q)
      rw [hcopq] at hdiv
      exact Nat.eq_one_of_dvd_one hdiv
    rw [if_pos hcopm, mul_one]
    exact primitiveCharacter_apply_of_coprime hcopq
  · have hχ0 : χ (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ (fun hu => hcopq ((ZMod.isUnit_iff_coprime n q).1 hu))
    rw [hχ0]
    by_cases hcopm : Nat.Coprime n (q / χ.conductor)
    · rw [if_pos hcopm, mul_one]
      have hχ'0 : χ.primitiveCharacter (n : ZMod χ.conductor) = 0 := by
        apply MulChar.map_nonunit
        intro hu
        have hcopc : Nat.Coprime n χ.conductor :=
          (ZMod.isUnit_iff_coprime n χ.conductor).1 hu
        have hmul : Nat.Coprime n (χ.conductor * (q / χ.conductor)) :=
          hcopc.mul_right hcopm
        rw [← hqeq] at hmul
        exact hcopq hmul
      rw [hχ'0]
    · rw [if_neg hcopm, mul_zero]

lemma imprimitive_sum_bound {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1)
    (t : ℝ) {N u : ℝ} (hN : 1 ≤ N) (hNu : N ≤ u) (huN : u ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖
      ≤ 400000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) * Real.log ((q : ℝ) * (|t| + 2)) := by
  haveI : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set qs : ℕ := χ.conductor with hqs
  have hqs_dvd : qs ∣ q := by simpa [hqs] using DirichletCharacter.conductor_dvd_level χ
  have hqs_pos : 0 < qs := by
    have hne : qs ≠ 0 := DirichletCharacter.conductor_ne_zero χ
    exact Nat.pos_of_ne_zero hne
  have hqs_ge2 : 2 ≤ qs := by
    by_contra hlt
    push_neg at hlt
    have hqs1 : qs = 1 := by omega
    have hχeq : χ = 1 := by
      rw [DirichletCharacter.eq_one_iff_conductor_eq_one]
      exact hqs.symm.trans hqs1
    exact hχ1 hχeq
  have hprim : χ.primitiveCharacter.IsPrimitive :=
    DirichletCharacter.primitiveCharacter_isPrimitive χ
  have hprim1 : χ.primitiveCharacter ≠ 1 := by
    intro h1
    have hcon := DirichletCharacter.primitiveCharacter_isPrimitive (χ := χ)
    rw [DirichletCharacter.isPrimitive_def] at hcon
    haveI : NeZero qs := ⟨by omega⟩
    have hc1 : DirichletCharacter.conductor (1 : DirichletCharacter ℂ qs) = 1 :=
      DirichletCharacter.conductor_one
    rw [h1, ← hqs, hc1] at hcon
    omega
  let m : ℕ := q / qs
  have hmpos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hqs_dvd) hqs_pos
  have hq_eq : qs * m = q := Nat.mul_div_cancel' hqs_dvd
  haveI : NeZero m := ⟨by omega⟩
  have hsum_expand : (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
      = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n => d ∣ n),
            χ.primitiveCharacter (n : ZMod qs) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    have hpt : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ((if d ∣ n then χ.primitiveCharacter (n : ZMod qs) else 0) *
            (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
      intro n hn
      have hnpos : 0 < n := by
        have hA1 : 1 ≤ ⌊N⌋₊ :=
          (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ N)).mpr (by simpa using hN)
        have := (Finset.mem_Ioc.mp hn).1
        omega
      rw [imprimitive_char_eq χ n]
      have hind : (if Nat.Coprime n (q / qs) then (1 : ℂ) else 0) =
          ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
            (if d ∣ n then (1 : ℂ) else 0) := by
        have h1 : (if Nat.Coprime n m then (1 : ℂ) else 0) =
            (1 : DirichletCharacter ℂ m) (n : ZMod m) := by
          by_cases hc : Nat.Coprime n m
          · rw [if_pos hc]
            exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime n m).2 hc)).symm
          · rw [if_neg hc]
            exact (MulChar.map_nonunit _ (fun hu => hc ((ZMod.isUnit_iff_coprime n m).1 hu))).symm
        rw [h1]
        exact principal_char_eq_sum m hnpos
      rw [hind, Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    calc ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
          χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
        = ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊, ∑ d ∈ m.divisors,
            (ArithmeticFunction.moebius d : ℂ) *
              ((if d ∣ n then χ.primitiveCharacter (n : ZMod qs) else 0) *
                (n : ℂ) ^ (-(t : ℂ) * Complex.I)) :=
          Finset.sum_congr rfl hpt
      _ = ∑ d ∈ m.divisors, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
            (ArithmeticFunction.moebius d : ℂ) *
              ((if d ∣ n then χ.primitiveCharacter (n : ZMod qs) else 0) *
                (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := Finset.sum_comm
      _ = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
              ((if d ∣ n then χ.primitiveCharacter (n : ZMod qs) else 0) *
                (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
          apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
      _ = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n => d ∣ n),
              χ.primitiveCharacter (n : ZMod qs) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
          apply Finset.sum_congr rfl
          intro d _
          congr 1
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n _
          split_ifs <;> ring
  have hsum_d : ∀ d ∈ m.divisors,
      ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n => d ∣ n),
          χ.primitiveCharacter (n : ZMod qs) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
        = (χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
            χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdRpos : (0 : ℝ) < d := by exact_mod_cast hdpos
    rw [sum_filter_dvd_eq
      (fun n => χ.primitiveCharacter (n : ZMod qs) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
      hN hNu d hdpos]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrpos : 0 < r := by
      have hA : ⌊N / (d : ℝ)⌋₊ < r := (Finset.mem_Ioc.mp hr).1
      omega
    have hrRpos : (0 : ℝ) < r := by exact_mod_cast hrpos
    have hcast1 : ((d * r : ℕ) : ZMod qs) = (d : ZMod qs) * (r : ZMod qs) := by
      push_cast; ring
    rw [hcast1, map_mul]
    have hpow : ((d * r : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
        (d : ℂ) ^ (-(t : ℂ) * Complex.I) * (r : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      have hcast2 : ((d * r : ℕ) : ℂ) = (d : ℂ) * (r : ℂ) := by push_cast; ring
      rw [hcast2]
      simpa only [Complex.ofReal_natCast] using
        complex_cpow_mul_pos (d : ℝ) (r : ℝ) hdRpos hrRpos (-(t : ℂ) * Complex.I)
    rw [hpow]
    ring
  have hterm : ∀ d ∈ m.divisors,
      ‖(ArithmeticFunction.moebius d : ℂ) *
        ((χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
            χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I))‖
      ≤ 100000 * Real.sqrt (qs : ℝ) * Real.sqrt (|t| + 1) *
          Real.log ((qs : ℝ) * (|t| + 2)) := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdRpos : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hcoef : ‖(ArithmeticFunction.moebius d : ℂ) *
        (χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ≤ 1 := by
      rw [norm_mul, norm_mul]
      have h1 : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        have h := ArithmeticFunction.abs_moebius_le_one (n := d)
        calc ‖(ArithmeticFunction.moebius d : ℂ)‖ = ((|(ArithmeticFunction.moebius d : ℤ)| : ℤ) : ℝ) := by
              rw [Complex.norm_intCast, ← Int.cast_abs]
          _ ≤ 1 := by exact_mod_cast h
      have h2 : ‖χ.primitiveCharacter (d : ZMod qs)‖ ≤ 1 :=
        DirichletCharacter.norm_le_one _ _
      have h3 : ‖(d : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := norm_cpow_it t hdRpos
      have h4 : ‖χ.primitiveCharacter (d : ZMod qs)‖ *
          ‖(d : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [h3, mul_one]; exact h2
      calc ‖(ArithmeticFunction.moebius d : ℂ)‖ *
            (‖χ.primitiveCharacter (d : ZMod qs)‖ *
              ‖(d : ℂ) ^ (-(t : ℂ) * Complex.I)‖)
          ≤ 1 * 1 := mul_le_mul h1 h4 (by positivity) (by norm_num)
        _ = 1 := one_mul 1
    have hMV : N / (d : ℝ) ≤ u / (d : ℝ) :=
      div_le_div_of_nonneg_right hNu hdRpos.le
    have hV2 : u / (d : ℝ) ≤ 2 * (N / (d : ℝ)) := by
      rw [show 2 * (N / (d : ℝ)) = 2 * N / (d : ℝ) by ring]
      exact div_le_div_of_nonneg_right huN hdRpos.le
    have hSd : ‖∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
          χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I)‖
        ≤ 100000 * Real.sqrt (qs : ℝ) * Real.sqrt (|t| + 1) *
          Real.log ((qs : ℝ) * (|t| + 2)) := by
      by_cases hMge : 1 ≤ N / (d : ℝ)
      · exact primitive_sum_bound hqs_ge2 hprim hprim1 t hMge hMV hV2
      · have hM0 : 0 < N / (d : ℝ) := div_pos (by linarith) hdRpos
        have hMlt : N / (d : ℝ) < 1 := lt_of_not_ge hMge
        have hA0 : ⌊N / (d : ℝ)⌋₊ = 0 := by
          have hle : ((⌊N / (d : ℝ)⌋₊ : ℕ) : ℝ) ≤ N / (d : ℝ) := Nat.floor_le hM0.le
          have hlt : ((⌊N / (d : ℝ)⌋₊ : ℕ) : ℝ) < 1 := lt_of_le_of_lt hle hMlt
          have : ⌊N / (d : ℝ)⌋₊ < 1 := by exact_mod_cast hlt
          omega
        have hB1 : ⌊u / (d : ℝ)⌋₊ ≤ 1 := by
          have hle : ((⌊u / (d : ℝ)⌋₊ : ℕ) : ℝ) ≤ u / (d : ℝ) := Nat.floor_le (by linarith)
          have hltV : u / (d : ℝ) < 2 := by nlinarith
          have hlt : ((⌊u / (d : ℝ)⌋₊ : ℕ) : ℝ) < 2 := lt_of_le_of_lt hle hltV
          have : ⌊u / (d : ℝ)⌋₊ < 2 := by exact_mod_cast hlt
          omega
        have hsmall : ‖∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
              χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
          rw [hA0]
          have hcard : (Finset.Ioc 0 ⌊u / (d : ℝ)⌋₊).card ≤ 1 := by
            rw [Nat.card_Ioc]; omega
          calc ‖∑ r ∈ Finset.Ioc 0 ⌊u / (d : ℝ)⌋₊,
                χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I)‖
              ≤ ∑ r ∈ Finset.Ioc 0 ⌊u / (d : ℝ)⌋₊,
                  ‖χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _r ∈ Finset.Ioc 0 ⌊u / (d : ℝ)⌋₊, (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro r hr
                rw [norm_mul]
                have hrpos : 0 < r := (Finset.mem_Ioc.mp hr).1
                have hrRpos : (0 : ℝ) < r := by exact_mod_cast hrpos
                have hr1 := DirichletCharacter.norm_le_one
                  (χ.primitiveCharacter) (r : ZMod qs)
                have hr2 : ‖(r : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := norm_cpow_it t hrRpos
                calc ‖χ.primitiveCharacter (r : ZMod qs)‖ *
                      ‖(r : ℂ) ^ (-(t : ℂ) * Complex.I)‖
                    ≤ 1 * 1 := mul_le_mul hr1 (le_of_eq hr2) (norm_nonneg _) (by norm_num)
                  _ = 1 := one_mul 1
            _ = ((Finset.Ioc 0 ⌊u / (d : ℝ)⌋₊).card : ℝ) := by simp
            _ ≤ 1 := by exact_mod_cast hcard
        have hrhs_ge1 : (1 : ℝ) ≤ 100000 * Real.sqrt (qs : ℝ) *
            Real.sqrt (|t| + 1) * Real.log ((qs : ℝ) * (|t| + 2)) := by
          have hqsR : (2 : ℝ) ≤ qs := by exact_mod_cast hqs_ge2
          have hs : (1 : ℝ) ≤ Real.sqrt (qs : ℝ) := Real.one_le_sqrt.mpr (by linarith)
          have hs2 : (1 : ℝ) ≤ Real.sqrt (|t| + 1) :=
            Real.one_le_sqrt.mpr (by linarith [abs_nonneg t])
          have hlog : Real.log 4 ≤ Real.log ((qs : ℝ) * (|t| + 2)) := by
            apply Real.log_le_log (by norm_num)
            have h2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
            have h := mul_le_mul hqsR h2 (by norm_num) (by linarith)
            linarith [h]
          have hl4 : (1 / 2 : ℝ) ≤ Real.log 4 := by
            have hlog4 : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
              ring
            have := Real.log_two_gt_d9
            rw [hlog4]; linarith
          have hloghalf : (1 / 2 : ℝ) ≤ Real.log ((qs : ℝ) * (|t| + 2)) := by linarith
          have hp : (1 : ℝ) ≤ Real.sqrt (qs : ℝ) * Real.sqrt (|t| + 1) := by
            have h := mul_le_mul hs hs2 (by norm_num) (Real.sqrt_nonneg (qs : ℝ))
            simpa using h
          have hX : (1 / 2 : ℝ) ≤ Real.sqrt (qs : ℝ) * Real.sqrt (|t| + 1) *
              Real.log ((qs : ℝ) * (|t| + 2)) := by
            have h := mul_le_mul hp hloghalf (by norm_num)
              (mul_nonneg (Real.sqrt_nonneg (qs : ℝ)) (Real.sqrt_nonneg (|t| + 1)))
            simpa using h
          nlinarith [hX]
        linarith
    calc ‖(ArithmeticFunction.moebius d : ℂ) *
          ((χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
              χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I))‖
        = ‖((ArithmeticFunction.moebius d : ℂ) *
            (χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I))) *
          (∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
              χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I))‖ := by
          rw [← mul_assoc]
      _ = ‖(ArithmeticFunction.moebius d : ℂ) *
            (χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I))‖ *
          ‖∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
              χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I)‖ :=
          norm_mul _ _
      _ ≤ 1 * (100000 * Real.sqrt (qs : ℝ) * Real.sqrt (|t| + 1) *
            Real.log ((qs : ℝ) * (|t| + 2))) :=
          mul_le_mul hcoef hSd (norm_nonneg _) (by norm_num)
      _ = 100000 * Real.sqrt (qs : ℝ) * Real.sqrt (|t| + 1) *
            Real.log ((qs : ℝ) * (|t| + 2)) := one_mul _
  have htotal : ‖∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ((χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
            χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I))‖
      ≤ 400000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) *
        Real.log ((q : ℝ) * (|t| + 2)) := by
    have h1 : ‖∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ((χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
              χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I))‖
        ≤ ∑ d ∈ m.divisors,
            ‖(ArithmeticFunction.moebius d : ℂ) *
              ((χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
                ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
                  χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I))‖ :=
          norm_sum_le _ _
    have h2 : ∑ d ∈ m.divisors,
          ‖(ArithmeticFunction.moebius d : ℂ) *
              ((χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
                ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
                  χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I))‖
        ≤ ∑ _d ∈ m.divisors, (100000 * Real.sqrt (qs : ℝ) * Real.sqrt (|t| + 1) *
            Real.log ((qs : ℝ) * (|t| + 2))) := Finset.sum_le_sum hterm
    have h3 : ∑ _d ∈ m.divisors, (100000 * Real.sqrt (qs : ℝ) * Real.sqrt (|t| + 1) *
            Real.log ((qs : ℝ) * (|t| + 2))) =
        ((m.divisors.card : ℕ) : ℝ) * (100000 * Real.sqrt (qs : ℝ) *
          Real.sqrt (|t| + 1) * Real.log ((qs : ℝ) * (|t| + 2))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : ((m.divisors.card : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) :=
      card_divisors_le_two_sqrt m (by omega)
    have h5 : 2 * Real.sqrt (m : ℝ) * (100000 * Real.sqrt (qs : ℝ) *
          Real.sqrt (|t| + 1) * Real.log ((qs : ℝ) * (|t| + 2))) =
        200000 * (Real.sqrt (m : ℝ) * Real.sqrt (qs : ℝ)) *
          Real.sqrt (|t| + 1) * Real.log ((qs : ℝ) * (|t| + 2)) := by ring
    have hsqrtmul : Real.sqrt (m : ℝ) * Real.sqrt (qs : ℝ) = Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
      congr 1
      have := congrArg (fun z : ℕ => (z : ℝ)) hq_eq
      push_cast at this
      rw [mul_comm (qs : ℝ)] at this
      exact this
    have hlogle : Real.log ((qs : ℝ) * (|t| + 2)) ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
      apply Real.log_le_log
      · have hqsR : (1 : ℝ) ≤ qs := by exact_mod_cast (by omega : 1 ≤ qs)
        have : (0 : ℝ) < |t| + 2 := by linarith [abs_nonneg t]
        exact mul_pos (by linarith) this
      · have hqsR : (qs : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hqs_dvd
        have h2 : (0 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
        exact mul_le_mul_of_nonneg_right hqsR h2
    have h6 : 200000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) *
          Real.log ((qs : ℝ) * (|t| + 2)) ≤
        400000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) *
          Real.log ((q : ℝ) * (|t| + 2)) := by
      have hpos : 0 ≤ 200000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) := by positivity
      have hlog2 : Real.log ((qs : ℝ) * (|t| + 2)) ≤
          Real.log ((q : ℝ) * (|t| + 2)) := hlogle
      have hmul := mul_le_mul_of_nonneg_left hlog2 hpos
      have hlog_nonneg : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
        apply Real.log_nonneg
        have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have h2 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
        have h := mul_le_mul hq1R h2 (by norm_num) (by linarith)
        simpa using h
      have hposlog : 0 ≤ 200000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) *
          Real.log ((q : ℝ) * (|t| + 2)) := mul_nonneg hpos hlog_nonneg
      linarith [hmul, hposlog]
    have hlogqs_nonneg : 0 ≤ Real.log ((qs : ℝ) * (|t| + 2)) := by
      apply Real.log_nonneg
      have hqsR : (2 : ℝ) ≤ qs := by exact_mod_cast hqs_ge2
      have h2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
      have h := mul_le_mul hqsR h2 (by norm_num) (by linarith)
      linarith [h]
    calc ‖∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ((χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
              χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I))‖
        ≤ ∑ d ∈ m.divisors,
            ‖(ArithmeticFunction.moebius d : ℂ) *
              ((χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
                ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
                  χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I))‖ := h1
      _ ≤ ∑ _d ∈ m.divisors, (100000 * Real.sqrt (qs : ℝ) * Real.sqrt (|t| + 1) *
            Real.log ((qs : ℝ) * (|t| + 2))) := h2
      _ = ((m.divisors.card : ℕ) : ℝ) * (100000 * Real.sqrt (qs : ℝ) *
            Real.sqrt (|t| + 1) * Real.log ((qs : ℝ) * (|t| + 2))) := h3
      _ ≤ (2 * Real.sqrt (m : ℝ)) * (100000 * Real.sqrt (qs : ℝ) *
            Real.sqrt (|t| + 1) * Real.log ((qs : ℝ) * (|t| + 2))) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg (by positivity) hlogqs_nonneg)
      _ = 200000 * (Real.sqrt (m : ℝ) * Real.sqrt (qs : ℝ)) *
            Real.sqrt (|t| + 1) * Real.log ((qs : ℝ) * (|t| + 2)) := h5
      _ = 200000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) *
            Real.log ((qs : ℝ) * (|t| + 2)) := by rw [hsqrtmul]
      _ ≤ 400000 * Real.sqrt (q : ℝ) * Real.sqrt (|t| + 1) *
            Real.log ((q : ℝ) * (|t| + 2)) := h6
  have hdecomp : (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊u⌋₊,
        χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
      = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ((χ.primitiveCharacter (d : ZMod qs) * (d : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            ∑ r ∈ Finset.Ioc ⌊N / (d : ℝ)⌋₊ ⌊u / (d : ℝ)⌋₊,
              χ.primitiveCharacter (r : ZMod qs) * (r : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
    rw [hsum_expand]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hsum_d d hd]
  rw [hdecomp]
  exact htotal

lemma fgm_bound_proof :
  ∃ C_FGM : ℝ, 0 < C_FGM ∧
  ∀ q : ℕ, q ≥ 1 → ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
  ∀ N u : ℝ, 1 ≤ N → N ≤ u → u ≤ 2 * N →
  ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) -
    (if χ = 1 then 1 else 0 : ℂ) * (Nat.totient q : ℂ) / (q : ℂ) *
    ∫ y in N..u, (y : ℂ) ^ (-(t : ℂ) * Complex.I)‖
  ≤ C_FGM * (q : ℝ) ^ (1 / 2 : ℝ) * (|t| + 1) ^ (1 / 2 : ℝ) * log ((q : ℝ) * (|t| + 2)) := by
  refine ⟨400000, by norm_num, ?_⟩
  intro q hq χ t N u hN hNu huN
  rw [← Real.sqrt_eq_rpow (x := (q : ℝ)), ← Real.sqrt_eq_rpow (x := |t| + 1)]
  by_cases hχ1 : χ = 1
  · subst hχ1
    have h := principal_sum_bound hq t hN hNu huN
    rw [if_pos rfl]
    simpa using h
  · have h := imprimitive_sum_bound hq χ hχ1 t hN hNu huN
    rw [if_neg hχ1]
    simpa using h

end LeanLab.BakerHarmanPintz1997.DecompJ883
