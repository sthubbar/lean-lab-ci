import LeanLab.Teravainen2016.SPLIT_leaf_P06_linear_major_prefix

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

private theorem mertens_interval_ge_n7r4c {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hba : (81 : ℝ) / 80 ≤ b / a)
    {X : ℕ} (hX2 : 2 ≤ X) (hlogX : 0 < Real.log X)
    (hlogy : 800 ≤ Real.log ((X : ℝ) ^ (a / 5))) :
    (1 : ℝ) / 200 ≤ ∑ p ∈ (Ioc ⌊(X : ℝ) ^ (a / 5)⌋₊ ⌊(X : ℝ) ^ (b / 5)⌋₊).filter Nat.Prime,
      (1 : ℝ) / p := by
  set y : ℝ := (X : ℝ) ^ (a / 5) with hy_def
  set x : ℝ := (X : ℝ) ^ (b / 5) with hx_def
  have hbpos : 0 < b := lt_trans ha hab
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hypos : 0 < y := Real.rpow_pos_of_pos hXpos _
  have hxpos : 0 < x := Real.rpow_pos_of_pos hXpos _
  have hlogy_id : (800 : ℝ) ≤ Real.log y := hlogy
  have hy2 : (2 : ℝ) ≤ y := by
    have h1 : (2 : ℝ) ≤ Real.exp 800 := by
      have h := Real.add_one_le_exp (800 : ℝ)
      linarith
    have h2 : Real.exp 800 ≤ Real.exp (Real.log y) := Real.exp_le_exp.mpr hlogy_id
    rw [Real.exp_log hypos] at h2
    linarith
  have hy_le_x : y ≤ x := by
    dsimp only [y, x]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega))
      (by linarith : a / 5 ≤ b / 5)
  have hcomb := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy2 hy_le_x
  have hdiff : Real.log (Real.log x) - Real.log (Real.log y) = Real.log (b / a) := by
    have hxlog : Real.log x = (b / 5) * Real.log X := by
      dsimp only [x]; rw [Real.log_rpow hXpos]
    have hylog : Real.log y = (a / 5) * Real.log X := by
      dsimp only [y]; rw [Real.log_rpow hXpos]
    have hxne : (b / 5) * Real.log X ≠ 0 :=
      mul_ne_zero (by positivity : (b / 5 : ℝ) ≠ 0) hlogX.ne'
    have hyne : (a / 5) * Real.log X ≠ 0 :=
      mul_ne_zero (by positivity : (a / 5 : ℝ) ≠ 0) hlogX.ne'
    rw [hxlog, hylog, ← Real.log_div hxne hyne]
    congr 1
    field_simp [hlogX.ne', ha.ne']
  have hratio : (1 : ℝ) / 100 ≤ Real.log (b / a) := by
    have hx0 : (0 : ℝ) ≤ b / a - 1 := by
      have : (1 : ℝ) ≤ b / a := by linarith [hba]
      linarith
    have h1 := Real.le_log_one_add_of_nonneg hx0
    have h1' : (1 : ℝ) + (b / a - 1) = b / a := by ring
    rw [h1'] at h1
    have hxge : (1 : ℝ) / 80 ≤ b / a - 1 := by linarith [hba]
    have h2 : (1 : ℝ) / 100 ≤ 2 * (b / a - 1) / ((b / a - 1) + 2) := by
      have hxpos : (0 : ℝ) < b / a - 1 := by linarith
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) (by positivity : (0 : ℝ) < (b / a - 1) + 2)]
      nlinarith
    linarith
  have herr : 4 / Real.log y ≤ (1 : ℝ) / 200 := by
    have h1 : (1 : ℝ) / Real.log y ≤ 1 / 800 := by
      exact one_div_le_one_div_of_le (by norm_num) hlogy_id
    calc 4 / Real.log y = 4 * (1 / Real.log y) := by ring
      _ ≤ 4 * (1 / 800) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1 / 200 := by norm_num
  have hlow := (abs_le.mp hcomb).1
  rw [hdiff] at hlow
  linarith

private theorem mertens_small_ge_n7r4c {a : ℝ} (ha : 0 < a) {X : ℕ}
    (hy3 : (3 : ℝ) ≤ (X : ℝ) ^ (a / 5)) :
    Real.log (Real.log ((X : ℝ) ^ (a / 5))) - Real.log (Real.log (3 : ℝ)) -
        4 / Real.log (3 : ℝ)
      ≤ ∑ p ∈ (Ioc 3 ⌊(X : ℝ) ^ (a / 5)⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
  have h23 : (2 : ℝ) ≤ 3 := by norm_num
  have hcomb := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block
    (x := (X : ℝ) ^ (a / 5)) (y := (3 : ℝ)) h23 hy3
  have hlow := (abs_le.mp hcomb).1
  linarith

private theorem prime_gt3_not_dvd_216_n7r4c {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ (p : ℤ) ∣ 216 := by
  intro h
  have hnat : p ∣ 216 := by exact_mod_cast h
  have h216 : (216 : ℕ) = 2 ^ 3 * 3 ^ 3 := by norm_num
  rw [h216] at hnat
  have h := (Nat.Prime.dvd_mul hp).mp hnat
  rcases h with h2 | h3
  · have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow h2
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2
    omega
  · have hd3 : p ∣ 3 := hp.dvd_of_dvd_pow h3
    have hp3eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd3
    omega

private theorem isCoprime_prod_seven_216_n7r4c {p : Fin 7 → ℕ}
    (hprime : ∀ i, (p i).Prime) (hgt : ∀ i, 3 < p i) :
    IsCoprime ((∏ i : Fin 7, p i : ℕ) : ℤ) 216 := by
  have hcop : ∀ i, Nat.Coprime (p i) 216 := by
    intro i
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hd : Nat.gcd (p i) 216 ∣ p i := Nat.gcd_dvd_left _ _
    have hcases := (Nat.dvd_prime (hprime i)).mp hd
    rcases hcases with h1 | hpeq
    · exact hne h1
    · have hdvd : p i ∣ 216 := hpeq ▸ Nat.gcd_dvd_right _ _
      exact prime_gt3_not_dvd_216_n7r4c (hprime i) (hgt i) (by exact_mod_cast hdvd)
  have hprod : Nat.Coprime (∏ i : Fin 7, p i) 216 := by
    simpa using Nat.Coprime.prod_left (t := Finset.univ) (s := p) (x := 216)
      (fun i _ => hcop i)
  rw [Int.isCoprime_iff_nat_coprime]
  have hcast : ((↑(∏ i : Fin 7, p i) : ℤ)).natAbs = ∏ i : Fin 7, p i := by
    exact Int.natAbs_natCast (∏ i : Fin 7, p i)
  rw [hcast]
  exact hprod

private theorem natCoprime_seven_18_n7r4c {p : Fin 7 → ℕ}
    (hprime : ∀ i, (p i).Prime) (hgt : ∀ i, 3 < p i) :
    Nat.Coprime 18 (∏ i : Fin 7, p i) := by
  have hcop : ∀ i, Nat.Coprime (p i) 18 := by
    intro i
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hd : Nat.gcd (p i) 18 ∣ p i := Nat.gcd_dvd_left _ _
    have hcases := (Nat.dvd_prime (hprime i)).mp hd
    rcases hcases with h1 | hpeq
    · exact hne h1
    · have hdvd : p i ∣ 18 := hpeq ▸ Nat.gcd_dvd_right _ _
      have hdvd216 : p i ∣ 216 := dvd_trans hdvd (by norm_num)
      exact prime_gt3_not_dvd_216_n7r4c (hprime i) (hgt i) (by exact_mod_cast hdvd216)
  have hprod : Nat.Coprime (∏ i : Fin 7, p i) 18 := by
    simpa using Nat.Coprime.prod_left (t := Finset.univ) (s := p) (x := 18)
      (fun i _ => hcop i)
  exact hprod.symm


private theorem list_prod_le_pow_real_n7r4c {L : List ℕ} {z : ℝ} (hz0 : 0 ≤ z)
    (h : ∀ p ∈ L, (p : ℝ) ≤ z) :
    ((L.prod : ℕ) : ℝ) ≤ z ^ L.length := by
  have hm : ∀ p ∈ L, p ≤ ⌊z⌋₊ := fun p hp => Nat.le_floor (h p hp)
  have h1 : L.prod ≤ ⌊z⌋₊ ^ L.length := List.prod_le_pow_card L ⌊z⌋₊ hm
  have h1r : ((L.prod : ℕ) : ℝ) ≤ ((⌊z⌋₊ : ℕ) : ℝ) ^ L.length := by exact_mod_cast h1
  have h2 : ((⌊z⌋₊ : ℕ) : ℝ) ≤ z := Nat.floor_le hz0
  exact h1r.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _)

private theorem natCoprime_prime_216_n7r4c {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.Coprime p 216 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hd : Nat.gcd p 216 ∣ p := Nat.gcd_dvd_left _ _
  rcases (Nat.dvd_prime hp).mp hd with h1 | hpeq
  · exact hne h1
  · have hdvd : p ∣ 216 := hpeq ▸ Nat.gcd_dvd_right _ _
    exact prime_gt3_not_dvd_216_n7r4c hp hp3 (by exact_mod_cast hdvd)

private theorem natCoprime_prime_18_n7r4c {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.Coprime p 18 := by
  have h216 := natCoprime_prime_216_n7r4c hp hp3
  exact Nat.Coprime.coprime_dvd_right (show (18 : ℕ) ∣ 216 by norm_num) h216

private theorem natCoprime_list_prod_216_n7r4c {L : List ℕ}
    (h : ∀ p ∈ L, p.Prime ∧ 3 < p) : Nat.Coprime L.prod 216 := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have ha := h a (by simp)
      have hL : ∀ p ∈ L, p.Prime ∧ 3 < p := fun p hp => h p (by simp [hp])
      have hmul : Nat.Coprime (a * L.prod) 216 :=
        (natCoprime_prime_216_n7r4c ha.1 ha.2).mul_left (ih hL)
      simpa [List.prod_cons] using hmul

private theorem natCoprime_list_prod_18_n7r4c {L : List ℕ}
    (h : ∀ p ∈ L, p.Prime ∧ 3 < p) : Nat.Coprime 18 L.prod := by
  have h216 := natCoprime_list_prod_216_n7r4c h
  exact (Nat.Coprime.coprime_dvd_right (show (18 : ℕ) ∣ 216 by norm_num) h216).symm

private theorem linArcModuli_mem_of_sorted_primes_n7r4c {X : ℕ} (hX1 : 1 ≤ X)
    {ps : List ℕ} (hprime : ∀ p ∈ ps, p.Prime) (hgt : ∀ p ∈ ps, 3 < p)
    (hz : ∀ p ∈ ps, (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5))
    (hlen : ps.length = 7) (hdec : ps.Pairwise (fun a b => b < a)) :
    ps.prod ∈ linArcModuli (216 : ℤ) X 2 := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  let z : ℝ := (X : ℝ) ^ ((1 : ℝ) / 5)
  have hz0 : 0 ≤ z := Real.rpow_nonneg hXpos.le _
  have hz1 : 1 ≤ z := Real.one_le_rpow hXr1 (by norm_num)
  have hz7 : z ^ 7 = (X : ℝ) ^ ((7 : ℝ) / 5) := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    congr 1
    norm_num
  have hz9 : z ^ 9 = (X : ℝ) ^ ((9 : ℝ) / 5) := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    congr 1
    norm_num
  have hprod_le : ((ps.prod : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) := by
    have h1 : ((ps.prod : ℕ) : ℝ) ≤ z ^ ps.length :=
      list_prod_le_pow_real_n7r4c hz0 hz
    rw [hlen, hz7] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hXr1 (by norm_num : (7 : ℝ) / 5 ≤ (2 : ℝ)))
  unfold linArcModuli
  rw [mem_filter, mem_range]
  constructor
  · exact Nat.lt_succ_iff.mpr (Nat.le_floor hprod_le)
  · constructor
    · unfold LinSupport
      constructor
      · exact hprod_le
      · refine ⟨ps, rfl, hdec, ?_, ?_⟩
        · intro p hp
          exact ⟨hprime p hp, hz p hp⟩
        · intro k hk1 hklen
          have hk4 : k ≤ 4 := by omega
          have hidx : 2 * k - 2 < ps.length := by omega
          have hle7 : 2 * k - 2 ≤ 7 := by omega
          have htake_len : (ps.take (2 * k - 2)).length = 2 * k - 2 := by
            rw [List.length_take, hlen, Nat.min_eq_left hle7]
          have htake_mem : ∀ p ∈ ps.take (2 * k - 2), (p : ℝ) ≤ z := by
            intro p hp
            exact hz p (List.mem_of_mem_take hp)
          have htake_le : (((ps.take (2 * k - 2)).prod : ℕ) : ℝ) ≤ z ^ (2 * k - 2) := by
            have hh := list_prod_le_pow_real_n7r4c hz0 htake_mem
            rwa [htake_len] at hh
          have hget_eq : ps.getD (2 * k - 2) 1 = ps[2 * k - 2]'hidx :=
            List.getD_eq_getElem ps 1 hidx
          have hget_le : ((ps.getD (2 * k - 2) 1 : ℕ) : ℝ) ≤ z := by
            rw [hget_eq]
            exact hz _ (List.getElem_mem (n := 2 * k - 2) (h := hidx))
          have hget_nonneg : (0 : ℝ) ≤ ((ps.getD (2 * k - 2) 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          calc (((ps.take (2 * k - 2)).prod : ℕ) : ℝ) * ((ps.getD (2 * k - 2) 1 : ℕ) : ℝ) ^ 3
              ≤ z ^ (2 * k - 2) * z ^ 3 := by
                exact mul_le_mul htake_le (pow_le_pow_left₀ hget_nonneg hget_le 3)
                  (pow_nonneg hget_nonneg 3) (pow_nonneg hz0 _)
            _ = z ^ (2 * k + 1) := by
                rw [← pow_add]
                congr 1
                omega
            _ ≤ z ^ 9 := pow_le_pow_right₀ hz1 (by omega)
            _ = (X : ℝ) ^ ((9 : ℝ) / 5) := hz9
            _ ≤ (X : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hXr1 (by norm_num : (9 : ℝ) / 5 ≤ (2 : ℝ))
    · rw [Int.isCoprime_iff_nat_coprime]
      have hcast : ((↑ps.prod : ℤ)).natAbs = ps.prod := Int.natAbs_natCast ps.prod
      rw [hcast]
      exact natCoprime_list_prod_216_n7r4c (fun p hp => ⟨hprime p hp, hgt p hp⟩)

private theorem mem_linArcScales_18_n7r4c {X : ℕ}
    (hreach : 18 ≤ ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊)
    {ps : List ℕ} (hprime : ∀ p ∈ ps, p.Prime) (hgt : ∀ p ∈ ps, 3 < p) :
    18 ∈ linArcScales (216 : ℤ) 19 X ps.prod := by
  unfold linArcScales
  rw [mem_filter, mem_Icc]
  refine ⟨⟨by norm_num, hreach⟩, ?_, ?_⟩
  · norm_num
  · have h216 := natCoprime_list_prod_216_n7r4c (fun p hp => ⟨hprime p hp, hgt p hp⟩)
    have h18 : Nat.Coprime ps.prod 18 :=
      Nat.Coprime.coprime_dvd_right (show (18 : ℕ) ∣ 216 by norm_num) h216
    exact h18.symm


private theorem linArcPoint_18_spike_n7r4c {X : ℕ} (hX1 : 1 ≤ X)
    {d n : ℕ} (hdgt : 432 * X < d) (hnlo : X ≤ n) (hnhi : n < 2 * X)
    (hd18 : 18 ∈ linArcScales (216 : ℤ) 19 X d)
    {g : ℕ → ℂ} (hg18 : g 18 = 1) (hgzero : ∀ ℓ, ℓ ≠ 18 → g ℓ = 0)
    (hlogpos : 0 < Real.log (12 * (n : ℝ))) :
    linArcPoint (216 : ℤ) 19 X g d n =
      -(((3 : ℝ) / ((Nat.totient d : ℝ) * Real.log (12 * (n : ℝ)))) : ℂ) := by
  have hXposN : 0 < X := by omega
  have hdpos : 0 < d := by
    have : 0 < 432 * X := by positivity
    omega
  have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hdpos)
  have hind : n ∉ linArcPrimeIndices (216 : ℤ) 19 X 18 d := by
    intro hm
    unfold linArcPrimeIndices at hm
    rw [mem_filter] at hm
    obtain ⟨_, _, hdvd⟩ := hm
    have hpos : (0 : ℤ) < 216 * (n : ℤ) + 19 := by
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      nlinarith
    have hle : (d : ℤ) ≤ 216 * (n : ℤ) + 19 := Int.le_of_dvd hpos hdvd
    have hhi : 216 * (n : ℤ) + 19 < (d : ℤ) := by
      have hnlt : (n : ℤ) < 2 * (X : ℤ) := by exact_mod_cast hnhi
      have hdgtz : (432 : ℤ) * (X : ℤ) < (d : ℤ) := by exact_mod_cast hdgt
      omega
    omega
  have hcoef : linArcModelCoeff (216 : ℤ) 19 d =
      ((54 / (Nat.totient d : ℝ) : ℝ) : ℂ) := by
    unfold linArcModelCoeff
    have hg : Int.gcd ((19 : ℤ) - 1) 216 = 18 := by norm_num
    have hna : (216 : ℤ).natAbs = 216 := by norm_num
    have hdiv : (216 : ℕ) / 18 = 12 := by norm_num
    have htot : Nat.totient 12 = 4 := by decide
    rw [hg, hna, hdiv, htot]
    norm_num
    rw [div_eq_mul_inv]
    ring
  have hden : linArcDenominator (216 : ℤ) 18 n =
      ((18 * Real.log (12 * (n : ℝ)) : ℝ) : ℂ) := by
    unfold linArcDenominator
    congr 1
    congr 1
    norm_num
    ring
  unfold linArcPoint
  rw [Finset.sum_eq_single 18]
  · rw [hg18, one_mul, if_neg hind, zero_sub, hcoef, hden]
    have hreal : -(54 / (Nat.totient d : ℝ)) / (18 * Real.log (12 * (n : ℝ))) =
        -(3 / ((Nat.totient d : ℝ) * Real.log (12 * (n : ℝ)))) := by
      field_simp [hφpos.ne', hlogpos.ne']
      ring
    push_cast
    have hφC : ((Nat.totient d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφpos.ne'
    have hlogC : ((Real.log (12 * (n : ℝ))) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogpos.ne'
    field_simp [hφC, hlogC]
    ring
  · intro b hb hbne
    simp [hgzero b hbne]
  · intro hnot
    exact (hnot hd18).elim

private theorem prefix_norm_lower_18_n7r4c {X k : ℕ} (hX1 : 1 ≤ X) (hk : k ≤ X)
    {d : ℕ} (hdgt : 432 * X < d)
    (hd18 : 18 ∈ linArcScales (216 : ℤ) 19 X d)
    {g : ℕ → ℂ} (hg18 : g 18 = 1) (hgzero : ∀ ℓ, ℓ ≠ 18 → g ℓ = 0) :
    ((3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (X : ℝ))))
      ≤ ‖∑ j ∈ range k, linArcPoint (216 : ℤ) 19 X g d (X + j)‖ := by
  have hXposN : 0 < X := by omega
  have hdpos : 0 < d := by
    have : 0 < 432 * X := by positivity
    omega
  have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hdpos)
  have hlogpos_of (j : ℕ) (hj : j < k) :
      (0 : ℝ) < Real.log (12 * ((X + j : ℕ) : ℝ)) := by
    apply Real.log_pos
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hjX : j < X := lt_of_lt_of_le hj hk
    have hcast : ((X + j : ℕ) : ℝ) = (X : ℝ) + (j : ℝ) := by push_cast; ring
    rw [hcast]
    have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hspike (j : ℕ) (hj : j < k) :
      linArcPoint (216 : ℤ) 19 X g d (X + j) =
        -(((3 : ℝ) / ((Nat.totient d : ℝ) *
          Real.log (12 * ((X + j : ℕ) : ℝ)))) : ℂ) := by
    have hjX : j < X := lt_of_lt_of_le hj hk
    have hlt : X + j < 2 * X := by
      have h := Nat.add_lt_add_left hjX X
      omega
    exact linArcPoint_18_spike_n7r4c (X := X) (d := d) (n := X + j) (g := g)
      hX1 hdgt (Nat.le_add_right X j) hlt hd18 hg18 hgzero (hlogpos_of j hj)
  have hsum : ∑ j ∈ range k, linArcPoint (216 : ℤ) 19 X g d (X + j) =
      -(((∑ j ∈ range k, (3 : ℝ) / ((Nat.totient d : ℝ) *
        Real.log (12 * ((X + j : ℕ) : ℝ)))) : ℝ) : ℂ) := by
    calc ∑ j ∈ range k, linArcPoint (216 : ℤ) 19 X g d (X + j)
        = ∑ j ∈ range k, -(((3 : ℝ) / ((Nat.totient d : ℝ) *
            Real.log (12 * ((X + j : ℕ) : ℝ)))) : ℂ) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hspike j (mem_range.mp hj)
      _ = -(∑ j ∈ range k, (((3 : ℝ) / ((Nat.totient d : ℝ) *
            Real.log (12 * ((X + j : ℕ) : ℝ)))) : ℂ)) := by
          rw [Finset.sum_neg_distrib]
      _ = -(((∑ j ∈ range k, (3 : ℝ) / ((Nat.totient d : ℝ) *
            Real.log (12 * ((X + j : ℕ) : ℝ)))) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          push_cast
          rfl
  rw [hsum]
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ ∑ j ∈ range k, (3 : ℝ) / ((Nat.totient d : ℝ) *
      Real.log (12 * ((X + j : ℕ) : ℝ))) := by
    apply Finset.sum_nonneg
    intro j hj
    have hpos := hlogpos_of j (mem_range.mp hj)
    exact div_nonneg (by norm_num) (mul_nonneg hφpos.le hpos.le)
  rw [abs_of_nonneg hnonneg]
  have hterm_le (j : ℕ) (hj : j < k) :
      (3 : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (X : ℝ))) ≤
        (3 : ℝ) / ((Nat.totient d : ℝ) * Real.log (12 * ((X + j : ℕ) : ℝ))) := by
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hjX : j < X := lt_of_lt_of_le hj hk
    have hcast : ((X + j : ℕ) : ℝ) = (X : ℝ) + (j : ℝ) := by push_cast; ring
    have hargpos : 0 < 12 * ((X + j : ℕ) : ℝ) := by
      rw [hcast]
      have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hargle : 12 * ((X + j : ℕ) : ℝ) ≤ 24 * (X : ℝ) := by
      rw [hcast]
      have hjR : (j : ℝ) < (X : ℝ) := by exact_mod_cast hjX
      linarith
    have hlog_le : Real.log (12 * ((X + j : ℕ) : ℝ)) ≤ Real.log (24 * (X : ℝ)) :=
      Real.log_le_log hargpos hargle
    have hlog24pos : 0 < Real.log (24 * (X : ℝ)) := by
      apply Real.log_pos
      linarith
    have hdenle : (Nat.totient d : ℝ) * Real.log (12 * ((X + j : ℕ) : ℝ)) ≤
        (Nat.totient d : ℝ) * Real.log (24 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le hφpos.le
    have hdenpos : 0 < (Nat.totient d : ℝ) *
        Real.log (12 * ((X + j : ℕ) : ℝ)) :=
      mul_pos hφpos (hlogpos_of j hj)
    have hinv : (1 : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (X : ℝ))) ≤
        (1 : ℝ) / ((Nat.totient d : ℝ) * Real.log (12 * ((X + j : ℕ) : ℝ))) :=
      one_div_le_one_div_of_le hdenpos hdenle
    calc (3 : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (X : ℝ)))
        = 3 * (1 / ((Nat.totient d : ℝ) * Real.log (24 * (X : ℝ)))) := by ring
      _ ≤ 3 * (1 / ((Nat.totient d : ℝ) * Real.log (12 * ((X + j : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = (3 : ℝ) / ((Nat.totient d : ℝ) * Real.log (12 * ((X + j : ℕ) : ℝ))) := by ring
  calc ((3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (X : ℝ))))
      = ∑ j ∈ range k, (3 : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (X : ℝ))) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ ∑ j ∈ range k, (3 : ℝ) / ((Nat.totient d : ℝ) *
          Real.log (12 * ((X + j : ℕ) : ℝ))) :=
        sum_le_sum fun j hj => hterm_le j (mem_range.mp hj)


private theorem prime_dvd_fin_prod_n7r4c {n : ℕ} {p : ℕ} (hp : p.Prime)
    {y : Fin n → ℕ} (h : p ∣ ∏ i, y i) : ∃ i, p ∣ y i := by
  classical
  induction n with
  | zero =>
      simp at h
      exact absurd h (by simp [hp.ne_one])
  | succ n ih =>
      rw [Fin.prod_univ_succ] at h
      rcases hp.dvd_mul.mp h with h0 | htail
      · exact ⟨0, h0⟩
      · obtain ⟨i, hi⟩ := ih htail
        exact ⟨i.succ, hi⟩


private theorem prod_le_prod_real_n7r4c {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) : ∏ i, f i ≤ ∏ i, g i := by
  let F : ι → NNReal := fun i => ⟨f i, hf0 i⟩
  let G : ι → NNReal := fun i => ⟨g i, le_trans (hf0 i) (hfg i)⟩
  have h : (∏ i, F i : NNReal) ≤ ∏ i, G i := by
    apply Finset.prod_le_prod'
    intro i _
    exact hfg i
  have hcast : ((∏ i, F i : NNReal) : ℝ) ≤ ((∏ i, G i : NNReal) : ℝ) := by exact_mod_cast h
  rw [NNReal.coe_prod, NNReal.coe_prod] at hcast
  have hFeq : (∏ i, (F i : ℝ)) = ∏ i, f i := by
    apply Finset.prod_congr rfl
    intro i hi
    rfl
  have hGeq : (∏ i, (G i : ℝ)) = ∏ i, g i := by
    apply Finset.prod_congr rfl
    intro i hi
    rfl
  rwa [hFeq, hGeq] at hcast

private theorem inv_phi_sum_lower_n7r4c {X : ℕ} (hlogX : 10000 ≤ Real.log X) :
    (1 / 200 : ℝ) ^ 6 *
      (Real.log (Real.log X) - (Real.log (Real.log 3) + 4 / Real.log 3 -
        Real.log ((3 : ℝ) / 20)))
      ≤ ∑ d ∈ (linArcModuli (216 : ℤ) X 2).filter (fun d => 432 * X < d),
          (1 : ℝ) / (Nat.totient d : ℝ) := by
  have hXge1 : 1 ≤ X := by
    by_contra h
    have hX0 : X = 0 := by omega
    subst X
    norm_num at hlogX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXge2 : 2 ≤ X := by
    have h1 : Real.exp 10000 ≤ (X : ℝ) := by
      rw [← Real.exp_log hXpos]
      exact Real.exp_le_exp.mpr hlogX
    have h2 : (10001 : ℝ) ≤ Real.exp 10000 := by
      have h := Real.add_one_le_exp (10000 : ℝ)
      linarith
    have h3 : (2 : ℝ) ≤ X := by linarith
    exact_mod_cast h3
  have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast hXge1
  have hlogXpos : 0 < Real.log X := by linarith
  let a : Fin 7 → ℝ := ![(3 : ℝ) / 4, (79 : ℝ) / 100, (83 : ℝ) / 100,
    (87 : ℝ) / 100, (91 : ℝ) / 100, (95 : ℝ) / 100, 1]
  have ha_ge (i : Fin 7) : (3 : ℝ) / 4 ≤ a i := by
    fin_cases i <;> simp [a] <;> norm_num
  have ha_mono : Monotone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a, Fin.le_def] at hij ⊢ <;>
      norm_num at hij ⊢
  let y : Fin 7 → ℝ := fun i => (X : ℝ) ^ (a i / 5)
  have hypos (i : Fin 7) : 0 < y i := Real.rpow_pos_of_pos hXpos _
  have hlogY (i : Fin 7) : 1500 ≤ Real.log (y i) := by
    dsimp only [y]
    rw [Real.log_rpow hXpos]
    have h1 : (3 : ℝ) / 4 ≤ a i := ha_ge i
    have h2 : (3 : ℝ) / 20 ≤ a i / 5 := by linarith
    nlinarith [hlogX, h2]
  have hy_ge3 (i : Fin 7) : (3 : ℝ) ≤ y i := by
    have h1 : (3 : ℝ) ≤ Real.exp 1500 := by
      have h := Real.add_one_le_exp (1500 : ℝ)
      linarith
    have h2 : Real.exp 1500 ≤ Real.exp (Real.log (y i)) :=
      Real.exp_le_exp.mpr (hlogY i)
    rw [Real.exp_log (hypos i)] at h2
    linarith
  have hfloor3 (i : Fin 7) : 3 ≤ ⌊y i⌋₊ := Nat.le_floor (hy_ge3 i)
  have hy_mono : Monotone y := by
    intro i j hij
    dsimp only [y]
    apply Real.rpow_le_rpow_of_exponent_le hXr1
    have h := ha_mono hij
    linarith
  have hfl_le (i j : Fin 7) (hij : i ≤ j) : ⌊y i⌋₊ ≤ ⌊y j⌋₊ :=
    Nat.floor_le_floor (hy_mono hij)
  let prev : Fin 7 → Fin 7 := fun j =>
    ⟨if h : j.val = 0 then 0 else j.val - 1, by
      have := j.isLt
      split_ifs <;> omega⟩
  have hprev_lt (j : Fin 7) (hj : j ≠ 0) : prev j < j := by
    have hjv : j.val ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
    dsimp only [prev]
    simp only [dif_neg hjv]
    rw [Fin.lt_def]
    simp only [Fin.val_mk]
    have := j.isLt
    omega
  have hprev_le (i j : Fin 7) (hij : i < j) : i ≤ prev j := by
    have hjv : j.val ≠ 0 := by
      rw [Fin.lt_def] at hij
      have := i.isLt
      omega
    dsimp only [prev]
    simp only [dif_neg hjv]
    rw [Fin.le_def]
    simp only [Fin.val_mk]
    rw [Fin.lt_def] at hij
    have := i.isLt
    omega
  let A : Fin 7 → Finset ℕ := fun j =>
    (Ioc (if j.val = 0 then 3 else ⌊y (prev j)⌋₊) ⌊y j⌋₊).filter Nat.Prime
  have hA_mem_data {i : Fin 7} {x : ℕ} (hx : x ∈ A i) :
      (if i.val = 0 then 3 else ⌊y (prev i)⌋₊) < x ∧ x ≤ ⌊y i⌋₊ ∧ x.Prime := by
    have h := hx
    dsimp only [A] at h
    rw [mem_filter, mem_Ioc] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hdisj (i j : Fin 7) (p : ℕ) (hpi : p ∈ A i) (hpj : p ∈ A j) : i = j := by
    by_contra hne
    have hdatai := hA_mem_data hpi
    have hdataj := hA_mem_data hpj
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hjv : j.val ≠ 0 := by
        rw [Fin.lt_def] at hij
        have := i.isLt
        omega
      have hlowj : ⌊y (prev j)⌋₊ < p := by
        simpa [hjv] using hdataj.1
      have hile : i ≤ prev j := hprev_le i j hij
      have hmono := hfl_le i (prev j) hile
      omega
    · have hiv : i.val ≠ 0 := by
        rw [Fin.lt_def] at hji
        have := j.isLt
        omega
      have hl : ⌊y (prev i)⌋₊ < p := by
        simpa [hiv] using hdatai.1
      have hle : j ≤ prev i := hprev_le j i hji
      have hmono := hfl_le j (prev i) hle
      omega
  have hprops (x : Fin 7 → ℕ) (hx : x ∈ Fintype.piFinset A) :
      (∀ i, (x i).Prime) ∧ (∀ i, 3 < x i) ∧
      (∀ i, (x i : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5)) ∧
      (∀ i j : Fin 7, i < j → x i < x j) := by
    have hxmem : ∀ i, x i ∈ A i := by
      rwa [Fintype.mem_piFinset] at hx
    have hprime (i : Fin 7) : (x i).Prime := (hA_mem_data (hxmem i)).2.2
    have hup (i : Fin 7) : x i ≤ ⌊y i⌋₊ := (hA_mem_data (hxmem i)).2.1
    have hgt (i : Fin 7) : 3 < x i := by
      have hd := hA_mem_data (hxmem i)
      by_cases hiv : i.val = 0
      · have : (if i.val = 0 then 3 else ⌊y (prev i)⌋₊) = 3 := by simp [hiv]
        rw [this] at hd
        exact hd.1
      · have hlow : ⌊y (prev i)⌋₊ < x i := by simpa [hiv] using hd.1
        have hin0 : i ≠ 0 := fun h => hiv (by simp [h])
        have h3 : 3 ≤ ⌊y (prev i)⌋₊ := hfloor3 (prev i)
        omega
    have hxz (i : Fin 7) : (x i : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := by
      have h1 : (x i : ℝ) ≤ y i :=
        (Nat.cast_le.mpr (hup i)).trans (Nat.floor_le (Real.rpow_nonneg hXpos.le _))
      have hi6 : i ≤ (6 : Fin 7) := Fin.le_last i
      have h2 : y i ≤ y 6 := hy_mono hi6
      have hy6 : y 6 = (X : ℝ) ^ ((1 : ℝ) / 5) := by
        simp [y, a]
      exact h1.trans (h2.trans_eq hy6)
    have hlt (i j : Fin 7) (hij : i < j) : x i < x j := by
      have hjv : j.val ≠ 0 := by
        rw [Fin.lt_def] at hij
        have := i.isLt
        omega
      have hlowj : ⌊y (prev j)⌋₊ < x j := by
        have hd := hA_mem_data (hxmem j)
        simpa [hjv] using hd.1
      have hile : i ≤ prev j := hprev_le i j hij
      have hmono := hfl_le i (prev j) hile
      have hup_i : x i ≤ ⌊y i⌋₊ := hup i
      omega
    exact ⟨hprime, hgt, hxz, hlt⟩
  -- interval sums
  let C0 : ℝ := Real.log (Real.log 3) + 4 / Real.log 3 - Real.log ((3 : ℝ) / 20)
  have hsmall_ge : Real.log (Real.log (y 0)) - Real.log (Real.log 3) -
      4 / Real.log 3 ≤ ∑ p ∈ A 0, (1 : ℝ) / p := by
    have hy3_0 : (3 : ℝ) ≤ (X : ℝ) ^ (((3 : ℝ) / 4) / 5) := by
      have := hy_ge3 0
      simpa [y, a] using this
    have h := mertens_small_ge_n7r4c (a := (3 : ℝ) / 4) (by norm_num) (X := X) hy3_0
    simpa [A, prev, y, a] using h
  have hloglog_y0 : Real.log (Real.log (y 0)) =
      Real.log ((3 : ℝ) / 20) + Real.log (Real.log X) := by
    have hy0log : Real.log (y 0) = ((3 : ℝ) / 20) * Real.log X := by
      dsimp only [y]
      rw [Real.log_rpow hXpos]
      congr 1
      norm_num [a]
    rw [hy0log, Real.log_mul (by positivity) hlogXpos.ne']
  have hsmall : Real.log (Real.log X) - C0 ≤ ∑ p ∈ A 0, (1 : ℝ) / p := by
    dsimp only [C0]
    linarith
  have hbig : ∀ i : Fin 6, (1 : ℝ) / 200 ≤ ∑ p ∈ A i.succ, (1 : ℝ) / p := by
    intro i
    fin_cases i
    · have hlogy : 800 ≤ Real.log ((X : ℝ) ^ (((3 : ℝ) / 4) / 5)) := by
        have h := hlogY 0
        have h1 : 800 ≤ (1500 : ℝ) := by norm_num
        have h2 : Real.log (y 0) = Real.log ((X : ℝ) ^ (((3 : ℝ) / 4) / 5)) := by
          simp [y, a]
        linarith
      have h := mertens_interval_ge_n7r4c (a := (3 : ℝ) / 4) (b := (79 : ℝ) / 100)
        (by norm_num) (by norm_num) (by norm_num) hXge2 hlogXpos hlogy
      simpa [A, prev, y, a] using h
    · have hlogy : 800 ≤ Real.log ((X : ℝ) ^ (((79 : ℝ) / 100) / 5)) := by
        have h := hlogY 1
        have h1 : 800 ≤ (1500 : ℝ) := by norm_num
        have h2 : Real.log (y 1) = Real.log ((X : ℝ) ^ (((79 : ℝ) / 100) / 5)) := by
          simp [y, a]
        linarith
      have h := mertens_interval_ge_n7r4c (a := (79 : ℝ) / 100) (b := (83 : ℝ) / 100)
        (by norm_num) (by norm_num) (by norm_num) hXge2 hlogXpos hlogy
      simpa [A, prev, y, a] using h
    · have hlogy : 800 ≤ Real.log ((X : ℝ) ^ (((83 : ℝ) / 100) / 5)) := by
        have h := hlogY 2
        have h1 : 800 ≤ (1500 : ℝ) := by norm_num
        have h2 : Real.log (y 2) = Real.log ((X : ℝ) ^ (((83 : ℝ) / 100) / 5)) := by
          simp [y, a]
        linarith
      have h := mertens_interval_ge_n7r4c (a := (83 : ℝ) / 100) (b := (87 : ℝ) / 100)
        (by norm_num) (by norm_num) (by norm_num) hXge2 hlogXpos hlogy
      simpa [A, prev, y, a] using h
    · have hlogy : 800 ≤ Real.log ((X : ℝ) ^ (((87 : ℝ) / 100) / 5)) := by
        have h := hlogY 3
        have h1 : 800 ≤ (1500 : ℝ) := by norm_num
        have h2 : Real.log (y 3) = Real.log ((X : ℝ) ^ (((87 : ℝ) / 100) / 5)) := by
          simp [y, a]
        linarith
      have h := mertens_interval_ge_n7r4c (a := (87 : ℝ) / 100) (b := (91 : ℝ) / 100)
        (by norm_num) (by norm_num) (by norm_num) hXge2 hlogXpos hlogy
      simpa [A, prev, y, a] using h
    · have hlogy : 800 ≤ Real.log ((X : ℝ) ^ (((91 : ℝ) / 100) / 5)) := by
        have h := hlogY 4
        have h1 : 800 ≤ (1500 : ℝ) := by norm_num
        have h2 : Real.log (y 4) = Real.log ((X : ℝ) ^ (((91 : ℝ) / 100) / 5)) := by
          simp [y, a]
        linarith
      have h := mertens_interval_ge_n7r4c (a := (91 : ℝ) / 100) (b := (95 : ℝ) / 100)
        (by norm_num) (by norm_num) (by norm_num) hXge2 hlogXpos hlogy
      simpa [A, prev, y, a] using h
    · have hlogy : 800 ≤ Real.log ((X : ℝ) ^ (((95 : ℝ) / 100) / 5)) := by
        have h := hlogY 5
        have h1 : 800 ≤ (1500 : ℝ) := by norm_num
        have h2 : Real.log (y 5) = Real.log ((X : ℝ) ^ (((95 : ℝ) / 100) / 5)) := by
          simp [y, a]
        linarith
      have h := mertens_interval_ge_n7r4c (a := (95 : ℝ) / 100) (b := (1 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) hXge2 hlogXpos hlogy
      simpa [A, prev, y, a] using h
  have hprod_lower :
      (1 / 200 : ℝ) ^ 6 * (Real.log (Real.log X) - C0) ≤
        ∏ i : Fin 7, (∑ p ∈ A i, (1 : ℝ) / p) := by
    rw [Fin.prod_univ_succ]
    have htail : (1 / 200 : ℝ) ^ 6 ≤ ∏ i : Fin 6, ∑ p ∈ A i.succ, (1 : ℝ) / p := by
      have hconst : (1 / 200 : ℝ) ^ 6 = ∏ _i : Fin 6, (1 : ℝ) / 200 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst]
      exact prod_le_prod_real_n7r4c (f := fun _ : Fin 6 => (1 : ℝ) / 200)
        (g := fun i : Fin 6 => ∑ p ∈ A i.succ, (1 : ℝ) / p)
        (fun _ => by norm_num) (fun i => hbig i)
    have hsum0_nonneg : 0 ≤ ∑ p ∈ A 0, (1 : ℝ) / p := by
      apply Finset.sum_nonneg
      intro p hp
      exact div_nonneg zero_le_one (Nat.cast_nonneg p)
    calc (1 / 200 : ℝ) ^ 6 * (Real.log (Real.log X) - C0)
        ≤ (1 / 200 : ℝ) ^ 6 * ∑ p ∈ A 0, (1 : ℝ) / p :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (∑ p ∈ A 0, (1 : ℝ) / p) * (1 / 200 : ℝ) ^ 6 := by ring
      _ ≤ (∑ p ∈ A 0, (1 : ℝ) / p) * ∏ i : Fin 6, ∑ p ∈ A i.succ, (1 : ℝ) / p :=
          mul_le_mul_of_nonneg_left htail hsum0_nonneg
  have hfactor := Finset.prod_univ_sum (t := A)
    (f := fun (_ : Fin 7) (p : ℕ) => (1 : ℝ) / p)
  have hterm (x : Fin 7 → ℕ) :
      (∏ i : Fin 7, (1 : ℝ) / (x i : ℝ)) = 1 / ((∏ i : Fin 7, x i : ℕ) : ℝ) := by
    rw [one_div]
    have h1 : (∏ i : Fin 7, (1 : ℝ) / (x i : ℝ)) =
        ∏ i : Fin 7, ((x i : ℝ))⁻¹ := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [one_div]
    rw [h1, Finset.prod_inv_distrib]
    congr 1
    have h2 : ((∏ i : Fin 7, x i : ℕ) : ℝ) = ∏ i : Fin 7, (x i : ℝ) := by
      simpa using (Nat.cast_prod (R := ℝ) x Finset.univ).symm
    rw [h2]
  let G : (Fin 7 → ℕ) → ℕ := fun x => ∏ i : Fin 7, x i
  have hinj : Set.InjOn G (Fintype.piFinset A) := by
    intro x hx y hy hxy
    funext i
    have hx' : x ∈ Fintype.piFinset A := by simpa using hx
    have hy' : y ∈ Fintype.piFinset A := by simpa using hy
    have hxp := hprops x hx'
    have hyp := hprops y hy'
    have hdvd : x i ∣ G y := by
      have h1 : x i ∣ G x := by
        dsimp only [G]
        exact Finset.dvd_prod_of_mem x (Finset.mem_univ i)
      rwa [hxy] at h1
    obtain ⟨j, hj⟩ := prime_dvd_fin_prod_n7r4c (hxp.1 i) hdvd
    have hxyj : x i = y j := by
      have hcases := (Nat.dvd_prime (hyp.1 j)).mp hj
      rcases hcases with h1 | h2
      · exact absurd h1 (hxp.1 i).ne_one
      · exact h2
    have hmem_i : x i ∈ A i := by
      simp only [Fintype.mem_piFinset] at hx'
      exact hx' i
    have hmem_j : y j ∈ A j := by
      simp only [Fintype.mem_piFinset] at hy'
      exact hy' j
    have hij : i = j := hdisj i j (x i) hmem_i (hxyj ▸ hmem_j)
    subst hij
    exact hxyj
  have htuple1 :
      ∑ x ∈ Fintype.piFinset A, (1 : ℝ) / ((∏ i : Fin 7, x i : ℕ) : ℝ) =
        ∏ i : Fin 7, (∑ p ∈ A i, (1 : ℝ) / p) := by
    calc ∑ x ∈ Fintype.piFinset A, (1 : ℝ) / ((∏ i : Fin 7, x i : ℕ) : ℝ)
        = ∑ x ∈ Fintype.piFinset A, ∏ i : Fin 7, (1 : ℝ) / (x i : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact (hterm x).symm
      _ = ∏ i : Fin 7, (∑ p ∈ A i, (1 : ℝ) / p) := hfactor.symm
  let T : Finset ℕ := (linArcModuli (216 : ℤ) X 2).filter (fun d => 432 * X < d)
  have hsub : (Fintype.piFinset A).image G ⊆ T := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    have hxp := hprops x hx
    have hxmem : ∀ i, x i ∈ A i := by
      rwa [Fintype.mem_piFinset] at hx
    have hdec : ((List.ofFn x).reverse).Pairwise (fun a b => b < a) := by
      rw [List.pairwise_reverse]
      rw [List.pairwise_ofFn]
      intro i j hij
      exact hxp.2.2.2 i j hij
    have hprod_eq : ((List.ofFn x).reverse).prod = G x := by
      rw [List.prod_reverse, List.prod_ofFn]
    have hmod : G x ∈ linArcModuli (216 : ℤ) X 2 := by
      rw [← hprod_eq]
      apply linArcModuli_mem_of_sorted_primes_n7r4c hXge1
        (ps := (List.ofFn x).reverse)
      · intro p hp
        rw [List.mem_reverse, List.mem_ofFn] at hp
        obtain ⟨i, rfl⟩ := hp
        exact hxp.1 i
      · intro p hp
        rw [List.mem_reverse, List.mem_ofFn] at hp
        obtain ⟨i, rfl⟩ := hp
        exact hxp.2.1 i
      · intro p hp
        rw [List.mem_reverse, List.mem_ofFn] at hp
        obtain ⟨i, rfl⟩ := hp
        exact hxp.2.2.1 i
      · simp [List.length_reverse, List.length_ofFn]
      · exact hdec
    have hgt432 : 432 * X < G x := by
      have hx0 : 3 ≤ (x 0 : ℝ) := by
        have h := hxp.2.1 0
        have : (3 : ℝ) ≤ (x 0 : ℕ) := by exact_mod_cast h.le
        exact this
      have hprod_y : ∏ i : Fin 6, y i.castSucc = (X : ℝ) ^ ((51 : ℝ) / 50) := by
        dsimp only [y]
        rw [← Real.rpow_sum_of_pos hXpos]
        congr 1
        norm_num [Fin.sum_univ_succ, a]
      have hfactor_le : ∀ i : Fin 6, (y i.castSucc / 2) ≤ (x i.succ : ℝ) := by
        intro i
        have hmem_j : x i.succ ∈ A i.succ := hxmem i.succ
        have hdj := hA_mem_data hmem_j
        have hprev : prev i.succ = i.castSucc := by
          apply Fin.ext
          dsimp only [prev]
          have hv : (i.succ : Fin 7).val ≠ 0 := by simp
          simp only [dif_neg hv]
          simp
        have hlow : ⌊y i.castSucc⌋₊ < x i.succ := by
          have hjv : (i.succ : Fin 7).val ≠ 0 := by simp
          have := hdj.1
          simp only [hjv, if_false] at this
          rwa [hprev] at this
        have hy3 : (3 : ℝ) ≤ y i.castSucc := hy_ge3 i.castSucc
        have hfloor_gt : y i.castSucc - 1 < (⌊y i.castSucc⌋₊ : ℝ) := by
          have h := Nat.lt_floor_add_one (y i.castSucc)
          linarith
        have hhalf : y i.castSucc / 2 ≤ (⌊y i.castSucc⌋₊ : ℝ) := by linarith
        have hxge : (⌊y i.castSucc⌋₊ : ℝ) ≤ (x i.succ : ℝ) := by
          exact_mod_cast hlow.le
        linarith
      have hprod_x : (∏ i : Fin 6, (x i.succ : ℝ)) ≥
          ∏ i : Fin 6, (y i.castSucc / 2) := by
        exact prod_le_prod_real_n7r4c (f := fun i : Fin 6 => y i.castSucc / 2)
          (g := fun i : Fin 6 => (x i.succ : ℝ))
          (fun i => by
            have : (0 : ℝ) ≤ y i.castSucc := by
              have := hy_ge3 i.castSucc
              linarith
            exact div_nonneg this (by norm_num))
          (fun i => hfactor_le i)
      have hGsplit : (G x : ℝ) = (x 0 : ℝ) * ∏ i : Fin 6, (x i.succ : ℝ) := by
        dsimp only [G]
        rw [Fin.prod_univ_succ]
        push_cast
        rfl
      have hprod_div : ∏ i : Fin 6, (y i.castSucc / 2) =
          ((1 / 2 : ℝ) ^ 6) * ∏ i : Fin 6, y i.castSucc := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        norm_num
        ring
      have hXpow : (X : ℝ) ^ ((1 : ℝ) / 50) = Real.exp (Real.log X / 50) := by
        rw [Real.rpow_def_of_pos hXpos]
        congr 1
        ring
      have hXpow_gt : (9216 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 50) := by
        rw [hXpow]
        have hexp_le : Real.exp 200 ≤ Real.exp (Real.log X / 50) := by
          apply Real.exp_le_exp.mpr
          linarith
        have hexp200 : (9216 : ℝ) < Real.exp 200 := by
          have hbase : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
          have hmul : Real.exp 200 = Real.exp 1 ^ 200 := by
            have h := Real.exp_nat_mul (x := (1 : ℝ)) (n := 200)
            simpa using h
          rw [hmul]
          have hpow : (2 : ℝ) ^ 200 ≤ (Real.exp 1) ^ 200 :=
            pow_le_pow_left₀ (by norm_num) hbase 200
          have h14 : (9216 : ℝ) < 2 ^ 14 := by norm_num
          have hpow2 : (2 : ℝ) ^ 14 ≤ 2 ^ 200 :=
            pow_le_pow_right₀ (by norm_num) (by norm_num : 14 ≤ 200)
          linarith
        linarith
      have hXposR : (0 : ℝ) < X := hXpos
      have hXeq : (X : ℝ) ^ ((51 : ℝ) / 50) = (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 50) := by
        rw [show (51 : ℝ) / 50 = 1 + (1 : ℝ) / 50 by norm_num,
          Real.rpow_add hXpos, Real.rpow_one]
      have hmain : (432 : ℝ) * (X : ℝ) <
          3 * (((1 / 2 : ℝ) ^ 6) * ((X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 50))) := by
        have hhalf6 : (1 / 2 : ℝ) ^ 6 = 1 / 64 := by norm_num
        rw [hhalf6]
        have hdiff : 0 < (X : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 50) - 9216) :=
          mul_pos hXpos (by linarith)
        nlinarith [hdiff]
      have hreal : ((432 * X : ℕ) : ℝ) < (G x : ℝ) := by
        have hcast : ((432 * X : ℕ) : ℝ) = (432 : ℝ) * (X : ℝ) := by
          push_cast
          ring
        rw [hcast]
        calc (432 : ℝ) * (X : ℝ)
            < 3 * (((1 / 2 : ℝ) ^ 6) * ((X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 50))) := hmain
          _ = 3 * ∏ i : Fin 6, (y i.castSucc / 2) := by
            rw [hprod_div, hprod_y, hXeq]
          _ ≤ (x 0 : ℝ) * ∏ i : Fin 6, (x i.succ : ℝ) := by
            exact mul_le_mul hx0 hprod_x
              (by
                apply Finset.prod_nonneg
                intro i hi
                have : (0 : ℝ) ≤ y i.castSucc := by
                  have := hy_ge3 i.castSucc
                  linarith
                exact div_nonneg this (by norm_num))
              (Nat.cast_nonneg (x 0))
          _ = (G x : ℝ) := hGsplit.symm
      exact_mod_cast hreal
    exact Finset.mem_filter.mpr ⟨hmod, hgt432⟩
  have himg_phi :
      ∑ d ∈ (Fintype.piFinset A).image G, (1 : ℝ) / (Nat.totient d : ℝ) =
        ∑ x ∈ Fintype.piFinset A, (1 : ℝ) / (Nat.totient (G x) : ℝ) := by
    exact Finset.sum_image (s := Fintype.piFinset A)
      (f := fun d : ℕ => (1 : ℝ) / (Nat.totient d : ℝ)) (g := G) hinj
  have himg_inv :
      ∑ d ∈ (Fintype.piFinset A).image G, (1 : ℝ) / (d : ℝ) =
        ∑ x ∈ Fintype.piFinset A, (1 : ℝ) / ((G x : ℕ) : ℝ) := by
    exact Finset.sum_image (s := Fintype.piFinset A)
      (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (g := G) hinj
  have hle_phi :
      ∑ d ∈ (Fintype.piFinset A).image G, (1 : ℝ) / (d : ℝ) ≤
        ∑ d ∈ (Fintype.piFinset A).image G, (1 : ℝ) / (Nat.totient d : ℝ) := by
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    have hxp := hprops x hx
    have hdpos : 0 < G x := by
      dsimp only [G]
      exact Finset.prod_pos (fun i _ => (hxp.1 i).pos)
    have hφposN : 0 < Nat.totient (G x) := Nat.totient_pos.mpr hdpos
    have hφleN : Nat.totient (G x) ≤ G x := Nat.totient_le (G x)
    have hφposR : (0 : ℝ) < ((Nat.totient (G x) : ℕ) : ℝ) := by exact_mod_cast hφposN
    have hφleR : ((Nat.totient (G x) : ℕ) : ℝ) ≤ (G x : ℝ) := by exact_mod_cast hφleN
    exact one_div_le_one_div_of_le hφposR hφleR
  have himg_le_T :
      ∑ d ∈ (Fintype.piFinset A).image G, (1 : ℝ) / (Nat.totient d : ℝ) ≤
        ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => by
      rw [one_div]
      exact inv_nonneg.mpr (Nat.cast_nonneg _))
  change (1 / 200 : ℝ) ^ 6 *
      (Real.log (Real.log X) - (Real.log (Real.log 3) + 4 / Real.log 3 -
        Real.log ((3 : ℝ) / 20))) ≤
      ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ)
  calc (1 / 200 : ℝ) ^ 6 * (Real.log (Real.log X) - C0)
      ≤ ∏ i : Fin 7, (∑ p ∈ A i, (1 : ℝ) / p) := hprod_lower
    _ = ∑ x ∈ Fintype.piFinset A, (1 : ℝ) / ((∏ i : Fin 7, x i : ℕ) : ℝ) := htuple1.symm
    _ = ∑ x ∈ Fintype.piFinset A, (1 : ℝ) / ((G x : ℕ) : ℝ) := by rfl
    _ = ∑ d ∈ (Fintype.piFinset A).image G, (1 : ℝ) / (d : ℝ) := himg_inv.symm
    _ ≤ ∑ d ∈ (Fintype.piFinset A).image G, (1 : ℝ) / (Nat.totient d : ℝ) := hle_phi
    _ ≤ ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ) := himg_le_T


private theorem convType_spike18_n7r4c {X : ℕ} (hX2 : 2 ≤ X) :
    ConvType X (-1) (fun ℓ : ℕ => if ℓ = 18 then (1 : ℂ) else 0) := by
  let α : ℕ → ℂ := fun k => if k = 2 then 1 else 0
  let β : ℕ → ℂ := fun m => if m = 9 then 1 else 0
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hlo : (X : ℝ) ^ ((1 : ℝ) / (-1 : ℝ)) ≤ (2 : ℝ) := by
    have hexp : (1 : ℝ) / (-1 : ℝ) = -1 := by norm_num
    rw [hexp]
    have h1 : (X : ℝ) ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hXr1 (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 := by norm_num
    exact h1.trans h2
  have hhi : (2 : ℝ) ≤ (X : ℝ) ^ (1 - (1 : ℝ) / (-1 : ℝ)) := by
    have hexp : (1 : ℝ) - (1 : ℝ) / (-1 : ℝ) = 2 := by norm_num
    rw [hexp, Real.rpow_two]
    have hX2r : (2 : ℝ) ≤ X := by exact_mod_cast hX2
    nlinarith [hX2r, hXpos]
  have hα : ∀ k, ‖α k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k := by
    intro k
    by_cases hk : k = 2
    · subst k
      have hcard : ((Nat.divisors 2).card : ℝ) = 2 := by
        exact_mod_cast (by decide : (Nat.divisors 2).card = 2)
      have hlog : (1 : ℝ) ≤ ((Nat.divisors 2).card : ℝ) ^ 2 * Real.log 2 := by
        rw [hcard]
        have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num)
        norm_num at h
        nlinarith
      simpa [α] using hlog
    · have hzero : α k = 0 := by simp [α, hk]
      rw [hzero, norm_zero]
      have hlog0 : 0 ≤ Real.log (k : ℝ) := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst k; simp
        · exact Real.log_nonneg (by exact_mod_cast h)
      exact mul_nonneg (by positivity) hlog0
  have hβ : ∀ m, ‖β m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * Real.log m := by
    intro m
    by_cases hm : m = 9
    · subst m
      have hcard : ((Nat.divisors 9).card : ℝ) = 3 := by
        exact_mod_cast (by decide : (Nat.divisors 9).card = 3)
      have hlog : (1 : ℝ) ≤ ((Nat.divisors 9).card : ℝ) ^ 2 * Real.log 9 := by
        rw [hcard]
        have h := Real.le_log_one_add_of_nonneg (x := (8 : ℝ)) (by norm_num)
        norm_num at h
        nlinarith
      simpa [β] using hlog
    · have hzero : β m = 0 := by simp [β, hm]
      rw [hzero, norm_zero]
      have hlog0 : 0 ≤ Real.log (m : ℝ) := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst m; simp
        · exact Real.log_nonneg (by exact_mod_cast h)
      exact mul_nonneg (by positivity) hlog0
  refine ⟨α, β, hα, hβ, ?_⟩
  intro ℓ
  dsimp only
  by_cases hℓ : ℓ = 18
  · subst ℓ
    have hmem : (2, 9) ∈ (Nat.divisorsAntidiagonal 18).filter
        (fun km : ℕ × ℕ => (X : ℝ) ^ ((1 : ℝ) / (-1)) ≤ km.1 ∧
          (km.1 : ℝ) ≤ (X : ℝ) ^ (1 - (1 : ℝ) / (-1))) := by
      rw [mem_filter, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨by norm_num, by norm_num⟩, hlo, hhi⟩
    rw [Finset.sum_eq_single (2, 9)]
    · simp [α, β]
    · intro b hb hbne
      have hprod : b.1 * b.2 = 18 :=
        (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hb).1).1
      by_cases h1 : b.1 = 2
      · have h2 : b.2 = 9 := by rw [h1] at hprod; omega
        exfalso
        exact hbne (Prod.ext h1 h2)
      · simp [α, β, h1]
    · intro hnot
      exact (hnot hmem).elim
  · have hzero : (if ℓ = 18 then (1 : ℂ) else 0) = 0 := by simp [hℓ]
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hprod : b.1 * b.2 = ℓ :=
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hb).1).1
    by_cases h1 : b.1 = 2
    · by_cases h2 : b.2 = 9
      · have hb18 : b = (2, 9) := Prod.ext h1 h2
        subst b
        exfalso
        exact hℓ (by omega)
      · simp [α, β, h1, h2]
    · simp [α, β, h1]

private theorem spike18_support_n7r4c {X : ℕ} (hX1 : 1 ≤ X) :
    ∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ ((1 : ℝ) / (-1)) →
      (if ℓ = 18 then (1 : ℂ) else 0) = 0 := by
  have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hpow : (X : ℝ) ^ ((1 : ℝ) / (-1)) = (X : ℝ)⁻¹ := by
    have hexp : (1 : ℝ) / (-1) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hinv : (X : ℝ)⁻¹ ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hXr1 (by norm_num : (-1 : ℝ) ≤ 0)
    rwa [Real.rpow_neg_one] at this
  intro ℓ hℓ
  rw [hpow] at hℓ
  have hℓ1 : (ℓ : ℝ) < 1 := lt_of_lt_of_le hℓ hinv
  have hℓ0 : ℓ = 0 := by
    by_contra h
    have hpos : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr h
    have hposR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hpos
    linarith
  subst ℓ
  norm_num

private theorem spike18_bound_n7r4c (ℓ : ℕ) :
    ‖(if ℓ = 18 then (1 : ℂ) else 0)‖ ≤
      ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2 := by
  by_cases hℓ : ℓ = 18
  · subst ℓ
    have hcard : ((Nat.divisors 18).card : ℝ) = 6 := by
      exact_mod_cast (by decide : (Nat.divisors 18).card = 6)
    have hlog : (1 : ℝ) ≤ Real.log ((18 : ℕ) : ℝ) := by
      have h := Real.le_log_one_add_of_nonneg (x := (17 : ℝ)) (by norm_num)
      have h18 : (1 : ℝ) + 17 = ((18 : ℕ) : ℝ) := by norm_num
      rw [h18] at h
      have h2 : (1 : ℝ) ≤ 2 * (17 : ℝ) / ((17 : ℝ) + 2) := by norm_num
      exact h2.trans h
    have hlog0 : 0 ≤ Real.log ((18 : ℕ) : ℝ) := by linarith
    have hsq : (1 : ℝ) ≤ Real.log ((18 : ℕ) : ℝ) ^ 2 := by
      have hm := mul_le_mul hlog hlog (by norm_num : (0:ℝ) ≤ 1) hlog0
      nlinarith [hm]
    have hc : (1 : ℝ) ≤ ((Nat.divisors 18).card : ℝ) ^ 5 := by
      rw [hcard]
      norm_num
    simp only [if_true, norm_one]
    rw [hcard]
    have hprod : (1 : ℝ) ≤ (6 : ℝ) ^ 5 * Real.log (18 : ℕ) ^ 2 := by
      have hmul := mul_le_mul hc hsq (by norm_num) (by positivity)
      nlinarith
    exact hprod
  · have hzero : (if ℓ = 18 then (1 : ℂ) else 0) = 0 := by simp [hℓ]
    rw [hzero, norm_zero]
    have hlog0 : 0 ≤ Real.log (ℓ : ℝ) := by
      rcases Nat.eq_zero_or_pos ℓ with h | h
      · subst ℓ; simp
      · exact Real.log_nonneg (by exact_mod_cast h)
    exact mul_nonneg (by positivity) (sq_nonneg _)

private theorem amenable_216_19_n7r4c : Amenable (216 : ℤ) 19 := by
  unfold Amenable
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · norm_num [Int.isCoprime_iff_gcd_eq_one]
  · intro p hp hpmod hpne hdvd
    have hnat : p ∣ 216 := by exact_mod_cast hdvd
    have h216 : (216 : ℕ) = 2 ^ 3 * 3 ^ 3 := by norm_num
    rw [h216] at hnat
    rcases (Nat.Prime.dvd_mul hp).mp hnat with h2 | h3
    · have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      subst p
      norm_num at hpmod
    · have hp3 : p = 3 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
      subst p
      exfalso
      exact hpne rfl
  · refine ⟨1, 1, 0, ?_, ?_, ?_⟩ <;> norm_num


private theorem mem_linArcScales_18_of_mem_moduli_n7r4c {X d : ℕ}
    (hReach : 18 ≤ ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊)
    (hd : d ∈ linArcModuli (216 : ℤ) X 2) :
    18 ∈ linArcScales (216 : ℤ) 19 X d := by
  have hd' := hd
  unfold linArcModuli at hd'
  rw [mem_filter] at hd'
  obtain ⟨_, hLin, hcop⟩ := hd'
  unfold LinSupport at hLin
  obtain ⟨_, ps, hprod, hpair, hprime, hbox⟩ := hLin
  have hprime' : ∀ p ∈ ps, p.Prime := fun p hp => (hprime p hp).1
  have hgt : ∀ p ∈ ps, 3 < p := by
    intro p hp
    have hpP := hprime' p hp
    by_contra hnot
    have hple3 : p ≤ 3 := by omega
    have hp23 : p = 2 ∨ p = 3 := by have := hpP.two_le; omega
    have hpsd : p ∣ ps.prod := List.dvd_prod hp
    have hpdvd : p ∣ d := by rwa [hprod] at hpsd
    have hp216 : p ∣ 216 := by rcases hp23 with rfl | rfl <;> norm_num
    have hcopNat : Nat.Coprime d 216 := by
      have := Int.isCoprime_iff_nat_coprime.mp hcop
      simpa using this
    have hg1 : Nat.gcd d 216 = 1 := by
      rwa [Nat.coprime_iff_gcd_eq_one] at hcopNat
    have hgdvd : p ∣ Nat.gcd d 216 := Nat.dvd_gcd hpdvd hp216
    rw [hg1] at hgdvd
    exact hpP.ne_one (Nat.dvd_one.mp hgdvd)
  have hscales := mem_linArcScales_18_n7r4c hReach hprime' hgt
  rwa [hprod] at hscales

theorem not_leaf_P06_linear_major_endpoint_average :
    ¬ (type_of% @leaf_P06_linear_major_endpoint_average) := by
  intro h
  obtain ⟨D, hD0, X₁, hX₁⟩ := h (2 : ℝ) (-1 : ℝ) 2 1
  let c : ℝ := (1 / 200 : ℝ) ^ 6
  let C0 : ℝ := Real.log (Real.log 3) + 4 / Real.log 3 - Real.log ((3 : ℝ) / 20)
  let Z : ℝ := max 100 (C0 + (4 * D) / (3 * c) + 1)
  let W : ℝ := max 10000 (Real.exp Z)
  let N : ℕ := max X₁ ⌈Real.exp W⌉₊
  have hcpos : 0 < c := by dsimp only [c]; positivity
  have hN₁ : X₁ ≤ N := le_max_left _ _
  have hNexp : Real.exp W ≤ (N : ℝ) := by
    have h1 : Real.exp W ≤ (⌈Real.exp W⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp W⌉₊ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right X₁ ⌈Real.exp W⌉₊)
    exact h1.trans h2
  have hXposR : (0 : ℝ) < (N : ℝ) := (Real.exp_pos W).trans_le hNexp
  have hlogN_W : W ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp W]
    exact Real.log_le_log (Real.exp_pos W) hNexp
  have hlogN : 10000 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN_W
  have hloglogN_Z : Z ≤ Real.log (Real.log (N : ℝ)) := by
    have hW10000 : (10000 : ℝ) ≤ W := le_max_left _ _
    have hWpos : 0 < W := by linarith [hlogN, hW10000]
    have hlogW : Z ≤ Real.log W := by
      have h := Real.log_le_log (Real.exp_pos Z) (le_max_right (10000 : ℝ) (Real.exp Z))
      rwa [Real.log_exp] at h
    exact le_trans hlogW (Real.log_le_log hWpos hlogN_W)
  have hXge2 : 2 ≤ N := by
    have hpow : Real.exp 10000 ≤ (N : ℝ) := by
      rw [← Real.exp_log hXposR]
      exact Real.exp_le_exp.mpr hlogN
    have h2 : (2 : ℝ) ≤ Real.exp 10000 := by
      have hh := Real.add_one_le_exp (10000 : ℝ)
      linarith
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hN2R
  have hN1 : 1 ≤ N := by omega
  have hKlog : (216 : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
    have h1 : (10000 : ℝ) ≤ Real.log (N : ℝ) := hlogN
    nlinarith
  let g : ℕ → ℂ := fun ℓ => if ℓ = 18 then 1 else 0
  have hConv : ConvType N (-1) g := by
    have := convType_spike18_n7r4c hXge2
    simpa [g] using this
  have hSupp : ∀ ℓ : ℕ, (ℓ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / (-1)) → g ℓ = 0 := by
    intro ℓ hℓ
    have := spike18_support_n7r4c hN1 ℓ hℓ
    simpa [g] using this
  have hBound : ∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2 := by
    intro ℓ
    have := spike18_bound_n7r4c ℓ
    simpa [g] using this
  have hUpper := hX₁ N hN₁ 216 19 amenable_216_19_n7r4c (by norm_num) (by norm_num)
    hKlog g hConv hSupp hBound
  rw [pow_one] at hUpper
  let T : Finset ℕ := (linArcModuli (216 : ℤ) N 2).filter (fun d => 432 * N < d)
  have hL24pos : (0 : ℝ) < Real.log (24 * (N : ℝ)) := by
    apply Real.log_pos
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXge2
    nlinarith
  have hLlogpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [hlogN]
  have hReach : 18 ≤ ⌊(N : ℝ) ^ ((9 : ℝ) / 10)⌋₊ := by
    apply Nat.le_floor
    rw [Real.rpow_def_of_pos hXposR]
    have hleexp : Real.exp 9000 ≤ Real.exp (Real.log (N : ℝ) * ((9 : ℝ) / 10)) := by
      apply Real.exp_le_exp.mpr
      have hL : (10000 : ℝ) ≤ Real.log (N : ℝ) := hlogN
      nlinarith
    have hexp9000 : (18 : ℝ) ≤ Real.exp 9000 := by
      have h := Real.add_one_le_exp (9000 : ℝ)
      linarith
    linarith
  have hstep_prefix :
      ∑ k ∈ range (N + 1), ∑ d ∈ T,
          ((3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (N : ℝ))))
        ≤ ∑ k ∈ range (N + 1),
            ∑ d ∈ linArcModuli (216 : ℤ) N 2,
              ‖∑ j ∈ range k, linArcPoint (216 : ℤ) 19 N g d (N + j)‖ := by
    apply Finset.sum_le_sum
    intro k hk
    have hkX : k ≤ N := by have := mem_range.mp hk; omega
    have hinner : ∀ d ∈ T,
        ((3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (N : ℝ))))
          ≤ ‖∑ j ∈ range k, linArcPoint (216 : ℤ) 19 N g d (N + j)‖ := by
      intro d hdT
      have hdinfo := hdT
      dsimp only [T] at hdinfo
      rw [mem_filter] at hdinfo
      obtain ⟨hdmod, hdgt⟩ := hdinfo
      have h18 := mem_linArcScales_18_of_mem_moduli_n7r4c hReach hdmod
      have hg18 : g 18 = 1 := by simp [g]
      have hgzero : ∀ ℓ, ℓ ≠ 18 → g ℓ = 0 := by intro ℓ hℓ; simp [g, hℓ]
      exact prefix_norm_lower_18_n7r4c hN1 hkX hdgt h18 hg18 hgzero
    calc ∑ d ∈ T, ((3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (N : ℝ))))
        ≤ ∑ d ∈ T, ‖∑ j ∈ range k, linArcPoint (216 : ℤ) 19 N g d (N + j)‖ :=
          Finset.sum_le_sum hinner
      _ ≤ ∑ d ∈ linArcModuli (216 : ℤ) N 2,
            ‖∑ j ∈ range k, linArcPoint (216 : ℤ) 19 N g d (N + j)‖ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hdT
            have := hdT
            dsimp only [T] at this
            exact (mem_filter.mp this).1
          · intro d _ _
            exact norm_nonneg _
  have hprefix_le_upper :
      ∑ k ∈ range (N + 1), ∑ d ∈ T,
          ((3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (N : ℝ))))
        ≤ D * (N : ℝ) ^ 2 / Real.log (N : ℝ) :=
    hstep_prefix.trans hUpper
  have hfactor_sum :
      ∑ k ∈ range (N + 1), ∑ d ∈ T,
          ((3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (N : ℝ))))
        = (3 / Real.log (24 * (N : ℝ))) *
            (∑ k ∈ range (N + 1), (k : ℝ)) * (∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ)) := by
    have hterm (k d : ℕ) (hd : 432 * N < d) :
        (3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (N : ℝ)))
          = (3 / Real.log (24 * (N : ℝ))) * (k : ℝ) * (1 / (Nat.totient d : ℝ)) := by
      have hNposN : 0 < N := by omega
      have hN432 : 0 < 432 * N := by positivity
      have hdpos : 0 < d := by omega
      have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by
        exact_mod_cast (Nat.totient_pos.mpr hdpos)
      field_simp [hφpos.ne', hL24pos.ne']
    have hstep (k : ℕ) :
        ∑ d ∈ T, (3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (N : ℝ)))
          = (3 / Real.log (24 * (N : ℝ))) * (k : ℝ) *
              ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hdT
      have hdgt : 432 * N < d := by
        have := hdT
        dsimp only [T] at this
        exact (mem_filter.mp this).2
      exact hterm k d hdgt
    simp_rw [hstep]
    let Ssum : ℝ := ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ)
    calc ∑ k ∈ range (N + 1), (3 / Real.log (24 * (N : ℝ))) * (k : ℝ) * Ssum
        = ∑ k ∈ range (N + 1), ((3 / Real.log (24 * (N : ℝ))) * Ssum) * (k : ℝ) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
      _ = ((3 / Real.log (24 * (N : ℝ))) * Ssum) * ∑ k ∈ range (N + 1), (k : ℝ) := by
          exact (Finset.mul_sum (range (N + 1)) (fun k : ℕ => (k : ℝ))
            ((3 / Real.log (24 * (N : ℝ))) * Ssum)).symm
      _ = (3 / Real.log (24 * (N : ℝ))) * (∑ k ∈ range (N + 1), (k : ℝ)) * Ssum := by
          ring
  have hsumk : (∑ k ∈ range (N + 1), (k : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two (N + 1))
    rw [Nat.add_sub_cancel] at h
    push_cast at h
    nlinarith [h]
  have hSsum : c * (Real.log (Real.log (N : ℝ)) - C0) ≤
      ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ) := by
    have hh := inv_phi_sum_lower_n7r4c hlogN
    have hc_eq : c = (1 / 200 : ℝ) ^ 6 := rfl
    have hC_eq : C0 = Real.log (Real.log 3) + 4 / Real.log 3 - Real.log ((3 : ℝ) / 20) := rfl
    have hT_eq : T = (linArcModuli (216 : ℤ) N 2).filter (fun d => 432 * N < d) := rfl
    rw [hc_eq, hC_eq, hT_eq]
    exact hh
  have hZbig : C0 + (4 * D) / (3 * c) + 1 ≤ Real.log (Real.log (N : ℝ)) := by
    exact le_trans (le_max_right _ _) hloglogN_Z
  have hS_lower : (4 * D) / 3 ≤ ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ) := by
    have h1 : (4 * D) / (3 * c) + 1 ≤ Real.log (Real.log (N : ℝ)) - C0 := by linarith
    have h2 : c * ((4 * D) / (3 * c) + 1) ≤ ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h1 hcpos.le
      linarith [hSsum]
    have h3 : c * ((4 * D) / (3 * c) + 1) = (4 * D) / 3 + c := by
      field_simp [hcpos.ne']
    nlinarith [h2, h3, hcpos]
  have hS_strict : (4 * D) / 3 < ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ) := by
    have h3 : c * ((4 * D) / (3 * c) + 1) = (4 * D) / 3 + c := by
      field_simp [hcpos.ne']
    have h1 : (4 * D) / (3 * c) + 1 ≤ Real.log (Real.log (N : ℝ)) - C0 := by linarith
    have h2 : c * ((4 * D) / (3 * c) + 1) ≤ ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h1 hcpos.le
      linarith [hSsum]
    nlinarith [h2, h3, hcpos]
  have hS_nonneg : 0 ≤ ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ) := by
    have h4 : (0 : ℝ) ≤ (4 * D) / 3 := by nlinarith [hD0]
    linarith
  have hlog_le : Real.log (24 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    have h24 : Real.log (24 * (N : ℝ)) = Real.log 24 + Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) hXposR.ne']
    have hlog24 : Real.log 24 ≤ 23 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24)
      linarith
    have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith [hlogN]
    linarith
  have hratio : (1 : ℝ) / (2 * Real.log (N : ℝ)) ≤ 1 / Real.log (24 * (N : ℝ)) :=
    one_div_le_one_div_of_le hL24pos hlog_le
  have hcoef_le : (3 : ℝ) / (4 * Real.log (N : ℝ)) ≤
      3 / (2 * Real.log (24 * (N : ℝ))) := by
    have hm := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have e1 : (3 : ℝ) / 2 * (1 / (2 * Real.log (N : ℝ))) =
        3 / (4 * Real.log (N : ℝ)) := by
      field_simp [hLlogpos.ne']
      ring
    have e2 : (3 : ℝ) / 2 * (1 / Real.log (24 * (N : ℝ))) =
        3 / (2 * Real.log (24 * (N : ℝ))) := by
      field_simp [hL24pos.ne']
    rwa [e1, e2] at hm
  have hsumk_ge : (N : ℝ) ^ 2 / 2 ≤ ∑ k ∈ range (N + 1), (k : ℝ) := by
    rw [hsumk]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := hXposR.le
    nlinarith
  have hdouble_S :
      (N : ℝ) ^ 2 * (3 / (4 * Real.log (N : ℝ))) *
          (∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ))
        ≤ ∑ k ∈ range (N + 1), ∑ d ∈ T,
            ((3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (N : ℝ)))) := by
    rw [hfactor_sum]
    let Ssum : ℝ := ∑ d ∈ T, (1 : ℝ) / (Nat.totient d : ℝ)
    have hstep1 : (N : ℝ) ^ 2 * (3 / (4 * Real.log (N : ℝ))) ≤
        (N : ℝ) ^ 2 * (3 / (2 * Real.log (24 * (N : ℝ)))) :=
      mul_le_mul_of_nonneg_left hcoef_le (sq_nonneg (N : ℝ))
    have hstep2 : (N : ℝ) ^ 2 * (3 / (4 * Real.log (N : ℝ))) * Ssum ≤
        (N : ℝ) ^ 2 * (3 / (2 * Real.log (24 * (N : ℝ)))) * Ssum :=
      mul_le_mul_of_nonneg_right hstep1 hS_nonneg
    have hmid : (N : ℝ) ^ 2 * (3 / (2 * Real.log (24 * (N : ℝ)))) * Ssum =
        (3 / Real.log (24 * (N : ℝ))) * ((N : ℝ) ^ 2 / 2) * Ssum := by
      field_simp [hL24pos.ne']
    have hcoefL : 0 ≤ (3 / Real.log (24 * (N : ℝ))) * Ssum :=
      mul_nonneg (div_nonneg (by norm_num) hL24pos.le) hS_nonneg
    have hstep3 : (3 / Real.log (24 * (N : ℝ))) * ((N : ℝ) ^ 2 / 2) * Ssum ≤
        (3 / Real.log (24 * (N : ℝ))) * (∑ k ∈ range (N + 1), (k : ℝ)) * Ssum := by
      have hmm := mul_le_mul_of_nonneg_left hsumk_ge
        (div_nonneg (show (0 : ℝ) ≤ 3 by norm_num) hL24pos.le)
      have hmm2 := mul_le_mul_of_nonneg_right hmm hS_nonneg
      calc (3 / Real.log (24 * (N : ℝ))) * ((N : ℝ) ^ 2 / 2) * Ssum
          = ((3 / Real.log (24 * (N : ℝ))) * ((N : ℝ) ^ 2 / 2)) * Ssum := by ring
        _ ≤ ((3 / Real.log (24 * (N : ℝ))) * (∑ k ∈ range (N + 1), (k : ℝ))) * Ssum := hmm2
        _ = (3 / Real.log (24 * (N : ℝ))) * (∑ k ∈ range (N + 1), (k : ℝ)) * Ssum := by ring
    calc (N : ℝ) ^ 2 * (3 / (4 * Real.log (N : ℝ))) * Ssum
        ≤ (N : ℝ) ^ 2 * (3 / (2 * Real.log (24 * (N : ℝ)))) * Ssum := hstep2
      _ = (3 / Real.log (24 * (N : ℝ))) * ((N : ℝ) ^ 2 / 2) * Ssum := hmid
      _ ≤ (3 / Real.log (24 * (N : ℝ))) * (∑ k ∈ range (N + 1), (k : ℝ)) * Ssum := hstep3
  have hstrict : D * (N : ℝ) ^ 2 / Real.log (N : ℝ) <
      ∑ k ∈ range (N + 1), ∑ d ∈ T,
        ((3 * k : ℝ) / ((Nat.totient d : ℝ) * Real.log (24 * (N : ℝ)))) := by
    have hfacpos : 0 < (N : ℝ) ^ 2 * (3 / (4 * Real.log (N : ℝ))) := by
      apply mul_pos (pow_pos hXposR 2)
      apply div_pos (by norm_num)
      have h4 : (0 : ℝ) < 4 * Real.log (N : ℝ) := by linarith [hLlogpos]
      exact h4
    have hlt_eq : D * (N : ℝ) ^ 2 / Real.log (N : ℝ) =
        (N : ℝ) ^ 2 * (3 / (4 * Real.log (N : ℝ))) * ((4 * D) / 3) := by
      field_simp [hLlogpos.ne']
    rw [hlt_eq]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hS_strict hfacpos) hdouble_S
  exact not_lt_of_ge hprefix_le_upper hstrict

end P06
end LeanLab.Teravainen2016
