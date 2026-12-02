import LeanLab.ExceptionalSet.SPLIT_knapowski_display72_1129

/-!
Knapowski 1962, page 176 after display 7.2.
https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task752

open Finset Real DirichletCharacter
open scoped ComplexOrder
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

/-- Group the selected prime powers by prime base and bound the multiplicity of each product. -/
theorem leaf_d72_count_1129_proved : type_of% @leaf_d72_count_1129 := by
  classical
  intro a b ha hab
  refine ⟨2, ?_⟩
  intro m _ χ hχ X hX
  have hχ2 : χ ^ 2 = 1 := by rwa [pow_two]
  have coefficient_le_mul_prime_pow {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
      (hχq : χ (p ^ k : ℕ) = 1) : knapA1129 χ n ≤ knapA1129 χ (n * p ^ k) := by
    have hr (u : ℕ) : (χ.zetaMul u).re = knapA1129 χ u := by
      rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']
    have hmul {u v : ℕ} (hcop : u.Coprime v) :
        knapA1129 χ (u * v) = knapA1129 χ u * knapA1129 χ v := by
      rw [← hr, ← hr, ← hr, χ.isMultiplicative_zetaMul.map_mul_of_coprime hcop, Complex.mul_re,
        ← (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).2, zero_mul, sub_zero]
    have hval := MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 (p : ZMod m)
    let r := (χ (p : ZMod m)).re
    have hcast : (r : ℂ) = χ (p : ZMod m) := by
      rcases hval with h | h | h <;> simp [r, h]
    have hpow (i : ℕ) : (χ (p ^ i : ℕ)).re = r ^ i := by
      rw [Nat.cast_pow, map_pow, ← hcast, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hlocal (j : ℕ) :
        knapA1129 χ (p ^ j) = ∑ i ∈ Finset.range (j + 1), r ^ i := by
      rw [knapA1129, Nat.sum_divisors_prime_pow hp]
      exact Finset.sum_congr rfl (fun i _ => hpow i)
    have hk : r ^ k = 1 := by
      rw [← hpow, hχq, Complex.one_re]
    have hhead (u : ℕ) : 0 ≤ ∑ i ∈ Finset.range u, r ^ i := by
      rcases hval with h | h | h
      · simp only [r, h, Complex.zero_re]; positivity
      · simp only [r, h, Complex.one_re, one_pow]; positivity
      · simp only [r, h, Complex.neg_re, Complex.one_re, neg_one_geom_sum]
        split <;> norm_num
    let j := n.factorization p
    let u := n / p ^ j
    have hfac : p ^ j * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop (i : ℕ) : (p ^ i).Coprime u := (Nat.coprime_ordCompl hp hn).pow_left _
    have hlocal_le : knapA1129 χ (p ^ j) ≤ knapA1129 χ (p ^ (j + k)) := by
      rw [hlocal, hlocal, show j + k + 1 = k + (j + 1) by omega,
        Finset.sum_range_add (fun i : ℕ => r ^ i) k (j + 1)]
      simp only [pow_add, hk, one_mul]
      exact le_add_of_nonneg_left (hhead k)
    calc
      _ = knapA1129 χ (p ^ j) * knapA1129 χ u := by rw [← hmul (hcop j), hfac]
      _ ≤ knapA1129 χ (p ^ (j + k)) * knapA1129 χ u :=
        mul_le_mul_of_nonneg_right hlocal_le (by
          rw [← hr]
          exact (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).1)
      _ = _ := by rw [← hmul (hcop (j + k)), pow_add, mul_right_comm, hfac]
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have ha0 : 0 < a := by linarith
  -- Group prime powers by their prime base and retain the least eligible power.
  let powers := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
    (fun q : ℕ => IsPrimePow q ∧ χ (q : ZMod m) = 1)
  let primes := powers.image Nat.minFac
  let powersOf (p : ℕ) := powers.filter (fun q => q.minFac = p)
  have hnonempty (p : ℕ) (hp : p ∈ primes) : (powersOf p).Nonempty := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  let first (p : ℕ) := if hp : p ∈ primes then (powersOf p).min' (hnonempty p hp) else 1
  have hfirst (p : ℕ) (hp : p ∈ primes) : first p ∈ powersOf p := by
    simp only [first, dite_eq_left hp]
    exact Finset.min'_mem _ _
  have hprime (p : ℕ) (hp : p ∈ primes) : p.Prime := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.minFac_prime ((Finset.mem_filter.mp hq).2.1.ne_one)
  have hpower (p q : ℕ) (hq : q ∈ powersOf p) : p ^ q.factorization p = q := by
    obtain ⟨hq, hmin⟩ := Finset.mem_filter.mp hq
    rw [← hmin]
    exact (Finset.mem_filter.mp hq).2.1.minFac_pow_factorization_eq
  have hbounds {q : ℕ} (hq : q ∈ powers) : X ^ a ≤ (q : ℝ) ∧ (q : ℝ) ≤ X ^ b :=
    ⟨Nat.ceil_le.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
  have hfirstbounds (p : ℕ) (hp : p ∈ primes) : X ^ a ≤ (first p : ℝ) ∧ (first p : ℝ) ≤ X ^ b :=
    hbounds (Finset.mem_filter.mp (hfirst p hp)).1
  have hgeometric (p : ℕ) (hp : p ∈ primes) :
      (∑ q ∈ powersOf p, 1 / (q : ℝ)) ≤ 2 * (1 / (first p : ℝ)) := by
    let e := (first p).factorization p
    have hpp := hprime p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hinv : (1 / (p : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hpos : 0 < 1 / (p : ℝ) := by positivity
    have hlt : 1 / (p : ℝ) < 1 := by linarith
    have hfirstPow : p ^ e = first p := hpower p _ (hfirst p hp)
    have hweight (q : ℕ) (hq : q ∈ powersOf p) :
        (1 / (p : ℝ)) ^ q.factorization p = 1 / (q : ℝ) := by
      rw [div_pow, one_pow, ← Nat.cast_pow, hpower p q hq]
    calc
      _ ≤ ∑ k ∈ Finset.Ico e (⌊X ^ b⌋₊ + 1), (1 / (p : ℝ)) ^ k := by
        apply Finset.sum_le_sum_of_injOn (fun q => q.factorization p)
        · intro q hq r hr hEq
          exact (hpower p q hq).symm.trans
            ((congrArg (fun i : ℕ => p ^ i) hEq).trans (hpower p r hr))
        · intro k hk
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
          have hf : first p ≤ q := by
            simp only [first, dite_eq_left hp]
            exact Finset.min'_le _ _ hq
          have hlow : e ≤ q.factorization p := by
            apply (Nat.pow_le_pow_iff_right hpp.one_lt).mp
            rwa [hfirstPow, hpower p q hq]
          have hhigh : q.factorization p ≤ ⌊X ^ b⌋₊ := by
            have hbq := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
            have hle : 2 ^ q.factorization p ≤ p ^ q.factorization p :=
              Nat.pow_le_pow_left hpp.two_le _
            rw [hpower p q hq] at hle
            exact Nat.lt_two_pow_self.le.trans (hle.trans hbq)
          exact Finset.mem_Ico.mpr ⟨hlow, Nat.lt_succ_of_le hhigh⟩
        · intro q hq
          exact (hweight q hq).symm.le
        · intro k _ _
          positivity
      _ ≤ (1 / (p : ℝ)) ^ e / (1 - 1 / (p : ℝ)) :=
        geom_sum_Ico_le_of_lt_one hpos.le hlt
      _ ≤ _ := by
        rw [hweight (first p) (hfirst p hp), div_le_iff₀ (sub_pos.mpr hlt)]
        have hden : 0 ≤ 1 - 2 * (1 / (p : ℝ)) := by linarith
        nlinarith [mul_nonneg (show 0 ≤ 1 / (first p : ℝ) by positivity) hden]
  have hprimeSum : posPrimePowSum1129 χ a b X ≤ 2 * ∑ p ∈ primes, 1 / (first p : ℝ) := by
    unfold posPrimePowSum1129
    change (∑ q ∈ powers, 1 / (q : ℝ)) ≤ _
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac)
      (t := primes) (fun q hq => Finset.mem_image_of_mem _ hq) (fun q => 1 / (q : ℝ)),
      Finset.mul_sum]
    exact Finset.sum_le_sum hgeometric
  let shorts := Finset.Icc 1 ⌊X ^ 2⌋₊
  let targets := Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊
  let pairs := shorts ×ˢ primes
  let prodValue (ip : ℕ × ℕ) := ip.1 * first ip.2
  have hmaps : (pairs : Set (ℕ × ℕ)).MapsTo prodValue targets := by
    intro ip hip
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hfa, hfb⟩ := hfirstbounds _ hp
    have hi1r : (1 : ℝ) ≤ ip.1 := by exact_mod_cast hi1
    have hi2r : (ip.1 : ℝ) ≤ X ^ (2 : ℕ) := (Nat.le_floor_iff (by positivity)).mp hi2
    refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
    · dsimp [prodValue]
      push_cast
      exact hfa.trans (le_mul_of_one_le_left (by positivity) hi1r)
    · dsimp [prodValue]
      rw [Nat.cast_mul, Real.rpow_add hX0, Real.rpow_two, mul_comm]
      exact mul_le_mul hfb hi2r (by positivity) (by positivity)
  -- For a fixed product the base determines the short factor.
  have hcard (v : ℕ) (hv : v ∈ targets) :
      (((pairs.filter (fun ip => prodValue ip = v)).card : ℕ) : ℝ) ≤ (b + 2) / a := by
    let pairsAt := pairs.filter (fun ip => prodValue ip = v)
    let bases := pairsAt.image Prod.snd
    have hcardEq : bases.card = pairsAt.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      have hxv := (Finset.mem_filter.mp hx).2
      have hyv := (Finset.mem_filter.mp hy).2
      have hpx := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      have hpos : 0 < first x.2 := by
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst _ hpx)).1).2.1.pos
      apply Prod.ext
      · have heq := hxv.trans hyv.symm
        dsimp [prodValue] at heq
        rw [← he] at heq
        exact Nat.eq_of_mul_eq_mul_right hpos heq
      · exact he
    have hbase (p : ℕ) (hp : p ∈ bases) : p ∈ primes ∧ first p ∣ v := by
      obtain ⟨ip, hi, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2, ?_⟩
      exact ⟨ip.1, by rw [mul_comm]; exact (Finset.mem_filter.mp hi).2.symm⟩
    have hv0 : 0 < v := by
      have hv' := Nat.ceil_le.mp (Finset.mem_Icc.mp hv).1
      exact_mod_cast (show (0 : ℝ) < v from (Real.rpow_pos_of_pos hX0 _).trans_le hv')
    have hsub : bases ⊆ v.primeFactors := by
      intro p hp
      obtain ⟨hp', hd⟩ := hbase p hp
      have hpp := hprime p hp'
      refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, hv0.ne'⟩
      have he : (first p).factorization p ≠ 0 := by
        intro hzero
        have hq := hpower p (first p) (hfirst p hp')
        rw [hzero, pow_zero] at hq
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst p hp')).1).2.1.ne_one hq.symm
      have hq := hpower p (first p) (hfirst p hp')
      exact (dvd_pow_self p he).trans (by rwa [hq])
    have hfdiv : (∏ p ∈ bases, first p) ∣ v := by
      calc
        (∏ p ∈ bases, first p) ∣ ∏ p ∈ bases, p ^ v.factorization p := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          obtain ⟨hp', hd⟩ := hbase p hp
          have hpp := hprime p hp'
          have hq := hpower p (first p) (hfirst p hp')
          rw [← hq]
          exact Nat.pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hv0.ne').mp (by rwa [hq]))
        _ ∣ ∏ p ∈ v.primeFactors, p ^ v.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ = v := (Nat.prod_primeFactors_pow_factorization hv0.ne').symm
    -- The product of the selected prime powers divides the fixed product.
    have hsize : X ^ (a * (bases.card : ℝ)) ≤ X ^ (b + 2) := by
      calc
        _ = ∏ p ∈ bases, X ^ a := by rw [Finset.prod_const, Real.rpow_mul hX0.le, Real.rpow_natCast]
        _ ≤ ∏ p ∈ bases, (first p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p hp => (hfirstbounds p (hbase p hp).1).1)
        _ = ((∏ p ∈ bases, first p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (v : ℝ) := by exact_mod_cast Nat.le_of_dvd hv0 hfdiv
        _ ≤ _ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hv).2
    rw [← hcardEq, le_div_iff₀ ha0, mul_comm]
    exact (Real.rpow_le_rpow_left_iff hX1).mp hsize
  have hA (u : ℕ) : 0 ≤ knapA1129 χ u := knapA_nonneg1129 χ hχ u
  have hpair (ip : ℕ × ℕ) (hip : ip ∈ pairs) :
      knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) ≤
        knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) := by
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    have hu : ip.1 ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    have hq := hpower ip.2 (first ip.2) (hfirst ip.2 hp)
    have hχq := (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst ip.2 hp)).1).2.2
    have hmono : knapA1129 χ ip.1 ≤ knapA1129 χ (prodValue ip) := by
      dsimp [prodValue]
      rw [← hq]
      exact coefficient_le_mul_prime_pow hu (hprime _ hp) (by rwa [hq])
    rw [div_mul_div_comm, mul_one, show (ip.1 : ℝ) * (first ip.2 : ℝ) =
      (prodValue ip : ℝ) by simp [prodValue]]
    exact div_le_div_of_nonneg_right hmono (by positivity)
  have hfibers :
      (∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) ≤
        ((b + 2) / a) * ∑ v ∈ targets, knapA1129 χ v / (v : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun ip =>
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hsum : (∑ ip ∈ pairs.filter (fun ip => prodValue ip = v),
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) =
      ((pairs.filter (fun ip => prodValue ip = v)).card : ℝ) * (knapA1129 χ v / (v : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun ip hip => by rw [(Finset.mem_filter.mp hip).2])
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (hcard v hv) (div_nonneg (hA v) (by positivity))
  let S := ∑ u ∈ shorts, knapA1129 χ u / (u : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun u _ => div_nonneg (hA u) (by positivity))
  change S * posPrimePowSum1129 χ a b X ≤ 2 * ((b + 2) / a) *
    ∑ v ∈ targets, knapA1129 χ v / (v : ℝ)
  calc
    _ ≤ S * (2 * ∑ p ∈ primes, 1 / (first p : ℝ)) := mul_le_mul_of_nonneg_left hprimeSum hS
    _ = 2 * ∑ ip ∈ pairs, knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) := by
      rw [mul_left_comm, Finset.sum_product]
      congr 1
      dsimp only [S]
      rw [Finset.sum_mul_sum]
    _ ≤ 2 * ∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) (by norm_num)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfibers (by norm_num)

end LeanLab.ExceptionalSet.Task752
