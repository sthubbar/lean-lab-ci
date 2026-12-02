import LeanLab.ExceptionalSet.SPLIT_knapowski_display72_1129
import LeanLab.ExceptionalSet.KnapowskiRamified

/-!
Knapowski 1962, page 176, the counting step after display 7.2.
Source https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

open Real Finset
open ArithmeticFunction Nat
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

/-- Knapowski 1962 page 176 uses the divisor weight at a product with
a selected prime power. Multiplying by the power preserves or increases
the weight when the character equals one on that power. -/
theorem knapA_mul_selected_prime_power_task750 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hreal : χ * χ = 1) {p n k : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) (hχ : χ ((p ^ k : ℕ) : ZMod m) = 1) :
    knapA1129 χ n ≤ knapA1129 χ (n * p ^ k) := by
  let f : ArithmeticFunction ℂ :=
    toArithmeticFunction (fun d : ℕ => χ (d : ZMod m)) * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  have hf : f.IsMultiplicative :=
    (DirichletCharacter.isMultiplicative_toArithmeticFunction χ).mul
      ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA (u : ℕ) : (knapA1129 χ u : ℂ) = f u := by
    rw [knapA_cast1129 χ hreal]
    dsimp only [f]
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    change χ (d : ZMod m) = if d = 0 then 0 else χ (d : ZMod m)
    rw [ite_eq_right (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  have hcoprime {u v : ℕ} (huv : u.Coprime v) :
      knapA1129 χ (u * v) = knapA1129 χ u * knapA1129 χ v := by
    exact_mod_cast (show (knapA1129 χ (u * v) : ℂ) = (knapA1129 χ u : ℂ) * (knapA1129 χ v : ℂ) by
      rw [hA, hA, hA]
      exact hf.map_mul_of_coprime huv)
  let u : ℝ := (χ (p : ZMod m)).re
  have hu : u = 0 ∨ u = 1 ∨ u = -1 := by
    rcases knapChar_trichotomy1129 χ hreal (p : ZMod m) with h | h | h <;> simp [u, h]
  have hpow (j : ℕ) : ((χ (p : ZMod m)) ^ j).re = u ^ j := by
    have hχreal : χ (p : ZMod m) = (u : ℂ) := by
      rcases knapChar_trichotomy1129 χ hreal (p : ZMod m) with h | h | h <;> simp [u, h]
    rw [hχreal, ← Complex.ofReal_pow, Complex.ofReal_re]
  have huk : u ^ k = 1 := by
    rw [Nat.cast_pow, map_pow] at hχ
    simpa only [hpow, Complex.one_re] using congrArg Complex.re hχ
  have hgeom (j : ℕ) : knapA1129 χ (p ^ j) = ∑ i ∈ range (j + 1), u ^ i := by
    rw [knapA1129, Nat.sum_divisors_prime_pow hp]
    exact sum_congr rfl fun i _ => by rw [Nat.cast_pow, map_pow, hpow]
  have hmonotone (j : ℕ) : knapA1129 χ (p ^ j) ≤ knapA1129 χ (p ^ (j + k)) := by
    rw [hgeom, hgeom, show j + k + 1 = k + (j + 1) by omega,
      sum_range_add (fun i => u ^ i) k (j + 1)]
    simp only [pow_add, huk, one_mul]
    exact le_add_of_nonneg_left (geom_sum_trichotomy_nonneg1129 hu k)
  let j := n.factorization p
  let v := n / p ^ j
  have hcv : p.Coprime v := Nat.coprime_ordCompl hp hn
  have heq : p ^ j * v = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hneq : p ^ (j + k) * v = n * p ^ k := by rw [pow_add, ← heq]; ac_rfl
  rw [← hneq, ← heq, hcoprime (hcv.pow_left _), hcoprime (hcv.pow_left _)]
  exact mul_le_mul_of_nonneg_right (hmonotone j) (knapA_nonneg1129 χ hreal v)

/-- Knapowski 1962 page 176 after display 7.2. Group by the prime and take
the first accepted power for each prime. A product in the target interval
can be represented using at most the ratio of the two exponents. -/
theorem knapowski_d72_count_task750 : type_of% @leaf_d72_count_1129 := by
  classical
  intro a b ha hab
  refine ⟨2, ?_⟩
  intro m hm χ hreal X hX
  let _ : NeZero m := hm
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have ha0 : 0 < a := by linarith
  let S := (Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
    (fun q : ℕ => IsPrimePow q ∧ χ (q : ZMod m) = 1)
  let primes := S.image Nat.minFac
  let fiber (p : ℕ) := S.filter (fun q => q.minFac = p)
  let pick (p : ℕ) := if h : (fiber p).Nonempty then (fiber p).min' h else 1
  have hnonempty (p : ℕ) (hp : p ∈ primes) : (fiber p).Nonempty := by
    obtain ⟨q, hq, he⟩ := mem_image.mp hp
    exact ⟨q, mem_filter.mpr ⟨hq, he⟩⟩
  have hpick (p : ℕ) (hp : p ∈ primes) : pick p ∈ fiber p := by
    dsimp only [pick]
    rw [dite_eq_left (hnonempty p hp)]
    exact min'_mem _ _
  have hmin (p : ℕ) (hp : p ∈ primes) (q : ℕ) (hq : q ∈ fiber p) : pick p ≤ q := by
    dsimp only [pick]
    rw [dite_eq_left (hnonempty p hp)]
    exact min'_le _ _ hq
  have hdata (p : ℕ) (hp : p ∈ primes) :
      ∃ k : ℕ, 0 < k ∧ p.Prime ∧ pick p = p ^ k ∧ χ (pick p : ZMod m) = 1 := by
    obtain ⟨hpS, hmin⟩ := mem_filter.mp (hpick p hp)
    obtain ⟨hpow, hχ⟩ := (mem_filter.mp hpS).2
    obtain ⟨q, k, hq, hk, he⟩ := (isPrimePow_nat_iff _).mp hpow
    have hpq : q = p := by rwa [← he, hq.pow_minFac hk.ne'] at hmin
    subst p
    exact ⟨k, hk, hq, he.symm, hχ⟩
  have hp0 (p : ℕ) (hp : p ∈ primes) : 0 < pick p := by
    obtain ⟨k, _, hpr, hk, _⟩ := hdata p hp
    rw [hk]
    exact pow_pos hpr.pos _
  have hbnd (p : ℕ) (hp : p ∈ primes) :
      X ^ a ≤ (pick p : ℝ) ∧ (pick p : ℝ) ≤ X ^ b := by
    have hi := mem_Icc.mp (mem_filter.mp (mem_filter.mp (hpick p hp)).1).1
    refine ⟨(Nat.le_ceil _).trans (by exact_mod_cast hi.1), ?_⟩
    exact (Nat.cast_le.mpr hi.2).trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
  have hfib (p : ℕ) (hp : p ∈ primes) :
      ∑ q ∈ fiber p, 1 / (q : ℝ) ≤ 2 / (pick p : ℝ) := by
    obtain ⟨k, _, hpr, _, _⟩ := hdata p hp
    refine prime_power_fiber_reciprocal_sum_le hpr.two_le (by exact_mod_cast hp0 p hp) ?_ ?_
    · intro q hq
      exact ⟨(mem_filter.mp (mem_filter.mp hq).1).2.1, (mem_filter.mp hq).2⟩
    · intro q hq
      exact_mod_cast hmin p hp q hq
  have hsum : posPrimePowSum1129 χ a b X ≤ 2 * ∑ p ∈ primes, 1 / (pick p : ℝ) := by
    change ∑ q ∈ S, 1 / (q : ℝ) ≤ _
    calc
      _ = ∑ p ∈ primes, ∑ q ∈ fiber p, 1 / (q : ℝ) :=
        (sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem Nat.minFac hq) _).symm
      _ ≤ ∑ p ∈ primes, 2 / (pick p : ℝ) := sum_le_sum hfib
      _ = _ := by simp only [mul_sum, div_eq_mul_inv, one_mul]
  let left := Icc 1 ⌊X ^ (2 : ℕ)⌋₊
  let target := Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊
  let weight (n : ℕ) := knapA1129 χ n / (n : ℝ)
  let imageAt (p : ℕ) := left.image (fun n => n * pick p)
  have hw (n : ℕ) : 0 ≤ weight n := div_nonneg (knapA_nonneg1129 χ hreal n) (Nat.cast_nonneg n)
  have hsub (p : ℕ) (hp : p ∈ primes) : imageAt p ⊆ target := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    have hnl : 1 ≤ n := (mem_Icc.mp hn).1
    have hnu : (n : ℝ) ≤ X ^ (2 : ℕ) :=
      (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
    refine mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩
    · exact (hbnd p hp).1.trans (by
        push_cast
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hnl))
    · rw [Nat.cast_mul, Real.rpow_add hX0, Real.rpow_two, mul_comm (X ^ b)]
      exact mul_le_mul hnu (hbnd p hp).2 (by positivity) (by positivity)
  have hinj (p : ℕ) (hp : p ∈ primes) :
      Set.InjOn (fun n : ℕ => n * pick p) (↑left : Set ℕ) := by
    intro n _ n' _ h
    exact Nat.eq_of_mul_eq_mul_right (hp0 p hp) h
  have hpush (p : ℕ) (hp : p ∈ primes) (n : ℕ) (hn : n ∈ left) :
      weight n * (1 / (pick p : ℝ)) ≤ weight (n * pick p) := by
    obtain ⟨k, _, hpr, hk, hχ⟩ := hdata p hp
    have hnc : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hA : knapA1129 χ n ≤ knapA1129 χ (n * pick p) := by
      rw [hk]
      exact knapA_mul_selected_prime_power_task750 χ hreal hpr hnc (hk ▸ hχ)
    calc
      _ = knapA1129 χ n / (n * pick p : ℕ) := by
        dsimp only [weight]
        rw [← mul_div_assoc, mul_one, div_div, Nat.cast_mul]
      _ ≤ _ := div_le_div_of_nonneg_right hA (by positivity)
  let used (t : ℕ) := primes.filter (fun p => t ∈ imageAt p)
  have hcount (t : ℕ) (ht : t ∈ target) : ((used t).card : ℝ) ≤ (b + 2) / a := by
    have htpos : 0 < t := by
      have hlo : 0 < X ^ a := Real.rpow_pos_of_pos hX0 _
      have hb : X ^ a ≤ (t : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp ht).1)
      exact_mod_cast hlo.trans_le hb
    have hdiv (p : ℕ) (hp : p ∈ used t) : pick p ∣ t := by
      obtain ⟨n, _, rfl⟩ := mem_image.mp (mem_filter.mp hp).2
      exact dvd_mul_left _ _
    have hcpr (p : ℕ) (hp : p ∈ used t) (q : ℕ) (hq : q ∈ used t) (hne : p ≠ q) :
        (pick p).Coprime (pick q) := by
      obtain ⟨k, _, hpr, hk, _⟩ := hdata p (mem_filter.mp hp).1
      obtain ⟨l, _, hqr, hl, _⟩ := hdata q (mem_filter.mp hq).1
      rw [hk, hl]
      exact ((hpr.coprime_iff_not_dvd.mpr fun h =>
        hne (((Nat.dvd_prime hqr).mp h).resolve_left hpr.ne_one)).pow_left k).pow_right l
    have hprod : (∏ p ∈ used t, pick p) ∣ t := by
      exact_mod_cast (Finset.prod_dvd_of_coprime (t := used t)
        (s := fun p => (pick p : ℤ)) (z := (t : ℤ))
        (fun p hp q hq hpq => Nat.isCoprime_iff_coprime.mpr
          (hcpr p (mem_coe.mp hp) q (mem_coe.mp hq) hpq))
        (fun p hp => by exact_mod_cast hdiv p hp))
    have hup : (t : ℝ) ≤ X ^ (b + 2) :=
      (Nat.cast_le.mpr (mem_Icc.mp ht).2).trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
    have hpow : (X ^ a) ^ (used t).card ≤ X ^ (b + 2) := by
      calc
        _ = ∏ _p ∈ used t, X ^ a := by simp
        _ ≤ ∏ p ∈ used t, (pick p : ℝ) := prod_le_prod₀
          (fun _ _ => Real.rpow_nonneg hX0.le _) (fun p hp => (hbnd p (mem_filter.mp hp).1).1)
        _ ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_dvd htpos hprod
        _ ≤ _ := hup
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le] at hpow
    have he := (Real.rpow_le_rpow_left_iff hX1).mp hpow
    exact (le_div_iff₀ ha0).mpr (by nlinarith)
  let total := ∑ n ∈ left, weight n
  have hblock (p : ℕ) (hp : p ∈ primes) :
      total * (1 / (pick p : ℝ)) ≤
        ∑ t ∈ target, if t ∈ imageAt p then weight t else 0 := by
    calc
      _ = ∑ n ∈ left, weight n * (1 / (pick p : ℝ)) := sum_mul ..
      _ ≤ ∑ n ∈ left, weight (n * pick p) := sum_le_sum (hpush p hp)
      _ = ∑ t ∈ imageAt p, weight t := (sum_image (hinj p hp)).symm
      _ = _ := by
        rw [← sum_filter]
        congr 1
        ext t
        exact ⟨fun ht => mem_filter.mpr ⟨hsub p hp ht, ht⟩, fun ht => (mem_filter.mp ht).2⟩
  change total * posPrimePowSum1129 χ a b X ≤ 2 * ((b + 2) / a) * ∑ t ∈ target, weight t
  calc
    _ ≤ total * (2 * ∑ p ∈ primes, 1 / (pick p : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (sum_nonneg fun n _ => hw n)
    _ = 2 * ∑ p ∈ primes, total * (1 / (pick p : ℝ)) := by rw [← mul_sum]; ring
    _ ≤ 2 * ∑ p ∈ primes, ∑ t ∈ target, if t ∈ imageAt p then weight t else 0 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hblock) (by norm_num)
    _ = 2 * ∑ t ∈ target, ((used t).card : ℝ) * weight t := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro t _
      rw [← sum_filter]
      simp only [used, sum_const, nsmul_eq_mul]
    _ ≤ 2 * ∑ t ∈ target, ((b + 2) / a) * weight t :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hcount t ht) (hw t)) (by norm_num)
    _ = _ := by rw [← mul_sum]; ring

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
