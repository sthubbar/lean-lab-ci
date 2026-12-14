/-
Split of the HARD LEAF `leaf_wu_R2_small_conductor`, Split118WuR2.lean, J. Wu, Quart. J. Math.
Oxford 44 (1993), 109 to 128, page 118, relations 3.5 and 3.6. ROUTE BURST burst-20261210,
session S1, KEEP GOING on target Cai2002, part p11 of claude/Cai2002-S1-b1210.

* LEAF `leaf_wu_R2_coprime_removal`, class EASY to MEDIUM: relation 3.5, dropping (n, m) = 1
  from E_m changes it by at most L times 2 log^2 (2 x).
* LEAF `leaf_wu_R2_small_unrestricted`, class HARD, a CITED wall, Wu Lemma 2.5: the small
  conductor sum with the unrestricted inner sum, relation 3.6.
* LEAF `leaf_wu_R2_small_removal_budget`, class EASY: the total cost of 3.5 over f at most
  log x ^ r and primitive chi, at most K y / log x ^ (A + 1).
* PROVED `wu_R2_small_conductor_of_parts`: the exact statement of `leaf_wu_R2_small_conductor`.

Part p12: `leaf_wu_R2_small_removal_budget` PROVED, statement unchanged.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- The von Mangoldt weight of the powers of one prime below `N` is at most `log N`. -/
private lemma sum_vonMangoldt_le_log {p : ℕ} (hp : p.Prime) {N : ℝ} (hN : 2 ≤ N) (S : Finset ℕ)
    (hpow : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≠ 0 → ∃ k, 0 < k ∧ n = p ^ k)
    (hle : ∀ n ∈ S, (n : ℝ) ≤ N) :
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp.pos
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have key : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≠ 0 →
      n ∈ (Finset.Icc 1 ⌊Real.log N / Real.log (p:ℝ)⌋₊).image (fun k => p ^ k) := by
    intro n hn hn0
    obtain ⟨k, hk, hnk⟩ := hpow n hn hn0
    rw [Finset.mem_image]
    refine ⟨k, ?_, hnk.symm⟩
    rw [Finset.mem_Icc]
    have hkle : ((p:ℝ)) ^ k ≤ N := by
      have h := hle n hn
      rw [hnk, Nat.cast_pow] at h
      exact h
    have h1 : (k:ℝ) * Real.log p ≤ Real.log N := by
      have hpos : (0:ℝ) < (p:ℝ)^k := pow_pos hp0 k
      have := Real.log_le_log hpos hkle
      rwa [Real.log_pow] at this
    refine ⟨by omega, ?_⟩
    apply Nat.le_floor
    rw [le_div_iff₀ hlogp]
    exact h1
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ S.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun n _ => by
          by_cases h : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h])
    _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊Real.log N / Real.log (p:ℝ)⌋₊).image (fun k => p ^ k),
          ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        intro n hn
        rw [Finset.mem_filter] at hn
        exact key n hn.1 hn.2
    _ = ∑ k ∈ Finset.Icc 1 ⌊Real.log N / Real.log (p:ℝ)⌋₊,
          ArithmeticFunction.vonMangoldt (p ^ k) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact Nat.pow_right_injective hp.two_le hxy
    _ = ∑ k ∈ Finset.Icc 1 ⌊Real.log N / Real.log (p:ℝ)⌋₊, Real.log (p:ℝ) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ = (⌊Real.log N / Real.log (p:ℝ)⌋₊ : ℝ) * Real.log (p:ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ Real.log N := by
        have hKN : ((⌊Real.log N / Real.log (p:ℝ)⌋₊ : ℕ) : ℝ) ≤
            Real.log N / Real.log (p:ℝ) := Nat.floor_le (by positivity)
        calc _ ≤ (Real.log N / Real.log (p:ℝ)) * Real.log (p:ℝ) :=
              mul_le_mul_of_nonneg_right hKN hlogp.le
          _ = Real.log N := by field_simp



private lemma vonMangoldt_ite_coprime_eq_sum {m n : ℕ} (hm : 1 ≤ m) :
    (if ¬ n.Coprime m then ArithmeticFunction.vonMangoldt n else 0)
      = ∑ p ∈ m.primeFactors, (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) := by
  have hm0 : m ≠ 0 := by omega
  by_cases hc : n.Coprime m
  · rw [if_neg (by simpa using hc)]
    refine (Finset.sum_eq_zero (fun p hp => ?_)).symm
    rw [if_neg]
    intro hpn
    have hpm : p ∣ m := (Nat.mem_primeFactors.mp hp).2.1
    have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
    have hgcd : p ∣ Nat.gcd n m := Nat.dvd_gcd hpn hpm
    rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hgcd
    have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hgcd
    omega
  · rw [if_pos hc]
    by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
    · simp [hΛ]
    · obtain ⟨q, k, hq, hk, hqk⟩ :=
        isPrimePow_nat_iff n |>.mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
      have hqn : q ∣ n := hqk ▸ dvd_pow_self q (by omega)
      have hqm : q ∈ m.primeFactors := by
        have hg1 : Nat.gcd n m ≠ 1 := fun h => hc (Nat.coprime_iff_gcd_eq_one.mpr h)
        obtain ⟨p0, hp0, hp0dvd⟩ := Nat.exists_prime_and_dvd hg1
        have hp0n : p0 ∣ n := hp0dvd.trans (Nat.gcd_dvd_left n m)
        have hp0m : p0 ∣ m := hp0dvd.trans (Nat.gcd_dvd_right n m)
        rw [← hqk] at hp0n
        have hpq : p0 = q := Nat.prime_eq_prime_of_dvd_pow hp0 hq hp0n
        subst hpq
        exact hp0.mem_primeFactors hp0m hm0
      rw [Finset.sum_eq_single q]
      · rw [if_pos hqn]
      · intro p hp hpq
        rw [if_neg]
        intro hpn
        rw [← hqk] at hpn
        exact hpq (Nat.prime_eq_prime_of_dvd_pow (Nat.mem_primeFactors.mp hp).1 hq hpn)
      · intro hqnot
        exact absurd hqm hqnot


/-- The von Mangoldt sum over the powers of the primes dividing `m` below `N` is at most
`log N` per prime, hence at most `2 (log N)^2` in total. -/
private lemma inner_sum_le {f : ℕ} (χ : DirichletCharacter ℂ f) {m : ℕ} (hm : 1 ≤ m)
    {N : ℝ} (hN : 2 ≤ N) (hmN : (m : ℝ) ≤ N) (A : Finset ℕ)
    (hA : ∀ n ∈ A, (n : ℝ) ≤ N) :
    ‖∑ n ∈ A.filter (fun n => ¬ n.Coprime m),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ 2 * Real.log N ^ 2 := by
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- step 1: the norm is at most the total von Mangoldt weight
  have h1 : ‖∑ n ∈ A.filter (fun n => ¬ n.Coprime m),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ∑ n ∈ A.filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod f)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _)
            ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _
  -- step 2: split over the primes dividing m
  have h2eq : ∑ n ∈ A.filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n
      = ∑ p ∈ m.primeFactors,
          ∑ n ∈ A.filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n := by
    calc ∑ n ∈ A.filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n
        = ∑ n ∈ A, (if ¬ n.Coprime m then ArithmeticFunction.vonMangoldt n else 0) :=
          Finset.sum_filter _ _
      _ = ∑ n ∈ A, ∑ p ∈ m.primeFactors,
            (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) :=
          Finset.sum_congr rfl (fun n _ => vonMangoldt_ite_coprime_eq_sum hm)
      _ = ∑ p ∈ m.primeFactors, ∑ n ∈ A,
            (if p ∣ n then ArithmeticFunction.vonMangoldt n else 0) := Finset.sum_comm
      _ = ∑ p ∈ m.primeFactors,
            ∑ n ∈ A.filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.sum_filter]
  have h2 : ∑ n ∈ A.filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n
      ≤ ∑ p ∈ m.primeFactors,
          ∑ n ∈ A.filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n := h2eq.le
  -- step 3: each prime contributes at most log N
  have h3 : ∀ p ∈ m.primeFactors,
      ∑ n ∈ A.filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
    intro p hp
    exact sum_vonMangoldt_le_log (Nat.mem_primeFactors.mp hp).1 hN _
      (fun n hn hΛ => by
        obtain ⟨q, k, hq, hk, hqk⟩ :=
          isPrimePow_nat_iff n |>.mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
        have hpn : p ∣ n := (Finset.mem_filter.mp hn).2
        rw [← hqk] at hpn
        have hpq : p = q := Nat.prime_eq_prime_of_dvd_pow (Nat.mem_primeFactors.mp hp).1 hq hpn
        exact ⟨k, hk, by rw [hpq, hqk]⟩)
      (fun n hn => hA n (Finset.mem_of_mem_filter n hn))
  -- step 4: at most log N / log 2 primes divide m
  have hcard_nat : 2 ^ m.primeFactors.card ≤ m := by
    have hkey : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ∣ m) →
        (∏ p ∈ T, p) ∣ m := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a T ha ih =>
          intro hP hD
          rw [Finset.prod_insert ha]
          have haP : a.Prime := hP a (Finset.mem_insert_self a T)
          have ham : a ∣ m := hD a (Finset.mem_insert_self a T)
          have hcop : Nat.Coprime a (∏ p ∈ T, p) := by
            refine Nat.Coprime.prod_right (fun p hp => ?_)
            exact (Nat.coprime_primes haP (hP p (Finset.mem_insert_of_mem hp))).mpr
              (fun h => ha (h ▸ hp))
          exact hcop.mul_dvd_of_dvd_of_dvd ham
            (ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
              (fun p hp => hD p (Finset.mem_insert_of_mem hp)))
    have hdvd : (∏ p ∈ m.primeFactors, p) ∣ m :=
      hkey _ (fun p hp => (Nat.mem_primeFactors.mp hp).1)
        (fun p hp => (Nat.mem_primeFactors.mp hp).2.1)
    have hle : (∏ p ∈ m.primeFactors, p) ≤ m := Nat.le_of_dvd (by omega) hdvd
    calc 2 ^ m.primeFactors.card = ∏ p ∈ m.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
      _ ≤ m := hle
  have hcard : ((m.primeFactors.card : ℕ) : ℝ) ≤ Real.log N / Real.log 2 := by
    have h2m : (2:ℝ) ^ m.primeFactors.card ≤ (m:ℝ) := by exact_mod_cast hcard_nat
    have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ) ^ m.primeFactors.card) h2m
    rw [Real.log_pow] at hlog
    rw [le_div_iff₀ hlog2]
    exact hlog.trans (Real.log_le_log hm0 hmN)
  calc ‖∑ n ∈ A.filter (fun n => ¬ n.Coprime m),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ∑ n ∈ A.filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n := h1
    _ ≤ ∑ p ∈ m.primeFactors,
          ∑ n ∈ A.filter (fun n => p ∣ n), ArithmeticFunction.vonMangoldt n := h2
    _ ≤ ∑ p ∈ m.primeFactors, Real.log N := Finset.sum_le_sum h3
    _ = (m.primeFactors.card : ℝ) * Real.log N := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log N / Real.log 2) * Real.log N :=
        mul_le_mul_of_nonneg_right hcard hlogN.le
    _ = Real.log N ^ 2 / Real.log 2 := by ring
    _ ≤ 2 * Real.log N ^ 2 := by
        rw [div_le_iff₀ hlog2]
        nlinarith [Real.log_two_gt_d9, sq_nonneg (Real.log N)]


/-- LEAF: Wu 1993 page 118, relation 3.5. The n with (n, m) > 1 and Lambda(n) nonzero are the
powers p^k of the primes p | m; with z < l n at most z + h at most 2 x there are at most
log (2 x) / log p of them for each p, each of weight log p, so at most omega(m) log (2 x), at
most 2 log^2 (2 x) for m at most x; each l has |g(l) chi(l)| at most 1. For large x, since m is at
most Q at most x. Class EASY to MEDIUM. -/
theorem leaf_wu_R2_coprime_removal :
    ∀ θ B : ℝ, 3 / 5 ≤ θ → θ ≤ 1 → 0 < B → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (g : ℕ → ℝ), (∀ n, |g n| ≤ 1) → ∀ (L m f : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ),
        1 ≤ m → (m : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B → 0 ≤ h → h ≤ x ^ θ →
        x / 2 < z → z ≤ x →
        ‖wuEm g L m χ z h -
          ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          (L : ℝ) * (2 * log (2 * x) ^ 2) := by
  intro θ B hθ hθ1 hB
  refine ⟨4, ?_⟩
  intro x hx g hg L m f χ z h hm1 hmQ hh0 hh hz1 hz2
  have hx0 : (0:ℝ) < x := by linarith
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    have h1 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h2 : (1:ℝ) ≤ Real.log 4 := by
      have h3 := Real.log_two_gt_d9
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  let A : ℕ → Finset ℕ := fun l => (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)
  have hN : (2:ℝ) ≤ 2 * x := by linarith
  have hzh : z + h ≤ 2 * x := by
    have hxθ : x ^ θ ≤ x := by
      calc x ^ θ ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
        _ = x := Real.rpow_one x
    linarith
  have hmN : (m:ℝ) ≤ 2 * x := by
    have hlogB : (1:ℝ) ≤ Real.log x ^ B := Real.one_le_rpow hlog1 hB.le
    have hθ' : x ^ (θ - 1 / 2) ≤ x := by
      calc x ^ (θ - 1 / 2) ≤ x ^ (1/2:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    calc (m:ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := hmQ
      _ ≤ x ^ (θ - 1 / 2) := div_le_self (by positivity) hlogB
      _ ≤ x := hθ'
      _ ≤ 2 * x := by linarith
  have hAle : ∀ (l n : ℕ), n ∈ A l → (n:ℝ) ≤ 2 * x := by
    intro l n hn
    have hn' : n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) := hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn'
    have hnle : n ≤ ⌊z + h⌋₊ := by omega
    have hcast : (n:ℝ) ≤ (⌊z + h⌋₊ : ℝ) := by exact_mod_cast hnle
    have hfl : ((⌊z + h⌋₊ : ℕ) : ℝ) ≤ z + h := Nat.floor_le (by linarith)
    linarith
  -- rewrite `wuEm` with the inner coprimality filter moved out
  have hwu : wuEm g L m χ z h
      = ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
          (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ A l,
              (if n.Coprime m then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
                else 0) := by
    simp only [wuEm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hfil : (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime m)
        = (A l).filter (fun n => n.Coprime m) := by
      show _ = ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun n => n.Coprime m)
      rw [Finset.filter_filter]
      refine Finset.filter_congr (fun n _ => ?_)
      simp only [and_assoc]
    rw [hfil, Finset.sum_filter]
  -- the difference is minus the sum over the non-coprime part
  have hdiff : wuEm g L m χ z h -
        ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ A l, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
      = -∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (A l).filter (fun n => ¬ n.Coprime m),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
    rw [hwu, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hstep : (∑ n ∈ A l,
          (if n.Coprime m then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0))
        - (∑ n ∈ A l, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
        = ∑ n ∈ A l,
            -((if ¬ n.Coprime m then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
              else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases hc : n.Coprime m
      · rw [if_pos hc, if_neg (by simpa using hc)]; ring
      · rw [if_neg hc, if_pos hc]; ring
    rw [← mul_sub, hstep, Finset.sum_neg_distrib, ← Finset.sum_filter]
    ring
  rw [hdiff, norm_neg]
  -- bound the double sum
  have hmain : ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (A l).filter (fun n => ¬ n.Coprime m),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ (L:ℝ) * (2 * Real.log (2 * x) ^ 2) := by
    calc ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (A l).filter (fun n => ¬ n.Coprime m),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        ≤ ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), ‖(g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (A l).filter (fun n => ¬ n.Coprime m),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
            (2 * Real.log (2 * x) ^ 2) := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          have hg1 : ‖(g l : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact hg l
          have hχ1 : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          have hinner := inner_sum_le χ hm1 hN hmN (A l) (hAle l)
          calc ‖(g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (A l).filter (fun n => ¬ n.Coprime m),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
              = ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ *
                  ‖∑ n ∈ (A l).filter (fun n => ¬ n.Coprime m),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
                  rw [norm_mul, norm_mul]
            _ ≤ 1 * 1 * (2 * Real.log (2 * x) ^ 2) := by
                  refine mul_le_mul (mul_le_mul hg1 hχ1 (norm_nonneg _) (by norm_num)) hinner
                    (norm_nonneg _) (by norm_num)
            _ = 2 * Real.log (2 * x) ^ 2 := by ring
      _ = (((Icc 1 L).filter (fun l => l.Coprime m)).card : ℝ) *
            (2 * Real.log (2 * x) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L:ℝ) * (2 * Real.log (2 * x) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hc : ((Icc 1 L).filter (fun l => l.Coprime m)).card ≤ L := by
            have h1 := Finset.card_le_card
              (Finset.filter_subset (fun l => l.Coprime m) (Icc 1 L))
            rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
          exact_mod_cast hc
  exact hmain

open Classical in
/-- LEAF: Wu 1993 page 118, relation 3.6 by Lemma 2.5: for primitive chi of conductor f at most
log x ^ r the sums over n of Lambda(n) chi(n) in (z/l, (z + h)/l] are O((h/l) exp(-c sqrt(log)))
plus a power saving, since l at most x^((5 theta - 3)/2 - epsilon) gives y/l at least
(x/l)^((3 + epsilon)/5); Cauchy Schwarz on g. For every choice of m, h, z. Every r and B.
Class HARD, a CITED wall: Wu Lemma 2.5, with Siegel's theorem behind it. -/
theorem leaf_wu_R2_small_unrestricted :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) *
                  ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                      Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

/-- The number of characters mod f in a filter is at most phi(f). -/
theorem wu_prim_card_le (f : ℕ) (hf : 1 ≤ f) (P : DirichletCharacter ℂ f → Prop) [DecidablePred P] :
    (((univ : Finset (DirichletCharacter ℂ f)).filter P).card : ℝ) ≤ f.totient := by
  have : NeZero f := ⟨by omega⟩
  have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ f)) P
  have h2 : (univ : Finset (DirichletCharacter ℂ f)).card = f.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
  exact_mod_cast h2 ▸ h1

open Classical in
/-- Proved here, formerly a LEAF: the cost of relation 3.5 summed, Wu 1993 page 118: at most log x ^ r conductors, at
most phi(f) primitive characters mod f, each costing L 2 log^2 (2 x), L at most
x^((5 theta - 3)/2 - epsilon), a power below x^theta for theta at most 1. Class EASY. -/
theorem leaf_wu_R2_small_removal_budget :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) * (2 * log (2 * x) ^ 2) ≤
          K * x ^ θ / log x ^ (A + 1) := by
  intro θ ε A B r hε hθ hθ1 hA hB hr
  have hev := (isLittleO_log_rpow_rpow_atTop (r + A + 3) hε).bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨8, by norm_num, max x1 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < log x := by linarith
  have hkey : log x ^ (r + A + 3) ≤ x ^ ε := by
    have := hx1 x ((le_max_left _ _).trans hx)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at this
  set Lr := ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) with hLr
  set c : ℝ := Lr * (2 * log (2 * x) ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set F := (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r)
    with hF
  have hterm : ∀ f ∈ F, 1 / (f.totient : ℝ) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), c ≤ c := by
    intro f hf
    have hf1 : 1 ≤ f := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1; omega
    have hφ : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf1
    rw [Finset.sum_const, nsmul_eq_mul]
    have := wu_prim_card_le f hf1 (fun χ => χ.IsPrimitive)
    rw [one_div, ← mul_assoc]
    have hinv : (f.totient : ℝ)⁻¹ *
        (((univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)).card : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hφ, mul_one]; exact this
    calc _ ≤ 1 * c := mul_le_mul_of_nonneg_right hinv hc0
      _ = c := one_mul c
  have hcard : (F.card : ℝ) ≤ log x ^ r := by
    have hsub : F ⊆ Icc 1 ⌊log x ^ r⌋₊ := by
      intro f hf
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at hf
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hf.2⟩
    have h1 : F.card ≤ ⌊log x ^ r⌋₊ := by simpa using Finset.card_le_card hsub
    calc (F.card : ℝ) ≤ (⌊log x ^ r⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ log x ^ r := Nat.floor_le (by positivity)
  have hL : Lr ≤ x ^ θ / x ^ ε := by
    rw [← Real.rpow_sub hx0]
    calc Lr ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (by positivity)
      _ ≤ x ^ (θ - ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlog2 : log (2 * x) ≤ 2 * log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog2' : log (2 * x) ^ 2 ≤ 4 * log x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have h0 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
    nlinarith [hlog2, h0]
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
  have hpowA : log x ^ (A + 1) * log x ^ r * log x ^ (2 : ℝ) = log x ^ (r + A + 3) := by
    rw [← Real.rpow_add hlog0, ← Real.rpow_add hlog0]; ring_nf
  have hLA : 0 < log x ^ (A + 1) := Real.rpow_pos_of_pos hlog0 _
  calc ∑ f ∈ F, 1 / (f.totient : ℝ) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), c
      ≤ ∑ f ∈ F, c := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ log x ^ r * ((x ^ θ / x ^ ε) * (2 * (4 * log x ^ (2 : ℝ)))) := by
        apply mul_le_mul hcard _ hc0 (by positivity)
        apply mul_le_mul hL (by linarith) (by positivity) (by positivity)
    _ ≤ 8 * x ^ θ / log x ^ (A + 1) := by
        rw [le_div_iff₀ hLA]
        have e : log x ^ r * (x ^ θ / x ^ ε * (2 * (4 * log x ^ (2 : ℝ)))) * log x ^ (A + 1) =
            8 * x ^ θ * (log x ^ (r + A + 3) / x ^ ε) := by
          rw [← hpowA]; field_simp; ring
        rw [e]
        have : log x ^ (r + A + 3) / x ^ ε ≤ 1 := by rw [div_le_one hxe]; exact hkey
        have h8 : 0 ≤ 8 * x ^ θ := by positivity
        nlinarith

open Classical in
/-- The exact statement of `leaf_wu_R2_small_conductor` from the three LEAFs of this file. -/
theorem wu_R2_small_conductor_of_parts : type_of% leaf_wu_R2_small_conductor := by
  intro θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_wu_R2_small_unrestricted θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K2, hK2, x2, H2⟩ := leaf_wu_R2_small_removal_budget θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨x3, H3⟩ := leaf_wu_R2_coprime_removal θ B (by linarith) hθ1 hB
  refine ⟨K1 + K2, by positivity, max x1 (max x2 x3), fun x hx g hg M H Z hMHZ => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg M H Z hMHZ
  have e2 := H2 x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hx3 : x3 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  set Lr := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLr
  set c : ℝ := (Lr : ℝ) * (2 * log (2 * x) ^ 2) with hc
  have hpt : ∀ f (χ : DirichletCharacter ℂ f),
      ‖wuEm g Lr (M f χ) χ (Z f χ) (H f χ)‖ ≤
        ‖∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ + c := by
    intro f χ
    obtain ⟨hm1, hmQ, hh0, hh, hz1, hz2⟩ := hMHZ f χ
    have := H3 x hx3 g hg Lr (M f χ) f χ (Z f χ) (H f χ) hm1 hmQ hh0 hh hz1 hz2
    have t := norm_sub_norm_le (wuEm g Lr (M f χ) χ (Z f χ) (H f χ))
      (∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
    linarith
  calc _ ≤ ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
        (1 / (f.totient : ℝ) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
         1 / (f.totient : ℝ) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), c) := by
        refine Finset.sum_le_sum (fun f _ => ?_)
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => hpt f χ)) (by positivity)
    _ = _ := Finset.sum_add_distrib
    _ ≤ K1 * x ^ θ / log x ^ (A + 1) + K2 * x ^ θ / log x ^ (A + 1) := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ (A + 1) := by ring

#print axioms wu_prim_card_le
#print axioms leaf_wu_R2_small_removal_budget
#print axioms wu_R2_small_conductor_of_parts

end LeanLab.Cai2002
