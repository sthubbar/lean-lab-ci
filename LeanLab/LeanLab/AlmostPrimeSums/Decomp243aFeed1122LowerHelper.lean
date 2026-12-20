import LeanLab.AlmostPrimeSums.Decomp243aCore875

/-!
AI wrote this Lean code, burst S117 burst-20261122 round 3. Binary Goldbach is open.
Split of `Decomp243aFeed1122Lower.leaf_linear_sieve_lower`, BJS
https://arxiv.org/abs/2207.09452 p. 43 equation 142, through the Jurkat Richert lower
bound `Decomp1527b.jr_lower`, Iwaniec Kowalski Theorem 11.13. The level satisfies
`z^2 ≤ D ≤ z^4` with `z = N^{1/8}` and `D = √N / (log N)^B` for large `N`, and the error
`(log D)^{-1/3}` is at most `2 (log N)^{-1/3}` since `log D ≥ log N / 4`.
`Decomp1527b` is already imported by `Decomp243a` through `Decomp1527c`, so no cycle.
-/

namespace LeanLab.AlmostPrimeSums.Decomp243aFeed1122LowerHelper

open Finset Real Filter Topology LeanLab.ChenExplicit
open LeanLab.AlmostPrimeSums.Decomp1527a LeanLab.AlmostPrimeSums.Decomp1527b
open LeanLab.AlmostPrimeSums.Decomp243a

noncomputable section

/-- Helper copy of the sealed sifting primorial used to avoid an import cycle. -/
def sievePrimorial (N : ℕ) (θ : ℝ) : ℕ :=
  ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
    (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N), p

/-- Helper copy of the sealed sieve remainder used to avoid an import cycle. -/
def sieveRemainder (N : ℕ) (B : ℝ) : ℝ :=
  ∑ d ∈ (sievePrimorial N ((1 : ℝ) / 8)).divisors.filter
      (fun d : ℕ => (d : ℝ) < sieveLevel N B),
    |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
      - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|

/-- The prime factors of the sifting primorial are its indexing primes.
BJS p. 37 equation 109. -/
theorem primeFactors_sievePrimorial (N : ℕ) (θ : ℝ) :
    (sievePrimorial N θ).primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N) := by
  unfold sievePrimorial
  exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)

/-- BJS p. 43 equations 141 and 142, the sieve setup, formerly a LEAF, now proved. For even `N` the set
`A = {N - p : p < N, p prime, p ∤ N}` with unit weights, sifting primes those of
`P(z) = sievePrimorial N (1/8)`, `X = π(N)` and density `g(d) = 1/φ(d)`, so `g(p) = 1/(p-1)`,
is a `BoundingSieve` whose sifted sum is `S(A, P(z))` and whose remainders are
`r_d = #A_d - X/φ(d)`. The map `p ↦ N - p` is injective on `p < N`. -/
theorem leaf_sieve_instance (N : ℕ) (hN : Even N) :
    ∃ s : BoundingSieve, s.prodPrimes = sievePrimorial N ((1 : ℝ) / 8) ∧
      s.totalMass = (Nat.primeCounting N : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      s.siftedSum = (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ) ∧
      ∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ) := by
  classical
  have hpf := primeFactors_sievePrimorial N ((1 : ℝ) / 8)
  have hsq : Squarefree (sievePrimorial N ((1 : ℝ) / 8)) := by
    unfold sievePrimorial
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hpq)
    · intro p hp; exact (mem_filter.mp hp).2.1.squarefree
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by rw [hnu]; simp, fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]; push_cast; rw [one_div_mul_one_div]
  have hmemP : ∀ p, p.Prime → p ∣ sievePrimorial N ((1 : ℝ) / 8) → 2 < p := by
    intro p hp hd
    have : p ∈ (sievePrimorial N ((1 : ℝ) / 8)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
    rw [hpf] at this
    exact (mem_filter.mp this).2.2.1
  set Q := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) with hQ
  have hinj : Set.InjOn (fun p => N - p) (Q : Set ℕ) := by
    intro p hp q hq h
    have h1 := mem_range.mp (mem_filter.mp hp).1
    have h2 := mem_range.mp (mem_filter.mp hq).1
    simp only at h; omega
  refine ⟨BoundingSieve.mk (Q.image (fun p => N - p)) (sievePrimorial N ((1 : ℝ) / 8)) hsq
      (fun _ => 1) (fun _ => zero_le_one) (Nat.primeCounting N : ℝ) nu hnu_mult ?_ ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp _
    rw [hnu]; have := Nat.totient_pos.mpr hp.pos; positivity
  · intro p hp hd
    have h2 := hmemP p hp hd
    rw [hnu, Nat.totient_prime hp]
    have : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    rw [div_lt_one (by linarith)]; linarith
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    show nu p = _
    rw [hnu, Nat.totient_prime hp', Nat.cast_sub hp'.one_le, Nat.cast_one]
  · show (∑ d ∈ Q.image (fun p => N - p),
        if Nat.Coprime (sievePrimorial N ((1 : ℝ) / 8)) d then (1 : ℝ) else 0) = _
    rw [sum_image hinj, sum_boole, SA, idxA, hQ, filter_filter]
    congr 2
    apply filter_congr
    intro p hp
    have hpN := mem_range.mp hp
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hzN : (N : ℝ) ^ ((1 : ℝ) / 8) ≤ N := by
      calc (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N := rpow_one _
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun r hr hrz hrN hdvd => ?_⟩
      have hrT : r ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
          (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
        refine mem_filter.mpr ⟨mem_range.mpr ?_, hr, ?_, hrz, hrN⟩
        · have : (r : ℝ) < N := lt_of_lt_of_le hrz hzN
          exact_mod_cast this
        · have h2r := hr.two_le
          rcases Nat.lt_or_ge 2 r with h | h
          · exact h
          · exfalso; have : r = 2 := by omega
            subst this; exact hrN (even_iff_two_dvd.mp hN)
      unfold sievePrimorial at h3
      have := Nat.coprime_prod_left_iff.mp h3 r hrT
      exact (Nat.Prime.coprime_iff_not_dvd hr).mp this hdvd
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      unfold sievePrimorial
      apply Nat.coprime_prod_left_iff.mpr
      intro r hr
      obtain ⟨-, hr1, -, hr3, hr4⟩ := mem_filter.mp hr
      exact (Nat.Prime.coprime_iff_not_dvd hr1).mpr (h3 r hr1 hr3 hr4)
  · intro d _
    show (∑ n ∈ Q.image (fun p => N - p), if d ∣ n then (1 : ℝ) else 0) -
        nu d * (Nat.primeCounting N : ℝ) = _
    rw [sum_image hinj, sum_boole, hQ, filter_filter, hnu]
    simp only [and_assoc]
    ring

/-- Helper, AI wrote it in S146: a local Mertens factor at a prime is at least one. -/
private lemma mertensFac_ge_one_p3 {p : ℝ} (hp : 2 ≤ p) : 1 ≤ (1 - 1 / p)⁻¹ := by
  have h1 : 0 < 1 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := by gcongr
    linarith
  have h2 : 1 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  exact one_le_inv₀ h1 |>.mpr h2

/-- Helper, AI wrote it in S146: `(1 - 1/q)⁻¹ ≤ exp(2/log w)` for `2 ≤ w ≤ q`. -/
private lemma mertensFac_le_exp_p3 {q w : ℝ} (hw : 2 ≤ w) (hq : w ≤ q) : (1 - 1 / q)⁻¹ ≤ exp (2 / log w) := by
  have hq2 : 2 ≤ q := le_trans hw hq
  have hqp : 0 < q - 1 := by linarith
  have heq : (1 - 1 / q)⁻¹ = 1 + 1 / (q - 1) := by
    field_simp
    ring
  rw [heq]
  have hx := add_one_le_exp (1 / (q - 1))
  refine le_trans (by rw [add_comm]; exact hx) (exp_le_exp.mpr ?_)
  have hlw : 0 < log w := log_pos (by linarith)
  have hlw2 : log w ≤ w - 1 := by
    have := log_le_sub_one_of_pos (show 0 < w by linarith); linarith
  rw [div_le_div_iff₀ hqp hlw]
  nlinarith

/-- Helper, AI wrote it in S146: `exp t ≤ 1 + exp c * t` for `0 ≤ t ≤ c`. -/
private lemma exp_le_one_add_p3 {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) : exp t ≤ 1 + exp c * t := by
  have h1 := add_one_le_exp (-t)
  have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have h3 : exp t ≤ exp c := exp_le_exp.mpr htc
  have h4 : 0 < exp t := exp_pos t
  nlinarith

/-- Mertens' third theorem in block form, Iwaniec Kowalski equation 6.34 with
`g(p) = 1/p`, Mertens 1874, restricted to any finite set of primes in `[w, w')`; the local
factors are at least `1`, so it follows from the full block, compare the PROVED
`LeanLab.AlmostPrimes.Decomp1528b.mertens3_block` up to endpoint conventions and the bound
`exp(c/log w) ≤ 1 + K/log w`. Class MEDIUM. -/
private theorem mertens_block_subset_p3 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨exp (7 / log 2) * 7, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hw0 : 0 < w := by linarith
  have hlw : 0 < log w := log_pos (by linarith)
  have hlw' : 0 < log w' := log_pos (by linarith)
  set T := (Ioc ⌊w⌋₊ ⌊w'⌋₊).filter Nat.Prime with hT
  set q : ℕ := ⌈w⌉₊ with hq
  have hwq : w ≤ (q : ℝ) := Nat.le_ceil w
  have hq2 : (2 : ℝ) ≤ q := le_trans hw hwq
  -- S ⊆ insert q T
  have hsub : S ⊆ insert q T := by
    intro p hp
    obtain ⟨hpp, hwp, hpw'⟩ := hS p hp
    rcases eq_or_ne p q with h | h
    · rw [h]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hpp⟩
      · have hqp : q ≤ p := Nat.ceil_le.mpr hwp
        have hqp' : q < p := lt_of_le_of_ne hqp (Ne.symm h)
        have : ⌊w⌋₊ ≤ q := Nat.floor_le_ceil w
        omega
      · exact Nat.le_floor hpw'.le
  have hge : ∀ p ∈ insert q T, 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    rcases mem_insert.mp hp with h | h
    · rw [h]; exact mertensFac_ge_one_p3 hq2
    · exact mertensFac_ge_one_p3 (by exact_mod_cast (mem_filter.mp h).2.two_le)
  have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => le_trans zero_le_one (hge p (hsub hp))) (fun p hp _ => hge p hp)
  have hTnn : 0 ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => le_trans zero_le_one (hge p (mem_insert_of_mem hp))
  have h2 : ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ ≤
      (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ := by
    by_cases hqT : q ∈ T
    · rw [insert_eq_of_mem hqT]
      exact le_mul_of_one_le_left hTnn (mertensFac_ge_one_p3 hq2)
    · rw [prod_insert hqT]
  -- Mertens block
  have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens3_block hw hww'.le
  set A := ∏ p ∈ T, (1 - (1 : ℝ) / p) with hA
  have hApos : 0 < A := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  have hfl : (w / 2) ≤ (⌊w⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one w
    have : (1 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    linarith
  have hE : 4 / log w + 1 / (2 * (⌊w⌋₊ : ℝ)) ≤ 5 / log w := by
    have hlw2 : log w ≤ w - 1 := by
      have := log_le_sub_one_of_pos hw0; linarith
    have : 1 / (2 * (⌊w⌋₊ : ℝ)) ≤ 1 / log w := by
      apply one_div_le_one_div_of_le hlw; linarith
    have e : 5 / log w = 4 / log w + 1 / log w := by ring
    linarith
  have hlogA : -(log (log w') - log (log w)) - 5 / log w ≤ log A := by
    have := (abs_le.mp hM).1; linarith
  have hTinv : ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ = A⁻¹ := by
    rw [hA, prod_inv_distrib]
  have h3 : A⁻¹ ≤ log w' / log w * exp (5 / log w) := by
    rw [← exp_log hApos, ← exp_neg]
    calc exp (-log A) ≤ exp (log (log w') - log (log w) + 5 / log w) := exp_le_exp.mpr (by linarith)
      _ = log w' / log w * exp (5 / log w) := by
        rw [exp_add, exp_sub, exp_log hlw', exp_log hlw]
  have hq3 := mertensFac_le_exp_p3 hw hwq
  have ht0 : 0 ≤ 7 / log w := by positivity
  have htc : 7 / log w ≤ 7 / log 2 := by
    gcongr
  have h4 := exp_le_one_add_p3 ht0 htc
  have hratio : 0 ≤ log w' / log w := by positivity
  calc ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
        h1.trans h2
    _ ≤ exp (2 / log w) * (log w' / log w * exp (5 / log w)) := by
        rw [hTinv]
        exact mul_le_mul hq3 h3 (inv_nonneg.mpr hApos.le) (exp_pos _).le
    _ = log w' / log w * exp (7 / log w) := by
        rw [mul_left_comm, ← exp_add]; congr 2; ring
    _ ≤ log w' / log w * (1 + exp (7 / log 2) * 7 / log w) := by
        apply mul_le_mul_of_nonneg_left _ hratio
        calc exp (7 / log w) ≤ 1 + exp (7 / log 2) * (7 / log w) := h4
          _ = 1 + exp (7 / log 2) * 7 / log w := by ring

/-- the tail of the convergent product `∏_{p ≥ w, p > 2} (1 + 1/(p(p-2)))` is
`1 + O(1/w)`, hence `1 + O(1/log w)`, Halberstam Richert p. 142 remark on `Ω₂(1)`, for any
finite set of odd primes at least `w`. Class EASY. -/
private theorem extra_factor_tail_p3 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w : ℝ), 2 ≤ w →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ)) →
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 + K / log w := by
  refine ⟨6, by norm_num, fun S w hw hS => ?_⟩
  set a : ℕ := max 3 ⌈w⌉₊ with ha
  have ha3 : 3 ≤ a := le_max_left _ _
  have hwa : w ≤ (a : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_max_right _ _)
  set b : ℕ := S.sup id + 1 with hb
  -- each element lies in Ico a (a + b)
  have hsub : S ⊆ Finset.image (fun i => a + i) (range b) := by
    intro p hp
    obtain ⟨hpp, h2p, hwp⟩ := hS p hp
    have hap : a ≤ p := by
      apply max_le (by omega)
      exact Nat.ceil_le.mpr hwp
    have hpb : p ≤ S.sup id := Finset.le_sup (f := id) hp
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨p - a, by omega, by omega⟩
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) - 2) with hg
  have hterm : ∀ n : ℕ, 3 ≤ n → 1 / ((n : ℝ) * ((n : ℝ) - 2)) ≤ g n - g (n + 1) := by
    intro n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [hg]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) + 1 - 2 := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnn : ∀ p ∈ S, 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  set T := ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hnn
  have hTle : T ≤ g a := by
    have e1 : T ≤ ∑ n ∈ Finset.image (fun i => a + i) (range b), 1 / ((n : ℝ) * ((n : ℝ) - 2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      simp only [Finset.mem_image, Finset.mem_range] at hn
      obtain ⟨i, _, rfl⟩ := hn
      have h3 : (3 : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + i)
      have : (0 : ℝ) < ((a + i : ℕ) : ℝ) - 2 := by linarith
      positivity
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at e1
    have e2 : ∑ i ∈ range b, 1 / (((a + i : ℕ) : ℝ) * (((a + i : ℕ) : ℝ) - 2)) ≤
        ∑ i ∈ range b, (g (a + i) - g (a + (i + 1))) :=
      Finset.sum_le_sum fun i _ => by
        have := hterm (a + i) (by omega); simpa [add_assoc] using this
    rw [Finset.sum_range_sub' (fun i => g (a + i))] at e2
    have hgpos : 0 ≤ g (a + b) := by
      simp only [hg]
      have : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + b)
      apply div_nonneg zero_le_one; linarith
    simp only [add_zero] at e2
    linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hga1 : g a ≤ 1 := by
    simp only [hg]; rw [div_le_one (by linarith)]; linarith
  have hga3 : g a ≤ 3 / w := by
    simp only [hg]
    have hw0 : 0 < w := by linarith
    rw [div_le_div_iff₀ (by linarith) hw0]; nlinarith
  have hlog : 0 < log w := log_pos (by linarith)
  have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have h3w : 3 / w ≤ 3 / log w := div_le_div_of_nonneg_left (by norm_num) hlog hlogw
  have hprod : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ exp T := by
    rw [hT, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp => by linarith [hnn p hp])
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have hexp : exp T ≤ 1 + 2 * T := by
    have h := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg hT0]; linarith)
    rw [abs_of_nonneg hT0] at h
    linarith [le_abs_self (exp T - 1)]
  have : 2 * T ≤ 6 / log w := by
    have : T ≤ 3 / log w := by linarith
    calc 2 * T ≤ 2 * (3 / log w) := by linarith
      _ = 6 / log w := by ring
  linarith

/-- The local identity `(1 - 1/(p-1))⁻¹ = (1 - 1/p)⁻¹ (1 + 1/(p(p-2)))` for `p ≥ 3`. -/
private theorem local_factor_split_p3 {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2))) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : p - 2 ≠ 0 := by intro h; linarith
  have h0 : p ≠ 0 := by intro h; linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h4 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h3, h4, inv_div, inv_div]
  field_simp
  ring

/-- Every prime factor of the sifting primorial is odd. -/
private theorem two_lt_of_mem_primeFactors_p3 {N : ℕ} {θ : ℝ} {p : ℕ}
    (hp : p ∈ (sievePrimorial N θ).primeFactors) : 2 < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  unfold sievePrimorial at hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp hd
  obtain ⟨-, hq1, hq2, -⟩ := mem_filter.mp hq
  rw [(Nat.prime_dvd_prime_iff_eq hpp hq1).mp hpq]
  exact hq2


/-- LEAF: the linear density condition `Ω(κ = 1)` of Iwaniec Kowalski 6.34, equivalently
Halberstam Richert `Ω₂(1)` p. 142, for `g(p) = 1/(p-1)` on the odd sifting primes of BJS
p. 43 equation 142, uniformly in `N`. It follows from Mertens' product theorem together with
`(1 - 1/(p-1))⁻¹ = (1 - 1/p)⁻¹ (1 + 1/(p(p-2)))` and `∏_{p ≥ w} (1 + 1/(p(p-2))) ≤ 1 + O(1/w)`.
Class MEDIUM. -/
theorem leaf_linearDensity_totient :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      ∏ p ∈ (sievePrimorial N ((1 : ℝ) / 8)).primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
        (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := mertens_block_subset_p3
  obtain ⟨K2, hK2, hE⟩ := extra_factor_tail_p3
  refine ⟨K1 + K2 + K1 * K2 / log 2, by positivity, fun N w w' hw hww' => ?_⟩
  set S := (sievePrimorial N ((1 : ℝ) / 8)).primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w')
  have hmem : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w' := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp1, two_lt_of_mem_primeFactors_p3 hp1, hp2, hp3⟩
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by
      have := (hmem p hp).2.1; exact_mod_cast this
    exact local_factor_split_p3 h3
  have hA := hM S w w' hw hww' (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.2⟩)
  have hB := hE S w hw (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1, (hmem p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    refine prod_nonneg fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by
      have := (hmem p hp).2.1; exact_mod_cast this
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      apply div_nonneg zero_le_one; nlinarith
    linarith
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  have hLw : log 2 ≤ log w := log_le_log (by norm_num) hw
  have hL : 0 < log w := lt_of_lt_of_le hL2 hLw
  have hL' : 0 < log w' := log_pos (by linarith)
  have hR1 : 0 ≤ log w' / log w * (1 + K1 / log w) := by positivity
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + K2 / log w) :=
        mul_le_mul hA hB hBnn hR1
    _ ≤ log w' / log w * (1 + (K1 + K2 + K1 * K2 / log 2) / log w) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq : K1 * K2 / log w / log w ≤ K1 * K2 / log 2 / log w := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact div_le_div_of_nonneg_left (by positivity) hL2 hLw
        have : (1 + K1 / log w) * (1 + K2 / log w) =
            1 + (K1 + K2) / log w + K1 * K2 / log w / log w := by
          field_simp; ring
        rw [this]
        have : 1 + (K1 + K2 + K1 * K2 / log 2) / log w =
            1 + (K1 + K2) / log w + K1 * K2 / log 2 / log w := by
          field_simp; ring
        rw [this]; linarith


/-- Error matching for BJS p. 43 equation 142: if `z^2 ≤ D` with `z = N^{1/8}` then
`(log D)^{-1/3} ≤ 2 (log N)^{-1/3}`. -/
theorem logD_rpow_le (N : ℕ) (D : ℝ) (hN : 1 < N)
    (hD : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 ≤ D) :
    log D ^ (-(1 / 3 : ℝ)) ≤ 2 / log N ^ ((1 : ℝ) / 3) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < log (N : ℝ) := log_pos hNr
  have hz2 : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [hz2] at hD
  have hpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hlog : log N / 8 ≤ log D := by
    have := log_le_log hpos hD
    rw [Real.log_rpow (by linarith)] at this
    linarith
  have h8 : 0 < log (N : ℝ) / 8 := by positivity
  have h1 : (log N / 8) ^ ((1 : ℝ) / 3) ≤ log D ^ ((1 : ℝ) / 3) :=
    rpow_le_rpow h8.le hlog (by norm_num)
  have h2 : (log N / 8) ^ ((1 : ℝ) / 3) = log N ^ ((1 : ℝ) / 3) / 2 := by
    rw [div_rpow hL.le (by norm_num)]
    congr 1
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hLD : 0 < log D := lt_of_lt_of_le h8 hlog
  have hA : 0 < log N ^ ((1 : ℝ) / 3) := by positivity
  rw [Real.rpow_neg hLD.le, ← one_div]
  rw [h2] at h1
  rw [div_le_div_iff₀ (by positivity) hA]
  nlinarith

/-- BJS p. 43 equation 142, `leaf_linear_sieve_lower` with the same statement, from
`Decomp1527b.jr_lower` and the two leaves above. -/
theorem leaf_linear_sieve_lower_of_leaves (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8) *
          fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
        - C * ((Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8)) /
            log N ^ ((1 : ℝ) / 3)
        - sieveRemainder N B ≤ SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) := by
  obtain ⟨K, hK, hden⟩ := leaf_linearDensity_totient
  obtain ⟨C, hC, hjr⟩ := jr_lower K hK
  -- eventually `(log x)^B ≤ x^{1/4}`
  have hev := (isLittleO_log_rpow_rpow_atTop B (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨2 * C, by positivity, max (⌈x0⌉₊) 256, fun N hEven hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNx, hN256⟩ := hN
  have hNr : (256 : ℝ) ≤ N := by exact_mod_cast hN256
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  set D := sieveLevel N B with hDdef
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) by
      rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact rpow_le_rpow (by norm_num) hNr (by norm_num)
  have hzsq : z ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hz4 : z ^ 4 = √(N : ℝ) := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, Real.sqrt_eq_rpow]; norm_num
  have hLB1 : 1 ≤ log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
  have hLBpos : 0 < log (N : ℝ) ^ B := by linarith
  have hbound : log (N : ℝ) ^ B ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have := hx0 N (Nat.ceil_le.mp hNx)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hLBpos,
      abs_of_pos (by positivity)] at this
    exact this
  have hzD : z ^ 2 ≤ D := by
    rw [hzsq, hDdef, sieveLevel, le_div_iff₀ hLBpos]
    have hsq : √(N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow]; norm_num
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hDz : D ≤ z ^ 4 := by
    rw [hz4, hDdef, sieveLevel]
    exact div_le_self (Real.sqrt_nonneg _) hLB1
  obtain ⟨s, hsP, hsX, hsnu, hsS, hsrem⟩ := leaf_sieve_instance N hEven
  have hpf := primeFactors_sievePrimorial N ((1 : ℝ) / 8)
  have hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hsP, hpf] at hp
    exact (mem_filter.mp hp).2.2.2.1
  have hLD : LinearDensity s K := by
    intro w w' hw hww'
    have := hden N w w' hw hww'
    rw [hsP]
    refine le_of_eq_of_le ?_ this
    apply prod_congr rfl
    intro p hp
    have hp' : p ∈ s.prodPrimes.primeFactors := by
      rw [hsP]; exact (mem_filter.mp hp).1
    rw [hsnu p hp']
  have hX : 0 ≤ s.totalMass := by rw [hsX]; positivity
  have hmain := hjr s z D hz2 hzD hDz hP hLD hX
  have hV : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = sieveProduct N ((1 : ℝ) / 8) := by
    rw [sieveProduct, ← hpf, ← hsP]
    apply prod_congr rfl
    intro p hp
    rw [hsnu p hp]
  have hR : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d|
      = sieveRemainder N B := by
    rw [sieveRemainder, ← hsP]
    apply sum_congr rfl
    intro d hd
    rw [hsrem d (mem_filter.mp hd).1]
  rw [hV, hR, hsX, hsS] at hmain
  have herr := logD_rpow_le N D (by omega) (by rw [← hz]; exact hzD)
  have hXV : 0 ≤ (Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8) :=
    mul_nonneg (by positivity) (sieveProduct_pos _ _).le
  have hL13 : 0 < log (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have key : C * ((Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8)) *
      log D ^ (-(1 / 3 : ℝ)) ≤
      2 * C * ((Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8)) /
        log N ^ ((1 : ℝ) / 3) := by
    calc C * ((Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8)) *
          log D ^ (-(1 / 3 : ℝ))
        ≤ C * ((Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8)) *
          (2 / log N ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left herr (mul_nonneg hC.le hXV)
      _ = _ := by ring
  have hexp : (Nat.primeCounting N : ℝ) * (sieveProduct N ((1 : ℝ) / 8) *
      (fsieve (log D / log z) - C * log D ^ (-(1 / 3 : ℝ)))) =
      (Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8) * fsieve (log D / log z)
        - C * ((Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8)) *
          log D ^ (-(1 / 3 : ℝ)) := by ring
  rw [hexp] at hmain
  linarith

end

#print axioms leaf_linear_sieve_lower_of_leaves
#print axioms leaf_sieve_instance
#print axioms primeFactors_sievePrimorial
#print axioms logD_rpow_le

end LeanLab.AlmostPrimeSums.Decomp243aFeed1122LowerHelper
