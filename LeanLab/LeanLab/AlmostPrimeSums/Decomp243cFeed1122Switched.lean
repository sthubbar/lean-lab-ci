import LeanLab.AlmostPrimeSums.Decomp243b
import LeanLab.AlmostPrimeSums.Double243

/-!
AI wrote this Lean code, burst S82 burst-20261122 feed1122. Binary Goldbach is open.
Split of `Decomp243c.switched_sieve_application` into leaves following
BJS https://arxiv.org/abs/2207.09452 p. 59 equation 191 and pp. 59 to 60.
The sieve set is the switched set `B = {N - m : m ∈ T}` sifted to `y = N^{1/3}`,
with mass `X = #T` and density `g(d) = 1/φ(d)`. The parent is proved here from the
leaves as `switched_sieve_application_of_leaves`, stated with `switchedMain`
unfolded, so `Decomp243c` can import this file without a cycle.
-/

namespace LeanLab.AlmostPrimeSums.Decomp243cFeed1122Switched

open Finset Real Filter Topology LeanLab.ChenExplicit
open LeanLab.AlmostPrimeSums.Decomp1527a LeanLab.AlmostPrimeSums.Decomp1527c
open LeanLab.AlmostPrimeSums.Decomp243a LeanLab.AlmostPrimeSums.Decomp243b

noncomputable section

private theorem sw_loglog_le (B : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, B * log (log (N : ℝ)) ≤ log (N : ℝ) / 24 := by
  have hlittle : (fun x : ℝ => log (log x)) =o[atTop] (fun x : ℝ => log x) :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hev : ∀ᶠ x : ℝ in atTop, |log (log x)| ≤ (1 / (24 * B)) * |log x| :=
    hlittle.bound (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_ge_atTop 3]
    with N hN hN3
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < log (N : ℝ) := log_pos hN1
  rw [abs_of_pos hL] at hN
  have h1 : log (log (N : ℝ)) ≤ |log (log (N : ℝ))| := le_abs_self _
  have h1' : B * log (log (N : ℝ)) ≤ B * |log (log (N : ℝ))| :=
    mul_le_mul_of_nonneg_left h1 hB.le
  have h2 : B * |log (log (N : ℝ))| ≤ log (N : ℝ) / 24 := by
    calc B * |log (log (N : ℝ))| ≤ B * ((1 / (24 * B)) * log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hN hB.le
      _ = log (N : ℝ) / 24 := by field_simp
  linarith [h1', h2]


/-! ### Mertens input for the linear density condition on the switched primorial

`Decomp1527b.jr_upper` needs the Iwaniec-Kowalski density condition on `g(p) = 1/φ(p)` for the
primes of the sifting primorial at `y = N^{1/3}`. The block Mertens product is
`Decomp1528b.mertens3_block`; the local factor is split as
`(1 - 1/(p-1))⁻¹ = (1 - 1/p)⁻¹ (1 + 1/(p(p-2)))` and the second factor is summed as a
convergent tail. -/


private lemma s146_fac_ge_one {p : ℝ} (hp : 2 ≤ p) : 1 ≤ (1 - 1 / p)⁻¹ := by
  have h1 : 0 < 1 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := by gcongr
    linarith
  have h2 : 1 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  exact one_le_inv₀ h1 |>.mpr h2

/-- Helper, AI wrote it in S146: `(1 - 1/q)⁻¹ ≤ exp(2/log w)` for `2 ≤ w ≤ q`. -/
private lemma s146_fac_le_exp {q w : ℝ} (hw : 2 ≤ w) (hq : w ≤ q) : (1 - 1 / q)⁻¹ ≤ exp (2 / log w) := by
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
private lemma s146_exp_le_one_add {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) : exp t ≤ 1 + exp c * t := by
  have h1 := add_one_le_exp (-t)
  have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have h3 : exp t ≤ exp c := exp_le_exp.mpr htc
  have h4 : 0 < exp t := exp_pos t
  nlinarith

/-- Input: Mertens' third product in block form, Iwaniec Kowalski equation 6.34 with
`g(p) = 1/p`, Mertens 1874, restricted to any finite set of primes in `[w, w')`; the local
factors are at least `1`, so it follows from the full block, compare the PROVED
`LeanLab.AlmostPrimes.Decomp1528b.mertens3_block` up to endpoint conventions and the bound
`exp(c/log w) ≤ 1 + K/log w`. Class MEDIUM. -/
private theorem s3_mertens_block_subset :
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
    · rw [h]; exact s146_fac_ge_one hq2
    · exact s146_fac_ge_one (by exact_mod_cast (mem_filter.mp h).2.two_le)
  have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => le_trans zero_le_one (hge p (hsub hp))) (fun p hp _ => hge p hp)
  have hTnn : 0 ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => le_trans zero_le_one (hge p (mem_insert_of_mem hp))
  have h2 : ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ ≤
      (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ := by
    by_cases hqT : q ∈ T
    · rw [insert_eq_of_mem hqT]
      exact le_mul_of_one_le_left hTnn (s146_fac_ge_one hq2)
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
  have hq3 := s146_fac_le_exp hw hwq
  have ht0 : 0 ≤ 7 / log w := by positivity
  have htc : 7 / log w ≤ 7 / log 2 := by
    gcongr
  have h4 := s146_exp_le_one_add ht0 htc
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

/-- Input: the tail of the convergent product `∏_{p ≥ w, p > 2} (1 + 1/(p(p-2)))` is
`1 + O(1/w)`, hence `1 + O(1/log w)`, Halberstam Richert p. 142 remark on `Ω₂(1)`, for any
finite set of odd primes at least `w`. Class EASY. -/
private theorem s3_extra_factor_tail :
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
private theorem s3_local_factor_split {p : ℝ} (hp : 3 ≤ p) :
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
private theorem s3_two_lt_of_mem_primeFactors {N P p : ℕ}
    (hP : P = ∏ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ 2 < q ∧
      (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ q ∣ N), q)
    (hp : p ∈ P.primeFactors) : 2 < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [hP] at hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
  obtain ⟨-, hq1, hq2, -⟩ := mem_filter.mp hq
  rw [(Nat.prime_dvd_prime_iff_eq hpp hq1).mp hpq]
  exact hq2

/-- `leaf_linearDensity_totient` with the same statement, from the two leaves. -/
private theorem s3_linearDensity :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N P : ℕ),
      P = ∏ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ 2 < q ∧
        (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ q ∣ N), q →
      ∀ (w w' : ℝ), 2 ≤ w → w < w' →
      ∏ p ∈ P.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
        (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := s3_mertens_block_subset
  obtain ⟨K2, hK2, hE⟩ := s3_extra_factor_tail
  refine ⟨K1 + K2 + K1 * K2 / log 2, by positivity, fun N P hP w w' hw hww' => ?_⟩
  set S := P.primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w')
  have hmem : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w' := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp1, s3_two_lt_of_mem_primeFactors hP hp1, hp2, hp3⟩
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by
      have := (hmem p hp).2.1; exact_mod_cast this
    exact s3_local_factor_split h3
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

/-- The switched sifting primorial `P(y) = ∏_{2 < p < N^{1/3}, p ∤ N} p`, the product of
the primes indexing `sieveProduct N (1/3)`. BJS p. 37 equation 109 at `y`. -/
def switchedPrimorial (N : ℕ) : ℕ :=
  ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
    (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p

/-- The switched remainder `Σ_{d ∣ P(y), d < D} |#B_d - #T/φ(d)|` with
`D = sieveLevel N B`. BJS p. 3 equations 3 and 10, specialised on pp. 59 to 60. -/
def switchedRemainder (N : ℕ) (B : ℝ) : ℝ :=
  ∑ d ∈ (switchedPrimorial N).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N B),
    |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
      - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
          (d.totient : ℝ)|

/-- The prime factors of the switched primorial are exactly its index set. -/
private theorem sw_primeFactors (N : ℕ) (P : ℕ) (hP : P = switchedPrimorial N) :
    P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
  subst hP
  unfold switchedPrimorial
  exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)

/-- On `B`, coprimality with the sifting primorial `P(y) = ∏_{2 < p < N^{1/3}, p ∤ N} p` is
exactly the sifting condition `SiftedBy N N^{1/3}`: if `r ∣ N` and `r ∣ N − m` then `r ∣ m`,
against `(m, N) = 1`, and `r = 2` is excluded because `N` is even. BJS (109). -/
private theorem sw_coprime_iff_sifted (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = switchedPrimorial N) (b : ℕ) :
    Nat.Coprime P b ↔ SiftedBy N ((N : ℝ) ^ ((1 : ℝ) / 3)) b := by
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hyN : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ N := by
    calc (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hN1r (by norm_num)
      _ = N := rpow_one _
  constructor
  · rintro h3 r hr hry hrN hrb
    have hrT : r ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hr, ?_, hry, hrN⟩
      · have : (r : ℝ) < N := lt_of_lt_of_le hry hyN
        exact_mod_cast this
      · rcases Nat.lt_or_ge 2 r with h | h
        · exact h
        · have hr2 : r = 2 := Nat.le_antisymm h hr.two_le
          subst hr2
          exact absurd (even_iff_two_dvd.mp hN) hrN
    rw [hP] at h3
    unfold switchedPrimorial at h3
    have h4 := Nat.coprime_prod_left_iff.mp h3 r hrT
    exact (Nat.Prime.coprime_iff_not_dvd hr).mp h4 hrb
  · intro h3
    rw [hP]
    unfold switchedPrimorial
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨-, hr1, -, hr3, hr4⟩ := mem_filter.mp hr
    exact (Nat.Prime.coprime_iff_not_dvd hr1).mpr (h3 r hr1 hr3 hr4)

/-- The sieve problem for `B = {N − m : m ∈ T}` with support `B`, mass `X = |T|`, density
`g(d) = 1/φ(d)` on the divisors of the switched primorial and remainders
`r_d = #B_d − |T|/φ(d)`. BJS p. 59 equations 186 to 191 at `z = N^{1/8}`, `y = N^{1/3}`. -/
private theorem sw_instance (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = switchedPrimorial N) :
    ∃ s : BoundingSieve, s.prodPrimes = P ∧
      s.totalMass = (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      s.siftedSum = (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ∧
      ∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
          - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) / (d.totient : ℝ) := by
  classical
  have hpf := sw_primeFactors N P hP
  have hsq : Squarefree P := by
    rw [hP]
    unfold switchedPrimorial
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q' hq' hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq').2.1).mpr hpq)
    · intro p hp; exact (mem_filter.mp hp).2.1.squarefree
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by rw [hnu]; simp, fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]; push_cast; rw [one_div_mul_one_div]
  have hmemP : ∀ p, p.Prime → p ∣ P → 2 < p := by
    intro p hp hd
    have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
    rw [hpf] at hmem
    exact (mem_filter.mp hmem).2.2.1
  refine ⟨BoundingSieve.mk (BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) P hsq
      (fun _ => 1) (fun _ => zero_le_one)
      (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
      nu hnu_mult ?_ ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp _
    rw [hnu]; have := Nat.totient_pos.mpr hp.pos; positivity
  · intro p hp hd
    have h2 := hmemP p hp hd
    rw [hnu, Nat.totient_prime hp]
    have h3 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    rw [div_lt_one (by linarith)]; linarith
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    show nu p = _
    rw [hnu, Nat.totient_prime hp', Nat.cast_sub hp'.one_le, Nat.cast_one]
  · show (∑ d ∈ BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        if Nat.Coprime P d then (1 : ℝ) else 0) = _
    rw [sum_boole]
    have hS : (BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
          (fun d => Nat.Coprime P d) =
        (BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
          (SiftedBy N ((N : ℝ) ^ ((1 : ℝ) / 3))) := by
      apply filter_congr
      intro b _
      exact sw_coprime_iff_sifted N hN hN1 P hP b
    rw [hS]
    unfold SB
    rfl
  · intro d _
    show (∑ n ∈ BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        if d ∣ n then (1 : ℝ) else 0) - nu d *
        (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) = _
    rw [sum_boole, hnu]; ring

/-- For `0 < b` and `b / 3 ≤ a`, the relative sieve error `a^{-1/3}` is at most
`3 b^{-1/3}`, so the linear sieve error term is dominated by `C (log N)^{-1/3}`. -/
private lemma sw_error_factor {a b : ℝ} (hb : 0 < b) (ha : b / 3 ≤ a) :
    a ^ (-(1 / 3 : ℝ)) ≤ 3 * b ^ (-(1 / 3 : ℝ)) := by
  have hc : (-(1 / 3 : ℝ)) ≤ 0 := by norm_num
  have ha0 : 0 < a := by linarith
  have h1 : a ^ (-(1 / 3 : ℝ)) ≤ (b / 3) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) ha hc
  have hbc : 0 < b ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hb _
  have h2 : (b / 3) ^ (-(1 / 3 : ℝ)) = b ^ (-(1 / 3 : ℝ)) / (3 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.div_rpow hb.le (by norm_num) (-(1 / 3 : ℝ))
  have h4 : 0 < (3 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (1 : ℝ) ≤ 3 * (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (3 : ℝ))
      (by norm_num : (-(1 : ℝ)) ≤ -(1 / 3 : ℝ))
    rw [Real.rpow_neg_one] at h
    nlinarith [h]
  calc a ^ (-(1 / 3 : ℝ)) ≤ (b / 3) ^ (-(1 / 3 : ℝ)) := h1
    _ = b ^ (-(1 / 3 : ℝ)) / (3 : ℝ) ^ (-(1 / 3 : ℝ)) := h2
    _ ≤ 3 * b ^ (-(1 / 3 : ℝ)) := by
        rw [div_le_iff₀ h4]
        have h5 : b ^ (-(1 / 3 : ℝ)) * 1 ≤
            b ^ (-(1 / 3 : ℝ)) * (3 * (3 : ℝ) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 hbc.le
        linarith [h5]

/-- LEAF: BJS p. 59 equation 191, the upper linear sieve applied to `B` at `y = N^{1/3}`,
level `D = sieveLevel N B`, mass `#T`, `g(d) = 1/φ(d)`, with a varying relative error
`O((log N)^{-1/3})`. Iwaniec 1980 Rosser sieve, or Halberstam and Richert Theorem 8.4
with an improved error; Theorem 11.1 alone has the weaker error
`(log log D)^{3/4} (log D)^{-1/4}`. Class HARD. -/
theorem leaf_switched_linear_sieve_upper (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
        ≤ (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
            sieveProduct N (1 / 3) *
            Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + C * ((#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
              sieveProduct N (1 / 3)) / log N ^ ((1 : ℝ) / 3)
          + switchedRemainder N B := by
  obtain ⟨K, hK, hden⟩ := s3_linearDensity
  obtain ⟨C, hC, hjr⟩ := Decomp1527b.jr_upper K hK
  obtain ⟨Nlog, hlog⟩ := eventually_atTop.mp (sw_loglog_le B hB)
  refine ⟨3 * C, by positivity, max (max Nlog 4096) 3, fun N hEven hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNlog, hN4096⟩, hN3⟩ := hN
  have hNr : (4096 : ℝ) ≤ N := by exact_mod_cast hN4096
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set L := log (N : ℝ) with hLdef
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hz
  set D : ℝ := sieveLevel N B with hDdef
  set P : ℕ := switchedPrimorial N with hPdef
  set X : ℝ := (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) with hXdef
  set V : ℝ := sieveProduct N ((1 : ℝ) / 3) with hVdef
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hzpos : 0 < z := Real.rpow_pos_of_pos hN0 _
  have hLBpos : 0 < log (N : ℝ) ^ B := Real.rpow_pos_of_pos hLpos B
  have hLB1 : 1 ≤ log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
  -- `(log N)^B ≤ N^{1/24}` from the logarithmic bound
  have hlogB : log (N : ℝ) ^ B ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by
    have h1 : log (N : ℝ) ^ B = exp (B * log (log (N : ℝ))) := by
      rw [Real.rpow_def_of_pos hLpos]
      congr 1
      ring
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 24) = exp (log (N : ℝ) / 24) := by
      rw [Real.rpow_def_of_pos hN0]
      congr 1
      ring
    rw [h1, h3]
    exact exp_le_exp.mpr (hlog N hNlog)
  have hDpos : 0 < D := by
    rw [hDdef]
    unfold sieveLevel
    exact div_pos (Real.sqrt_pos.mpr hN0) hLBpos
  -- `z ≤ D`
  have hzD : z ≤ D := by
    rw [hz, hDdef]
    unfold sieveLevel
    rw [le_div_iff₀ hLBpos]
    calc (N : ℝ) ^ ((1 : ℝ) / 3) * log (N : ℝ) ^ B
        ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 24) :=
          mul_le_mul_of_nonneg_left hlogB (by positivity)
      _ = (N : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_add hN0]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = √(N : ℝ) := (Real.sqrt_eq_rpow N).symm
  -- `D ≤ z^5`
  have hDz : D ≤ z ^ 5 := by
    have h1 : D ≤ √(N : ℝ) := by
      rw [hDdef]
      unfold sieveLevel
      rw [div_le_iff₀ hLBpos]
      calc √(N : ℝ) = √(N : ℝ) * 1 := by ring
        _ ≤ √(N : ℝ) * log (N : ℝ) ^ B :=
            mul_le_mul_of_nonneg_left hLB1 (Real.sqrt_nonneg N)
    have h2 : √(N : ℝ) ≤ z ^ 5 := by
      have h5 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (5 : ℕ) = (N : ℝ) ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)) 5, ← Real.rpow_mul hN0.le]
        norm_num
      rw [hz, h5, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans h2
  -- the sieve instance
  obtain ⟨s, hsP, hsX, hsnu, hsS, hsrem⟩ := sw_instance N hEven (by omega : 1 ≤ N) P hPdef
  have hsp : s.prodPrimes.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
    rw [hsP]
    exact sw_primeFactors N P hPdef
  have hPsmall : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hsp, ← hz] at hp
    exact (mem_filter.mp hp).2.2.2.1
  have hLD : Decomp1527b.LinearDensity s K := by
    intro w w' hw hww'
    have h := hden N P hPdef w w' hw hww'
    have hprod : ∏ p ∈ s.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - s.nu p)⁻¹ =
        ∏ p ∈ P.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      rw [hsP]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsP]; exact (mem_filter.mp hp).1
      rw [hsnu p hp']
    rw [hprod]
    exact h
  have hXt : 0 ≤ s.totalMass := by rw [hsX]; positivity
  have hmain := hjr s z D hz2 hzD hDz hPsmall hLD hXt
  have hVs : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = V := by
    rw [hsp, hVdef]
    unfold sieveProduct
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsp]; exact hp
    rw [hsnu p hp']
  -- the remainder is `switchedRemainder`
  have hremc : (∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d|)
      = switchedRemainder N B := by
    unfold switchedRemainder
    rw [← hDdef, hsP, hPdef]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    rw [hsrem d (by rw [hsP, hPdef]; exact hd1)]
  -- the relative sieve error term
  have hLd : log (N : ℝ) / 3 ≤ log D := by
    rw [hDdef]
    unfold sieveLevel
    rw [log_div (Real.sqrt_pos.mpr hN0).ne' hLBpos.ne', Real.log_sqrt hN0.le, log_rpow hLpos]
    linarith [hlog N hNlog]
  have herrL : log D ^ (-(1 / 3 : ℝ)) ≤ 3 * log (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    sw_error_factor hLpos hLd
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hV0 : 0 ≤ V := by rw [hVdef]; exact (sieveProduct_pos _ _).le
  rw [hsS, hsX, hVs, hremc] at hmain
  have hF : Fsieve (log D / log z) = Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3))) := by
    rw [hDdef, hz]
  have hErr : X * V * (C * log D ^ (-(1 / 3 : ℝ))) ≤
      3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : C * log D ^ (-(1 / 3 : ℝ)) ≤ 3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      calc C * log D ^ (-(1 / 3 : ℝ)) ≤ C * (3 * log (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left herrL hC.le
        _ = 3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
    have h2 : X * V * (C * log D ^ (-(1 / 3 : ℝ))) ≤
        X * V * (3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : X * V * (3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ))) =
        3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.rpow_neg hLpos.le (1 / 3)]
      ring
    rw [← h3]
    exact h2
  calc (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ X * (V * (Fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) + switchedRemainder N B :=
        hmain
    _ = X * V * Fsieve (log D / log z) + X * V * (C * log D ^ (-(1 / 3 : ℝ)))
          + switchedRemainder N B := by ring
    _ ≤ X * V * Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + 3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) + switchedRemainder N B := by
        rw [hF]
        linarith [hErr]
    _ = (X * V) * Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + 3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) + switchedRemainder N B := by ring
    _ = _ := by rw [hVdef, hXdef]


/-- LEAF: BJS pp. 59 to 60 remainder calculation: for some level exponent `B`, the
switched remainder is at most `C N / (log N)^3`. Follows from the proved conditional
`remainder_bset_full_mass_of_levelBVTriples` with `A = 3`, since divisors of `P(y)`
below `D` are coprime to `N` and lie in `[1, ⌊D⌋]`, together with
`N^{7/8} (1 + log D)^2 ≤ N / (log N)^3` for large `N`. Class MEDIUM. -/
theorem leaf_switched_remainder (h : LevelBVTriples) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      switchedRemainder N B ≤ C * N / log N ^ 3 := by
  obtain ⟨K, hK, hA⟩ := remainder_bset_full_mass_of_levelBVTriples h
  obtain ⟨B0, C0, hBC⟩ := hA 3 (by norm_num)
  have hlo := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (show (0 : ℝ) < 1 / 8 by norm_num)).bound one_pos
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hlo
  set c1 : ℝ := 1 / 2 + |B0| with hc1
  have hc1pos : 0 < c1 := by positivity
  refine ⟨max B0 1, |C0| + K * (1 + c1) ^ 2, by positivity, by positivity,
    max 3 ⌈x0⌉₊, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_of_max_le_left hN
  have hNx : x0 ≤ (N : ℝ) := Nat.ceil_le.mp (le_of_max_le_right hN)
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hmain := hBC N (by omega)
  simp only at hmain
  have hlo' := hx0 N hNx
  set L := log (N : ℝ) with hL
  have hLpos : 0 < L := by linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  have hzpos : 0 < z := rpow_pos_of_pos hNpos _
  have h5 : L ^ (5 : ℕ) ≤ z := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hLpos.le _),
      abs_of_nonneg hzpos.le, one_mul] at hlo'
    have : L ^ (5 : ℝ) = L ^ (5 : ℕ) := by exact_mod_cast Real.rpow_natCast L 5
    rw [← this]; exact hlo'
  have h3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
  rw [h3] at hmain
  set D0 := ⌊√(N : ℝ) / L ^ B0⌋₊ with hD0
  have hcop : Nat.Coprime (switchedPrimorial N) N := by
    unfold switchedPrimorial
    apply Nat.Coprime.prod_left
    intro p hp
    have hp' := (mem_filter.mp hp).2
    exact (Nat.Prime.coprime_iff_not_dvd hp'.1).mpr hp'.2.2.2
  have hLB : L ^ B0 ≤ L ^ (max B0 1) := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hsub : (switchedPrimorial N).divisors.filter
      (fun d : ℕ => (d : ℝ) < sieveLevel N (max B0 1)) ⊆
      (Icc 1 D0).filter (fun d => Nat.Coprime d N) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd1, Nat.le_floor ?_⟩,
      Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1) hcop⟩
    have : sieveLevel N (max B0 1) ≤ √(N : ℝ) / L ^ B0 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _) hLB
    linarith
  have hR : switchedRemainder N (max B0 1) ≤
      C0 * N / L ^ 3 + K * ((N : ℝ) / z) * (1 + log (D0 : ℝ)) ^ 2 := by
    unfold switchedRemainder
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans hmain
  have hlogD : 0 ≤ log (D0 : ℝ) ∧ log (D0 : ℝ) ≤ c1 * L := by
    rcases Nat.eq_zero_or_pos D0 with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, log_zero, le_refl, true_and]; positivity
    · have hD1 : (1 : ℝ) ≤ D0 := by exact_mod_cast h0
      refine ⟨log_nonneg hD1, ?_⟩
      have hfl : (D0 : ℝ) ≤ √(N : ℝ) / L ^ B0 := Nat.floor_le (by positivity)
      have hl0 : 0 ≤ log L := log_nonneg hL1
      have hlL : log L ≤ L := (log_le_sub_one_of_pos hLpos).trans (by linarith)
      have hB : -B0 * log L ≤ |B0| * L := by
        calc -B0 * log L ≤ |B0| * log L := by gcongr; exact neg_le_abs B0
          _ ≤ |B0| * L := by gcongr
      calc log (D0 : ℝ) ≤ log (√(N : ℝ) / L ^ B0) := log_le_log (by linarith) hfl
        _ = log (√(N : ℝ)) - B0 * log L := by
            rw [log_div (by positivity) (by positivity), log_rpow hLpos]
        _ = L / 2 - B0 * log L := by rw [Real.log_sqrt hNpos.le]
        _ ≤ c1 * L := by rw [hc1]; nlinarith
  have hsq : (1 + log (D0 : ℝ)) ^ 2 ≤ (1 + c1) ^ 2 * L ^ 2 := by
    have h1 : 0 ≤ 1 + log (D0 : ℝ) := by linarith [hlogD.1]
    have h2 : 1 + log (D0 : ℝ) ≤ (1 + c1) * L := by nlinarith [hlogD.2]
    calc (1 + log (D0 : ℝ)) ^ 2 ≤ ((1 + c1) * L) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = _ := by ring
  have hL3 : 0 < L ^ 3 := by positivity
  have hNz : (N : ℝ) / z * L ^ 2 ≤ N / L ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos hL3]
    have : (N : ℝ) * L ^ 2 * L ^ 3 = N * L ^ 5 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h5 hNpos.le
  have hNz0 : 0 ≤ (N : ℝ) / z := by positivity
  have hE : K * ((N : ℝ) / z) * (1 + log (D0 : ℝ)) ^ 2 ≤ K * (1 + c1) ^ 2 * (N / L ^ 3) := by
    calc K * ((N : ℝ) / z) * (1 + log (D0 : ℝ)) ^ 2
        ≤ K * ((N : ℝ) / z) * ((1 + c1) ^ 2 * L ^ 2) := by gcongr
      _ = K * (1 + c1) ^ 2 * ((N : ℝ) / z * L ^ 2) := by ring
      _ ≤ K * (1 + c1) ^ 2 * (N / L ^ 3) := by gcongr
  have hC0 : C0 * N / L ^ 3 ≤ |C0| * N / L ^ 3 := by
    gcongr; exact le_abs_self C0
  calc switchedRemainder N (max B0 1) ≤ |C0| * N / L ^ 3 + K * (1 + c1) ^ 2 * (N / L ^ 3) := by
        linarith
    _ = (|C0| + K * (1 + c1) ^ 2) * N / L ^ 3 := by ring

/-- A uniform positive lower bound for `U_N`. -/
theorem U_ge'' (N : ℕ) : 2 * exp (-eulerMascheroniConstant) * twinC ≤ U N := by
  unfold U
  have h1 := one_le_oddFactor N
  have h2 : 0 ≤ 2 * exp (-eulerMascheroniConstant) * twinC := by
    have := twinC_pos; positivity
  calc 2 * exp (-eulerMascheroniConstant) * twinC
      = 2 * exp (-eulerMascheroniConstant) * twinC * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2

/-- The parent `switched_sieve_application` with `switchedMain` unfolded, assembled from
the two leaves and the proved `Double243.triple_mass_upper`.
CONDITIONAL ON LevelBVTriples and the open leaves above. -/
theorem switched_sieve_application_of_leaves (h : LevelBVTriples) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ,
      Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
            (sieveProduct N (1 / 3) *
              Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3))) / 2)
          + C * sieveError N := by
  obtain ⟨B, C2, hB, hC2, N2, h2⟩ := leaf_switched_remainder h
  obtain ⟨C1, hC1, N1, h1⟩ := leaf_switched_linear_sieve_upper B hB
  obtain ⟨Nt, ht⟩ := LeanLab.AlmostPrimeSums.Double243.triple_mass_upper 1 one_pos
  set cb := ∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β)) with hcb
  set K : ℝ := 1 / (2 * exp eulerMascheroniConstant * (1 / 3)) + 1 with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have hratio := (idealMass_ratio (1 / 3) (by norm_num) (by norm_num)).eventually
    (gt_mem_nhds (show 1 / (2 * exp eulerMascheroniConstant * (1 / 3)) < K by rw [hK]; linarith))
  obtain ⟨N5, h5⟩ := eventually_atTop.mp hratio
  set c0 : ℝ := 2 * exp eulerMascheroniConstant * (2 * exp (-eulerMascheroniConstant) * twinC)
    with hc0
  have hc0pos : 0 < c0 := by have := twinC_pos; rw [hc0]; positivity
  have hcbp : 0 < |cb| + 1 := by positivity
  refine ⟨B, C1 * (|cb| + 1) * K + C2 / c0, hB, by positivity,
    max (max (max N1 N2) (max Nt N5)) 3, fun N hEven hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN2⟩, hNt, hN5⟩, hN7⟩ := hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN7
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set L := log (N : ℝ) with hL
  set P := sieveProduct N (1 / 3)
  set T : ℝ := (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
  set F := Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
  have hP : 0 < P := sieveProduct_pos _ _
  have hM : 0 < Mchen N := Mchen_pos N (by omega)
  have hA := h1 N hEven hN1
  have hR := h2 N hN2
  have hT : T ≤ (|cb| + 1) * (N / L) := by
    have := ht N hNt
    have hle : cb + 1 ≤ |cb| + 1 := by linarith [le_abs_self cb]
    calc T ≤ (cb + 1) * (N / L) := this
      _ ≤ (|cb| + 1) * (N / L) := mul_le_mul_of_nonneg_right hle (by positivity)
  have hI := h5 N hN5
  have hI' : idealMass N (1 / 3) ≤ K * Mchen N := by
    have := (div_lt_iff₀ hM).mp hI; linarith
  have hidl : idealMass N (1 / 3) = N / L * P := rfl
  have hL14 : 0 < L ^ ((1 : ℝ) / 4) := rpow_pos_of_pos hLpos _
  have hL13 : 0 < L ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hLpos _
  have h1413 : L ^ ((1 : ℝ) / 4) ≤ L ^ ((1 : ℝ) / 3) :=
    rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h14L : L ^ ((1 : ℝ) / 4) ≤ L := by
    calc L ^ ((1 : ℝ) / 4) ≤ L ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := rpow_one L
  have hSE : sieveError N = Mchen N / L ^ ((1 : ℝ) / 4) := rfl
  have hSEpos : 0 ≤ sieveError N := by rw [hSE]; positivity
  have hE1 : C1 * (T * P) / L ^ ((1 : ℝ) / 3) ≤ C1 * (|cb| + 1) * K * sieveError N := by
    have hTP : T * P ≤ (|cb| + 1) * K * Mchen N := by
      calc T * P ≤ (|cb| + 1) * (N / L) * P := mul_le_mul_of_nonneg_right hT hP.le
        _ = (|cb| + 1) * idealMass N (1 / 3) := by rw [hidl]; ring
        _ ≤ (|cb| + 1) * (K * Mchen N) := mul_le_mul_of_nonneg_left hI' hcbp.le
        _ = (|cb| + 1) * K * Mchen N := by ring
    calc C1 * (T * P) / L ^ ((1 : ℝ) / 3) ≤ C1 * ((|cb| + 1) * K * Mchen N) / L ^ ((1 : ℝ) / 4) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hTP hC1.le) hL14 h1413
      _ = C1 * (|cb| + 1) * K * sieveError N := by rw [hSE]; ring
  have hE2 : switchedRemainder N B ≤ C2 / c0 * sieveError N := by
    have hU := U_ge'' N
    have hMc : c0 * N / L ^ 2 ≤ Mchen N := by
      simp only [Mchen, hc0]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ (N : ℝ) := hNpos.le
      calc 2 * exp eulerMascheroniConstant * (2 * exp (-eulerMascheroniConstant) * twinC) * N
          = 2 * exp eulerMascheroniConstant * ((2 * exp (-eulerMascheroniConstant) * twinC) * N)
            := by ring
        _ ≤ 2 * exp eulerMascheroniConstant * (U N * N) := by gcongr
        _ = _ := by ring
    calc switchedRemainder N B ≤ C2 * N / L ^ 3 := hR
      _ ≤ C2 * N / (L ^ 2 * L ^ ((1 : ℝ) / 4)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left h14L (by positivity)
      _ = C2 / c0 * ((c0 * N / L ^ 2) / L ^ ((1 : ℝ) / 4)) := by
          field_simp
      _ ≤ C2 / c0 * (Mchen N / L ^ ((1 : ℝ) / 4)) := by
          gcongr
      _ = C2 / c0 * sieveError N := by rw [hSE]
  have hmain : T * P * F = 2 * (T * (P * F / 2)) := by ring
  have hpos2 : 0 ≤ C2 / c0 * sieveError N := by positivity
  have hpos1 : 0 ≤ C1 * (|cb| + 1) * K * sieveError N := by positivity
  have hfin : (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ 2 * (T * (P * F / 2) + (C1 * (|cb| + 1) * K + C2 / c0) * sieveError N) := by
    nlinarith only [hA, hmain, hE1, hE2, hpos1, hpos2]
  linarith

end

#print axioms switched_sieve_application_of_leaves
#print axioms U_ge''

end LeanLab.AlmostPrimeSums.Decomp243cFeed1122Switched
