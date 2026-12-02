import LeanLab.AlmostPrimeSums.Base243
import LeanLab.AlmostPrimeSums.Lower243
import LeanLab.AlmostPrimeSums.S146PiBounds

/-!
AI wrote this Lean code, burst S82 burst-20261122 feed1122. Binary Goldbach is open.
Split of `Decomp243b.summed_sieve_application` into leaves following
BJS https://arxiv.org/abs/2207.09452 pp. 52 to 54 equations 164 to 172.
For each middle prime `q` the sieve set is `A_q = {N - p : q ∣ N - p}`, of mass
`π(N)/(q - 1)` with density `g(d) = 1/φ(d)`, sifted to level `D/q`.
The parent is proved here from the leaves as `summed_sieve_application_of_leaves`,
over the definitions of `Base243` and `Decomp243a`, so `Decomp243b` can import this file.
-/

namespace LeanLab.AlmostPrimeSums.Decomp243bFeed1122Summed

open Finset Real Filter Topology LeanLab.ChenExplicit
open LeanLab.AlmostPrimeSums.Decomp1527a LeanLab.AlmostPrimeSums.Decomp1527c
open LeanLab.AlmostPrimeSums.Decomp243a LeanLab.AlmostPrimeSums.Decomp243b

noncomputable section

/-- The sifting primorial `P(z) = ∏_{2 < p < N^{1/8}, p ∤ N} p`, the product of the primes
indexing `sieveProduct N (1/8)`. BJS p. 37 equation 109 and p. 38 equation 119. -/
def summedPrimorial (N : ℕ) : ℕ :=
  ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
    (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p

/-- The summed remainder `Σ_q Σ_{d ∣ P(z), d < D/q} |#A_{qd} - π(N)/φ(qd)|` over the
primes `q` of `qSet`, with `D = sieveLevel N B`. BJS p. 3 equations 3 and 10,
specialised on p. 53 equations 168 to 171. -/
def summedRemainder (N : ℕ) (B : ℝ) : ℝ :=
  ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
    ∑ d ∈ (summedPrimorial N).divisors.filter
        (fun d : ℕ => (d : ℝ) < sieveLevel N B / q),
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
        - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|

/-- `2 ≤ N^{1/8}` for `N ≥ 256`. -/
private theorem summed_z_two {N : ℕ} (hN : 256 ≤ N) : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
  rw [show (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num]
  exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN) (by norm_num)

/-- The size estimate `B log log N ≤ log N / 24` holds eventually; from
`log =o id` at infinity composed with `log`. -/
private theorem summed_loglog_le (B : ℝ) (hB : 0 < B) :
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

/-- For a middle prime `q < N^{1/3}` the sieve level satisfies
`log (D/q) ≥ log N / 8`, with `D = √N / (log N)^B`. -/
private theorem summed_logDq_lower {N : ℕ} {B : ℝ} (hNpos : 0 < (N : ℝ))
    (hLpos : 0 < log (N : ℝ)) {q : ℕ} (hq : q.Prime)
    (hqy : (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3))
    (hBlog : B * log (log (N : ℝ)) ≤ log (N : ℝ) / 24) :
    log (N : ℝ) / 8 ≤ log (√(N : ℝ) / log (N : ℝ) ^ B / q) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hLB : 0 < log (N : ℝ) ^ B := Real.rpow_pos_of_pos hLpos B
  have hqy' : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
  have h1 : log (√(N : ℝ)) = log (N : ℝ) / 2 := by
    rw [Real.log_sqrt hNpos.le]
  have h2 : log (log (N : ℝ) ^ B) = B * log (log (N : ℝ)) := Real.log_rpow hLpos B
  have h3 : log (q : ℝ) ≤ log (N : ℝ) / 3 := by
    calc log (q : ℝ) ≤ log ((N : ℝ) ^ ((1 : ℝ) / 3)) := Real.log_le_log hqpos hqy.le
      _ = log (N : ℝ) / 3 := by rw [Real.log_rpow hNpos]; ring
  have h4 : log (√(N : ℝ) / log (N : ℝ) ^ B / q) =
      log (N : ℝ) / 2 - log (log (N : ℝ) ^ B) - log (q : ℝ) := by
    rw [Real.log_div (div_ne_zero hsq.ne' hLB.ne') hqpos.ne',
      Real.log_div hsq.ne' hLB.ne', h1]
  rw [h4, h2]
  linarith

/-- For a middle prime `q < N^{1/3}` the sieve parameter `s_q = log (D/q) / log z`
lies in `(0, 5]`. -/
private theorem summed_sq_bounds {N : ℕ} {B : ℝ} (hNpos : 0 < (N : ℝ))
    (hL1 : 1 ≤ log (N : ℝ)) (hB : 0 < B) {q : ℕ} (hq : q.Prime)
    (hqy : (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3))
    (hBlog : B * log (log (N : ℝ)) ≤ log (N : ℝ) / 24) :
    0 < log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)) ∧
      log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)) ≤ 5 := by
  have hLpos : 0 < log (N : ℝ) := by linarith
  have hN1r : (1 : ℝ) ≤ N := by
    have := Real.log_le_sub_one_of_pos hNpos
    linarith
  have hlow := summed_logDq_lower hNpos hLpos hq hqy hBlog
  have hlogz : log ((N : ℝ) ^ ((1 : ℝ) / 8)) = log (N : ℝ) / 8 := by
    rw [Real.log_rpow hNpos]; ring
  have hzpos : (0 : ℝ) < log ((N : ℝ) ^ ((1 : ℝ) / 8)) := by rw [hlogz]; linarith
  have hII : log (√(N : ℝ) / log (N : ℝ) ^ B / q) ≤
      5 * log ((N : ℝ) ^ ((1 : ℝ) / 8)) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
    have hLB1 : 1 ≤ log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
    have hone : (1 : ℝ) ≤ log (N : ℝ) ^ B * q := by
      have h := mul_le_mul hLB1 hq1 (by norm_num : (0 : ℝ) ≤ 1)
        (le_of_lt (Real.rpow_pos_of_pos hLpos B))
      simpa using h
    have hDq : √(N : ℝ) / log (N : ℝ) ^ B / q ≤ √(N : ℝ) := by
      rw [div_div, div_le_iff₀ (by positivity : (0 : ℝ) < log (N : ℝ) ^ B * q)]
      calc √(N : ℝ) = √(N : ℝ) * 1 := by ring
        _ ≤ √(N : ℝ) * (log (N : ℝ) ^ B * q) :=
            mul_le_mul_of_nonneg_left hone (Real.sqrt_nonneg N)
    have h2 : √(N : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 5 := by
      have h5 : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ (5 : ℕ) = (N : ℝ) ^ ((5 : ℝ) / 8) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 8)) 5, ← Real.rpow_mul hNpos.le]
        norm_num
      rw [h5, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
    have hpos : 0 < √(N : ℝ) / log (N : ℝ) ^ B / q := by positivity
    have hlog_le := Real.log_le_log hpos (hDq.trans h2)
    rw [Real.log_pow] at hlog_le
    linarith
  exact ⟨div_pos (by linarith) hzpos, (div_le_iff₀ hzpos).mpr hII⟩

/-- The relative sieve error of a middle prime is at most `2 (log N)^{-1/3}`. -/
private theorem summed_logDq_rpow_le {N : ℕ} {B : ℝ} (hNpos : 0 < (N : ℝ))
    (hLpos : 0 < log (N : ℝ)) {q : ℕ} (hq : q.Prime)
    (hqy : (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3))
    (hBlog : B * log (log (N : ℝ)) ≤ log (N : ℝ) / 24) :
    log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ)) ≤
      2 * log (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hlow := summed_logDq_lower hNpos hLpos hq hqy hBlog
  have hL8pos : 0 < log (N : ℝ) / 8 := by linarith
  have hstep := Real.rpow_le_rpow_of_nonpos hL8pos hlow (by norm_num : (-(1 / 3 : ℝ)) ≤ 0)
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have heq : (log (N : ℝ) / 8) ^ (-(1 / 3 : ℝ)) = 2 * log (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have h8' : (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), h8]
      norm_num
    rw [Real.div_rpow hLpos.le (by norm_num : (0 : ℝ) ≤ 8), h8']
    ring
  rw [heq] at hstep
  exact hstep

/-- Helper, AI wrote it in S146: a local Mertens factor at a prime is at least one. -/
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
      (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ q ∣ N), q)
    (hp : p ∈ P.primeFactors) : 2 < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [hP] at hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp hd
  obtain ⟨-, hq1, hq2, -⟩ := mem_filter.mp hq
  rw [(Nat.prime_dvd_prime_iff_eq hpp hq1).mp hpq]
  exact hq2

/-- `leaf_linearDensity_totient` with the same statement, from the two leaves. -/
private theorem s3_linearDensity :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N P : ℕ),
      P = ∏ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ 2 < q ∧
        (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ q ∣ N), q →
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

/-- Helper for `prime_sum_sAq_le`, BJS equation 173: the reciprocal prime sum over a block
`y ≤ q < x`, from the PROVED explicit Mertens second product identity `Decomp1528b.mertens2_block`,
at most `1/y + log log x - log log y + 4/log y`. -/
private theorem prime_sum_block_recip {y x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) (T : Finset ℕ)
    (hT : ∀ q ∈ T, q.Prime ∧ y ≤ (q : ℝ) ∧ (q : ℝ) < x) :
    ∑ q ∈ T, (1 : ℝ) / q ≤ 1 / y + (log (log x) - log (log y)) + 4 / log y := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun q => q ≤ ⌊y⌋₊)]
  have h1 : ∑ q ∈ T.filter (fun q => q ≤ ⌊y⌋₊), (1 : ℝ) / q ≤ 1 / y := by
    have hsub : T.filter (fun q => q ≤ ⌊y⌋₊) ⊆ {⌊y⌋₊} := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨_, hyq, _⟩ := hT q hq.1
      have : ⌊y⌋₊ ≤ q := Nat.floor_le_of_le hyq
      rw [Finset.mem_singleton]; omega
    have hc : (T.filter (fun q => q ≤ ⌊y⌋₊)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    calc ∑ q ∈ T.filter (fun q => q ≤ ⌊y⌋₊), (1 : ℝ) / q
        ≤ (T.filter (fun q => q ≤ ⌊y⌋₊)).card • (1 / y) := by
          apply Finset.sum_le_card_nsmul
          intro q hq
          rw [Finset.mem_filter] at hq
          obtain ⟨_, hyq, _⟩ := hT q hq.1
          exact one_div_le_one_div_of_le (by linarith) hyq
      _ ≤ 1 • (1 / y) := by
          apply nsmul_le_nsmul_left (by positivity) hc
      _ = 1 / y := one_smul _ _
  have h2 : ∑ q ∈ T.filter (fun q => ¬ q ≤ ⌊y⌋₊), (1 : ℝ) / q ≤
      (log (log x) - log (log y)) + 4 / log y := by
    have hsub : T.filter (fun q => ¬ q ≤ ⌊y⌋₊) ⊆ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hp, _, hqx⟩ := hT q hq.1
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, Nat.le_floor hqx.le⟩, hp⟩
    have hm := (abs_le.mp (LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy hyx)).2
    calc _ ≤ ∑ q ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := by linarith
  linarith

/-- `Σ_{q ∈ qSet N z y} 1/(q-1)` is bounded uniformly, by the Mertens block estimate. -/
private theorem summed_recip_le (N : ℕ) (hN : 256 ≤ N) :
    ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        1 / ((q : ℝ) - 1) ≤ 2 * (1 + log (8 / 3) + 4 / log 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hzdef
  set y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hydef
  have hz2 : 2 ≤ z := summed_z_two hN
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hzy : z ≤ y := by
    rw [hzdef, hydef]
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
  have hmem : ∀ q ∈ qSet N z y, q.Prime ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < y := by
    intro q hq
    rw [qSet, mem_filter, mem_range] at hq
    obtain ⟨hqlt, hqp, hzq, -⟩ := hq
    exact ⟨hqp, hzq, by rwa [Nat.lt_ceil] at hqlt⟩
  have h1 : ∑ q ∈ qSet N z y, 1 / ((q : ℝ) - 1) ≤ ∑ q ∈ qSet N z y, 2 / (q : ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := le_trans hz2 (hmem q hq).2.1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 := prime_sum_block_recip hz2 hzy (qSet N z y) hmem
  have hlogy : log y = log (N : ℝ) / 3 := by rw [hydef, Real.log_rpow hNpos]; ring
  have hlogz : log z = log (N : ℝ) / 8 := by rw [hzdef, Real.log_rpow hNpos]; ring
  have h3 : log (log y) - log (log z) = log (8 / 3) := by
    rw [hlogy, hlogz, Real.log_div (ne_of_gt hLpos) (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div (ne_of_gt hLpos) (by norm_num : (8 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
    ring
  have hsum2 : ∑ q ∈ qSet N z y, 2 / (q : ℝ) = 2 * ∑ q ∈ qSet N z y, 1 / (q : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hsum2] at h1
  have h4 : 2 * (1 / z + (log (log y) - log (log z)) + 4 / log z) ≤
      2 * (1 + log (8 / 3) + 4 / log 2) := by
    rw [h3]
    have hz1 : 1 / z ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < z)]
      linarith
    have hlg : 4 / log z ≤ 4 / log 2 := by
      apply div_le_div_of_nonneg_left (by norm_num)
      · exact Real.log_pos (by norm_num)
      · exact Real.log_le_log (by norm_num) hz2
    linarith
  calc ∑ q ∈ qSet N z y, 1 / ((q : ℝ) - 1) ≤ 2 * ∑ q ∈ qSet N z y, 1 / (q : ℝ) := h1
    _ ≤ 2 * (1 / z + (log (log y) - log (log z)) + 4 / log z) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 2 * (1 + log (8 / 3) + 4 / log 2) := h4

/-- For even `N ≥ 1`, coprimality with the sifting primorial `P(N^{1/8})` is exactly the
sifting condition `SiftedBy N N^{1/8}`. -/
private theorem s7_coprime_iff_sifted (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p) (p : ℕ) :
    Nat.Coprime P (N - p) ↔ SiftedBy N ((N : ℝ) ^ ((1 : ℝ) / 8)) (N - p) := by
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hzN : (N : ℝ) ^ ((1 : ℝ) / 8) ≤ N := by
    calc (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hN1r (by norm_num)
      _ = N := rpow_one _
  constructor
  · rintro h3 r hr hrz hrN hdvd
    have hrT : r ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hr, ?_, hrz, hrN⟩
      · have : (r : ℝ) < N := lt_of_lt_of_le hrz hzN
        exact_mod_cast this
      · have h2r := hr.two_le
        rcases Nat.lt_or_ge 2 r with h | h
        · exact h
        · exfalso
          have hr2 : r = 2 := by omega
          subst hr2
          exact hrN (even_iff_two_dvd.mp hN)
    rw [hP] at h3
    have h4 := Nat.coprime_prod_left_iff.mp h3 r hrT
    exact (Nat.Prime.coprime_iff_not_dvd hr).mp h4 hdvd
  · intro h3
    rw [hP]
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨-, hr1, -, hr3, hr4⟩ := mem_filter.mp hr
    exact (Nat.Prime.coprime_iff_not_dvd hr1).mpr (h3 r hr1 hr3 hr4)

/-- The sieve problem for `A_q = {N - p : p < N prime, q ∤ N, q ∣ N - p}`, with mass
`X_q = π(N)/φ(q)`, density `g(d) = 1/φ(d)` and remainders
`r_d = #A_{q,d} - π(N)/(φ(q)φ(d))`. BJS p. 44 equations 146 and 147. -/
private theorem s7_aq_instance (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (q : ℕ)
    (hq : q.Prime) (hqN : ¬ q ∣ N) (P : ℕ)
    (hP : P = ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p) :
    ∃ s : BoundingSieve, s.prodPrimes = P ∧
      s.totalMass = (Nat.primeCounting N : ℝ) / (q.totient : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      s.siftedSum = (SAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) q : ℝ) ∧
      ∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q ∣ N - p ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (q.totient : ℝ) / (d.totient : ℝ) := by
  classical
  have hpf : P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
    rw [hP]
    exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)
  have hsq : Squarefree P := by
    rw [hP]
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
  set Q := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q ∣ N - p) with hQ
  have hinj : Set.InjOn (fun p => N - p) (Q : Set ℕ) := by
    intro p hp q' hq' h
    have h1 := mem_range.mp (mem_filter.mp hp).1
    have h2 := mem_range.mp (mem_filter.mp hq').1
    simp only at h
    omega
  have hqpos : (0 : ℝ) < (q.totient : ℝ) := by
    have := Nat.totient_pos.mpr hq.pos
    exact_mod_cast this
  refine ⟨BoundingSieve.mk (Q.image (fun p => N - p)) P hsq
      (fun _ => 1) (fun _ => zero_le_one) ((Nat.primeCounting N : ℝ) / (q.totient : ℝ))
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
  · show (∑ d ∈ Q.image (fun p => N - p), if Nat.Coprime P d then (1 : ℝ) else 0) = _
    rw [sum_image hinj, sum_boole, SAq]
    have hS : Q.filter (fun p => Nat.Coprime P (N - p)) =
        (idxA N ((N : ℝ) ^ ((1 : ℝ) / 8))).filter (fun p => q ∣ N - p) := by
      rw [hQ, idxA, filter_filter, filter_filter]
      apply Finset.filter_congr
      intro p _
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, h2, (s7_coprime_iff_sifted N hN hN1 P hP p).mp h4⟩, h3⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, h2, h4⟩, (s7_coprime_iff_sifted N hN hN1 P hP p).mpr h3⟩
    rw [hS]
  · intro d _
    show (∑ n ∈ Q.image (fun p => N - p), if d ∣ n then (1 : ℝ) else 0) -
        nu d * ((Nat.primeCounting N : ℝ) / (q.totient : ℝ)) = _
    rw [sum_image hinj, sum_boole, hnu, hQ, filter_filter]
    simp only [and_assoc]
    ring

/-- BJS pp. 52 to 53 equations 164 to 170 for one middle prime `q`: the upper linear sieve
(BJS equation 170) applied to `A_q` at `z = N^{1/8}`, level `D/q`, mass `π(N)/φ(q)` and density
`1/φ`, before the Mertens step. From `Decomp1527b.jr_upper` through `s7_aq_instance`. -/
private theorem aq_upper_application (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N → ∀ q : ℕ, q.Prime → ¬ q ∣ N →
      (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ) → (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) →
      (SAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) q : ℝ)
        ≤ (Nat.primeCounting N : ℝ) / (q.totient : ℝ) *
          (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
          (Decomp1527a.Fsieve (log (√(N : ℝ) / log N ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
            + C * log (√(N : ℝ) / log N ^ B / q) ^ (-(1 / 3 : ℝ)))
        + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
              (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)| := by
  obtain ⟨K, hK, hden⟩ := s3_linearDensity
  obtain ⟨C, hC, hjr⟩ := Decomp1527b.jr_upper K hK
  obtain ⟨K2, hK2, hlog⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow B (1 / 48) (by norm_num)
  refine ⟨C, hC, max (max ⌈K2 ^ (48 : ℕ)⌉₊ 4096) 3,
    fun N hEven hN q hq hqN hzq hqy => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNK, hN4096⟩, hN3⟩ := hN
  have hNr : (4096 : ℝ) ≤ N := by exact_mod_cast hN4096
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  set D : ℝ := √(N : ℝ) / log N ^ B with hDdef
  set Dq : ℝ := D / q with hDq
  set P : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPdef
  set V : ℝ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) with hVdef
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) by
      rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hzpos : 0 < z := Real.rpow_pos_of_pos hN0 _
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hLBpos : 0 < log (N : ℝ) ^ B := Real.rpow_pos_of_pos hLpos B
  have hLB1 : 1 ≤ log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
  have hK48 : K2 ^ (48 : ℕ) ≤ (N : ℝ) := by
    have := Nat.ceil_le.mp hNK
    exact le_trans this (by exact_mod_cast le_rfl)
  have hKle : K2 ≤ (N : ℝ) ^ ((1 : ℝ) / 48) := by
    have hroot : ((K2 ^ (48 : ℕ) : ℝ)) ^ ((1 : ℝ) / 48) = K2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK2.le]
      norm_num
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) hK48 (by norm_num)
  have hlogB : log (N : ℝ) ^ B ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by
    have h1 : log (N : ℝ) ^ B ≤ K2 * (N : ℝ) ^ ((1 : ℝ) / 48) := hlog (N : ℝ) (by linarith)
    have h2 : K2 * (N : ℝ) ^ ((1 : ℝ) / 48) ≤
        (N : ℝ) ^ ((1 : ℝ) / 48) * (N : ℝ) ^ ((1 : ℝ) / 48) :=
      mul_le_mul_of_nonneg_right hKle (by positivity)
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 48) * (N : ℝ) ^ ((1 : ℝ) / 48) =
        (N : ℝ) ^ ((1 : ℝ) / 24) := by
      rw [← Real.rpow_add hN0]
      norm_num
    rw [h3] at h2
    linarith
  have hDpos : 0 < D := by
    rw [hDdef]
    exact div_pos (Real.sqrt_pos.mpr hN0) hLBpos
  have hDqpos : 0 < Dq := by
    rw [hDq]
    exact div_pos hDpos hqpos
  -- `z ≤ D/q`
  have hzDq : z ≤ Dq := by
    rw [hz, hDq, hDdef, div_div]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < log N ^ B * q)]
    have hqle : (q : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := le_of_lt hqy
    have hstep : (N : ℝ) ^ ((1 : ℝ) / 8) * (log (N : ℝ) ^ B * q) ≤
        (N : ℝ) ^ ((1 : ℝ) / 8) * ((N : ℝ) ^ ((1 : ℝ) / 24) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hlogB hqle (by positivity) (by positivity)
    have he : (N : ℝ) ^ ((1 : ℝ) / 8) * ((N : ℝ) ^ ((1 : ℝ) / 24) * (N : ℝ) ^ ((1 : ℝ) / 3)) =
        (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      norm_num
    have hsq : (N : ℝ) ^ ((1 : ℝ) / 2) = √(N : ℝ) := (Real.sqrt_eq_rpow N).symm
    rw [he, hsq] at hstep
    exact hstep
  -- `D/q ≤ z^5`
  have hDqz : Dq ≤ z ^ 5 := by
    have h1 : Dq ≤ √(N : ℝ) := by
      rw [hDq, hDdef, div_div]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < log N ^ B * q)]
      have hone : (1 : ℝ) ≤ log (N : ℝ) ^ B * q := by
        have h := mul_le_mul hLB1 (show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq.one_le)
          (by norm_num) (by linarith)
        simpa using h
      calc √(N : ℝ) = √(N : ℝ) * 1 := by ring
        _ ≤ √(N : ℝ) * (log (N : ℝ) ^ B * q) :=
            mul_le_mul_of_nonneg_left hone (Real.sqrt_nonneg N)
    have h2 : √(N : ℝ) ≤ z ^ 5 := by
      have h5 : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ (5 : ℕ) = (N : ℝ) ^ ((5 : ℝ) / 8) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 8)) 5, ← Real.rpow_mul hN0.le]
        norm_num
      rw [hz, h5, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans h2
  -- the sieve instance for `A_q`
  obtain ⟨s, hsP, hsX, hsnu, hsS, hsrem⟩ :=
    s7_aq_instance N hEven (by omega : 1 ≤ N) q hq hqN P hPdef
  have hprime : P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
    rw [hPdef]
    exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)
  have hPsmall : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hsP, hprime] at hp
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
      have hp' : p ∈ P.primeFactors := (mem_filter.mp hp).1
      have hp'' : p ∈ s.prodPrimes.primeFactors := by rw [hsP]; exact hp'
      rw [hsnu p hp'']
    rw [hprod]
    exact h
  have hXt : 0 ≤ s.totalMass := by
    rw [hsX]
    have : 0 < (q.totient : ℝ) := by
      have := Nat.totient_pos.mpr hq.pos
      exact_mod_cast this
    positivity
  have hmain := hjr s z Dq hz2 hzDq hDqz hPsmall hLD hXt
  have hVs : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = V := by
    have hsp : s.prodPrimes.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
      rw [hsP]; exact hprime
    rw [hsp, hVdef]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsp]; exact hp
    rw [hsnu p hp']
  -- the remainder in the `q * d` form
  have hsmallP : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) < z := by
    intro p hp hpd
    rw [hPdef] at hpd
    obtain ⟨r, hr, hpr⟩ := (Nat.Prime.prime hp).dvd_finset_prod_iff _ |>.mp hpd
    have hr' := (mem_filter.mp hr).2
    have hpr' : p = r := (Nat.prime_dvd_prime_iff_eq hp hr'.1).mp hpr
    subst hpr'; exact hr'.2.2.1
  have hpq : ∀ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < Dq), Nat.Coprime q d := by
    intro d hd
    have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    refine (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hqd => ?_)
    exact absurd (hsmallP q hq (hqd.trans hdP)) (not_lt.mpr hzq)
  have hremc : (∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < Dq),
        |s.rem d|)
      = ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < Dq),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)| := by
    rw [← hsP]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hsrem d (mem_filter.mp hd).1]
    have hpqd := hpq d (by rw [← hsP]; exact hd)
    have hsets : ((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q ∣ N - p ∧ d ∣ N - p))
        = ((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) := by
      apply filter_congr
      intro p _
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, hpqd.mul_dvd_of_dvd_of_dvd h3 h4⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, dvd_trans (dvd_mul_right q d) h3, dvd_trans (dvd_mul_left d q) h3⟩
    have hphi : (Nat.primeCounting N : ℝ) / (q.totient : ℝ) / (d.totient : ℝ)
        = (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ) := by
      have hdpos : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
      have hqT : (0 : ℝ) < (q.totient : ℝ) := by
        have := Nat.totient_pos.mpr hq.pos
        exact_mod_cast this
      have hdT : (0 : ℝ) < (d.totient : ℝ) := by
        have := Nat.totient_pos.mpr hdpos
        exact_mod_cast this
      rw [Nat.totient_mul hpqd, Nat.cast_mul]
      field_simp
    rw [hsets, hphi]
  rw [hVs, hsX, hsS, hremc] at hmain
  rw [hVdef, hPdef, hDq, hDdef, hz] at hmain
  have hassoc : (Nat.primeCounting N : ℝ) / (q.totient : ℝ) *
      ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
        (Decomp1527a.Fsieve (log (√(N : ℝ) / log N ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
          + C * log (√(N : ℝ) / log N ^ B / q) ^ (-(1 / 3 : ℝ)))) =
      (Nat.primeCounting N : ℝ) / (q.totient : ℝ) *
        (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
        (Decomp1527a.Fsieve (log (√(N : ℝ) / log N ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
          + C * log (√(N : ℝ) / log N ^ B / q) ^ (-(1 / 3 : ℝ))) := by ring
  linarith [hmain, hassoc]

/-- LEAF: BJS pp. 52 to 53 equations 164 to 170, the upper linear sieve applied to each
`A_q` at `z = N^{1/8}`, level `D/q`, mass `π(N)/(q - 1)`, summed over `q`, with the sum
of `F(s_q)/(q - 1)` extended from `q ∤ N` to all middle primes, and a varying relative
error `O((log N)^{-1/3})`. Iwaniec 1980 Rosser sieve, or Halberstam and Richert
Theorem 8.4 with an improved error; Theorem 11.1 alone has the weaker error
`(log log D)^{3/4} (log D)^{-1/4}`. Class HARD. -/
theorem leaf_summed_linear_sieve_upper (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
        ≤ (Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8) * primeCoefficient N B
          + C * ((Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8)) /
              log N ^ ((1 : ℝ) / 3)
          + summedRemainder N B := by
  obtain ⟨C, hC, Nc, hCb⟩ := aq_upper_application B hB
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (summed_loglog_le B hB)
  have hlog2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog83 : 0 < log (8 / 3) := Real.log_pos (by norm_num)
  refine ⟨C * 4 * (1 + log (8 / 3) + 4 / log 2), by positivity, max Nc (max N1 100000), ?_⟩
  intro N hEven hN
  simp only [max_le_iff] at hN
  obtain ⟨hNc, hN1', hNbig⟩ := hN
  have hNr : (100000 : ℝ) ≤ N := by exact_mod_cast hNbig
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hBlog : B * log (log (N : ℝ)) ≤ log (N : ℝ) / 24 := hN1 N hN1'
  have h256 : 256 ≤ N := by omega
  have hz2 : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := summed_z_two h256
  have hrecip := summed_recip_le N h256
  have hWnn : 0 ≤ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
    have h : 1 / ((p : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hπnn : 0 ≤ (Nat.primeCounting N : ℝ) := by positivity
  -- the per-prime bound, summed over the middle primes
  have hstep1 : (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤
      ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        ((Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
          + (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * (C * log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ)))
          + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log (N : ℝ) ^ B / q),
              |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
                - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) := by
    rw [sumSAq, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro q hq
    rw [qSet, mem_filter, mem_range] at hq
    obtain ⟨hqlt, hqp, hzq, hqnd⟩ := hq
    have hqy : (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by rwa [Nat.lt_ceil] at hqlt
    have hbound := hCb N hEven hNc q hqp hqnd hzq hqy
    have hphi : (q.totient : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
    rw [hphi] at hbound
    have hdist : (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * (Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8))) + C * log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ))) =
        (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
          + (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * (C * log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ))) := by ring
    linarith [hbound, hdist]
  -- the main term
  have hQsub : qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) ⊆ middlePrimes N := by
    intro q hq
    rw [qSet, mem_filter, mem_range] at hq
    obtain ⟨hqlt, hqp, hzq, -⟩ := hq
    rw [middlePrimes, mem_filter, mem_range]
    exact ⟨hqlt, hqp, hzq⟩
  have hTermNonneg : ∀ q ∈ middlePrimes N, 0 ≤ Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8))) / ((q : ℝ) - 1) := by
    intro q hq
    rw [middlePrimes, mem_filter, mem_range] at hq
    obtain ⟨hqlt, hqp, hzq⟩ := hq
    have hqy : (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by rwa [Nat.lt_ceil] at hqlt
    have hs := summed_sq_bounds hNpos hL1 hB hqp hqy hBlog
    have hF : 0 < Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8))) := lt_trans zero_lt_one (one_lt_Fsieve _ hs.1 hs.2)
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := le_trans hz2 hzq
    exact div_nonneg hF.le (by linarith)
  have hSumLe : ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8))) / ((q : ℝ) - 1) ≤ primeCoefficient N B := by
    rw [primeCoefficient]
    exact Finset.sum_le_sum_of_subset_of_nonneg hQsub (fun q hqt _ => hTermNonneg q hqt)
  have hmain : ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
      ≤ (Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * primeCoefficient N B := by
    have e : ∀ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8))) =
        (Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * (Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8))) / ((q : ℝ) - 1)) := by
      intro q hq
      rw [qSet, mem_filter, mem_range] at hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := le_trans hz2 hq.2.2.1
      have hq1 : ((q : ℝ) - 1) ≠ 0 := by linarith
      field_simp
      try ring
    have hsum_eq : ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
        = (Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8))) / ((q : ℝ) - 1) := by
      rw [Finset.sum_congr rfl e, Finset.mul_sum]
    have hstep := mul_le_mul_of_nonneg_left hSumLe (mul_nonneg hπnn hWnn)
    linarith [hsum_eq, hstep]
  -- the relative error
  have hEsum : ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ)) / ((q : ℝ) - 1)
      ≤ 2 * log (N : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * (1 + log (8 / 3) + 4 / log 2)) := by
    have h1 : ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ)) / ((q : ℝ) - 1)
        ≤ ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (2 * log (N : ℝ) ^ (-(1 / 3 : ℝ))) / ((q : ℝ) - 1) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [qSet, mem_filter, mem_range] at hq
      obtain ⟨hqlt, hqp, hzq, -⟩ := hq
      have hqy : (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by rwa [Nat.lt_ceil] at hqlt
      have hE := summed_logDq_rpow_le hNpos hLpos hqp hqy hBlog
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := le_trans hz2 hzq
      have hpos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      exact div_le_div_of_nonneg_right hE hpos.le
    have h2 : ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (2 * log (N : ℝ) ^ (-(1 / 3 : ℝ))) / ((q : ℝ) - 1) =
        2 * log (N : ℝ) ^ (-(1 / 3 : ℝ)) * ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), 1 / ((q : ℝ) - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [h2] at h1
    have h2pos : (0 : ℝ) ≤ 2 * log (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hrecip h2pos
    linarith [h1, hstep]
  have herr : ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * (C * log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ)))
      ≤ C * 4 * (1 + log (8 / 3) + 4 / log 2) * ((Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))) / log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have e : ∀ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * (C * log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ))) =
        (Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * C * (log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ)) / ((q : ℝ) - 1)) := by
      intro q hq
      rw [qSet, mem_filter, mem_range] at hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := le_trans hz2 hq.2.2.1
      have hq1 : ((q : ℝ) - 1) ≠ 0 := by linarith
      field_simp
      try ring
    have h3 : (Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * C * (2 * log (N : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * (1 + log (8 / 3) + 4 / log 2))) =
        C * 4 * (1 + log (8 / 3) + 4 / log 2) * ((Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))) / log (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.rpow_neg hLpos.le (1 / 3)]
      field_simp
      try ring
    have hsum_eq : ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * (C * log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ)))
        = (Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * C * ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ)) / ((q : ℝ) - 1) := by
      rw [Finset.sum_congr rfl e, Finset.mul_sum]
    have hstep := mul_le_mul_of_nonneg_left hEsum (by positivity :
      (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * C)
    linarith [hsum_eq, hstep, h3]
  -- the remainder is `summedRemainder`
  have hR : ∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
        (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log (N : ℝ) ^ B / q),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) = summedRemainder N B := by
    rw [summedRemainder]
    simp only [summedPrimorial, sieveLevel]
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hstep1
  rw [hR] at hstep1
  have hW : sieveProduct N ((1 : ℝ) / 8) = (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) := by rfl
  calc (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * Fsieve (log (√(N : ℝ) / log (N : ℝ) ^ B / q) / log ((N : ℝ) ^ ((1 : ℝ) / 8))))
          + (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)), (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * (C * log (√(N : ℝ) / log (N : ℝ) ^ B / q) ^ (-(1 / 3 : ℝ))))
          + summedRemainder N B := hstep1
    _ ≤ (Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * primeCoefficient N B
          + C * 4 * (1 + log (8 / 3) + 4 / log 2) * ((Nat.primeCounting N : ℝ) * (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))) / log (N : ℝ) ^ ((1 : ℝ) / 3) + summedRemainder N B := by
        linarith [hmain, herr]
    _ = (Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8) * primeCoefficient N B
          + C * 4 * (1 + log (8 / 3) + 4 / log 2) * ((Nat.primeCounting N : ℝ) * sieveProduct N ((1 : ℝ) / 8)) /
              log N ^ ((1 : ℝ) / 3) + summedRemainder N B := by
        rw [hW]
        try ring

/-- LEAF: BJS p. 53 equation 171, the bilinear remainder bound from Bombieri
Vinogradov: for some level exponent `B`, the summed remainder is at most
`C N / (log N)^3`. Moduli `qd < D` are squarefree; each is counted at most
`ω(qd)` times, absorbed by taking `A = 4` in `LevelBV`. Class HARD. -/
theorem leaf_summed_remainder_BV (h : LevelBV) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      summedRemainder N B ≤ C * N / log N ^ 3 := by
  obtain ⟨B0, C0, hBV⟩ := h 3 (by norm_num)
  refine ⟨max B0 4, |C0| + 2, by positivity, by positivity, 3, fun N hN => ?_⟩
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  set L := log (N : ℝ) with hL
  have hLpos : 0 < L := by linarith
  set B := max B0 4 with hBdef
  let a : ℕ → ℕ := fun q => if Nat.Coprime N q then N else 1
  have ha : ∀ q, Nat.Coprime (a q) q := by
    intro q; simp only [a]; split_ifs with hq
    · exact hq
    · exact Nat.coprime_one_left q
  have hBV' := hBV N (by omega) (fun _ => N) a (fun _ => le_rfl) ha
  have h3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
  rw [h3] at hBV'
  have hcop : Nat.Coprime (summedPrimorial N) N := by
    unfold summedPrimorial
    apply Nat.Coprime.prod_left
    intro p hp
    have hp' := (mem_filter.mp hp).2
    exact (Nat.Prime.coprime_iff_not_dvd hp'.1).mpr hp'.2.2.2
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ summedPrimorial N → (p : ℝ) < z := by
    intro p hp hpd
    unfold summedPrimorial at hpd
    obtain ⟨r, hr, hpr⟩ := (Nat.Prime.prime hp).dvd_finset_prod_iff _ |>.mp hpd
    have hr' := (mem_filter.mp hr).2
    have : p = r := (Nat.prime_dvd_prime_iff_eq hp hr'.1).mp hpr
    subst this; exact hr'.2.2.1
  set T := (qSet N z ((N : ℝ) ^ ((1 : ℝ) / 3))).sigma (fun q => (summedPrimorial N).divisors.filter
      (fun d : ℕ => (d : ℝ) < sieveLevel N B / q)) with hT
  set S := T.image (fun x => x.1 * x.2) with hS
  have hrw : summedRemainder N B = ∑ m ∈ S,
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ m ∣ N - p)) : ℝ)
        - (Nat.primeCounting N : ℝ) / (m.totient : ℝ)| := by
    unfold summedRemainder
    rw [Finset.sum_sigma', hS, Finset.sum_image]
    intro x hx y hy hxy
    have hx' := mem_sigma.mp hx
    have hy' := mem_sigma.mp hy
    have hq1 := (mem_filter.mp hx'.1).2
    have hq2 := (mem_filter.mp hy'.1).2
    have hd2 := Nat.dvd_of_mem_divisors (mem_filter.mp hy'.2).1
    have hxy' : x.1 * x.2 = y.1 * y.2 := hxy
    have hdv : x.1 ∣ y.1 * y.2 := hxy' ▸ dvd_mul_right _ _
    have h1 : x.1 = y.1 := by
      rcases (Nat.Prime.dvd_mul hq1.1).mp hdv with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hq1.1 hq2.1).mp h
      · exfalso
        have := hsmall _ hq1.1 (h.trans hd2)
        linarith [hq1.2.1]
    have h2 : x.2 = y.2 := by
      rw [h1] at hxy'
      exact Nat.eq_of_mul_eq_mul_left hq2.1.pos hxy'
    exact Sigma.ext h1 (heq_of_eq h2)
  have hmem : ∀ m ∈ S, 0 < m ∧ (m : ℝ) < sieveLevel N B ∧ Nat.Coprime N m := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    have hx' := mem_sigma.mp hx
    have hq1 := (mem_filter.mp hx'.1).2
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hx'.2
    have hdpos : 0 < x.2 := Nat.pos_of_mem_divisors hd1
    have hqpos : (0 : ℝ) < x.1 := by exact_mod_cast hq1.1.pos
    refine ⟨Nat.mul_pos hq1.1.pos hdpos, ?_, ?_⟩
    · push_cast
      have := (lt_div_iff₀ hqpos).mp hd2
      linarith
    · apply Nat.Coprime.mul_right
      · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq1.1).mpr hq1.2.2)
      · exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1) hcop
          |> Nat.coprime_comm.mp
  have hLB : L ^ B0 ≤ L ^ B := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hsqrt : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hDle : sieveLevel N B ≤ √(N : ℝ) / L ^ B0 :=
    div_le_div_of_nonneg_left hsqrt (rpow_pos_of_pos hLpos _) hLB
  have hSsub : S ⊆ Icc 1 ⌊√(N : ℝ) / L ^ B0⌋₊ := by
    intro d hd
    obtain ⟨hdpos, hd2, -⟩ := hmem d hd
    refine mem_Icc.mpr ⟨hdpos, Nat.le_floor ?_⟩
    linarith
  have hScard : (#S : ℝ) ≤ sieveLevel N B := by
    have h1 : #S ≤ ⌊sieveLevel N B⌋₊ := by
      have : S ⊆ Icc 1 ⌊sieveLevel N B⌋₊ := by
        intro d hd
        obtain ⟨hdpos, hd2, -⟩ := hmem d hd
        exact mem_Icc.mpr ⟨hdpos, Nat.le_floor hd2.le⟩
      simpa using card_le_card this
    have hD0 : 0 ≤ sieveLevel N B := by unfold sieveLevel; positivity
    calc (#S : ℝ) ≤ (⌊sieveLevel N B⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ _ := Nat.floor_le hD0
  have hLB4 : L ^ (4 : ℕ) ≤ L ^ B := by
    rw [← Real.rpow_natCast]; exact rpow_le_rpow_of_exponent_le hL1 (by simp [hBdef])
  -- prime divisors of N
  set E := (range (N + 1)).filter (fun p => p.Prime ∧ p ∣ N) with hE
  have hEsub : E ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨-, hp1, hp2⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp1, hp2, by omega⟩
  have hEcard : (#E : ℝ) ≤ 2 * L := by
    have h2 : 2 ^ #N.primeFactors ≤ N := by
      calc 2 ^ #N.primeFactors = ∏ _p ∈ N.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ N.primeFactors, p :=
            Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
    have h2r : (2 : ℝ) ^ #N.primeFactors ≤ N := by exact_mod_cast h2
    have hlog : (#N.primeFactors : ℝ) * log 2 ≤ L := by
      rw [← Real.log_pow]; exact log_le_log (by positivity) h2r
    have hl2 : (1 : ℝ) / 2 < log 2 := by have := Real.log_two_gt_d9; linarith
    have hc : (#E : ℝ) ≤ #N.primeFactors := by exact_mod_cast card_le_card hEsub
    nlinarith
  -- termwise bound
  have hterm : ∀ d ∈ S,
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
        - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤
      |(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| + 2 * L := by
    intro d hd
    have hdcop : Nat.Coprime N d := (hmem d hd).2.2
    have had : a d = N := by
      show (if N.Coprime d then N else 1) = N
      exact if_pos hdcop
    rw [had]
    set Ad := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)
    set AP := (range (N + 1)).filter (fun p => p.Prime ∧ p % d = N % d)
    have hAP : primesAP N d N = #AP := rfl
    have hsub1 : Ad ⊆ AP := by
      intro p hp
      obtain ⟨hp0, hp1, -, hp3⟩ := mem_filter.mp hp
      have hpN : p < N := mem_range.mp hp0
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), hp1, ?_⟩
      exact ((Nat.modEq_iff_dvd' hpN.le).mpr hp3)
    have hsub2 : AP ⊆ Ad ∪ E := by
      intro p hp
      obtain ⟨hp0, hp1, hp3⟩ := mem_filter.mp hp
      have hpN : p ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hp0)
      by_cases hpd : p ∣ N
      · exact mem_union_right _ (mem_filter.mpr ⟨hp0, hp1, hpd⟩)
      · have hpN' : p < N := lt_of_le_of_ne hpN (fun h => hpd (h ▸ dvd_rfl))
        exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hpN', hp1, hpd,
          (Nat.modEq_iff_dvd' hpN).mp hp3⟩)
    have c1 : (#Ad : ℝ) ≤ #AP := by exact_mod_cast card_le_card hsub1
    have c2 : (#AP : ℝ) ≤ #Ad + #E := by
      exact_mod_cast (card_le_card hsub2).trans (card_union_le _ _)
    rw [hAP]
    have := abs_sub_le (#Ad : ℝ) (#AP) ((Nat.primeCounting N : ℝ) / (d.totient : ℝ))
    have h4 : |(#Ad : ℝ) - #AP| ≤ #E := by
      rw [abs_sub_le_iff]; constructor <;> linarith [(Nat.cast_nonneg (#E) : (0:ℝ) ≤ #E)]
    linarith
  -- assemble
  have hsum1 : summedRemainder N B ≤
      ∑ d ∈ S, (|(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
        + 2 * L) := by rw [hrw]; exact sum_le_sum hterm
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum1
  have hsum2 : ∑ d ∈ S, |(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
      ≤ C0 * N / L ^ 3 :=
    (sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => abs_nonneg _)).trans hBV'
  have hL3 : 0 < L ^ 3 := by positivity
  have hC0 : C0 * N / L ^ 3 ≤ |C0| * N / L ^ 3 := by
    gcongr; exact le_abs_self C0
  have hD2 : sieveLevel N B * (2 * L) ≤ 2 * N / L ^ 3 := by
    have hLBpos : 0 < L ^ B := rpow_pos_of_pos hLpos _
    have hsq : √(N : ℝ) ≤ N := by
      exact Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩
    unfold sieveLevel
    rw [← hL]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hLBpos hL3]
    have : L ^ 4 = L * L ^ 3 := by ring
    calc √(N : ℝ) * (2 * L) * L ^ 3 = 2 * √(N : ℝ) * L ^ 4 := by ring
      _ ≤ 2 * N * L ^ B := by gcongr
  have hSL : (#S : ℝ) * (2 * L) ≤ sieveLevel N B * (2 * L) :=
    mul_le_mul_of_nonneg_right hScard (by linarith)
  calc summedRemainder N B ≤ C0 * N / L ^ 3 + 2 * N / L ^ 3 := by linarith
    _ ≤ |C0| * N / L ^ 3 + 2 * N / L ^ 3 := by linarith
    _ = (|C0| + 2) * N / L ^ 3 := by ring

/-- LEAF: Rosser and Schoenfeld 1962 Theorem 1 equation 3.2,
`π(x) < x/log x · (1 + 3/(2 log x))` for `x > 1`, in the weaker eventual form
`π(N) ≤ N/log N + 2N/(log N)^2`; passes from `X = π(N)` to the ideal mass of
BJS p. 52 equation 164. Class MEDIUM. -/
theorem leaf_pi_upper_sharp : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (Nat.primeCounting N : ℝ) ≤ N / log N + 2 * N / log N ^ 2 :=
  LeanLab.AlmostPrimeSums.S146PiBounds.pi_upper_nat

/-- A uniform positive lower bound for `U_N`. -/
theorem U_ge' (N : ℕ) : 2 * exp (-eulerMascheroniConstant) * twinC ≤ U N := by
  unfold U
  have h1 := one_le_oddFactor N
  have h2 : 0 ≤ 2 * exp (-eulerMascheroniConstant) * twinC := by
    have := twinC_pos; positivity
  calc 2 * exp (-eulerMascheroniConstant) * twinC
      = 2 * exp (-eulerMascheroniConstant) * twinC * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2

/-- The parent `summed_sieve_application`, assembled from the three leaves and the
proved prime coefficient limit. CONDITIONAL ON LevelBV and the open leaves above. -/
theorem summed_sieve_application_of_leaves (h : LevelBV) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ,
      Even N → N₀ ≤ N →
      (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ summedMain N B + C * sieveError N := by
  obtain ⟨B, C2, hB, hC2, N2, h2⟩ := leaf_summed_remainder_BV h
  obtain ⟨C1, hC1, N1, h1⟩ := leaf_summed_linear_sieve_upper B hB
  obtain ⟨N4, h4⟩ := leaf_pi_upper_sharp
  set K : ℝ := 1 / (2 * exp eulerMascheroniConstant * (1 / 8)) + 1 with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have hratio := (idealMass_ratio (1 / 8) (by norm_num) (by norm_num)).eventually
    (gt_mem_nhds (show 1 / (2 * exp eulerMascheroniConstant * (1 / 8)) < K by rw [hK]; linarith))
  obtain ⟨N5, h5⟩ := eventually_atTop.mp hratio
  set K2 : ℝ := exp eulerMascheroniConstant * log 6 / 2 + 1 with hK2
  have hlog6 : 0 < log (6 : ℝ) := log_pos (by norm_num)
  have hK2pos : 0 < K2 := by rw [hK2]; positivity
  have hpc := LeanLab.AlmostPrimeSums.Lower243.primeCoefficient_limit B hB
  have hpc1 := hpc.eventually (gt_mem_nhds (show exp eulerMascheroniConstant * log 6 / 2 < K2 by
    rw [hK2]; linarith))
  have hpc0 := hpc.eventually (lt_mem_nhds (show (0 : ℝ) < exp eulerMascheroniConstant * log 6 / 2
    by positivity))
  obtain ⟨N6, h6⟩ := eventually_atTop.mp (hpc1.and hpc0)
  set c0 : ℝ := 2 * exp eulerMascheroniConstant * (2 * exp (-eulerMascheroniConstant) * twinC)
    with hc0
  have hc0pos : 0 < c0 := by have := twinC_pos; rw [hc0]; positivity
  refine ⟨B, K * K2 + 3 * C1 * K + C2 / c0, hB, by positivity,
    max (max (max N1 N2) (max N4 N5)) (max N6 3), fun N hEven hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN2⟩, hN4, hN5⟩, hN6, hN7⟩ := hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN7
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set L := log (N : ℝ) with hL
  set P := sieveProduct N ((1 : ℝ) / 8)
  set pc := primeCoefficient N B
  set pi : ℝ := (Nat.primeCounting N : ℝ)
  have hP : 0 < P := sieveProduct_pos _ _
  have hM : 0 < Mchen N := Mchen_pos N (by omega)
  have hA := h1 N hEven hN1
  have hR := h2 N hN2
  have hpu := h4 N hN4
  have hI := h5 N hN5
  obtain ⟨hpcK, hpc0'⟩ := h6 N hN6
  have hI' : idealMass N (1 / 8) ≤ K * Mchen N := by
    have := (div_lt_iff₀ hM).mp hI; linarith
  have hidl : idealMass N (1 / 8) = N / L * P := rfl
  have hidpos : 0 ≤ idealMass N (1 / 8) := by rw [hidl]; positivity
  have hL14 : 0 < L ^ ((1 : ℝ) / 4) := rpow_pos_of_pos hLpos _
  have hL13 : 0 < L ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hLpos _
  have h1413 : L ^ ((1 : ℝ) / 4) ≤ L ^ ((1 : ℝ) / 3) :=
    rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h14L : L ^ ((1 : ℝ) / 4) ≤ L := by
    calc L ^ ((1 : ℝ) / 4) ≤ L ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := rpow_one L
  have hSE : sieveError N = Mchen N / L ^ ((1 : ℝ) / 4) := rfl
  have hSEpos : 0 ≤ sieveError N := by rw [hSE]; positivity
  -- π(N) ≤ 3 N / log N
  have hpi3 : pi * P ≤ 3 * idealMass N (1 / 8) := by
    have : 2 * N / L ^ 2 ≤ 2 * N / L := by
      apply div_le_div_of_nonneg_left (by positivity) hLpos
      nlinarith
    calc pi * P ≤ (N / L + 2 * N / L) * P := mul_le_mul_of_nonneg_right (by linarith) hP.le
      _ = 3 * idealMass N (1 / 8) := by rw [hidl]; ring
  -- main term
  have hmain : pi * P * pc ≤ 2 * summedMain N B + 2 * K * K2 * sieveError N := by
    have hstep : pi * P * pc ≤ (N / L + 2 * N / L ^ 2) * P * pc :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpu hP.le) hpc0'.le
    have hsplit : (N / L + 2 * N / L ^ 2) * P * pc =
        2 * summedMain N B + 2 * (idealMass N (1 / 8) * pc) / L := by
      simp only [summedMain, hidl]; field_simp; ring
    have hx : idealMass N (1 / 8) * pc ≤ K * Mchen N * K2 :=
      mul_le_mul hI' hpcK.le hpc0'.le (by positivity)
    have hy : 2 * (idealMass N (1 / 8) * pc) / L ≤ 2 * (K * Mchen N * K2) / L ^ ((1 : ℝ) / 4) :=
      div_le_div₀ (by positivity) (by linarith) hL14 h14L
    have hz : 2 * (K * Mchen N * K2) / L ^ ((1 : ℝ) / 4) = 2 * K * K2 * sieveError N := by
      rw [hSE]; ring
    linarith
  -- relative sieve error
  have hE1 : C1 * (pi * P) / L ^ ((1 : ℝ) / 3) ≤ 2 * (3 * C1 * K) * sieveError N := by
    have hpiP : pi * P ≤ 3 * K * Mchen N := by linarith
    calc C1 * (pi * P) / L ^ ((1 : ℝ) / 3) ≤ C1 * (3 * K * Mchen N) / L ^ ((1 : ℝ) / 4) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpiP hC1.le) hL14 h1413
      _ ≤ 2 * (3 * C1 * K) * sieveError N := by
          rw [hSE]
          have : 0 ≤ C1 * (3 * K * Mchen N) / L ^ ((1 : ℝ) / 4) := by positivity
          have he : 2 * (3 * C1 * K) * (Mchen N / L ^ ((1 : ℝ) / 4)) =
            2 * (C1 * (3 * K * Mchen N) / L ^ ((1 : ℝ) / 4)) := by ring
          rw [he]; linarith
  -- remainder
  have hE2 : summedRemainder N B ≤ 2 * (C2 / c0) * sieveError N := by
    have hU := U_ge' N
    have hMc : c0 * N / L ^ 2 ≤ Mchen N := by
      simp only [Mchen, hc0]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ (N : ℝ) := hNpos.le
      calc 2 * exp eulerMascheroniConstant * (2 * exp (-eulerMascheroniConstant) * twinC) * N
          = 2 * exp eulerMascheroniConstant * ((2 * exp (-eulerMascheroniConstant) * twinC) * N)
            := by ring
        _ ≤ 2 * exp eulerMascheroniConstant * (U N * N) := by gcongr
        _ = _ := by ring
    have hb : summedRemainder N B ≤ C2 / c0 * sieveError N := by
      calc summedRemainder N B ≤ C2 * N / L ^ 3 := hR
        _ ≤ C2 * N / (L ^ 2 * L ^ ((1 : ℝ) / 4)) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            rw [pow_succ]; exact mul_le_mul_of_nonneg_left h14L (by positivity)
        _ = C2 / c0 * ((c0 * N / L ^ 2) / L ^ ((1 : ℝ) / 4)) := by
            field_simp
        _ ≤ C2 / c0 * (Mchen N / L ^ ((1 : ℝ) / 4)) := by
            gcongr
        _ = C2 / c0 * sieveError N := by rw [hSE]
    have : 0 ≤ C2 / c0 * sieveError N := by positivity
    linarith
  have hfin : (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ 2 * (summedMain N B + (K * K2 + 3 * C1 * K + C2 / c0) * sieveError N) := by
    have := hA
    nlinarith only [this, hmain, hE1, hE2]
  linarith

end

#print axioms summed_sieve_application_of_leaves
#print axioms U_ge'

end LeanLab.AlmostPrimeSums.Decomp243bFeed1122Summed
