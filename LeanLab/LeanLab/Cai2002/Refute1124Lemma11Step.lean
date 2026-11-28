/-
Refute1124Lemma11Step: a Lean refutation of leaf306_lemma11_step of Split306Theorem6.lean,
BJS Lemma 11 for n ≥ 2, Bordignon, Johnston and Starichkova, arXiv 2207.09452v6,
papers/P0009.pdf, pages 10 to 13, with display 29 stated, as on page 10, for 1 < u < z only.
The candidate counterexample of notes/burst-20261122/Cai2002-lemma11stepsplit.md is moved to
rational atoms: P = {47, 967, 9973}, g 47 = 3/7, g 967 = 1/4, g 9973 = 2/3, z = D = 10 ^ 12,
n = 3. Every hypothesis is proved here, display 18 from the PROVED leaf306_lemma8. The one
numerical input was f_3(1) ≤ 2/5, cex_f3_le_1124, PROVED in burst-20261127 S1 with the bound
71/180; the true value is about 0.2936. leaf306_lemma11_step_false_1127 is the refutation.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split1122bLemma11Step

open Finset Real
noncomputable section

namespace LeanLab.Cai2002
namespace Refute1124

/-- The sequence c of the counterexample: c_1 = 1 as stated after BJS display 18, page 6, and
c_n = 0.9607 for n ≥ 2, the constant of BJS Lemma 8, page 7, for which display 18 is the
PROVED leaf306_lemma8. -/
def cexC : ℕ → ℝ := fun n => if n ≤ 1 then 1 else 0.9607

theorem xi_le5 (γ κ ε : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 4) (hκ : κ ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) :
    bjsXi306 γ κ ε 1 0.9607 3 ≤ 5 := by
  unfold bjsXi306; nlinarith

theorem exp_le4 (x : ℝ) (hx : x ≤ 1) : exp x ≤ 4 := by
  have he1 : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have := exp_le_exp.mpr hx
  linarith

theorem tau2_cex (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) :
    0 < bjsTau306 cexC ε 2 ∧ bjsTau306 cexC ε 2 ≤ 15 := by
  have he1 : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  simp only [bjsTau306, cexC]
  norm_num
  refine ⟨Or.inl (Or.inl (Or.inl ?_)), ?_⟩
  · unfold bjsXi306; positivity
  · have key : ∀ γ κ : ℝ, 0 ≤ γ → γ ≤ 4 → κ ≤ 1 → 3 * bjsXi306 γ κ ε 1 (9607/10000) 3 ≤ 15 :=
      fun γ κ a b c => by have := xi_le5 γ κ ε a b c hε0.le hε; norm_num at this; linarith
    simp only [mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 3 by norm_num), max_le_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> apply key <;>
      first | exact exp_le4 _ (by norm_num) | positivity | linarith | norm_num

theorem tau3_cex (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) :
    bjsTau306 cexC ε 3 ≤ 100 := by
  obtain ⟨ht0, ht⟩ := tau2_cex ε hε0 hε
  have he1 : exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have e3 : bjsTau306 cexC ε 3 = bjsTau306 cexC ε 2 *
      max (bjsXi306 (4 * exp 1 / 3) 0.8349 ε (cexC 2 ^ 1) (cexC 3 ^ 2) (bjsTau306 cexC ε 2))
        (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * (cexC 2 ^ 1) / bjsTau306 cexC ε 2 +
          2 * (2 + ε) * (cexC 3 ^ 2) / bjsTau306 cexC ε 2) := by
    rw [bjsTau306]; simp [show ¬ Even 3 by decide]
  rw [e3]
  set t := bjsTau306 cexC ε 2
  have c2 : cexC 2 = 0.9607 := by simp [cexC]
  have c3 : cexC 3 = 0.9607 := by simp [cexC]
  rw [c2, c3, mul_max_of_nonneg _ _ ht0.le]
  unfold bjsXi306
  apply max_le
  · rw [show t * (0.8349 + (4 * exp 1 / 3 + 0.8349) * ε + 2 * (4 * exp 1 / 3) * 0.9607 ^ 1 / t
        + 2 * 0.9607 ^ 2 / t) = t * 0.8349 + t * (4 * exp 1 / 3 + 0.8349) * ε
        + 2 * (4 * exp 1 / 3) * 0.9607 ^ 1 + 2 * 0.9607 ^ 2 by field_simp]
    have : t * (4 * exp 1 / 3 + 0.8349) * ε ≤ 15 * 5 * 1 := by
      have h1 : 4 * exp 1 / 3 + 0.8349 ≤ 5 := by linarith
      have h2 : 0 ≤ 4 * exp 1 / 3 + 0.8349 := by positivity
      calc t * (4 * exp 1 / 3 + 0.8349) * ε ≤ 15 * 5 * ε := by gcongr
        _ ≤ 15 * 5 * 1 := by nlinarith
    nlinarith
  · rw [show t * (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * 0.9607 ^ 1 / t
        + 2 * (2 + ε) * 0.9607 ^ 2 / t) = t * (0.9214 + (5 + 4 * ε) * ε)
        + 6 * (1 + ε) * 0.9607 ^ 1 + 2 * (2 + ε) * 0.9607 ^ 2 by field_simp]
    have : (5 + 4 * ε) * ε ≤ 1 := by nlinarith
    nlinarith

/-- The prime values of the multiplicative g of the counterexample, g 47 = 3/7, g 967 = 1/4,
g 9973 = 2/3 and 0 at other primes; g d is their product over the prime factors of d, so the
one parameter display 29 of BJS Lemma 11, page 10, holds with K = 1 at z = 10 ^ 12. -/
def cexGv (p : ℕ) : ℝ := if p = 47 then 3 / 7 else if p = 967 then 1 / 4 else if p = 9973 then 2 / 3 else 0

theorem cexGv_nonneg (p : ℕ) : 0 ≤ cexGv p := by unfold cexGv; split_ifs <;> norm_num

theorem cex_g_prime (q : ℕ) (hq : q.Prime) : ArithmeticFunction.prodPrimeFactors cexGv q = cexGv q := by
  rw [ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero, hq.primeFactors, Finset.prod_singleton]

theorem cex_g_nonneg (d : ℕ) : 0 ≤ ArithmeticFunction.prodPrimeFactors cexGv d := by
  by_cases h : d = 0
  · subst h; simp
  · rw [ArithmeticFunction.prodPrimeFactors_apply h]; exact Finset.prod_nonneg fun p _ => cexGv_nonneg p

theorem p47 : Nat.Prime 47 := by norm_num
theorem p967 : Nat.Prime 967 := by norm_num
theorem p9973 : Nat.Prime 9973 := by norm_num

theorem cex_S : LeanLab.ChenExplicit.primesBelowIn ({47, 967, 9973} : Set ℕ) ((10 : ℝ) ^ 12) =
    {47, 967, 9973} := by
  have hc : ⌈(10 : ℝ) ^ 12⌉₊ = 10 ^ 12 := by
    rw [show (10 : ℝ) ^ 12 = ((10 ^ 12 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  ext p
  simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range, hc,
    Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem cex_S47 : LeanLab.ChenExplicit.primesBelowIn ({47, 967, 9973} : Set ℕ) ((47 : ℕ) : ℝ) = ∅ := by
  ext p
  simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range, Nat.ceil_natCast,
    Set.mem_insert_iff, Set.mem_singleton_iff, Finset.notMem_empty, iff_false]
  omega

theorem cex_pf : Nat.primeFactors 453262877 = {47, 967, 9973} := by
  rw [show (453262877 : ℕ) = 47 * (967 * 9973) by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
    p47.primeFactors, p967.primeFactors, p9973.primeFactors]
  decide

theorem cex_minFac : Nat.minFac 453262877 = 47 := by norm_num


theorem cex_g47 : ArithmeticFunction.prodPrimeFactors cexGv 47 = 3 / 7 := by
  rw [cex_g_prime 47 p47]; simp [cexGv]
theorem cex_g967 : ArithmeticFunction.prodPrimeFactors cexGv 967 = 1 / 4 := by
  rw [cex_g_prime 967 p967]; simp [cexGv]
theorem cex_g9973 : ArithmeticFunction.prodPrimeFactors cexGv 9973 = 2 / 3 := by
  rw [cex_g_prime 9973 p9973]; simp [cexGv]

theorem cex_V : ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn ({47, 967, 9973} : Set ℕ) ((10 : ℝ) ^ 12),
    (1 - ArithmeticFunction.prodPrimeFactors cexGv p) = 1 / 7 := by
  rw [cex_S]
  simp only [Finset.prod_insert (by decide : (47 : ℕ) ∉ ({967, 9973} : Finset ℕ)),
    Finset.prod_insert (by decide : (967 : ℕ) ∉ ({9973} : Finset ℕ)), Finset.prod_singleton,
    cex_g47, cex_g967, cex_g9973]
  norm_num

theorem cex_T : (1 : ℝ) / 14 ≤ rosserT306 ({47, 967, 9973} : Set ℕ)
    (ArithmeticFunction.prodPrimeFactors cexGv) ((10 : ℝ) ^ 12) ((10 : ℝ) ^ 12) 3 := by
  unfold rosserT306
  rw [cex_S]
  have hN : ∏ p ∈ ({47, 967, 9973} : Finset ℕ), p = 453262877 := by decide
  rw [hN]
  have hmem : (453262877 : ℕ) ∈ (Nat.divisors 453262877).filter (fun d : ℕ =>
      d.primeFactors.card = 3 ∧ (10 : ℝ) ^ 12 ≤ (d : ℝ) * (d.minFac : ℝ) ^ 2 ∧
      ∀ p ∈ d.primeFactors, (d.primeFactors.filter (fun q => p ≤ q)).card < 3 →
        (d.primeFactors.filter (fun q => p ≤ q)).card % 2 = 3 % 2 →
          ((∏ q ∈ d.primeFactors.filter (fun q => p < q), q : ℕ) : ℝ) * (p : ℝ) ^ 3 < (10 : ℝ) ^ 12) := by
    rw [Finset.mem_filter, cex_pf, cex_minFac]
    refine ⟨Nat.mem_divisors_self _ (by norm_num), by decide, by norm_num, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl | rfl)
    · intro h; exact absurd h (by decide)
    · intro _ h; exact absurd h (by decide)
    · intro _ _
      rw [show ({47, 967, 9973} : Finset ℕ).filter (fun q => 9973 < q) = ∅ by decide]
      norm_num
  refine le_trans ?_ (Finset.single_le_sum (f := fun d : ℕ =>
    ArithmeticFunction.prodPrimeFactors cexGv d * ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      ({47, 967, 9973} : Set ℕ) (d.minFac : ℝ), (1 - ArithmeticFunction.prodPrimeFactors cexGv p))
    ?_ hmem)
  · simp only [cex_minFac, cex_S47, Finset.prod_empty, mul_one]
    rw [ArithmeticFunction.prodPrimeFactors_apply (by norm_num), cex_pf]
    simp only [Finset.prod_insert (by decide : (47 : ℕ) ∉ ({967, 9973} : Finset ℕ)),
      Finset.prod_insert (by decide : (967 : ℕ) ∉ ({9973} : Finset ℕ)), Finset.prod_singleton, cexGv]
    norm_num
  · intro d _
    refine mul_nonneg (cex_g_nonneg d) (Finset.prod_nonneg fun p hp => ?_)
    simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp.2 with rfl | rfl | rfl
    · rw [cex_g47]; norm_num
    · rw [cex_g967]; norm_num
    · rw [cex_g9973]; norm_num


theorem cex_ratio (K : ℝ) (hK : 1 ≤ K) (a q u : ℝ) (ha : 0 ≤ a) (hu : 1 < u) (huq : u ≤ q)
    (hq : a * log q ≤ log ((10 : ℝ) ^ 12)) : a ≤ K * (log ((10 : ℝ) ^ 12) / log u) := by
  have hlu : 0 < log u := log_pos hu
  have hl : log u ≤ log q := log_le_log (by linarith) huq
  have h1 : a ≤ log ((10 : ℝ) ^ 12) / log u := by
    rw [le_div_iff₀ hlu]; nlinarith
  have h0 : 0 ≤ log ((10 : ℝ) ^ 12) / log u := ha.trans h1
  nlinarith

theorem cex_h29 (K : ℝ) (hK : 1 ≤ K) : ∀ u : ℝ, 1 < u → u < (10 : ℝ) ^ 12 →
    ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn ({47, 967, 9973} : Set ℕ) ((10 : ℝ) ^ 12)).filter
      (fun p : ℕ => u ≤ (p : ℝ)), (1 - ArithmeticFunction.prodPrimeFactors cexGv p)⁻¹ ≤
        K * (log ((10 : ℝ) ^ 12) / log u) := by
  intro u hu1 huz
  have l47 : 7 * log (47 : ℝ) ≤ log ((10 : ℝ) ^ 12) := by
    calc 7 * log (47 : ℝ) = log ((47 : ℝ) ^ 7) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := log_le_log (by norm_num) (by norm_num)
  have l967 : 4 * log (967 : ℝ) ≤ log ((10 : ℝ) ^ 12) := by
    calc 4 * log (967 : ℝ) = log ((967 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := log_le_log (by norm_num) (by norm_num)
  have l9973 : 3 * log (9973 : ℝ) ≤ log ((10 : ℝ) ^ 12) := by
    calc 3 * log (9973 : ℝ) = log ((9973 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := log_le_log (by norm_num) (by norm_num)
  have lz : 1 * log u ≤ log ((10 : ℝ) ^ 12) := by
    rw [one_mul]; exact log_le_log (by linarith) huz.le
  rw [cex_S]
  simp only [Finset.filter_insert, Finset.filter_singleton, Nat.cast_ofNat]
  rcases le_or_gt u 47 with h1 | h1
  · rw [ite_eq_left_of_eq_true _ _ <| eq_true h1, ite_eq_left_of_eq_true _ _ <| eq_true (by linarith), ite_eq_left_of_eq_true _ _ <| eq_true (by linarith)]
    simp only [Finset.prod_insert (by decide : (47 : ℕ) ∉ ({967, 9973} : Finset ℕ)),
      Finset.prod_insert (by decide : (967 : ℕ) ∉ ({9973} : Finset ℕ)), Finset.prod_singleton,
      cex_g47, cex_g967, cex_g9973]
    exact le_trans (le_of_eq (by norm_num)) (cex_ratio K hK 7 47 u (by norm_num) hu1 h1 l47)
  rw [ite_eq_right_of_eq_false _ _ <| eq_false (by linarith)]
  rcases le_or_gt u 967 with h2 | h2
  · rw [ite_eq_left_of_eq_true _ _ <| eq_true h2, ite_eq_left_of_eq_true _ _ <| eq_true (by linarith)]
    simp only [Finset.prod_insert (by decide : (967 : ℕ) ∉ ({9973} : Finset ℕ)), Finset.prod_singleton,
      cex_g967, cex_g9973]
    exact le_trans (le_of_eq (by norm_num)) (cex_ratio K hK 4 967 u (by norm_num) hu1 h2 l967)
  rw [ite_eq_right_of_eq_false _ _ <| eq_false (by linarith)]
  rcases le_or_gt u 9973 with h3 | h3
  · rw [ite_eq_left_of_eq_true _ _ <| eq_true h3]
    simp only [Finset.prod_singleton, cex_g9973]
    exact le_trans (le_of_eq (by norm_num)) (cex_ratio K hK 3 9973 u (by norm_num) hu1 h3 l9973)
  rw [ite_eq_right_of_eq_false _ _ <| eq_false (by linarith)]
  simp only [Finset.prod_empty]
  exact cex_ratio K hK 1 u u (by norm_num) hu1 le_rfl lz

theorem cex_h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
    bjsF306 n s ≤ 2 * exp 2 * cexC n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s := by
  intro n hn s hs
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : n = 1 := by omega
    subst h1
    have := display18_one306 s (by rcases hs with h | h <;> linarith [h.2])
    simpa using this
  · have hc : cexC n = 0.9607 := by simp [cexC]; omega
    rw [hc]; exact leaf306_lemma8 n h s hs


/-! Helpers for cex_f3_le_1124, burst-20261127 S1. The bounds used: (4 - t)/(t - 1) ≤
(4 - t)(5 - t)/3 for 2 ≤ t ≤ 4, chord of 1/(t - 1), and 1/u ≤ (6 - u)/8 for 2 ≤ u ≤ 4, chord of
1/u; the resulting polynomial integral is 71/180. AI wrote the Lean code. -/

section F3C
open MeasureTheory

theorem f3c_f1_eq (t : ℝ) : bjsF306 1 t = if t ≤ 3 then (3 - t) / t else 0 := by
  rw [bjsF306.eq_2]

theorem f3c_f2_eq (u : ℝ) : bjsF306 2 u = (∫ t in Set.Ioi u, bjsF306 1 (t - 1)) / u := by
  rw [show (2:ℕ) = 0 + 2 from rfl, bjsF306.eq_3]
  simp only [show ¬ Odd (0+2) by decide, false_and, ite_false]

theorem f3c_f3_eq : bjsF306 3 1 = ∫ t in Set.Ioi (3:ℝ), bjsF306 2 (t - 1) := by
  rw [show (3:ℕ) = 1 + 2 from rfl, bjsF306.eq_3]
  simp only [show Odd (1+2) by decide, true_and, show (1:ℝ) ≤ 3 by norm_num, ite_true, div_one]

theorem f3c_f1_le (t : ℝ) (h2 : 2 ≤ t) (h4 : t ≤ 4) :
    bjsF306 1 (t - 1) ≤ (4 - t) * (5 - t) / 3 := by
  rw [f3c_f1_eq, if_pos (by linarith)]
  have ht : 0 < t - 1 := by linarith
  rw [div_le_iff₀ ht]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h4)]

theorem f3c_f1_zero (t : ℝ) (h4 : 4 < t) : bjsF306 1 (t - 1) = 0 := by
  rw [f3c_f1_eq, if_neg (by linarith)]

theorem f3c_inner_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => -((4 - x) ^ 2 / 2 + (4 - x) ^ 3 / 3) / 3) ((4 - t) * (5 - t) / 3) t := by
  have h1 := ((hasDerivAt_id t).const_sub 4).pow 2
  have h2 := ((hasDerivAt_id t).const_sub 4).pow 3
  have := (((h1.div_const 2).add (h2.div_const 3)).neg).div_const 3
  convert this using 1
  · funext x; simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply, id]
  · simp only [id]; push_cast; ring

theorem f3c_inner (u : ℝ) (h2 : 2 ≤ u) (h4 : u ≤ 4) :
    ∫ t in Set.Ioi u, bjsF306 1 (t - 1) ≤ ((4 - u) ^ 2 / 2 + (4 - u) ^ 3 / 3) / 3 := by
  have hpc : Continuous (fun t : ℝ => (4 - t) * (5 - t) / 3) := by fun_prop
  have hint : Integrable ((Set.Ioc u 4).indicator (fun t : ℝ => (4 - t) * (5 - t) / 3))
      (volume.restrict (Set.Ioi u)) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      ((hpc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)).restrict
  have h0 : 0 ≤ᵐ[volume.restrict (Set.Ioi u)] (fun t => bjsF306 1 (t - 1)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    exact leaf306_fn_nonneg 1 (t - 1) (Or.inl ⟨odd_one, by simp at ht; linarith⟩)
  have hle : (fun t => bjsF306 1 (t - 1)) ≤ᵐ[volume.restrict (Set.Ioi u)]
      (Set.Ioc u 4).indicator (fun t : ℝ => (4 - t) * (5 - t) / 3) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    simp only [Set.mem_Ioi] at ht
    by_cases ht4 : t ≤ 4
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc u 4 from ⟨ht, ht4⟩)]
      exact f3c_f1_le t (by linarith) ht4
    · show bjsF306 1 (t - 1) ≤ _
      rw [Set.indicator_of_notMem (fun h => ht4 h.2), f3c_f1_zero t (by linarith)]
  refine (integral_mono_of_nonneg h0 hint hle).trans (le_of_eq ?_)
  rw [setIntegral_indicator measurableSet_Ioc,
    show Set.Ioi u ∩ Set.Ioc u 4 = Set.Ioc u 4 from Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le h4,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => f3c_inner_deriv t)
      (hpc.intervalIntegrable _ _)]
  ring


theorem f3c_f2_le (t : ℝ) (h3 : 3 < t) (h5 : t ≤ 5) :
    bjsF306 2 (t - 1) ≤ ((5 - t) ^ 2 / 2 + (5 - t) ^ 3 / 3) / 3 * (7 - t) / 8 := by
  rw [f3c_f2_eq]
  have hI := f3c_inner (t - 1) (by linarith) (by linarith)
  rw [show 4 - (t - 1) = 5 - t by ring] at hI
  have hu : 0 < t - 1 := by linarith
  rw [div_le_iff₀ hu]
  have hA : 0 ≤ ((5 - t) ^ 2 / 2 + (5 - t) ^ 3 / 3) / 3 := by
    have : 0 ≤ 5 - t := by linarith
    positivity
  have hq : 0 ≤ (7 - t) * (t - 1) - 8 := by nlinarith
  nlinarith [mul_nonneg hA hq]

theorem f3c_f2_zero (t : ℝ) (h5 : 5 < t) : bjsF306 2 (t - 1) = 0 := by
  rw [f3c_f2_eq, setIntegral_eq_zero_of_forall_eq_zero
    (fun x hx => f3c_f1_zero x (by simp only [Set.mem_Ioi] at hx; linarith)), zero_div]

theorem f3c_outer_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => -((5 - x) ^ 3 / 3 + 7 * (5 - x) ^ 4 / 24 + (5 - x) ^ 5 / 15) / 24)
      (((5 - t) ^ 2 / 2 + (5 - t) ^ 3 / 3) / 3 * (7 - t) / 8) t := by
  have h3 := ((hasDerivAt_id t).const_sub 5).pow 3
  have h4 := (((hasDerivAt_id t).const_sub 5).pow 4).const_mul 7
  have h5 := ((hasDerivAt_id t).const_sub 5).pow 5
  have := ((((h3.div_const 3).add (h4.div_const 24)).add (h5.div_const 15)).neg).div_const 24
  convert this using 1
  · funext x; simp only [Pi.add_apply, Pi.neg_apply, Pi.pow_apply, id]
  · simp only [id]; push_cast; ring

theorem f3c_main : bjsF306 3 1 ≤ 2 / 5 := by
  rw [f3c_f3_eq]
  set B : ℝ → ℝ := fun t => ((5 - t) ^ 2 / 2 + (5 - t) ^ 3 / 3) / 3 * (7 - t) / 8 with hB
  have hpc : Continuous B := by rw [hB]; fun_prop
  have hint : Integrable ((Set.Ioc 3 5).indicator B) (volume.restrict (Set.Ioi (3:ℝ))) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      ((hpc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)).restrict
  have h0 : 0 ≤ᵐ[volume.restrict (Set.Ioi (3:ℝ))] (fun t => bjsF306 2 (t - 1)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    exact leaf306_fn_nonneg 2 (t - 1) (Or.inr ⟨even_two, by simp at ht; linarith⟩)
  have hle : (fun t => bjsF306 2 (t - 1)) ≤ᵐ[volume.restrict (Set.Ioi (3:ℝ))]
      (Set.Ioc 3 5).indicator B := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    simp only [Set.mem_Ioi] at ht
    show bjsF306 2 (t - 1) ≤ _
    by_cases ht5 : t ≤ 5
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 3 5 from ⟨ht, ht5⟩)]
      exact f3c_f2_le t ht ht5
    · rw [Set.indicator_of_notMem (fun h => ht5 h.2), f3c_f2_zero t (by linarith)]
  refine (integral_mono_of_nonneg h0 hint hle).trans (le_of_eq_of_le ?_ (show (71:ℝ) / 180 ≤ 2 / 5 by norm_num))
  rw [setIntegral_indicator measurableSet_Ioc,
    show Set.Ioi (3:ℝ) ∩ Set.Ioc 3 5 = Set.Ioc 3 5 from Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by norm_num : (3:ℝ) ≤ 5),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => f3c_outer_deriv t)
      (hpc.intervalIntegrable _ _)]
  norm_num

end F3C

/-- BJS displays 15 to 17, page 6, the value f_3(1) of the functions f_n of the linear sieve,
f_3(1) = integral over t > 3 of f_2(t - 1), about 0.2936 by Simpson's rule, see
notes/burst-20261122/Cai2002-lemma11stepsplit.md, where an independent falsifier found 0.293636.
Only the bound 2/5 is needed. Class MEDIUM: two nested integrals of elementary functions.
PROVED in burst-20261127 S1 through f3c_main, which bounds f_3(1) by 71/180. -/
theorem cex_f3_le_1124 : bjsF306 3 1 ≤ 2 / 5 := f3c_main

/-- leaf306_lemma11_step of Split306Theorem6.lean, BJS Lemma 11 for n ≥ 2 with the one parameter
display 29, is FALSE given f_3(1) ≤ 2/5: at n = 3, z = D = 10 ^ 12, P = {47, 967, 9973},
ε = 1/2000, K = 1 + 1/4000, c = cexC, the left side is at least V z / 2 with V z = 1/7, and the
right side is at most V z times 2/5 + ε τ_3 with τ_3 ≤ 100. With cex_f3_le_1124 this is a
refutation; see leaf306_lemma11_step_false_1127. -/
theorem leaf306_lemma11_step_refuted_1124 (hf3 : bjsF306 3 1 ≤ 2 / 5) :
    ¬ (∀ (P : Set ℕ) (_ : ∀ p ∈ P, p.Prime) (z : ℝ) (_ : 2 ≤ z)
      (g : ArithmeticFunction ℝ) (_ : g.IsMultiplicative) (_ : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (ε : ℝ) (_ : 0 < ε) (K : ℝ) (_ : 1 < K) (_ : K < 1 + ε)
      (_ : ∀ u : ℝ, 1 < u → u < z →
        ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter (fun p : ℕ => u ≤ (p : ℝ)),
          (1 - g p)⁻¹ ≤ K * (log z / log u))
      (c : ℕ → ℝ) (_ : ∀ n, 0 < c n)
      (_ : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
        bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
      (n : ℕ) (_ : 2 ≤ n) (D : ℝ) (_ : 0 < D)
      (_ : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)),
      rosserT306 P g z D n ≤
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (bjsF306 n (log D / log z) +
            ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z))) := by
  intro H
  have hs1 : log ((10 : ℝ) ^ 12) / log ((10 : ℝ) ^ 12) = 1 :=
    div_self (log_pos (by norm_num)).ne'
  have hgp : ∀ p ∈ ({47, 967, 9973} : Set ℕ), 0 ≤ ArithmeticFunction.prodPrimeFactors cexGv p ∧
      ArithmeticFunction.prodPrimeFactors cexGv p < 1 := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · rw [cex_g47]; norm_num
    · rw [cex_g967]; norm_num
    · rw [cex_g9973]; norm_num
  have hP : ∀ p ∈ ({47, 967, 9973} : Set ℕ), p.Prime := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    exacts [p47, p967, p9973]
  have hc : ∀ n, 0 < cexC n := fun n => by unfold cexC; split_ifs <;> norm_num
  have h := H {47, 967, 9973} hP ((10 : ℝ) ^ 12) (by norm_num)
    (ArithmeticFunction.prodPrimeFactors cexGv) (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _)
    hgp (1 / 2000) (by norm_num) (1 + 1 / 4000) (by norm_num) (by norm_num)
    (cex_h29 _ (by norm_num)) cexC hc cex_h18 3 (by norm_num) ((10 : ℝ) ^ 12) (by norm_num)
    (Or.inl ⟨by decide, hs1.ge⟩)
  rw [hs1, cex_V, mul_assoc _ (exp 2), lemma11step_exp_hSieve_one] at h
  have hT := cex_T
  have ht := tau3_cex (1 / 2000) (by norm_num) (by norm_num)
  nlinarith

/-- leaf306_lemma11_step of Split306Theorem6.lean is FALSE as stated: the refutation
leaf306_lemma11_step_refuted_1124 with its numerical input cex_f3_le_1124 now PROVED.
burst-20261127 S1. -/
theorem leaf306_lemma11_step_false_1127 :
    ¬ (∀ (P : Set ℕ) (_ : ∀ p ∈ P, p.Prime) (z : ℝ) (_ : 2 ≤ z)
      (g : ArithmeticFunction ℝ) (_ : g.IsMultiplicative) (_ : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (ε : ℝ) (_ : 0 < ε) (K : ℝ) (_ : 1 < K) (_ : K < 1 + ε)
      (_ : ∀ u : ℝ, 1 < u → u < z →
        ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter (fun p : ℕ => u ≤ (p : ℝ)),
          (1 - g p)⁻¹ ≤ K * (log z / log u))
      (c : ℕ → ℝ) (_ : ∀ n, 0 < c n)
      (_ : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
        bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
      (n : ℕ) (_ : 2 ≤ n) (D : ℝ) (_ : 0 < D)
      (_ : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)),
      rosserT306 P g z D n ≤
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (bjsF306 n (log D / log z) +
            ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z))) :=
  leaf306_lemma11_step_refuted_1124 cex_f3_le_1124

/-- leaf306_lemma11 of Split306Theorem6.lean, BJS Lemma 11 with display 29 at the top end z
only, is FALSE as stated: its case n = 3 is the refuted leaf306_lemma11_step. So
tau_T_odd_bound306 and tau_T_even_bound306, which call it, are CONDITIONAL ON a false statement.
burst-20261127 S1. -/
theorem leaf306_lemma11_false_1127 :
    ¬ (∀ (P : Set ℕ) (_ : ∀ p ∈ P, p.Prime) (z : ℝ) (_ : 2 ≤ z)
      (g : ArithmeticFunction ℝ) (_ : g.IsMultiplicative) (_ : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (ε : ℝ) (_ : 0 < ε) (K : ℝ) (_ : 1 < K) (_ : K < 1 + ε)
      (_ : ∀ u : ℝ, 1 < u → u < z →
        ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter (fun p : ℕ => u ≤ (p : ℝ)),
          (1 - g p)⁻¹ ≤ K * (log z / log u))
      (c : ℕ → ℝ) (_ : ∀ n, 0 < c n)
      (_ : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
        bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
      (n : ℕ) (_ : 1 ≤ n) (D : ℝ) (_ : 0 < D)
      (_ : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z)),
      rosserT306 P g z D n ≤
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (bjsF306 n (log D / log z) +
            ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z))) := by
  intro H
  exact leaf306_lemma11_step_false_1127
    (fun P hP z hz g hg hgp ε hε K hK1 hKε h29 c hc h18 n hn D hD0 hs =>
      H P hP z hz g hg hgp ε hε K hK1 hKε h29 c hc h18 n (by omega) D hD0 hs)

end Refute1124
end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.Refute1124.xi_le5
#print axioms LeanLab.Cai2002.Refute1124.exp_le4
#print axioms LeanLab.Cai2002.Refute1124.tau2_cex
#print axioms LeanLab.Cai2002.Refute1124.tau3_cex
#print axioms LeanLab.Cai2002.Refute1124.cexGv_nonneg
#print axioms LeanLab.Cai2002.Refute1124.cex_g_prime
#print axioms LeanLab.Cai2002.Refute1124.cex_g_nonneg
#print axioms LeanLab.Cai2002.Refute1124.p47
#print axioms LeanLab.Cai2002.Refute1124.p967
#print axioms LeanLab.Cai2002.Refute1124.p9973
#print axioms LeanLab.Cai2002.Refute1124.cex_S
#print axioms LeanLab.Cai2002.Refute1124.cex_S47
#print axioms LeanLab.Cai2002.Refute1124.cex_pf
#print axioms LeanLab.Cai2002.Refute1124.cex_minFac
#print axioms LeanLab.Cai2002.Refute1124.cex_g47
#print axioms LeanLab.Cai2002.Refute1124.cex_g967
#print axioms LeanLab.Cai2002.Refute1124.cex_g9973
#print axioms LeanLab.Cai2002.Refute1124.cex_V
#print axioms LeanLab.Cai2002.Refute1124.cex_T
#print axioms LeanLab.Cai2002.Refute1124.cex_ratio
#print axioms LeanLab.Cai2002.Refute1124.cex_h29
#print axioms LeanLab.Cai2002.Refute1124.cex_h18
#print axioms LeanLab.Cai2002.Refute1124.cex_f3_le_1124
#print axioms LeanLab.Cai2002.Refute1124.leaf306_lemma11_step_refuted_1124
#print axioms LeanLab.Cai2002.Refute1124.f3c_main
#print axioms LeanLab.Cai2002.Refute1124.leaf306_lemma11_step_false_1127
#print axioms LeanLab.Cai2002.Refute1124.leaf306_lemma11_false_1127
