/-
Johnston and Starichkova, P0019, arXiv 2208.01229v3, page 3 and page 13.
SPLIT of sifted_count_lower_v3 from SPLIT_sieve_positive_v3.lean, ROUTE BURST S98 burst-20261122.
Page 13: Theorem 4.2 gives S(A, P(z)) > 38 U_N N / log^2 N if k1 < Kδ(x1) and
S(A, P(z)) > 5 U_N N / log^2 N if k1 ≥ Kδ(x1), z = N^(1/40), all even N ≥ exp(exp 7.9).
Page 3: U_N = 2 e^(-γ) prod_{p>2} (1 - 1/(p-1)^2) prod_{p>2, p | N} (p-1)/(p-2), and each
factor (p-1)/(p-2) is at least 1, so U_N ≥ 2 e^(-γ) C_2 with C_2 the twin prime constant.
The final constant: 5 * 2 * 0.56145 * 0.66016 = 3.70646 > 3.7, proved below by linarith.
AI wrote this Lean code.
-/
import LeanLab.JohnstonStarichkova.SPLIT_sieve_positive_v3
import LeanLab.JohnstonStarichkova.P2M_twin_prime_tail_ge

namespace LeanLab.JohnstonStarichkova
open LeanLab.AlmostPrimes

/-
Numerics: e^(-γ) = 0.5614594836 with γ = 0.5772156649, margin 9.5e-6 over 0.56145.
-/

private lemma eulerSeq_succ_le_k7q2 (k : ℕ) :
    (fun k : ℕ => (harmonic (k + 8) : ℝ) - Real.log ((k + 8 : ℕ) : ℝ) -
      1 / (2 * ((k + 8 : ℕ) : ℝ)) + 1 / (12 * ((k + 8 : ℕ) : ℝ) ^ 2)) (k + 1) ≤
    (fun k : ℕ => (harmonic (k + 8) : ℝ) - Real.log ((k + 8 : ℕ) : ℝ) -
      1 / (2 * ((k + 8 : ℕ) : ℝ)) + 1 / (12 * ((k + 8 : ℕ) : ℝ) ^ 2)) k := by
  dsimp only
  set m : ℕ := k + 8
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hcast : ((k + 1 + 8 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    have : k + 1 + 8 = m + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have hharm : (harmonic (k + 1 + 8) : ℝ) = (harmonic m : ℝ) + 1 / ((m : ℝ) + 1) := by
    have : k + 1 + 8 = m + 1 := by omega
    rw [this, harmonic_succ]
    push_cast
    ring
  rw [hharm, hcast]
  set x : ℝ := 1 / (2 * (m : ℝ) + 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one h2m1_pos]
    linarith
  have hlog_step := Real.sum_range_le_log_div hx0 hx1 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hlog_step
  norm_num at hlog_step
  have hx_ratio : (1 + x) / (1 - x) = ((m : ℝ) + 1) / (m : ℝ) := by
    have hsub : 1 - x ≠ 0 := by linarith
    dsimp [x]
    field_simp
    ring
  rw [hx_ratio, Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog_step
  have halg :
      (1 / ((m : ℝ) + 1) - 1 / (2 * ((m : ℝ) + 1)) + 1 / (12 * ((m : ℝ) + 1) ^ 2) +
          1 / (2 * (m : ℝ)) - 1 / (12 * (m : ℝ) ^ 2)) ≤
        2 * (x + x ^ 3 / 3) := by
    rw [← sub_nonneg]
    have hid :
        2 * (x + x ^ 3 / 3) -
            (1 / ((m : ℝ) + 1) - 1 / (2 * ((m : ℝ) + 1)) + 1 / (12 * ((m : ℝ) + 1) ^ 2) +
              1 / (2 * (m : ℝ)) - 1 / (12 * (m : ℝ) ^ 2)) =
          (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) /
            (12 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) ^ 3) := by
      dsimp [x]
      field_simp
      ring
    rw [hid]
    positivity
  linarith

private lemma eulerSeq_antitone_k7q2 :
    Antitone (fun k : ℕ => (harmonic (k + 8) : ℝ) - Real.log ((k + 8 : ℕ) : ℝ) -
      1 / (2 * ((k + 8 : ℕ) : ℝ)) + 1 / (12 * ((k + 8 : ℕ) : ℝ) ^ 2)) :=
  antitone_nat_of_succ_le eulerSeq_succ_le_k7q2

private lemma eulerSeq_tendsto_k7q2 :
    Filter.Tendsto (fun k : ℕ => (harmonic (k + 8) : ℝ) - Real.log ((k + 8 : ℕ) : ℝ) -
      1 / (2 * ((k + 8 : ℕ) : ℝ)) + 1 / (12 * ((k + 8 : ℕ) : ℝ) ^ 2))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have h1 : Filter.Tendsto (fun k : ℕ => (harmonic (k + 8) : ℝ) - Real.log ((k + 8 : ℕ) : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 8)
  have h_nat : Filter.Tendsto (fun k : ℕ => ((k + 8 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
     tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 8)
  have h2 : Filter.Tendsto (fun k : ℕ => 1 / (2 * ((k + 8 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    have h2' : Filter.Tendsto (fun x : ℝ => (2 * x)⁻¹) Filter.atTop (nhds 0) :=
      Filter.Tendsto.inv_tendsto_atTop
        (Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < 2 by norm_num) Filter.tendsto_id)
    have h2'' : Filter.Tendsto (fun x : ℝ => 1 / (2 * x)) Filter.atTop (nhds 0) := by
      simpa only [one_div] using h2'
    exact h2''.comp h_nat
  have h3 : Filter.Tendsto (fun k : ℕ => 1 / (12 * ((k + 8 : ℕ) : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    have h3' : Filter.Tendsto (fun x : ℝ => (12 * x ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      Filter.Tendsto.inv_tendsto_atTop
        (Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < 12 by norm_num)
          (Filter.tendsto_pow_atTop (by norm_num)))
    have h3'' : Filter.Tendsto (fun x : ℝ => 1 / (12 * x ^ 2)) Filter.atTop (nhds 0) := by
      simpa only [one_div] using h3'
    exact h3''.comp h_nat
  have h123 : Filter.Tendsto (fun k : ℕ => (harmonic (k + 8) : ℝ) - Real.log ((k + 8 : ℕ) : ℝ) -
      1 / (2 * ((k + 8 : ℕ) : ℝ)) + 1 / (12 * ((k + 8 : ℕ) : ℝ) ^ 2)) Filter.atTop
      (nhds ((Real.eulerMascheroniConstant - 0) + 0)) :=
    (h1.sub h2).add h3
  simpa only [sub_zero, add_zero] using h123

private lemma eulerSeq_zero_lt_k7q2 :
    (fun k : ℕ => (harmonic (k + 8) : ℝ) - Real.log ((k + 8 : ℕ) : ℝ) -
      1 / (2 * ((k + 8 : ℕ) : ℝ)) + 1 / (12 * ((k + 8 : ℕ) : ℝ) ^ 2)) 0 < (0.57722 : ℝ) := by
  dsimp only
  have h8 : (harmonic 8 : ℝ) = 761 / 280 := by
    norm_num [harmonic_succ, harmonic_zero]
  have hlog8 : Real.log ((0 + 8 : ℕ) : ℝ) = 3 * Real.log 2 := by
    have : ((0 + 8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  rw [show (0 + 8 : ℕ) = 8 from rfl] at hlog8 ⊢
  rw [h8, hlog8]
  have hlog2 := Real.log_two_gt_d9
  linarith

private lemma twin_prime_partial_eq_k7q2 :
    ∏ x ∈ (Finset.range 51).subtype (fun p : ℕ => p.Prime ∧ 2 < p),
      (1 - 1 / ((((x : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) : ℝ) - 1) ^ 2) =
    ∏ n ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ),
      (1 - 1 / (((n : ℕ) : ℝ) - 1) ^ 2) := by
  have hf : (Finset.range 51).filter (fun p : ℕ => p.Prime ∧ 2 < p) =
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ) := by
    decide +kernel
  rw [← hf, ← Finset.subtype_map, Finset.prod_map]
  rfl

private lemma twin_prime_partial_ge_k7q2 : (0.6627822807 : ℝ) ≤ ∏ n ∈
    ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ),
    (1 - 1 / (((n : ℕ) : ℝ) - 1) ^ 2) := by
  rw [Finset.prod_eq_multiset_prod]
  simp only [Finset.insert_val, Finset.singleton_val]
  norm_num

private lemma twin_prime_tail_multipliable_local_k7q2 :
    Multipliable (fun x : ((((Finset.range 51).subtype (fun p : ℕ => p.Prime ∧ 2 < p) :
        Finset {p : ℕ // p.Prime ∧ 2 < p}) : Set {p : ℕ // p.Prime ∧ 2 < p})ᶜ :
        Set {p : ℕ // p.Prime ∧ 2 < p}) =>
      (1 - 1 / ((((x : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) : ℝ) - 1) ^ 2)) := by
  let f : ((((Finset.range 51).subtype (fun p : ℕ => p.Prime ∧ 2 < p) :
      Finset {p : ℕ // p.Prime ∧ 2 < p}) : Set {p : ℕ // p.Prime ∧ 2 < p})ᶜ :
      Set {p : ℕ // p.Prime ∧ 2 < p}) → ℝ :=
    fun x => -(1 / ((((x : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) : ℝ) - 1) ^ 2)
  have hinj : Function.Injective (fun x :
      ((((Finset.range 51).subtype (fun p : ℕ => p.Prime ∧ 2 < p) :
        Finset {p : ℕ // p.Prime ∧ 2 < p}) : Set {p : ℕ // p.Prime ∧ 2 < p})ᶜ :
        Set {p : ℕ // p.Prime ∧ 2 < p}) =>
      (((x : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) - 1)) := by
    intro x y hxy
    dsimp only at hxy
    have hx2 : 2 < ((x : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) := x.1.2.2
    have hy2 : 2 < ((y : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) := y.1.2.2
    have hval : ((x : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) =
        ((y : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) := by omega
    exact Subtype.ext (Subtype.ext hval)
  have hsum_nat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by simp [one_div]
  have hsum_comp : Summable (fun x :
      ((((Finset.range 51).subtype (fun p : ℕ => p.Prime ∧ 2 < p) :
        Finset {p : ℕ // p.Prime ∧ 2 < p}) : Set {p : ℕ // p.Prime ∧ 2 < p})ᶜ :
        Set {p : ℕ // p.Prime ∧ 2 < p}) =>
      1 / ((((x : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) - 1 : ℕ) : ℝ) ^ 2) :=
    hsum_nat.comp_injective hinj
  have hsum_pos : Summable (fun x => -f x) := by
    refine hsum_comp.congr fun x => ?_
    have hx1 : 1 ≤ ((x : {p : ℕ // p.Prime ∧ 2 < p}) : ℕ) := by
      have := x.1.2.2; omega
    simp [f, Nat.cast_sub hx1]
  have hf : Summable f := by
    simpa using hsum_pos.neg
  simpa [f, sub_eq_add_neg] using Real.multipliable_one_add_of_summable hf

/-- LEAF: P0019 v3 page 3 constant in U_N: e^(-γ) > 0.56145, γ the Euler constant
0.5772156649, so e^(-γ) = 0.56145948. Needs γ < 0.577217, sharper than the Mathlib
bound γ < 2/3, via an Euler Maclaurin bound on H_n - log n, then an exp lower
bound. Class HARD. -/
theorem exp_neg_euler_gt : (0.56145 : ℝ) < Real.exp (-Real.eulerMascheroniConstant) := by
  have hγ : Real.eulerMascheroniConstant < (0.57722 : ℝ) :=
    lt_of_le_of_lt (eulerSeq_antitone_k7q2.le_of_tendsto eulerSeq_tendsto_k7q2 0) eulerSeq_zero_lt_k7q2
  have hx := Real.exp_bound' (x := (0.57722 : ℝ)) (by norm_num) (by norm_num) (n := 12)
    (by norm_num)
  have hexp : Real.exp (0.57722 : ℝ) < 1 / 0.56145 := by
    refine lt_of_le_of_lt hx ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have h1 : Real.exp (-(0.57722 : ℝ)) < Real.exp (-Real.eulerMascheroniConstant) :=
    Real.exp_lt_exp.mpr (by linarith)
  have h2 : (0.56145 : ℝ) < Real.exp (-(0.57722 : ℝ)) := by
    rw [Real.exp_neg]
    have hp := Real.exp_pos (0.57722 : ℝ)
    rw [lt_inv_comm₀ (by norm_num) hp]
    calc Real.exp 0.57722 < 1 / 0.56145 := hexp
      _ = (0.56145 : ℝ)⁻¹ := by norm_num
  linarith

/-
Numerics: C_2 = 0.6601618158; partial product over 2 < p < 10^4 is about 0.66017,
tail factor prod_{p ≥ 10^4} (1 - 1/(p-1)^2) ≥ 1 - 1.1e-5. Margin 1.8e-6 over 0.66016.
-/
/-- LEAF: P0019 v3 page 3, the twin prime constant inside U_N:
C_2 = prod over primes p > 2 of (1 - 1/(p-1)^2) = 0.66016181... exceeds 0.66016.
Finite partial product plus an explicit tail bound. Class HARD. -/
theorem twin_prime_const_gt :
    (0.66016 : ℝ) < ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
  have h := Multipliable.tprod_mul_tprod_compl
    (f := fun p : {p : ℕ // p.Prime ∧ 2 < p} => (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2))
    (Finset.multipliable _ _) twin_prime_tail_multipliable_local_k7q2
  rw [← h, Finset.tprod_subtype' _ (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)), twin_prime_partial_eq_k7q2]
  have ht := LeanLab.P2M.TwinPrimeTailGe.solution
  have hval := twin_prime_partial_ge_k7q2
  calc (0.66016 : ℝ) < 0.6627822807 * 0.996044 := by norm_num
    _ ≤ _ := mul_le_mul hval ht (by norm_num) (le_trans (by norm_num) hval)

/-
Numerics: at N = exp(exp 7.9), log N ≈ 2697.3; the bound 5 U N / log^2 N with
U = 2 e^(-γ) C_2 ≈ 0.74131 is about 5.1e-7 N, positive and huge.
-/

private lemma sifted_rough_iff_cutoff_k7q2 {N p : ℕ} (hN : 0 < N) :
    (∀ q : ℕ, q.Prime → q ∣ N - p → N ≤ q ^ 40) ↔
    (∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 40) → ¬ q ∣ N - p) := by
  constructor
  · intro H q hq hlt hdvd
    have hnat : N ≤ q ^ 40 := H q hq hdvd
    have hle0 : (N : ℝ) ≤ ((q ^ 40 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hle : (N : ℝ) ≤ (q : ℝ) ^ 40 := by simpa [Nat.cast_pow] using hle0
    have hlt40 : (q : ℝ) ^ 40 < ((N : ℝ) ^ ((1 : ℝ) / 40)) ^ (40 : ℕ) := by
      exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have hpow : ((N : ℝ) ^ ((1 : ℝ) / 40)) ^ (40 : ℕ) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (N : ℝ))]
      norm_num
    rw [hpow] at hlt40
    linarith
  · intro H q hq hdvd
    by_contra hcon
    have hnat : q ^ 40 < N := not_le.mp hcon
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    have hq40_0 : ((q ^ 40 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hnat
    have hq40 : (q : ℝ) ^ 40 < (N : ℝ) := by simpa [Nat.cast_pow] using hq40_0
    have hroot : ((q : ℝ) ^ 40) ^ ((1 : ℝ) / 40) < (N : ℝ) ^ ((1 : ℝ) / 40) := by
      exact Real.rpow_lt_rpow (by positivity) hq40 (by norm_num)
    have hq_eq : ((q : ℝ) ^ 40) ^ ((1 : ℝ) / 40) = (q : ℝ) := by
      rw [← Real.rpow_natCast (q : ℝ) 40, ← Real.rpow_mul hqpos.le]
      norm_num
    rw [hq_eq] at hroot
    exact H q hq hroot hdvd

private lemma sifted_ncard_eq_card_k7q2 (N : ℕ) (T : Finset ℕ)
    (hT : ∀ p : ℕ, p ∈ T ↔ p.Prime ∧ p < N ∧ ¬ p ∣ N ∧
      ∀ q : ℕ, q.Prime → q ∣ N - p → N ≤ q ^ 40) :
    (({p : ℕ | p.Prime ∧ p < N ∧ ¬ p ∣ N ∧
        ∀ q : ℕ, q.Prime → q ∣ N - p → N ≤ q ^ 40} : Set ℕ).ncard : ℝ) = (T.card : ℝ) := by
  have hset : ({p : ℕ | p.Prime ∧ p < N ∧ ¬ p ∣ N ∧
      ∀ q : ℕ, q.Prime → q ∣ N - p → N ≤ q ^ 40} : Set ℕ) = (T : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact (hT p).symm
  rw [hset, Set.ncard_coe_finset]

/-- LEAF: P0019 v3 page 13, proof of Theorem 1.3: Theorem 4.2 with (4.6), u0 = 400,
δ = 1.3, α = 0.25, M = 40 gives S(A, P(z)) > 5 U_N N / log^2 N in both cases on k1,
z = N^(1/40), even N ≥ exp(exp 7.9); with U_N ≥ 2 e^(-γ) C_2 from page 3 and S
counting primes p < N, p ∤ N, every prime q | N - p having q^40 ≥ N. Class HARD. -/
theorem sifted_count_lower_UN (N : ℕ) (hN : Even N) (hX : Real.exp (Real.exp 7.9) ≤ N) :
    5 * (2 * Real.exp (-Real.eulerMascheroniConstant) *
        ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)) *
        (N : ℝ) / Real.log N ^ 2 <
      (({p : ℕ | p.Prime ∧ p < N ∧ ¬ p ∣ N ∧
        ∀ q : ℕ, q.Prime → q ∣ N - p → N ≤ q ^ 40} : Set ℕ).ncard : ℝ) := by
  sorry

theorem sifted_count_lower_v3_split (N : ℕ) (hN : Even N) (hX : Real.exp (Real.exp 7.9) ≤ N) :
    3.7 * (N : ℝ) / Real.log N ^ 2 <
      (({p : ℕ | p.Prime ∧ p < N ∧ ¬ p ∣ N ∧
        ∀ q : ℕ, q.Prime → q ∣ N - p → N ≤ q ^ 40} : Set ℕ).ncard : ℝ) := by
  refine lt_trans ?_ (sifted_count_lower_UN N hN hX)
  have he := exp_neg_euler_gt
  have hc := twin_prime_const_gt
  set E := Real.exp (-Real.eulerMascheroniConstant)
  set C := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hX
  have hN1 : (1 : ℝ) < N := by
    refine lt_of_lt_of_le ?_ hX
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (Real.exp_pos _)
  have hL : 0 < Real.log N := Real.log_pos hN1
  have hEC : (0.56145 : ℝ) * 0.66016 < E * C := by
    have : (0.56145 : ℝ) * 0.66016 < E * 0.66016 := by nlinarith
    have h2 : E * 0.66016 < E * C := by
      have : 0 < E := Real.exp_pos _
      nlinarith
    linarith
  have hk : (3.7 : ℝ) < 5 * (2 * E * C) := by nlinarith
  have hpos : 0 < (N : ℝ) / Real.log N ^ 2 := by positivity
  have := mul_lt_mul_of_pos_right hk hpos
  calc 3.7 * (N : ℝ) / Real.log N ^ 2 = 3.7 * ((N : ℝ) / Real.log N ^ 2) := by ring
    _ < 5 * (2 * E * C) * ((N : ℝ) / Real.log N ^ 2) := this
    _ = 5 * (2 * E * C) * (N : ℝ) / Real.log N ^ 2 := by ring

end LeanLab.JohnstonStarichkova
