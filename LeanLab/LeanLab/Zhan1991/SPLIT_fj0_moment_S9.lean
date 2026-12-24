/-
P0068 Zhan 1991, the LEAF `f_j0_moment_311_leaf_S9` of SPLIT_prop1_311_S9.lean, page 266, proof
of Proposition 1, split into three cited LEAFs. Burst 20261124, session S9, unit B-extra-3.
Source: papers/P0068.pdf, journal page 266, pdf page 8, read from the page image.
AI-written Lean code, Claude. Checked only by the Lean kernel. Binary Goldbach is OPEN.

Page 266: for `|t| ≤ 3T₀`, Perron's formula, the shift to `Re w = 0` with Lemma 7, and Cauchy in `v`
give `f₁(1/2+it, χ) ≪ L^{1/2} (∫_{-N}^{N} |L'(1/2+it+iv, χ)|² dv/(1+|v|))^{1/2} + 1`, `χ ≠ χ₀`.
"By Lemma 2 we get"
`Σ_{χ≠χ₀} ∫_{T₁}^{T₁+H} |f₁|² dt ≪ L Σ_{χ≠χ₀} ∫_{T₁}^{T₁+H} dt ∫_{-N}^{N} |L'|² dv/(1+|v|) + qH
≪ L ∫_{-N}^{N} dv/(1+|v|) ∫_{T₁+v}^{T₁+v+H} Σ_{χ≠χ₀} |L'(1/2+it, χ)|² dt ≪ L⁵ qH`.
1. `fj0_pointwise_leaf_S9`: LEAF HARD, the pointwise bound, squared.
2. `moment_swap_leaf_S9`: LEAF MEDIUM, integrating in `t` and exchanging the integrals.
3. `Lk_window_leaf_S9`: LEAF MEDIUM, Lemma 2 on the shifted windows, `χ ≠ χ₀`.
4. `int_inv_one_add_abs_S9`: PROVED, `∫_{-R}^{R} dv/(1+|v|) = 2 log(1+R)`.
5. `fj0_moment_of_leaves_S9`: PROVED from 1, 2, 3, the statement of `f_j0_moment_311_leaf_S9`.
-/
import LeanLab.Zhan1991.SPLIT_prop1_311_S9
import LeanLab.PNTPort.DirichletZF.Growth

namespace LeanLab.Zhan1991
open Finset Real MeasureTheory

noncomputable section

/-- LEAF: page 266, proof of Proposition 1, the pointwise bound before "By Lemma 2", squared:
Perron's formula for `f_{j₀}` with `c = 1/2 + L⁻¹`, `|t| ≤ 3T₀`, the shift of the integral to
`[-iN, iN]` with Lemma 7, and Cauchy in `v` give, for `χ ≠ χ₀`,
`|f_{j₀}(1/2+it, χ)|² ≪ L ∫_{-N}^{N} |L^{(k)}(1/2+it+iv, χ)|² dv/(1+|v|) + 1`, where `k = 1` for
`j₀ = 1`, coefficient `log n`, and `k = 0` for `2 ≤ j₀ ≤ 10`, coefficient `1`, the case the
paper covers by "without loss of generality". Class HARD. -/
theorem fj0_pointwise_leaf_S9 : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → χ ≠ 1 →
      |t| ≤ 3 * T0cut N A lam →
      ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * (Real.log N * (∫ v in Set.Ioc (-(N : ℝ)) N,
            ‖iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
              (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) + 1) := by
  intro c1 c2 c3
  refine ⟨3362, 16, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hC hj hχ ht
  sorry

/-! ### Transplanted from `SwapProof_S9.lean` (unit S9 B-extra-4), whose module imports this one

`SwapProof_S9.lean` proves the Tonelli step of the LEAF `moment_swap_leaf_S9` in full, but it
imports this file, so its proofs cannot be cited here; they are copied below as private helpers,
statements untouched. -/

/-- the translation `∫_{T₁+v}^{T₁+v+H} g = ∫_{T₁}^{T₁+H} g(t+v) dt`. -/
private theorem shift_Ioc_S9 (g : ℝ → ℝ) (T1 H v : ℝ) (hH : 0 ≤ H) :
    ∫ t in Set.Ioc (T1 + v) (T1 + v + H), g t = ∫ t in T1..(T1 + H), g (t + v) := by
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le (by linarith),
    show T1 + H + v = T1 + v + H by ring]

/-- `t ↦ ∫_{-R}^{R} g(t+v) dv/(1+|v|)` is continuous for continuous `g`. -/
private theorem Phi_cont_S9 (g : ℝ → ℝ) (hg : Continuous g) (R : ℝ) :
    Continuous (fun t => ∫ v in (-R)..R, g (t + v) / (1 + |v|)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (hg.comp (by fun_prop)).div (by fun_prop) (fun p => by positivity)

/-- `v ↦ ∫_{T₁}^{T₁+H} g(t+v) dt` is continuous for continuous `g`. -/
private theorem W_cont_S9 (g : ℝ → ℝ) (hg : Continuous g) (T1 H : ℝ) :
    Continuous (fun v => ∫ t in T1..(T1 + H), g (t + v)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hg.comp (by fun_prop)

/-- Tonelli for one character, page 266: the `t` and `v` integrals exchange. -/
private theorem swap_one_S9 (g : ℝ → ℝ) (hg : Continuous g) (R T1 H : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H) :
    ∫ t in Set.Ioc T1 (T1 + H), ∫ v in Set.Ioc (-R) R, g (t + v) / (1 + |v|)
      = ∫ v in Set.Ioc (-R) R, (∫ t in Set.Ioc (T1 + v) (T1 + v + H), g t) / (1 + |v|) := by
  have hF : Continuous (fun p : ℝ × ℝ => g (p.1 + p.2) / (1 + |p.2|)) :=
    (hg.comp (by fun_prop)).div (by fun_prop) (fun p => by positivity)
  have hint : Integrable (Function.uncurry fun t v => g (t + v) / (1 + |v|))
      ((volume.restrict (Set.Ioc T1 (T1 + H))).prod (volume.restrict (Set.Ioc (-R) R))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [integral_integral_swap hint]
  congr 1; funext v
  rw [integral_div, shift_Ioc_S9 g T1 H v hH, intervalIntegral.integral_of_le (by linarith)]

/-- LEAF: page 266, the step from the first to the second line after "By Lemma 2": integrate a
pointwise bound `f_i(t) ≤ K (L ∫_{-R}^{R} g_i(t+v) dv/(1+|v|) + 1)` over `t ∈ (T₁, T₁+H]`, sum over
`i`, and exchange the `t` and `v` integrals, Tonelli for continuous nonnegative integrands on a
bounded box. Class MEDIUM. -/
theorem moment_swap_leaf_S9 {ι : Type*} (s : Finset ι) (f g : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) (hg : ∀ i ∈ s, Continuous (g i))
    (hg0 : ∀ i ∈ s, ∀ t, 0 ≤ g i t) (K L R T1 H : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (h : ∀ i ∈ s, ∀ t ∈ Set.Ioc T1 (T1 + H),
      f i t ≤ K * (L * (∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|)) + 1)) :
    ∑ i ∈ s, ∫ t in Set.Ioc T1 (T1 + H), f i t
      ≤ K * (L * (∫ v in Set.Ioc (-R) R,
          (∑ i ∈ s, ∫ t in Set.Ioc (T1 + v) (T1 + v + H), g i t) / (1 + |v|)) + s.card * H) := by
  have hPc : ∀ i ∈ s, Continuous (fun t => ∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|)) := by
    intro i hi
    have e : (fun t => ∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|)) =
        fun t => ∫ v in (-R)..R, g i (t + v) / (1 + |v|) := by
      funext t; exact (intervalIntegral.integral_of_le (by linarith)).symm
    rw [e]; exact Phi_cont_S9 (g i) (hg i hi) R
  have hvol : volume.real (Set.Ioc T1 (T1 + H)) = H := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have step1 : ∀ i ∈ s, ∫ t in Set.Ioc T1 (T1 + H), f i t ≤
      K * (L * (∫ t in Set.Ioc T1 (T1 + H), ∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|)) + H) := by
    intro i hi
    have hP := hPc i hi
    have hc : Continuous (fun t =>
        K * (L * (∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|)) + 1)) := by fun_prop
    calc ∫ t in Set.Ioc T1 (T1 + H), f i t
        ≤ ∫ t in Set.Ioc T1 (T1 + H),
            K * (L * (∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|)) + 1) :=
          setIntegral_mono_on ((hf i hi).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc (h i hi)
      _ = K * (L * (∫ t in Set.Ioc T1 (T1 + H), ∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|))
            + H) := by
          rw [integral_const_mul, integral_add, integral_const_mul, setIntegral_const, hvol,
            smul_eq_mul, mul_one]
          · exact (continuous_const.mul hP).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          · exact continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hWi : ∀ i ∈ s, Continuous (fun v =>
      (∫ t in Set.Ioc (T1 + v) (T1 + v + H), g i t) / (1 + |v|)) := by
    intro i hi
    have e : (fun v => (∫ t in Set.Ioc (T1 + v) (T1 + v + H), g i t) / (1 + |v|)) =
        fun v => (∫ t in T1..(T1 + H), g i (t + v)) / (1 + |v|) := by
      funext v; rw [shift_Ioc_S9 (g i) T1 H v hH]
    rw [e]
    exact (W_cont_S9 (g i) (hg i hi) T1 H).div (by fun_prop) (fun v => by positivity)
  have key : ∑ i ∈ s, ∫ t in Set.Ioc T1 (T1 + H), ∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|)
      = ∫ v in Set.Ioc (-R) R,
          (∑ i ∈ s, ∫ t in Set.Ioc (T1 + v) (T1 + v + H), g i t) / (1 + |v|) := by
    rw [Finset.sum_congr rfl (fun i hi => swap_one_S9 (g i) (hg i hi) R T1 H hR hH)]
    rw [← integral_finsetSum _ (fun i hi =>
      (hWi i hi).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
    congr 1; funext v; rw [Finset.sum_div]
  calc ∑ i ∈ s, ∫ t in Set.Ioc T1 (T1 + H), f i t
      ≤ ∑ i ∈ s, K * (L * (∫ t in Set.Ioc T1 (T1 + H),
          ∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|)) + H) := Finset.sum_le_sum step1
    _ = K * (L * (∑ i ∈ s, ∫ t in Set.Ioc T1 (T1 + H),
          ∫ v in Set.Ioc (-R) R, g i (t + v) / (1 + |v|)) + s.card * H) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
    _ = _ := by rw [key]


private theorem two_pow_card_sq_le_four_mul_prod (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) :
    (2 : ℕ) ^ (2 * s.card) ≤ 4 * ∏ p ∈ s, p := by
  classical
  have aux : ∀ n, ∀ s : Finset ℕ, s.card = n → (∀ p ∈ s, p.Prime) →
      (2 : ℕ) ^ (2 * s.card) ≤ 4 * ∏ p ∈ s, p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs hp
      by_cases hsmall : s.card ≤ 2
      · have hcard0 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
        rcases hcard0 with h0 | h1 | h2
        · have hs0 : s = ∅ := Finset.card_eq_zero.mp h0
          subst hs0; simp
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
          have hx := hp x (Finset.mem_singleton_self x)
          have hx2 : 2 ≤ x := hx.two_le
          simp only [Finset.card_singleton, Finset.prod_singleton]
          have hpow : (2 : ℕ) ^ (2 * 1) = 4 := by norm_num
          rw [hpow]
          nlinarith
        · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
          have hx := hp x (by simp)
          have hy := hp y (by simp)
          have hx2 : 2 ≤ x := hx.two_le
          have hy2 : 2 ≤ y := hy.two_le
          have hne : x ≠ y := hxy
          have hprod : 6 ≤ x * y := by
            by_cases hx2' : x = 2
            · subst hx2'
              have hy3 : 3 ≤ y := by
                have := hy.two_le
                omega
              nlinarith
            · have hx3 : 3 ≤ x := by omega
              nlinarith
          simp only [Finset.card_pair hxy, Finset.prod_pair hxy]
          norm_num
          nlinarith
      · push Not at hsmall
        have hex : ∃ p ∈ s, 5 ≤ p := by
          by_contra h
          push Not at h
          have hsub : s ⊆ ({2, 3} : Finset ℕ) := by
            intro q hq
            have hqp := hp q hq
            have hq5 := h q hq
            have hq2 := hqp.two_le
            have hq4 : q < 5 := by omega
            interval_cases q
            · simp
            · simp
            · norm_num at hqp
          have hc := Finset.card_le_card hsub
          simp at hc
          omega
        obtain ⟨p, hps, hp5⟩ := hex
        have hcard_erase : (s.erase p).card = n - 1 := by
          rw [Finset.card_erase_of_mem hps, hs]
        have hsub : ∀ q ∈ s.erase p, q.Prime := fun q hq => hp q (Finset.mem_of_mem_erase hq)
        have hih := ih (n - 1) (by omega) (s.erase p) hcard_erase hsub
        have hprod : ∏ q ∈ s, q = p * ∏ q ∈ s.erase p, q := by
          conv_lhs => rw [← Finset.insert_erase hps]
          rw [Finset.prod_insert (Finset.notMem_erase p s)]
        have hcard_eq : s.card = (s.erase p).card + 1 := by
          rw [Finset.card_erase_of_mem hps]; omega
        rw [hprod, hcard_eq]
        -- 2 ^ (2 * ((s.erase p).card + 1)) = 4 * 2 ^ (2 * (s.erase p).card)
        have hpow : (2 : ℕ) ^ (2 * ((s.erase p).card + 1)) =
            4 * (2 : ℕ) ^ (2 * (s.erase p).card) := by
          rw [mul_add, mul_one, pow_add]; ring
        rw [hpow]
        have h4 : 4 * (2 : ℕ) ^ (2 * (s.erase p).card) ≤
            4 * (4 * ∏ q ∈ s.erase p, q) := Nat.mul_le_mul_left 4 hih
        have hstep : 4 * (4 * ∏ q ∈ s.erase p, q) ≤
            4 * (p * ∏ q ∈ s.erase p, q) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_right _ (by omega)
        exact le_trans h4 hstep
  exact aux s.card s rfl hp

private theorem two_pow_card_le_two_mul_sqrt_prod (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) :
    (2 : ℝ) ^ s.card ≤ 2 * Real.sqrt (∏ p ∈ s, p) := by
  have hnat := two_pow_card_sq_le_four_mul_prod s hp
  have hcast : (2 : ℝ) ^ (2 * s.card) ≤ 4 * ((∏ p ∈ s, p : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hcast' : ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := by push_cast; simp
  rw [hcast'] at hcast
  have hP0 : 0 ≤ ∏ p ∈ s, (p : ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hsq : ((2 : ℝ) ^ s.card) ^ 2 ≤ (2 * Real.sqrt (∏ p ∈ s, (p : ℝ))) ^ 2 := by
    have hpow : ((2 : ℝ) ^ s.card) ^ 2 = (2 : ℝ) ^ (2 * s.card) := by
      rw [← pow_mul]; congr 1; ring
    rw [hpow, mul_pow, Real.sq_sqrt hP0]
    norm_num
    linarith
  have hR : 0 ≤ 2 * Real.sqrt (∏ p ∈ s, (p : ℝ)) := by positivity
  have hL : 0 ≤ (2 : ℝ) ^ s.card := by positivity
  have habs := (sq_le_sq.mp hsq)
  simpa only [abs_of_nonneg hL, abs_of_nonneg hR] using habs

private theorem card_divisors_prod_primes (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).divisors.card = 2 ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert p s hpnot ih =>
    have hps : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hpprime : p.Prime := hp p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hqprime := hps q hq
      refine hpprime.coprime_iff_not_dvd.mpr ?_
      intro hpq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hpq
      exact hpnot (heq ▸ hq)
    rw [Finset.prod_insert hpnot, Finset.card_insert_of_notMem hpnot]
    rw [Nat.Coprime.card_divisors_mul hcop, ih hps]
    have hpcard : p.divisors.card = 2 := by
      rw [hpprime.divisors]
      exact Finset.card_pair (Ne.symm hpprime.ne_one)
    rw [hpcard, pow_succ]
    ring


private theorem sum_mu_divisors_eq_indicator (m n : ℕ) (hm : 0 < m) :
    (∑ e ∈ m.divisors,
        if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
      = if Nat.Coprime n m then (1 : ℂ) else 0 := by
  classical
  have hfilt : m.divisors.filter (fun e => e ∣ n) = (Nat.gcd n m).divisors := by
    have h1 := Nat.divisors_filter_dvd_of_dvd (n := m) (m := Nat.gcd n m) hm.ne'
      (Nat.gcd_dvd_right n m)
    rw [← h1]
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hem, hmne⟩, hen⟩
      exact ⟨⟨hem, hmne⟩, Nat.dvd_gcd hen hem⟩
    · rintro ⟨⟨hem, hmne⟩, hgcd⟩
      exact ⟨⟨hem, hmne⟩, hgcd.trans (Nat.gcd_dvd_left n m)⟩
  have hsum : (∑ e ∈ m.divisors,
      if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
      = ∑ e ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius e : ℂ) := by
    rw [← hfilt, Finset.sum_filter]
  rw [hsum]
  have hmul : ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      ArithmeticFunction.zeta) (Nat.gcd n m)
      = ∑ e ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius e : ℂ) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    rfl
  rw [← hmul]
  have hone : ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      ArithmeticFunction.zeta) = (1 : ArithmeticFunction ℂ) :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  rw [hone, ArithmeticFunction.one_apply]

private theorem coprime_prod_primes_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (n : ℕ) :
    (∀ p ∈ S, ¬ p ∣ n) ↔ Nat.Coprime n (∏ p ∈ S, p) := by
  constructor
  · intro h
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    exact ((hS p hp).coprime_iff_not_dvd.mpr (h p hp)).symm
  · intro h p hp hpn
    have hpp := hS p hp
    have hpm : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q => q) hp
    have hgd : p ∣ Nat.gcd n (∏ q ∈ S, q) := Nat.dvd_gcd hpn hpm
    rw [Nat.Coprime] at h
    rw [h] at hgd
    exact hpp.not_dvd_one hgd

private theorem apply_eq_primitive_mul_indicator_S {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    χ (n : ZMod q) =
      χ.primitiveCharacter (n : ZMod χ.conductor) *
        (if ∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)),
            ¬ p ∣ n then (1 : ℂ) else 0) := by
  classical
  set d := χ.conductor with hddef
  have hdvd : d ∣ q := χ.conductor_dvd_level
  have hdne0 : d ≠ 0 := χ.conductor_ne_zero
  haveI : NeZero d := ⟨hdne0⟩
  set S : Finset ℕ := q.primeFactors.filter (fun p => ¬ p ∣ d) with hSdef
  by_cases hdiv : ∀ p ∈ S, ¬ p ∣ n
  · rw [if_pos hdiv]
    by_cases hχ0 : χ.primitiveCharacter (n : ZMod d) = 0
    · rw [hχ0, zero_mul]
      have hnotd : ¬ Nat.Coprime n d := by
        intro hc
        have hcZ : IsCoprime (n : ℤ) d := Nat.isCoprime_iff_coprime.mpr hc
        have hz : χ.primitiveCharacter (n : ℤ) = 0 := by simpa using hχ0
        exact (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (n : ℤ)).mp hz hcZ
      have hnotq : ¬ Nat.Coprime n q := fun hc => hnotd (hc.of_dvd_right hdvd)
      have hz := (DirichletCharacter.apply_eq_zero_iff χ (n : ℤ)).mpr
        (fun h => hnotq (Nat.isCoprime_iff_coprime.mp h))
      simpa using hz
    · have hcopd : IsCoprime (n : ℤ) d := by
        by_contra h
        apply hχ0
        have hz := (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (n : ℤ)).mpr h
        simpa using hz
      have hcopdNat : Nat.Coprime n d := Nat.isCoprime_iff_coprime.mp hcopd
      have hcopqNat : Nat.Coprime n q := by
        by_contra hnot
        obtain ⟨p, hpprime, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
        by_cases hpd : p ∣ d
        · have hpdvd : p ∣ Nat.gcd n d := Nat.dvd_gcd hpn hpd
          rw [hcopdNat] at hpdvd
          exact hpprime.not_dvd_one hpdvd
        · have hpS : p ∈ S := by
            rw [hSdef]
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hpprime, hpq, NeZero.ne q⟩, hpd⟩
          exact hdiv p hpS hpn
      have hcopq : IsCoprime (n : ℤ) q := Nat.isCoprime_iff_coprime.mpr hcopqNat
      have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) hcopq
      simpa using h.symm
  · rw [if_neg hdiv, mul_zero]
    push Not at hdiv
    obtain ⟨p, hpqmem, hpn⟩ := hdiv
    rw [hSdef] at hpqmem
    obtain ⟨hpqmem, hpd⟩ := Finset.mem_filter.mp hpqmem
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hpqmem
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpqmem
    have hnotq : ¬ Nat.Coprime n q :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpprime, hpn, hpq⟩
    have hz := (DirichletCharacter.apply_eq_zero_iff χ (n : ℤ)).mpr
      (fun h => hnotq (Nat.isCoprime_iff_coprime.mp h))
    simpa using hz

private theorem norm_sum_Icc_all_char_le (q : ℕ) [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (y : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 y, χ (n : ZMod q)‖ ≤
      2 * Real.sqrt q * (1 + Real.log q) := by
  classical
  set d := χ.conductor with hddef
  have hdvd : d ∣ q := χ.conductor_dvd_level
  have hdne0 : d ≠ 0 := χ.conductor_ne_zero
  haveI : NeZero d := ⟨hdne0⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero hdne0
  have hd1 : 1 < d := by
    by_contra hnot
    have hd_eq1 : d = 1 := by omega
    exact hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hd_eq1)
  have hχ0prim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  set S : Finset ℕ := q.primeFactors.filter (fun p => ¬ p ∣ d) with hSdef
  have hpS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rw [hSdef] at hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  set m : ℕ := ∏ p ∈ S, p with hmdef
  have hm_ne0 : m ≠ 0 := by
    rw [hmdef]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hpS p hp).ne_zero)
  have hm_dvd_q : m ∣ q := by
    have hsub : S ⊆ q.primeFactors := by
      intro p hp
      rw [hSdef] at hp
      exact (Finset.mem_filter.mp hp).1
    have h1 : m ∣ ∏ p ∈ q.primeFactors, p := by
      rw [hmdef]
      exact Finset.prod_dvd_prod_of_subset S q.primeFactors id hsub
    exact h1.trans (Nat.prod_primeFactors_dvd q)
  have hcop_md : Nat.Coprime m d := by
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    have hpp := hpS p hp
    have hn : ¬ p ∣ d := by
      rw [hSdef] at hp
      exact (Finset.mem_filter.mp hp).2
    exact hpp.coprime_iff_not_dvd.mpr hn
  have hq_eq : q = d * (q / d) := (Nat.mul_div_cancel' hdvd).symm
  have hm_dvd_qd : m ∣ q / d := by
    have hmul : m ∣ d * (q / d) := by
      rw [← hq_eq]
      exact hm_dvd_q
    rw [mul_comm] at hmul
    exact (Nat.Coprime.dvd_mul_right hcop_md).mp hmul
  have hdm_le_q : d * m ≤ q := by
    have hle : m ≤ q / d := Nat.le_of_dvd
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) hdpos) hm_dvd_qd
    calc d * m ≤ d * (q / d) := Nat.mul_le_mul_left d hle
      _ = q := hq_eq.symm
  have hcard : m.divisors.card = 2 ^ S.card := by
    rw [hmdef]
    exact card_divisors_prod_primes S hpS
  have hbound0 : ∀ r : ℕ,
      ‖∑ n ∈ Finset.Icc 1 r, χ.primitiveCharacter (n : ZMod d)‖ ≤
        Real.sqrt d * (1 + Real.log d) := by
    intro r
    exact LeanLab.PNTPort.BV.polya_vinogradov_Icc hd1 hχ0prim r
  have hpoint : ∀ n : ℕ,
      χ (n : ZMod q) =
        χ.primitiveCharacter (n : ZMod d) *
          (∑ e ∈ m.divisors,
            if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) := by
    intro n
    rw [apply_eq_primitive_mul_indicator_S χ hχ n]
    congr 1
    have hmu := sum_mu_divisors_eq_indicator m n (Nat.pos_of_ne_zero hm_ne0)
    rw [hmu]
    have hiff : (∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)), ¬ p ∣ n)
        ↔ Nat.Coprime n m := by
      simpa [hmdef, hSdef, hddef] using coprime_prod_primes_iff S hpS n
    by_cases hC : Nat.Coprime n m
    · have hP : ∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)), ¬ p ∣ n :=
        hiff.mpr hC
      rw [if_pos hP, if_pos hC]
    · have hP : ¬ ∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)), ¬ p ∣ n :=
        fun hh => hC (hiff.mp hh)
      rw [if_neg hP, if_neg hC]
  have hreindex : ∀ e ∈ m.divisors,
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => e ∣ n), χ.primitiveCharacter (n : ZMod d)
        = χ.primitiveCharacter (e : ZMod d) *
          ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d) := by
    intro e he
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (s := (Finset.Icc 1 y).filter (fun n => e ∣ n))
      (t := Finset.Icc 1 (y / e)) (fun n => n / e) (fun r => e * r)
      (f := fun n => χ.primitiveCharacter (n : ZMod d))
      (g := fun r => χ.primitiveCharacter (e : ZMod d) * χ.primitiveCharacter (r : ZMod d))
      ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hny⟩, hen⟩ := hn
      rw [Finset.mem_Icc]
      constructor
      · have hele : e ≤ n := Nat.le_of_dvd (by omega) hen
        exact Nat.div_pos hele hepos
      · exact Nat.div_le_div_right hny
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · constructor
        · exact Nat.mul_pos hepos (by omega)
        · have hmul : e * r ≤ e * (y / e) := Nat.mul_le_mul_left e hr.2
          have hdivle : e * (y / e) ≤ y := Nat.mul_div_le y e
          exact hmul.trans hdivle
      · exact dvd_mul_right e r
    · intro n hn
      rw [Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro r _
      exact Nat.mul_div_cancel_left r hepos
    · intro n hn
      rw [Finset.mem_filter] at hn
      have hcast : (n : ZMod d) = (e : ZMod d) * ((n / e : ℕ) : ZMod d) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hn.2]
      rw [hcast, map_mul]
  have hsum_rewrite :
      ‖∑ n ∈ Finset.Icc 1 y, χ (n : ZMod q)‖
        = ‖∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) *
            (χ.primitiveCharacter (e : ZMod d) *
              ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d))‖ := by
    congr 1
    rw [Finset.sum_congr rfl (fun n _ => hpoint n)]
    have hLsum : ∑ n ∈ Finset.Icc 1 y,
        χ.primitiveCharacter (n : ZMod d) *
          ∑ e ∈ m.divisors,
            (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
        = ∑ n ∈ Finset.Icc 1 y, ∑ e ∈ m.divisors,
            χ.primitiveCharacter (n : ZMod d) *
              (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
    rw [hLsum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have hL : ∑ n ∈ Finset.Icc 1 y,
        χ.primitiveCharacter (n : ZMod d) *
          (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
        = ∑ n ∈ (Finset.Icc 1 y).filter (fun n => e ∣ n),
            χ.primitiveCharacter (n : ZMod d) * (ArithmeticFunction.moebius e : ℂ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : e ∣ n <;> simp [h]
    rw [hL, ← hreindex e he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hsum_rewrite]
  have hnorm_sum : ‖∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) *
            (χ.primitiveCharacter (e : ZMod d) *
              ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d))‖
      ≤ ∑ e ∈ m.divisors, Real.sqrt d * (1 + Real.log d) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e he => ?_))
    have hμ : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
      have h1 : |ArithmeticFunction.moebius e| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      rw [show (ArithmeticFunction.moebius e : ℂ) =
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) by simp, Complex.norm_intCast]
      have h2 : ((|ArithmeticFunction.moebius e| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa [Int.cast_abs] using h2
    have hχ0e : ‖χ.primitiveCharacter (e : ZMod d)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one χ.primitiveCharacter _
    have hA := hbound0 (y / e)
    calc
      ‖(ArithmeticFunction.moebius e : ℂ) *
          (χ.primitiveCharacter (e : ZMod d) *
            ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d))‖
          = ‖(ArithmeticFunction.moebius e : ℂ)‖ *
              ‖χ.primitiveCharacter (e : ZMod d)‖ *
              ‖∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d)‖ := by
            rw [norm_mul, norm_mul, mul_assoc]
      _ ≤ 1 * 1 * (Real.sqrt d * (1 + Real.log d)) := by
            apply mul_le_mul
            · exact mul_le_mul hμ hχ0e (norm_nonneg _) (by positivity)
            · exact hA
            · positivity
            · positivity
      _ = Real.sqrt d * (1 + Real.log d) := by ring
  refine hnorm_sum.trans ?_
  have hcard' : ∑ e ∈ m.divisors, Real.sqrt d * (1 + Real.log d)
      = (m.divisors.card : ℝ) * (Real.sqrt d * (1 + Real.log d)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcard', hcard]
  push_cast
  have h2m : (2 : ℝ) ^ S.card ≤ 2 * Real.sqrt m := by
    simpa [hmdef] using two_pow_card_le_two_mul_sqrt_prod S hpS
  have hlogd : 0 ≤ 1 + Real.log d := by
    have : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1.le)
    linarith
  have hmain : (2 : ℝ) ^ S.card * (Real.sqrt d * (1 + Real.log d))
      ≤ (2 * Real.sqrt m) * (Real.sqrt d * (1 + Real.log d)) := by
    apply mul_le_mul_of_nonneg_right h2m
    positivity
  refine hmain.trans ?_
  have hsqrt_eq : 2 * Real.sqrt m * (Real.sqrt d * (1 + Real.log d))
      = 2 * (Real.sqrt m * Real.sqrt d) * (1 + Real.log d) := by ring
  rw [hsqrt_eq]
  have hsqrtmd : Real.sqrt m * Real.sqrt d = Real.sqrt ((d * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d)]
    ring
  rw [hsqrtmd]
  have hdm : Real.sqrt ((d * m : ℕ) : ℝ) ≤ Real.sqrt q := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hdm_le_q
  have hdq : d ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd
  have hlog_le : Real.log d ≤ Real.log q := by
    apply Real.log_le_log (by exact_mod_cast hdpos)
    exact_mod_cast hdq
  have h1log : 0 ≤ 1 + Real.log d := hlogd
  calc
    2 * Real.sqrt ((d * m : ℕ) : ℝ) * (1 + Real.log d)
        = 2 * (Real.sqrt ((d * m : ℕ) : ℝ) * (1 + Real.log d)) := by ring
    _ ≤ 2 * (Real.sqrt q * (1 + Real.log q)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hdm (by linarith [hlog_le]) h1log (Real.sqrt_nonneg q)
    _ = 2 * Real.sqrt q * (1 + Real.log q) := by ring

private theorem norm_A_le_S9 (q : ℕ) [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ≤
      2 * Real.sqrt q * (1 + Real.log q) := by
  unfold LeanLab.PNTPort.DirichletZF.A
  exact norm_sum_Icc_all_char_le q hq χ hχ ⌊t⌋₊

private theorem sum_A_sq_le_orth_S9 (q : ℕ) [NeZero q] (t : ℝ)
    (ht : 1 < t) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2
      ≤ ((q : ℝ) + t) * t := by
  classical
  set M : ℕ := ⌊t⌋₊ with hMdef
  have hMle : (M : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hbound := LeanLab.BHP1997.Decomp513a.character_square_sum_interval (q := q)
    (S := Finset.Icc 1 M) (a := fun _ => (1 : ℂ)) (y := 0) (z := (M : ℝ))
    hMnonneg (by
      intro n hn
      rw [Finset.mem_Icc] at hn
      constructor
      · exact_mod_cast (by omega : 0 < n)
      · simp only [zero_add]
        exact_mod_cast hn.2)
  have hsum : ∑ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ Finset.Icc 1 M, (1 : ℂ) * χ (n : ZMod q)‖ ^ 2
      = ∑ χ : DirichletCharacter ℂ q,
        ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro χ hχ
    congr 2
    unfold LeanLab.PNTPort.DirichletZF.A
    rw [hMdef]
    apply Finset.sum_congr rfl
    intro n hn
    simp
  rw [hsum] at hbound
  have hsum_rhs : ∑ n ∈ Finset.Icc 1 M, ‖(1 : ℂ)‖ ^ 2 = (M : ℝ) := by
    have hcard : (Finset.Icc 1 M).card = M := by simp
    simp [hcard]
  rw [hsum_rhs] at hbound
  have hfilter := Finset.sum_le_sum_of_subset_of_nonneg
    (s := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1))
    (t := (Finset.univ : Finset (DirichletCharacter ℂ q)))
    (f := fun χ => ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2)
    (Finset.filter_subset _ _) (fun χ _ _ => by positivity)
  refine hfilter.trans ?_
  have h1 : ((q : ℝ) + (M : ℝ)) * (M : ℝ) ≤ ((q : ℝ) + t) * t := by
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  exact hbound.trans h1

private theorem sum_A_sq_le_pv_S9 (q : ℕ) [NeZero q] (hq : 1 < q)
    (t : ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2
      ≤ 4 * (q : ℝ) ^ 2 * (1 + Real.log q) ^ 2 := by
  classical
  have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (· ≠ 1)).card : ℝ) ≤ q := by
    have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (· ≠ 1)).card ≤ Fintype.card (DirichletCharacter ℂ q) := by
      rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
    have h2 : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have h3 : Nat.totient q ≤ q := Nat.totient_le q
    exact_mod_cast le_trans h1 (h2 ▸ h3)
  have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 ≤
        4 * (q : ℝ) * (1 + Real.log q) ^ 2 := by
    intro χ hχ
    have hne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    have h := norm_A_le_S9 q hq χ hne t
    have h0 : 0 ≤ ‖LeanLab.PNTPort.DirichletZF.A χ t‖ := norm_nonneg _
    have hsq : ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 ≤
        (2 * Real.sqrt q * (1 + Real.log q)) ^ 2 :=
      pow_le_pow_left₀ h0 h 2
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have hsqrt : (Real.sqrt q) ^ 2 = (q : ℝ) := Real.sq_sqrt hq0
    calc ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2
        ≤ (2 * Real.sqrt q * (1 + Real.log q)) ^ 2 := hsq
      _ = 4 * (q : ℝ) * (1 + Real.log q) ^ 2 := by
          rw [mul_pow, mul_pow, hsqrt]; ring
  calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2
      ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          4 * (q : ℝ) * (1 + Real.log q) ^ 2 := Finset.sum_le_sum hterm
    _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) *
          (4 * (q : ℝ) * (1 + Real.log q) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (4 * (q : ℝ) * (1 + Real.log q) ^ 2) := by
        apply mul_le_mul_of_nonneg_right hcard
        positivity
    _ = 4 * (q : ℝ) ^ 2 * (1 + Real.log q) ^ 2 := by ring

private theorem integral_Ioi_inv_pow_5_4 (c : ℝ) (hc : 0 < c) :
    ∫ t in Set.Ioi c, t ^ (-(5 / 4 : ℝ)) = 4 * c ^ (-(1 / 4 : ℝ)) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hc]
  have h1 : -(5 / 4 : ℝ) + 1 = -(1 / 4 : ℝ) := by norm_num
  rw [h1]
  ring_nf


private theorem weighted_cs_Ioi_S9 (F : ℝ → ℝ) (hF0 : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ F t)
    (hFint : IntegrableOn F (Set.Ioi 1))
    (hFWint : IntegrableOn (fun t => F t ^ 2 * t ^ (5 / 4 : ℝ)) (Set.Ioi 1)) :
    (∫ t in Set.Ioi 1, F t) ^ 2 ≤
      (∫ t in Set.Ioi 1, F t ^ 2 * t ^ (5 / 4 : ℝ)) * 4 := by
  set A : ℝ := ∫ t in Set.Ioi 1, F t ^ 2 * t ^ (5 / 4 : ℝ) with hAdef
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hW : 0 ≤ t ^ (5 / 4 : ℝ) := Real.rpow_nonneg ht0.le _
    exact mul_nonneg (sq_nonneg (F t)) hW
  have hWinv_int : IntegrableOn (fun t : ℝ => (t ^ (5 / 4 : ℝ))⁻¹) (Set.Ioi 1) := by
    have hbase : IntegrableOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hst : Set.EqOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ)))
        (fun t : ℝ => (t ^ (5 / 4 : ℝ))⁻¹) (Set.Ioi 1) := by
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      exact Real.rpow_neg ht0.le (5 / 4 : ℝ)
    exact hbase.congr_fun hst measurableSet_Ioi
  have hWinv_eq : ∫ t : ℝ in Set.Ioi 1, (t ^ (5 / 4 : ℝ))⁻¹ = 4 := by
    have hcong : ∫ t : ℝ in Set.Ioi 1, (t ^ (5 / 4 : ℝ))⁻¹
        = ∫ t : ℝ in Set.Ioi 1, t ^ (-(5 / 4 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      exact (Real.rpow_neg ht0.le (5 / 4 : ℝ)).symm
    rw [hcong, integral_Ioi_inv_pow_5_4 1 zero_lt_one]
    norm_num
  by_cases hA : A = 0
  · have hzero_ae : (fun t : ℝ => F t ^ 2 * t ^ (5 / 4 : ℝ))
        =ᵐ[volume.restrict (Set.Ioi 1)] 0 := by
      have h1 : 0 ≤ᵐ[volume.restrict (Set.Ioi 1)] (fun t : ℝ => F t ^ 2 * t ^ (5 / 4 : ℝ)) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        have hW : 0 ≤ t ^ (5 / 4 : ℝ) := Real.rpow_nonneg ht0.le _
        positivity
      exact (integral_eq_zero_iff_of_nonneg_ae h1 hFWint).mp (by simpa [hAdef] using hA)
    have hFzero : F =ᵐ[volume.restrict (Set.Ioi 1)] 0 := by
      filter_upwards [hzero_ae, MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht hmem
      have ht0 : 0 < t := lt_trans zero_lt_one hmem
      have hWpos : 0 < t ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
      have hsq : F t ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < F t ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        exact (ne_of_gt (mul_pos hpos hWpos)) ht
      exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hsq
    have hInt0 : ∫ t in Set.Ioi 1, F t = 0 := integral_eq_zero_of_ae hFzero
    have hAeq : (∫ t : ℝ in Set.Ioi 1, F t ^ 2 * t ^ (5 / 4 : ℝ)) = A := hAdef.symm
    have hgoal : (0 : ℝ) ^ 2 ≤ A * 4 := by
      rw [hA]; norm_num
    simpa [hInt0, hAeq] using hgoal
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    let c : ℝ := Real.sqrt (4 / A)
    have hcpos : 0 < c := Real.sqrt_pos.mpr (div_pos (by norm_num) hApos)
    have hcsq : c ^ 2 = 4 / A := Real.sq_sqrt (by positivity)
    have hpt : ∀ t ∈ Set.Ioi (1 : ℝ),
        2 * c * F t ≤ c ^ 2 * (F t ^ 2 * t ^ (5 / 4 : ℝ)) + (t ^ (5 / 4 : ℝ))⁻¹ := by
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hWpos : 0 < t ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
      set s : ℝ := Real.sqrt (t ^ (5 / 4 : ℝ)) with hsdef
      have hspos : 0 < s := Real.sqrt_pos.mpr hWpos
      have hs2 : s ^ 2 = t ^ (5 / 4 : ℝ) := Real.sq_sqrt hWpos.le
      have hsq := sq_nonneg (c * s * F t - s⁻¹)
      have hsinv : (s⁻¹) ^ 2 = (t ^ (5 / 4 : ℝ))⁻¹ := by
        rw [inv_pow, hs2]
      have h1 : (c * s * F t - s⁻¹) ^ 2 =
          c ^ 2 * s ^ 2 * (F t) ^ 2 - 2 * c * F t * (s * s⁻¹) + (s⁻¹) ^ 2 := by ring
      rw [h1] at hsq
      simp only [mul_inv_cancel₀ hspos.ne', mul_one] at hsq
      rw [hs2, hsinv] at hsq
      linarith [hsq]
    have hint_rhs : IntegrableOn
        (fun t : ℝ => c ^ 2 * (F t ^ 2 * t ^ (5 / 4 : ℝ)) + (t ^ (5 / 4 : ℝ))⁻¹)
        (Set.Ioi 1) := (hFWint.const_mul (c ^ 2)).add hWinv_int
    have hInt_le : ∫ t in Set.Ioi 1, 2 * c * F t ≤
        ∫ t in Set.Ioi 1, c ^ 2 * (F t ^ 2 * t ^ (5 / 4 : ℝ)) + (t ^ (5 / 4 : ℝ))⁻¹ := by
      apply MeasureTheory.integral_mono_of_nonneg
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        have := hF0 t ht; positivity
      · exact hint_rhs
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        exact hpt t ht
    rw [MeasureTheory.integral_const_mul] at hInt_le
    rw [show (fun t : ℝ => c ^ 2 * (F t ^ 2 * t ^ (5 / 4 : ℝ)) + (t ^ (5 / 4 : ℝ))⁻¹)
        = fun t => (fun t => c ^ 2 * (F t ^ 2 * t ^ (5 / 4 : ℝ))) t + (t ^ (5 / 4 : ℝ))⁻¹ from rfl,
      MeasureTheory.integral_add (hFWint.const_mul (c ^ 2)) hWinv_int,
      MeasureTheory.integral_const_mul, hWinv_eq] at hInt_le
    have hrhs : c ^ 2 * A + 4 = 8 := by
      rw [hcsq]; field_simp [hApos.ne']; ring
    have hle : 2 * c * (∫ t in Set.Ioi 1, F t) ≤ 8 := by
      have := hInt_le
      rw [← hAdef] at this
      linarith
    have hc2pos : 0 < 2 * c := mul_pos (by norm_num) hcpos
    have hle' : ∫ t in Set.Ioi 1, F t ≤ 8 / (2 * c) := by
      rw [le_div_iff₀ hc2pos]
      linarith
    have hsq : (∫ t in Set.Ioi 1, F t) ^ 2 ≤ (8 / (2 * c)) ^ 2 := by
      have hI0 : 0 ≤ ∫ t in Set.Ioi 1, F t :=
        MeasureTheory.integral_nonneg_of_ae
          (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
              exact hF0 t ht)
      exact pow_le_pow_left₀ hI0 hle' 2
    refine hsq.trans ?_
    have : (8 / (2 * c)) ^ 2 = 4 * A := by
      rw [div_pow, mul_pow, hcsq]
      field_simp [hApos.ne']
      ring
    rw [this]
    linarith


private theorem log_u0_le_S9 (q : ℕ) (hq : 2 ≤ q) :
    Real.log (4 * (q : ℝ) * (1 + Real.log q) ^ 2) ≤
      6 * (1 + Real.log q) := by
  set L : ℝ := 1 + Real.log q with hLdef
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
    linarith
  have hLpos : 0 < L := by linarith
  have h4pos : 0 < (4 : ℝ) := by norm_num
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos h4pos
    norm_num at this
    linarith
  have hlogq : Real.log q ≤ L := by rw [hLdef]; linarith
  have hlogL : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hcalc : Real.log (4 * (q : ℝ) * L ^ 2)
      = Real.log 4 + Real.log q + 2 * Real.log L := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul h4pos.ne' hqpos.ne', Real.log_pow]
    norm_num
  rw [hcalc]
  nlinarith

private theorem u0_pow_le_S9 (q : ℕ) (hq : 2 ≤ q) :
    (4 * (q : ℝ) * (1 + Real.log q) ^ 2) ^ (3 / 4 : ℝ) ≤
      4 * (q : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log q) ^ 2 := by
  set L : ℝ := 1 + Real.log q with hLdef
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
    linarith
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hL0 : 0 ≤ L := by linarith
  have h4 : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num)
      (show (3 / 4 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have hLs : (L ^ 2) ^ (3 / 4 : ℝ) ≤ L ^ 2 := by
    have hL2ge1 : 1 ≤ L ^ 2 := by nlinarith [hL1]
    calc (L ^ 2) ^ (3 / 4 : ℝ) ≤ (L ^ 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL2ge1 (by norm_num)
      _ = L ^ 2 := by rw [Real.rpow_one]
  calc
    (4 * (q : ℝ) * L ^ 2) ^ (3 / 4 : ℝ)
        = (4 : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (L ^ 2) ^ (3 / 4 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) hq0]
    _ ≤ 4 * (q : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by
          have hq34 : 0 ≤ (q : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hq0 _
          have hL20 : 0 ≤ (L ^ 2) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (sq_nonneg L) _
          calc (4 : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) * (L ^ 2) ^ (3 / 4 : ℝ)
              ≤ 4 * (q : ℝ) ^ (3 / 4 : ℝ) * (L ^ 2) ^ (3 / 4 : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ hL20
                exact mul_le_mul_of_nonneg_right h4 hq34
            _ ≤ 4 * (q : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by
                apply mul_le_mul_of_nonneg_left hLs
                exact mul_nonneg (by norm_num) hq34

private theorem integral_sum_A_sq_le_S9 (q : ℕ) [NeZero q] (hq : 1 < q)
    (σ : ℝ) (hσ : (1 / 4 : ℝ) ≤ σ) :
    ∫ t in Set.Ioi 1, t ^ (5 / 4 - 2 * σ - 2) *
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2)
      ≤ 200 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by
  classical
  have hq2 : 2 ≤ q := by omega
  set Lq : ℝ := 1 + Real.log q with hLqdef
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLq1 : 1 ≤ Lq := by
    rw [hLqdef]
    have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.le)
    linarith
  set u0 : ℝ := 4 * (q : ℝ) * Lq ^ 2 with hu0def
  have hu0_ge1 : 1 ≤ u0 := by
    rw [hu0def]
    have hL2 : 1 ≤ Lq ^ 2 := by nlinarith
    nlinarith
  have hu0_pos : 0 < u0 := by linarith
  set S : ℝ → ℝ := fun t => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
    ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 with hSdef
  have hSmeas : Measurable S := by
    rw [hSdef]
    apply Finset.measurable_sum
    intro χ hχ
    exact (LeanLab.PNTPort.DirichletZF.measurable_A χ).norm.pow_const 2
  have hS_nonneg : ∀ t, 0 ≤ S t := by
    intro t
    rw [hSdef]
    exact Finset.sum_nonneg (fun χ hχ => by positivity)
  have hS_orth : ∀ t ∈ Set.Ioi (1 : ℝ), S t ≤ ((q : ℝ) + t) * t := by
    intro t ht
    rw [hSdef]
    exact sum_A_sq_le_orth_S9 q t ht
  have hS_pv : ∀ t : ℝ, S t ≤ 4 * (q : ℝ) ^ 2 * Lq ^ 2 := by
    intro t
    rw [hSdef, hLqdef]
    exact sum_A_sq_le_pv_S9 q hq t
  set a : ℝ := 5 / 4 - 2 * σ with hadef
  have ha_le : a ≤ 3 / 4 := by rw [hadef]; linarith
  set F : ℝ → ℝ := fun t => t ^ (a - 2) * S t with hFdef
  have hF_eq_pow : ∀ t : ℝ, t ^ (5 / 4 - 2 * σ - 2) = t ^ (a - 2) := by
    intro t; rw [hadef]
  have hcont_pow_Ioc : ContinuousOn (fun t : ℝ => t ^ (a - 2)) (Set.Icc 1 u0) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro t ht
    left
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
  have hcont_pow_Ioi : ContinuousOn (fun t : ℝ => t ^ (a - 2)) (Set.Ioi 1) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro t ht
    left
    exact ne_of_gt (lt_trans zero_lt_one ht)
  have hF_ae_Ioc : AEStronglyMeasurable F (volume.restrict (Set.Ioc 1 u0)) := by
    have hp : AEStronglyMeasurable (fun t : ℝ => t ^ (a - 2)) (volume.restrict (Set.Ioc 1 u0)) :=
      (hcont_pow_Ioc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact hp.mul hSmeas.aestronglyMeasurable.restrict
  have hF_ae_Ioi : AEStronglyMeasurable F (volume.restrict (Set.Ioi 1)) := by
    have hp : AEStronglyMeasurable (fun t : ℝ => t ^ (a - 2)) (volume.restrict (Set.Ioi 1)) :=
      hcont_pow_Ioi.aestronglyMeasurable measurableSet_Ioi
    exact hp.mul hSmeas.aestronglyMeasurable.restrict
  have hpow_le_u0 : ∀ t ∈ Set.Ioc (1 : ℝ) u0, t ^ (a - 2) ≤ u0 ^ (3 / 4 : ℝ) * t ^ (-2 : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := ht.1.le
    have htu0 : t ≤ u0 := ht.2
    have htpos : 0 < t := by linarith
    have hta : t ^ a ≤ u0 ^ (3 / 4 : ℝ) := by
      by_cases ha0 : 0 ≤ a
      · calc t ^ a ≤ u0 ^ a := Real.rpow_le_rpow htpos.le htu0 ha0
          _ ≤ u0 ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu0_ge1 ha_le
      · have haneg : a ≤ 0 := le_of_not_ge ha0
        calc t ^ a ≤ t ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 haneg
          _ = 1 := Real.rpow_zero t
          _ ≤ u0 ^ (3 / 4 : ℝ) := Real.one_le_rpow hu0_ge1 (by norm_num)
    calc t ^ (a - 2) = t ^ (a - 1) * t ^ (-1 : ℝ) := by
          rw [← Real.rpow_add htpos]; congr 1; ring
      _ ≤ (u0 ^ (3 / 4 : ℝ) * t ^ (-1 : ℝ)) * t ^ (-1 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg htpos.le _)
          rw [show a - 1 = a + (-1 : ℝ) by ring, Real.rpow_add htpos]
          exact mul_le_mul_of_nonneg_right hta (Real.rpow_nonneg htpos.le _)
      _ = u0 ^ (3 / 4 : ℝ) * t ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add htpos]
          ring
  have hF_le_major_Ioc : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 u0)),
      ‖F t‖ ≤ (5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ)) * t ^ (-1 : ℝ) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : 1 < t := ht.1
    have htpos : 0 < t := by linarith
    have htu0 : t ≤ u0 := ht.2
    have hSbound : S t ≤ 5 * (q : ℝ) * Lq ^ 2 * t := by
      have h1 := hS_orth t ht1
      have h2 : ((q : ℝ) + t) * t ≤ 5 * (q : ℝ) * Lq ^ 2 * t := by
        have hsum : (q : ℝ) + t ≤ (q : ℝ) + u0 := by linarith
        have hfac : (q : ℝ) + u0 ≤ 5 * (q : ℝ) * Lq ^ 2 := by
          have hL2 : 1 ≤ Lq ^ 2 := by nlinarith [hLq1]
          have hqL : (q : ℝ) ≤ (q : ℝ) * Lq ^ 2 := le_mul_of_one_le_right hqpos.le hL2
          rw [hu0def]
          linarith [hqL]
        calc ((q : ℝ) + t) * t ≤ ((q : ℝ) + u0) * t := mul_le_mul_of_nonneg_right hsum htpos.le
          _ ≤ (5 * (q : ℝ) * Lq ^ 2) * t := mul_le_mul_of_nonneg_right hfac htpos.le
          _ = 5 * (q : ℝ) * Lq ^ 2 * t := by ring
      exact h1.trans h2
    have hFnonneg : 0 ≤ F t := by
      rw [hFdef]
      have : 0 ≤ t ^ (a - 2) := Real.rpow_nonneg htpos.le _
      positivity
    rw [Real.norm_of_nonneg hFnonneg, hFdef]
    have hpow0 : 0 ≤ t ^ (a - 2) := Real.rpow_nonneg htpos.le _
    calc t ^ (a - 2) * S t
        ≤ t ^ (a - 2) * (5 * (q : ℝ) * Lq ^ 2 * t) :=
          mul_le_mul_of_nonneg_left hSbound hpow0
      _ = 5 * (q : ℝ) * Lq ^ 2 * (t ^ (a - 2) * t) := by ring
      _ ≤ 5 * (q : ℝ) * Lq ^ 2 * (u0 ^ (3 / 4 : ℝ) * t ^ (-2 : ℝ) * t) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc t ^ (a - 2) * t
              ≤ (u0 ^ (3 / 4 : ℝ) * t ^ (-2 : ℝ)) * t :=
                mul_le_mul_of_nonneg_right (hpow_le_u0 t ht) htpos.le
            _ = u0 ^ (3 / 4 : ℝ) * t ^ (-2 : ℝ) * t := by ring
      _ = (5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ)) * t ^ (-1 : ℝ) := by
          have h1 : t ^ (-2 : ℝ) * t = t ^ (-1 : ℝ) := by
            calc t ^ (-2 : ℝ) * t
                = t ^ (-2 : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = t ^ (-2 + 1 : ℝ) := (Real.rpow_add htpos _ _).symm
              _ = t ^ (-1 : ℝ) := by congr 1; norm_num
          calc 5 * (q : ℝ) * Lq ^ 2 * (u0 ^ (3 / 4 : ℝ) * t ^ (-2 : ℝ) * t)
              = 5 * (q : ℝ) * Lq ^ 2 * (u0 ^ (3 / 4 : ℝ) * (t ^ (-2 : ℝ) * t)) := by ring
            _ = 5 * (q : ℝ) * Lq ^ 2 * (u0 ^ (3 / 4 : ℝ) * t ^ (-1 : ℝ)) := by rw [h1]
            _ = (5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ)) * t ^ (-1 : ℝ) := by ring
  have hbase_Ioc_int : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Set.Ioc 1 u0) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-1 : ℝ)) (Set.Icc 1 u0) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      left
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmajor_Ioc_int : IntegrableOn
      (fun t : ℝ => (5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ)) * t ^ (-1 : ℝ))
      (Set.Ioc 1 u0) := hbase_Ioc_int.const_mul _
  have hint_Ioc : IntegrableOn F (Set.Ioc 1 u0) :=
    Integrable.mono' hmajor_Ioc_int hF_ae_Ioc hF_le_major_Ioc
  have hF_le_major_Ioi : ∀ᵐ t ∂(volume.restrict (Set.Ioi 1)),
      ‖F t‖ ≤ (4 * (q : ℝ) ^ 2 * Lq ^ 2) * t ^ (-(5 / 4 : ℝ)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have htpos : 0 < t := by linarith
    have hFnonneg : 0 ≤ F t := by
      rw [hFdef]
      have : 0 ≤ t ^ (a - 2) := Real.rpow_nonneg htpos.le _
      positivity
    rw [Real.norm_of_nonneg hFnonneg, hFdef]
    have hSbound : S t ≤ 4 * (q : ℝ) ^ 2 * Lq ^ 2 := hS_pv t
    have hpow0 : 0 ≤ t ^ (a - 2) := Real.rpow_nonneg htpos.le _
    calc t ^ (a - 2) * S t
        ≤ t ^ (a - 2) * (4 * (q : ℝ) ^ 2 * Lq ^ 2) :=
          mul_le_mul_of_nonneg_left hSbound hpow0
      _ = (4 * (q : ℝ) ^ 2 * Lq ^ 2) * t ^ (a - 2) := by ring
      _ ≤ (4 * (q : ℝ) ^ 2 * Lq ^ 2) * t ^ (-(5 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ t from le_of_lt ht1)
          linarith
  have hbase_Ioi_int : IntegrableOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) (Set.Ioi u0) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hu0_pos
  have hmajor_Ioi_int : IntegrableOn
      (fun t : ℝ => (4 * (q : ℝ) ^ 2 * Lq ^ 2) * t ^ (-(5 / 4 : ℝ))) (Set.Ioi u0) :=
    hbase_Ioi_int.const_mul _
  have hF_ae_Ioi_u0 : AEStronglyMeasurable F (volume.restrict (Set.Ioi u0)) := by
    have hcont2 : ContinuousOn (fun t : ℝ => t ^ (a - 2)) (Set.Ioi u0) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      left
      exact ne_of_gt (lt_trans hu0_pos ht)
    exact (hcont2.aestronglyMeasurable measurableSet_Ioi).mul
      hSmeas.aestronglyMeasurable.restrict
  have hF_le_major_Ioi_u0 : ∀ᵐ t ∂(volume.restrict (Set.Ioi u0)),
      ‖F t‖ ≤ (4 * (q : ℝ) ^ 2 * Lq ^ 2) * t ^ (-(5 / 4 : ℝ)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have htu0 : u0 < t := ht
    have htpos : 0 < t := by linarith
    have hFnonneg : 0 ≤ F t := by
      rw [hFdef]
      have : 0 ≤ t ^ (a - 2) := Real.rpow_nonneg htpos.le _
      positivity
    rw [Real.norm_of_nonneg hFnonneg, hFdef]
    have hSbound : S t ≤ 4 * (q : ℝ) ^ 2 * Lq ^ 2 := hS_pv t
    have hpow0 : 0 ≤ t ^ (a - 2) := Real.rpow_nonneg htpos.le _
    calc t ^ (a - 2) * S t
        ≤ t ^ (a - 2) * (4 * (q : ℝ) ^ 2 * Lq ^ 2) :=
          mul_le_mul_of_nonneg_left hSbound hpow0
      _ = (4 * (q : ℝ) ^ 2 * Lq ^ 2) * t ^ (a - 2) := by ring
      _ ≤ (4 * (q : ℝ) ^ 2 * Lq ^ 2) * t ^ (-(5 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ t from le_trans hu0_ge1 htu0.le)
          linarith
  have hint_Ioi_u0 : IntegrableOn F (Set.Ioi u0) :=
    Integrable.mono' hmajor_Ioi_int hF_ae_Ioi_u0 hF_le_major_Ioi_u0
  have hFint : IntegrableOn F (Set.Ioi 1) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hu0_ge1]
    exact hint_Ioc.union hint_Ioi_u0
  -- pointwise bound on Ioc
  have hbound_Ioc_integral : ∫ t in Set.Ioc 1 u0, F t ≤
      5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ) * Real.log u0 := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 1 u0)] F := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hFdef]
      have htpos : 0 < t := by linarith [ht.1]
      exact mul_nonneg (Real.rpow_nonneg htpos.le _) (hS_nonneg t)
    have hle_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 u0)),
        F t ≤ (5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ)) * t ^ (-1 : ℝ) := by
      filter_upwards [hF_le_major_Ioc, MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht hmem
      have hFnonneg : 0 ≤ F t := by
        rw [hFdef]
        have htpos : 0 < t := by linarith [hmem.1]
        exact mul_nonneg (Real.rpow_nonneg htpos.le _) (hS_nonneg t)
      rwa [Real.norm_of_nonneg hFnonneg] at ht
    have hle := MeasureTheory.integral_mono_of_nonneg hnonneg hmajor_Ioc_int hle_ae
    rw [MeasureTheory.integral_const_mul] at hle
    have hbase_eq : ∫ t in Set.Ioc 1 u0, t ^ (-1 : ℝ) = Real.log u0 := by
      rw [← intervalIntegral.integral_of_le hu0_ge1]
      have hcongr : ∫ t in (1 : ℝ)..u0, t ^ (-1 : ℝ) = ∫ t in (1 : ℝ)..u0, t⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        simpa using Real.rpow_neg_one t
      rw [hcongr, integral_inv_of_pos zero_lt_one hu0_pos]
      simp
    rw [hbase_eq] at hle
    exact hle
  have hbound_Ioi_integral : ∫ t in Set.Ioi u0, F t ≤
      (4 * (q : ℝ) ^ 2 * Lq ^ 2) * (4 * u0 ^ (-(1 / 4 : ℝ))) := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi u0)] F := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hFdef]
      have htpos : 0 < t := lt_trans hu0_pos ht
      exact mul_nonneg (Real.rpow_nonneg htpos.le _) (hS_nonneg t)
    have hle_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi u0)),
        F t ≤ (4 * (q : ℝ) ^ 2 * Lq ^ 2) * t ^ (-(5 / 4 : ℝ)) := by
      filter_upwards [hF_le_major_Ioi_u0, MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht hmem
      have hFnonneg : 0 ≤ F t := by
        rw [hFdef]
        have htpos : 0 < t := lt_trans hu0_pos hmem
        exact mul_nonneg (Real.rpow_nonneg htpos.le _) (hS_nonneg t)
      rwa [Real.norm_of_nonneg hFnonneg] at ht
    have hle := MeasureTheory.integral_mono_of_nonneg hnonneg hmajor_Ioi_int hle_ae
    rw [MeasureTheory.integral_const_mul] at hle
    have hbase_eq : ∫ t in Set.Ioi u0, t ^ (-(5 / 4 : ℝ)) = 4 * u0 ^ (-(1 / 4 : ℝ)) :=
      integral_Ioi_inv_pow_5_4 u0 hu0_pos
    rw [hbase_eq] at hle
    exact hle
  rw [← Set.Ioc_union_Ioi_eq_Ioi hu0_ge1,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi_u0]
  have hlogu0 : Real.log u0 ≤ 6 * Lq := by
    rw [hu0def, hLqdef]
    exact log_u0_le_S9 q hq2
  have hpowu0 : u0 ^ (3 / 4 : ℝ) ≤ 4 * (q : ℝ) ^ (3 / 4 : ℝ) * Lq ^ 2 := by
    rw [hu0def, hLqdef]
    exact u0_pow_le_S9 q hq2
  have hu0_ge_q : (q : ℝ) ≤ u0 := by
    rw [hu0def]
    have hL2 : 1 ≤ Lq ^ 2 := by nlinarith
    nlinarith
  have htail_pow : u0 ^ (-(1 / 4 : ℝ)) ≤ (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos hqpos hu0_ge_q (by norm_num)
  have hqmul : (q : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) = (q : ℝ) ^ (7 / 4 : ℝ) := by
    calc (q : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ)
        = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = (q : ℝ) ^ (1 + 3 / 4 : ℝ) := (Real.rpow_add hqpos _ _).symm
      _ = (q : ℝ) ^ (7 / 4 : ℝ) := by congr 1; norm_num
  have hLq_pow : Lq ^ 2 * Lq ^ 2 * Lq ≤ Lq ^ 10 := by
    have h1 : Lq ^ 2 * Lq ^ 2 * Lq = Lq ^ 5 := by ring
    rw [h1]
    exact pow_le_pow_right₀ hLq1 (by norm_num)
  have hfirst : 5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ) * Real.log u0 ≤
      120 * (q : ℝ) ^ (7 / 4 : ℝ) * Lq ^ 10 := by
    have hstep : 5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ) * Real.log u0
        ≤ 5 * (q : ℝ) * Lq ^ 2 * (4 * (q : ℝ) ^ (3 / 4 : ℝ) * Lq ^ 2) * (6 * Lq) := by
      have hq34 : 0 ≤ (q : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hqpos.le _
      have hA0 : 0 ≤ 5 * (q : ℝ) * Lq ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hqpos.le) (sq_nonneg Lq)
      have hB0 : 0 ≤ 4 * (q : ℝ) ^ (3 / 4 : ℝ) * Lq ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hq34) (sq_nonneg Lq)
      have hL0 : 0 ≤ Real.log u0 := Real.log_nonneg hu0_ge1
      calc 5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ) * Real.log u0
          = (5 * (q : ℝ) * Lq ^ 2) * u0 ^ (3 / 4 : ℝ) * Real.log u0 := by ring
        _ ≤ (5 * (q : ℝ) * Lq ^ 2) * (4 * (q : ℝ) ^ (3 / 4 : ℝ) * Lq ^ 2) * Real.log u0 := by
            apply mul_le_mul_of_nonneg_right _ hL0
            exact mul_le_mul_of_nonneg_left hpowu0 hA0
        _ ≤ (5 * (q : ℝ) * Lq ^ 2) * (4 * (q : ℝ) ^ (3 / 4 : ℝ) * Lq ^ 2) * (6 * Lq) := by
            apply mul_le_mul_of_nonneg_left hlogu0
            exact mul_nonneg hA0 hB0
    refine hstep.trans ?_
    calc 5 * (q : ℝ) * Lq ^ 2 * (4 * (q : ℝ) ^ (3 / 4 : ℝ) * Lq ^ 2) * (6 * Lq)
        = 120 * ((q : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ)) * (Lq ^ 2 * Lq ^ 2 * Lq) := by ring
      _ = 120 * (q : ℝ) ^ (7 / 4 : ℝ) * (Lq ^ 2 * Lq ^ 2 * Lq) := by rw [hqmul]
      _ ≤ 120 * (q : ℝ) ^ (7 / 4 : ℝ) * Lq ^ 10 := by
          apply mul_le_mul_of_nonneg_left hLq_pow
          positivity
  have hsecond : (4 * (q : ℝ) ^ 2 * Lq ^ 2) * (4 * u0 ^ (-(1 / 4 : ℝ))) ≤
      16 * (q : ℝ) ^ (7 / 4 : ℝ) * Lq ^ 10 := by
    have hstep : (4 * (q : ℝ) ^ 2 * Lq ^ 2) * (4 * u0 ^ (-(1 / 4 : ℝ)))
        ≤ (4 * (q : ℝ) ^ 2 * Lq ^ 2) * (4 * (q : ℝ) ^ (-(1 / 4 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left htail_pow (by norm_num)
    refine hstep.trans ?_
    have hq2r : (q : ℝ) ^ 2 * (q : ℝ) ^ (-(1 / 4 : ℝ)) = (q : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_add hqpos]
      norm_num
    have hLq2 : Lq ^ 2 ≤ Lq ^ 10 := pow_le_pow_right₀ hLq1 (by norm_num)
    calc (4 * (q : ℝ) ^ 2 * Lq ^ 2) * (4 * (q : ℝ) ^ (-(1 / 4 : ℝ)))
        = 16 * ((q : ℝ) ^ 2 * (q : ℝ) ^ (-(1 / 4 : ℝ))) * Lq ^ 2 := by ring
      _ = 16 * (q : ℝ) ^ (7 / 4 : ℝ) * Lq ^ 2 := by rw [hq2r]
      _ ≤ 16 * (q : ℝ) ^ (7 / 4 : ℝ) * Lq ^ 10 := by
          apply mul_le_mul_of_nonneg_left hLq2
          positivity
  calc
    (∫ t in Set.Ioc 1 u0, F t) + ∫ t in Set.Ioi u0, F t
        ≤ (5 * (q : ℝ) * Lq ^ 2 * u0 ^ (3 / 4 : ℝ) * Real.log u0) +
            ((4 * (q : ℝ) ^ 2 * Lq ^ 2) * (4 * u0 ^ (-(1 / 4 : ℝ)))) :=
          add_le_add hbound_Ioc_integral hbound_Ioi_integral
    _ ≤ 120 * (q : ℝ) ^ (7 / 4 : ℝ) * Lq ^ 10 +
          16 * (q : ℝ) ^ (7 / 4 : ℝ) * Lq ^ 10 := add_le_add hfirst hsecond
    _ = 136 * (q : ℝ) ^ (7 / 4 : ℝ) * Lq ^ 10 := by ring
    _ ≤ 200 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by
        have hqpow : 0 ≤ (q : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_nonneg hqpos.le _
        have hLq10 : 0 ≤ Lq ^ 10 := pow_nonneg (by linarith [hLq1]) 10
        have h1 : 136 * (q : ℝ) ^ (7 / 4 : ℝ) ≤ 200 * (q : ℝ) ^ (7 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hqpow
        calc 136 * (q : ℝ) ^ (7 / 4 : ℝ) * Lq ^ 10
            = (136 * (q : ℝ) ^ (7 / 4 : ℝ)) * Lq ^ 10 := by ring
          _ ≤ (200 * (q : ℝ) ^ (7 / 4 : ℝ)) * Lq ^ 10 :=
              mul_le_mul_of_nonneg_right h1 hLq10
          _ = 200 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by rw [hLqdef]

private theorem Fχ_integrableOn_S9 (q : ℕ) [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (σ : ℝ) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => ‖LeanLab.PNTPort.DirichletZF.A χ t‖ * t ^ (-(σ + 1)))
      (Set.Ioi 1) := by
  set C0 : ℝ := 2 * Real.sqrt q * (1 + Real.log q) with hC0def
  have hC0 : 0 ≤ C0 := by
    have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.le)
    positivity
  have hmajor : IntegrableOn (fun t : ℝ => C0 * t ^ (-(σ + 1))) (Set.Ioi 1) := by
    have hbase := integrableOn_Ioi_rpow_of_lt (c := 1)
      (by linarith : (-(σ + 1) : ℝ) < -1) zero_lt_one
    exact hbase.const_mul C0
  have hmeas_pow : AEStronglyMeasurable (fun t : ℝ => t ^ (-(σ + 1))) (volume.restrict (Set.Ioi 1)) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-(σ + 1))) (Set.Ioi 1) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      left
      exact ne_of_gt (lt_trans zero_lt_one ht)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hmeas_Aχ : AEStronglyMeasurable (fun t : ℝ => ‖LeanLab.PNTPort.DirichletZF.A χ t‖)
      (volume.restrict (Set.Ioi 1)) :=
    (LeanLab.PNTPort.DirichletZF.measurable_A χ).norm.aestronglyMeasurable.restrict
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ‖LeanLab.PNTPort.DirichletZF.A χ t‖ * t ^ (-(σ + 1)))
      (volume.restrict (Set.Ioi 1)) := hmeas_Aχ.mul hmeas_pow
  refine Integrable.mono' hmajor hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hpow0 : 0 ≤ t ^ (-(σ + 1)) := Real.rpow_nonneg ht0.le _
  have hA := norm_A_le_S9 q hq χ hχ t
  have hnonneg : 0 ≤ ‖LeanLab.PNTPort.DirichletZF.A χ t‖ * t ^ (-(σ + 1)) :=
    mul_nonneg (norm_nonneg _) hpow0
  rw [Real.norm_of_nonneg hnonneg, hC0def]
  exact mul_le_mul_of_nonneg_right hA hpow0

private theorem Fχ_sq_weight_integrableOn_S9 (q : ℕ) [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (σ : ℝ) (hσ : (1 / 4 : ℝ) ≤ σ) :
    IntegrableOn (fun t : ℝ =>
      (‖LeanLab.PNTPort.DirichletZF.A χ t‖ * t ^ (-(σ + 1))) ^ 2 * t ^ (5 / 4 : ℝ))
      (Set.Ioi 1) := by
  set C0 : ℝ := 2 * Real.sqrt q * (1 + Real.log q) with hC0def
  have hC00 : 0 ≤ C0 := by
    have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.le)
    positivity
  have hmajor : IntegrableOn (fun t : ℝ => C0 ^ 2 * t ^ (-(5 / 4 : ℝ))) (Set.Ioi 1) := by
    have hbase := integrableOn_Ioi_rpow_of_lt (c := 1)
      (by norm_num : (-(5 / 4 : ℝ)) < -1) zero_lt_one
    exact hbase.const_mul (C0 ^ 2)
  have hpow1 : AEStronglyMeasurable (fun t : ℝ => t ^ (-(σ + 1))) (volume.restrict (Set.Ioi 1)) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-(σ + 1))) (Set.Ioi 1) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      left
      exact ne_of_gt (lt_trans zero_lt_one ht)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hpow2 : AEStronglyMeasurable (fun t : ℝ => t ^ (5 / 4 : ℝ)) (volume.restrict (Set.Ioi 1)) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ (5 / 4 : ℝ)) (Set.Ioi 1) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      left
      exact ne_of_gt (lt_trans zero_lt_one ht)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hmeas_Aχ : AEStronglyMeasurable (fun t : ℝ => ‖LeanLab.PNTPort.DirichletZF.A χ t‖)
      (volume.restrict (Set.Ioi 1)) :=
    (LeanLab.PNTPort.DirichletZF.measurable_A χ).norm.aestronglyMeasurable.restrict
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (‖LeanLab.PNTPort.DirichletZF.A χ t‖ * t ^ (-(σ + 1))) ^ 2 * t ^ (5 / 4 : ℝ))
      (volume.restrict (Set.Ioi 1)) :=
    ((hmeas_Aχ.mul hpow1).pow 2).mul hpow2
  refine Integrable.mono' hmajor hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hpow0 : 0 ≤ t ^ (-(σ + 1)) := Real.rpow_nonneg ht0.le _
  have hA := norm_A_le_S9 q hq χ hχ t
  have hnonneg : 0 ≤ (‖LeanLab.PNTPort.DirichletZF.A χ t‖ * t ^ (-(σ + 1))) ^ 2 * t ^ (5 / 4 : ℝ) := by
    have := Real.rpow_nonneg ht0.le (5 / 4 : ℝ)
    positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hboundA2 : ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 ≤ C0 ^ 2 := by
    rw [hC0def]
    exact pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hcombine : (‖LeanLab.PNTPort.DirichletZF.A χ t‖ * t ^ (-(σ + 1))) ^ 2 * t ^ (5 / 4 : ℝ)
      = ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 * t ^ (-(2 * σ + 3 / 4)) := by
    have h1 : (‖LeanLab.PNTPort.DirichletZF.A χ t‖ * t ^ (-(σ + 1))) ^ 2
        = ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 * t ^ (-(2 * σ + 2)) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-(σ + 1))) 2,
        ← Real.rpow_mul ht0.le]
      congr 2
      norm_num
      ring
    rw [h1, mul_assoc, ← Real.rpow_add ht0]
    congr 1
    ring
  rw [hcombine]
  have hpowle : t ^ (-(2 * σ + 3 / 4)) ≤ t ^ (-(5 / 4 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ t from le_of_lt ht)
    linarith
  calc ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 * t ^ (-(2 * σ + 3 / 4))
      ≤ C0 ^ 2 * t ^ (-(2 * σ + 3 / 4)) :=
        mul_le_mul_of_nonneg_right hboundA2 (Real.rpow_nonneg ht0.le _)
    _ ≤ C0 ^ 2 * t ^ (-(5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpowle (sq_nonneg C0)


private theorem LFunction_sq_sum_strip_S9 (q : ℕ) [NeZero q] (hq : 2 ≤ q) (s : ℂ)
    (hs : (1 / 4 : ℝ) ≤ s.re) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖DirichletCharacter.LFunction χ s‖ ^ 2
    ≤ 1000 * (1 + ‖s‖) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by
  classical
  have hq1 : 1 < q := by omega
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  let F : DirichletCharacter ℂ q → ℝ → ℝ := fun χ t =>
    ‖LeanLab.PNTPort.DirichletZF.A χ t‖ * t ^ (-(s.re + 1))
  have hper : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖DirichletCharacter.LFunction χ s‖ ^ 2 ≤
        (‖s‖ ^ 2) * (4 * ∫ t in Set.Ioi 1, (F χ t) ^ 2 * t ^ (5 / 4 : ℝ)) := by
    intro χ hχmem
    have hχ : χ ≠ 1 := (Finset.mem_filter.mp hχmem).2
    have hrep := LeanLab.PNTPort.DirichletZF.LFunction_eq_integral (N := q) hχ hs0
    have hFint := Fχ_integrableOn_S9 q hq1 χ hχ s.re hs0
    have hFWint := Fχ_sq_weight_integrableOn_S9 q hq1 χ hχ s.re hs
    have hnorm : ‖DirichletCharacter.LFunction χ s‖ ≤ ‖s‖ * ∫ t in Set.Ioi 1, F χ t := by
      rw [hrep, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hupper : ∫ t in Set.Ioi 1, ‖LeanLab.PNTPort.DirichletZF.A χ t * (t : ℂ) ^ (-(s + 1))‖
          = ∫ t in Set.Ioi 1, F χ t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        dsimp only [F]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        congr 2
      calc ‖∫ t in Set.Ioi 1, LeanLab.PNTPort.DirichletZF.A χ t * (t : ℂ) ^ (-(s + 1))‖
          ≤ ∫ t in Set.Ioi 1,
              ‖LeanLab.PNTPort.DirichletZF.A χ t * (t : ℂ) ^ (-(s + 1))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ t in Set.Ioi 1, F χ t := hupper
    have hFnonneg : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ F χ t := by
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht0.le _)
    have hcs := weighted_cs_Ioi_S9 (F χ) hFnonneg hFint hFWint
    have hsq : ‖DirichletCharacter.LFunction χ s‖ ^ 2 ≤
        (‖s‖ * (∫ t in Set.Ioi 1, F χ t)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    calc ‖DirichletCharacter.LFunction χ s‖ ^ 2
        ≤ (‖s‖ * (∫ t in Set.Ioi 1, F χ t)) ^ 2 := hsq
      _ = ‖s‖ ^ 2 * (∫ t in Set.Ioi 1, F χ t) ^ 2 := by ring
      _ ≤ ‖s‖ ^ 2 * ((∫ t in Set.Ioi 1, (F χ t) ^ 2 * t ^ (5 / 4 : ℝ)) * 4) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact hcs
      _ = (‖s‖ ^ 2) * (4 * ∫ t in Set.Ioi 1, (F χ t) ^ 2 * t ^ (5 / 4 : ℝ)) := by ring
  set Sfil := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hSfil
  have hsum_le : ∑ χ ∈ Sfil, ‖DirichletCharacter.LFunction χ s‖ ^ 2 ≤
      ∑ χ ∈ Sfil, (‖s‖ ^ 2) * (4 * ∫ t in Set.Ioi 1, (F χ t) ^ 2 * t ^ (5 / 4 : ℝ)) :=
    Finset.sum_le_sum hper
  have hswap : ∑ χ ∈ Sfil, (‖s‖ ^ 2) * (4 * ∫ t in Set.Ioi 1, (F χ t) ^ 2 * t ^ (5 / 4 : ℝ))
      = ‖s‖ ^ 2 * 4 * ∫ t in Set.Ioi 1,
          (t ^ (5 / 4 - 2 * s.re - 2) *
            ∑ χ ∈ Sfil, ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2) := by
    have hint_each : ∀ χ ∈ Sfil,
        IntegrableOn (fun t : ℝ => (F χ t) ^ 2 * t ^ (5 / 4 : ℝ)) (Set.Ioi 1) := by
      intro χ hχ
      exact Fχ_sq_weight_integrableOn_S9 q hq1 χ (Finset.mem_filter.mp hχ).2 s.re hs
    have hint_each2 : ∀ χ ∈ Sfil,
        IntegrableOn (fun t : ℝ => t ^ (5 / 4 - 2 * s.re - 2) *
          ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2) (Set.Ioi 1) := by
      intro χ hχ
      have hbase := hint_each χ hχ
      refine hbase.congr_fun ?_ measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      simp only [F]
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-(s.re + 1))) 2,
        ← Real.rpow_mul ht0.le, mul_assoc, ← Real.rpow_add ht0]
      ring_nf
    have hcongr : ∀ χ ∈ Sfil,
        ∫ t in Set.Ioi 1, (F χ t) ^ 2 * t ^ (5 / 4 : ℝ)
          = ∫ t in Set.Ioi 1, t ^ (5 / 4 - 2 * s.re - 2) *
              ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 := by
      intro χ hχ
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      simp only [F]
      rw [mul_pow, ← Real.rpow_natCast (t ^ (-(s.re + 1))) 2,
        ← Real.rpow_mul ht0.le, mul_assoc, ← Real.rpow_add ht0]
      ring_nf
    rw [Finset.sum_congr rfl (fun χ hχ => by rw [hcongr χ hχ])]
    have hinter : ∫ t in Set.Ioi 1, t ^ (5 / 4 - 2 * s.re - 2) *
          ∑ χ ∈ Sfil, ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2
        = ∑ χ ∈ Sfil, ∫ t in Set.Ioi 1, t ^ (5 / 4 - 2 * s.re - 2) *
          ‖LeanLab.PNTPort.DirichletZF.A χ t‖ ^ 2 := by
      rw [← MeasureTheory.integral_finsetSum Sfil hint_each2]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [Finset.mul_sum]
    rw [hinter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    ring
  refine hsum_le.trans ?_
  rw [hswap]
  have hint_bound := integral_sum_A_sq_le_S9 q hq1 s.re hs
  have hmul := mul_le_mul_of_nonneg_left hint_bound
    (by positivity : (0 : ℝ) ≤ ‖s‖ ^ 2 * 4)
  refine hmul.trans ?_
  have hsle : ‖s‖ ^ 2 ≤ (1 + ‖s‖) ^ 2 := by
    have : 0 ≤ ‖s‖ := norm_nonneg s
    nlinarith
  have h1 : ‖s‖ ^ 2 * 4 * (200 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10)
      = 800 * ‖s‖ ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by ring
  rw [h1]
  have hqpow : 0 ≤ (q : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hlogpow : 0 ≤ (1 + Real.log q) ^ 10 := by positivity
  have hcoef : 800 * ‖s‖ ^ 2 ≤ 1000 * (1 + ‖s‖) ^ 2 := by nlinarith [hsle, sq_nonneg ‖s‖]
  calc 800 * ‖s‖ ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10
      = (800 * ‖s‖ ^ 2) * ((q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by ring
    _ ≤ (1000 * (1 + ‖s‖) ^ 2) * ((q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by
        apply mul_le_mul_of_nonneg_right hcoef
        positivity
    _ = 1000 * (1 + ‖s‖) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by ring


private theorem LFunction_deriv_sq_sum_line_S9 (q : ℕ) [NeZero q] (hq : 2 ≤ q) (t : ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖deriv (DirichletCharacter.LFunction χ) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
    ≤ 20000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by
  classical
  let c : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let R : ℝ := 1 / 4
  let g : DirichletCharacter ℂ q → ℂ → ℂ := fun χ z =>
    if χ = 1 then 0 else DirichletCharacter.LFunction χ z
  let Φ : ℂ → EuclideanSpace ℂ (DirichletCharacter ℂ q) :=
    fun z => WithLp.toLp 2 (fun χ : DirichletCharacter ℂ q => g χ z)
  have hgdiff : ∀ χ z, DifferentiableAt ℂ (g χ) z := by
    intro χ z
    by_cases hχ : χ = 1
    · simp only [g, hχ, if_true]
      exact differentiableAt_const (0 : ℂ)
    · have hfun : g χ = DirichletCharacter.LFunction χ := by
        funext w
        simp [g, hχ]
      rw [hfun]
      exact DirichletCharacter.differentiable_LFunction hχ z
  have hΦdiff : Differentiable ℂ Φ := by
    rw [differentiable_euclidean]
    intro χ z
    simpa [Φ] using hgdiff χ z
  have hderiv_coord : ∀ z (χ : DirichletCharacter ℂ q),
      (deriv Φ z) χ = deriv (g χ) z := by
    intro z χ
    let e := PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : DirichletCharacter ℂ q => ℂ)
    have hψ : HasDerivAt (fun w : ℂ => fun χ : DirichletCharacter ℂ q => g χ w)
        (fun χ => deriv (g χ) z) z := by
      rw [hasDerivAt_pi]
      intro χ
      exact (hgdiff χ z).hasDerivAt
    have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z hψ
    have hcomp' : HasDerivAt Φ (e.symm.toContinuousLinearMap (fun χ => deriv (g χ) z)) z := by
      convert hcomp using 1
      funext w
      rfl
    have hderiv_eq : deriv Φ z = WithLp.toLp 2 (fun χ => deriv (g χ) z) := by
      rw [hcomp'.deriv]
      rfl
    rw [hderiv_eq]
  have hR : 0 < R := by norm_num [R]
  have hΦ_diffOn : DiffContOnCl ℂ Φ (Metric.ball c R) :=
    hΦdiff.differentiableOn.diffContOnCl
  let B : ℝ := 1000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10
  have hB0 : 0 ≤ B := by
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hqpow : (0 : ℝ) ≤ (q : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_nonneg hq0 _
    have hlogpow : (0 : ℝ) ≤ (1 + Real.log q) ^ 10 := by positivity
    positivity
  have hC : ∀ z ∈ Metric.sphere c R, ‖Φ z‖ ≤ Real.sqrt B := by
    intro z hz
    have hz_norm : ‖z - c‖ = R := by
      simpa [Metric.mem_sphere] using hz
    have hre_c : c.re = 1 / 2 := by simp [c]
    have hre_z_ge : (1 / 4 : ℝ) ≤ z.re := by
      have h1 : |z.re - c.re| ≤ ‖z - c‖ := by
        have := Complex.abs_re_le_norm (z - c)
        simpa [Complex.sub_re] using this
      rw [hz_norm] at h1
      have hRval : R = 1 / 4 := rfl
      rw [hRval] at h1
      rw [hre_c] at h1
      have := abs_le.mp h1
      linarith [this.1]
    have hstrip := LFunction_sq_sum_strip_S9 q hq z hre_z_ge
    have hnorm_eq : ‖Φ z‖ ^ 2 =
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ‖DirichletCharacter.LFunction χ z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Φ, PiLp.toLp_apply, g]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro χ hχ
      by_cases hχ1 : χ = 1
      · simp [hχ1]
      · simp [hχ1]
    have hz_le : 1 + ‖z‖ ≤ 2 + |t| := by
      have h1 : ‖z‖ ≤ ‖c‖ + R := by
        calc ‖z‖ = ‖c + (z - c)‖ := by rw [add_sub_cancel]
          _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
          _ = ‖c‖ + R := by rw [hz_norm]
      have hc : ‖c‖ ≤ 1 / 2 + |t| := by
        calc ‖c‖ = ‖((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by simp [c]
          _ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 1 / 2 + |t| := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2),
                norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hRval : R = 1 / 4 := rfl
      rw [hRval] at h1
      linarith [hc, h1, abs_nonneg t]
    have hB_le : ‖Φ z‖ ^ 2 ≤ B := by
      rw [hnorm_eq]
      refine hstrip.trans ?_
      dsimp [B]
      have hsq : (1 + ‖z‖) ^ 2 ≤ (2 + |t|) ^ 2 := by
        have hz0 : 0 ≤ 1 + ‖z‖ := by positivity
        exact pow_le_pow_left₀ hz0 hz_le 2
      have hqpow : 0 ≤ (q : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
      have hlogpow : 0 ≤ (1 + Real.log q) ^ 10 := by positivity
      gcongr
    exact Real.le_sqrt_of_sq_le hB_le
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (f := Φ) hR hΦ_diffOn hC
  have hsq : ‖deriv Φ c‖ ^ 2 ≤ (Real.sqrt B / R) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hcauchy 2
  have hLHS : ‖deriv Φ c‖ ^ 2 =
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖deriv (DirichletCharacter.LFunction χ) c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hderiv_coord c]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro χ hχ
    by_cases hχ1 : χ = 1
    · simp [g, hχ1]
    · simp [g, hχ1]
  have hbound : (Real.sqrt B / R) ^ 2 = 16 * B := by
    rw [div_pow, Real.sq_sqrt hB0]
    have hR2 : R ^ 2 = 1 / 16 := by norm_num [R]
    rw [hR2]
    field_simp
  have hfinal : ‖deriv Φ c‖ ^ 2 ≤ 16000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) *
      (1 + Real.log q) ^ 10 := by
    have := hsq.trans_eq hbound
    have hB : 16 * B = 16000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) *
        (1 + Real.log q) ^ 10 := by
      dsimp [B]; ring
    rwa [hB] at this
  rw [hLHS] at hfinal
  have hmono : 16000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10
      ≤ 20000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num
  exact hfinal.trans hmono


private theorem LFunction_star_conj_S9 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction (star χ) (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.LFunction χ s) := by
  have hstar : star χ ≠ 1 := by
    rw [MulChar.star_eq_inv]
    exact inv_ne_one.mpr hne
  have hf_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction (star χ)) Set.univ :=
    (DirichletCharacter.differentiable_LFunction hstar).differentiableOn.analyticOnNhd
      isOpen_univ
  have hg_an : AnalyticOnNhd ℂ
      (fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (differentiableAt_conj_conj_iff.mpr
        (DirichletCharacter.differentiable_LFunction hne (starRingEnd ℂ z))).differentiableWithinAt)
      isOpen_univ
  have hgz (z : ℂ) (hz : 1 < z.re) :
      starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)) =
        DirichletCharacter.LFunction (star χ) z := by
    rw [DirichletCharacter.LFunction_eq_LSeries (star χ) hz,
      DirichletCharacter.LFunction_eq_LSeries χ (by rwa [Complex.conj_re]),
      LSeries, LSeries, Complex.conj_tsum]
    refine tsum_congr (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← Complex.conj_cpow _ _ (by rw [Complex.natCast_arg]; positivity), Complex.conj_natCast]
    congr 1
  have heq : Set.EqOn (fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)))
      (DirichletCharacter.LFunction (star χ)) Set.univ := by
    refine hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an isPreconnected_univ (Set.mem_univ 2) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact hgz z hz
  have h := heq (Set.mem_univ (starRingEnd ℂ s))
  simp only [Complex.conj_conj] at h
  exact h.symm

private theorem deriv_LFunction_star_conj_S9 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) :
    deriv (DirichletCharacter.LFunction (star χ)) (starRingEnd ℂ s) =
      starRingEnd ℂ (deriv (DirichletCharacter.LFunction χ) s) := by
  have hfun : DirichletCharacter.LFunction (star χ) =
      starRingEnd ℂ ∘ DirichletCharacter.LFunction χ ∘ starRingEnd ℂ := by
    funext z
    have h := LFunction_star_conj_S9 χ hne (starRingEnd ℂ z)
    simp only [Complex.conj_conj] at h
    exact h
  rw [hfun, deriv_conj_conj]
  simp

private theorem norm_iteratedDeriv_conj_eq_S9 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (k : ℕ) (hk : k ≤ 1) (s : ℂ) :
    ‖iteratedDeriv k (DirichletCharacter.LFunction (star χ)) (starRingEnd ℂ s)‖ =
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ) s‖ := by
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · simp only [iteratedDeriv_zero]
    rw [LFunction_star_conj_S9 χ hχ s, Complex.norm_conj]
  · simp only [iteratedDeriv_one]
    rw [deriv_LFunction_star_conj_S9 χ hχ s, Complex.norm_conj]

private theorem sum_norm_iteratedDeriv_conj_S9 (q : ℕ) [NeZero q] (k : ℕ) (hk : k ≤ 1)
    (s : ℂ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (starRingEnd ℂ s)‖ ^ 2
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) s‖ ^ 2 := by
  classical
  have hstar_ne : ∀ χ : DirichletCharacter ℂ q, star χ ≠ 1 ↔ χ ≠ 1 := by
    intro χ
    rw [MulChar.star_eq_inv]
    exact inv_ne_one
  refine Finset.sum_nbij' (s := (Finset.univ : Finset
      (DirichletCharacter ℂ q)).filter (· ≠ 1))
    (t := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1))
    (fun χ => star χ) (fun χ => star χ) ?_ ?_ ?_ ?_ ?_
  · intro χ hχ
    rw [Finset.mem_filter] at hχ ⊢
    exact ⟨Finset.mem_univ _, (hstar_ne χ).mpr hχ.2⟩
  · intro χ hχ
    rw [Finset.mem_filter] at hχ ⊢
    exact ⟨Finset.mem_univ _, (hstar_ne χ).mpr hχ.2⟩
  · intro χ _
    exact star_star χ
  · intro χ _
    exact star_star χ
  · intro χ hχ
    have hχne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hstarχ : star χ ≠ 1 := (hstar_ne χ).mpr hχne
    have h := norm_iteratedDeriv_conj_eq_S9 (star χ) hstarχ k hk s
    have h' : ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (starRingEnd ℂ s)‖ =
        ‖iteratedDeriv k (DirichletCharacter.LFunction (star χ)) s‖ := by
      simpa using h
    rw [h']


private lemma exists_log_rpow_le_mul_rpow_S9 (c δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ X : ℝ, Real.exp 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → (Real.log x) ^ c ≤ C * x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop c hδ).bound hC
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (h.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨max X (Real.exp 1), le_max_right _ _, fun x hx => ?_⟩
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hexp : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨h1, h2⟩ := hX x hxX
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hexp
  have hL1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hexp
  have hLp : 0 < Real.log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hLp.le _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at h1
  exact h1

private theorem hyp2_bounds_S9 (c1 c2 c3 : ℝ) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q],
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q →
      let L : ℝ := Real.log N
      1 ≤ L ∧ 1 ≤ A ∧
      (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) / A ∧
      (N : ℝ) / A ≤ (N : ℝ) ^ (3 / 5 : ℝ) ∧
      |lam| * (N : ℝ) ≤ (N : ℝ) ∧
      T0cut N A lam ≤ 33 * (N : ℝ) ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * L ^ (-c1) ∧
      (q : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ) ∧
      L ^ (-(3 * c1) / 4 - 3) ≤ (N : ℝ) ^ (1 / 12 : ℝ) ∧
      (q : ℝ) * ((N : ℝ) / A) ≤ (N : ℝ) ^ (3 / 4 : ℝ) ∧
      5 * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ 2 := by
  classical
  set D : ℝ := |c1| + |c3| + 4 with hDdef
  obtain ⟨X1, hX1exp, hX1⟩ := exists_log_rpow_le_mul_rpow_S9 (c1 - 2 * c3) (1 / 5 : ℝ) 1
    (by norm_num) (by norm_num)
  obtain ⟨X2, hX2exp, hX2⟩ := exists_log_rpow_le_mul_rpow_S9 (-c3) (1 / 5 : ℝ) 1
    (by norm_num) (by norm_num)
  obtain ⟨X3, hX3exp, hX3⟩ := exists_log_rpow_le_mul_rpow_S9 D (1 / 12 : ℝ) 1
    (by norm_num) (by norm_num)
  have hX1pos : 0 < X1 := lt_of_lt_of_le (Real.exp_pos 1) hX1exp
  have hX2pos : 0 < X2 := lt_of_lt_of_le (Real.exp_pos 1) hX2exp
  have hX3pos : 0 < X3 := lt_of_lt_of_le (Real.exp_pos 1) hX3exp
  refine ⟨max (max (max X1 X2) X3) 16, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro N A lam q _ hN hH
  have hN3 : (3 : ℝ) ≤ N := by
    have : (16 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
    linarith
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNX1 : X1 ≤ (N : ℝ) := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hN
  have hNX2 : X2 ≤ (N : ℝ) := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hN
  have hNX3 : X3 ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < L := by linarith
  have hLc3_low : (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ L ^ c3 := by
    have h1 : L ^ (-c3) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by simpa using hX2 N hNX2
    have h3 : ((N : ℝ) ^ (1 / 5 : ℝ))⁻¹ ≤ (L ^ (-c3))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hLpos (-c3)) h1
    have h4 : (L ^ (-c3))⁻¹ = L ^ c3 := by
      rw [Real.rpow_neg hLpos.le, inv_inv]
    have h5 : ((N : ℝ) ^ (1 / 5 : ℝ))⁻¹ = (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [Real.rpow_neg hNpos.le]
    rwa [h4, h5] at h3
  have hLD : L ^ D ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by simpa using hX3 N hNX3
  have hLc1' : L ^ (-c1) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
    have hnegc1_le_D : -c1 ≤ D := by
      dsimp [D]
      have hc3 : 0 ≤ |c3| := abs_nonneg c3
      by_cases hc : 0 ≤ c1
      · have hc1 : |c1| = c1 := abs_of_nonneg hc
        linarith
      · have hc' : c1 ≤ 0 := le_of_not_ge hc
        have hc1 : |c1| = -c1 := abs_of_nonpos hc'
        linarith
    exact (Real.rpow_le_rpow_of_exponent_le hL1 hnegc1_le_D).trans hLD
  obtain ⟨hA1, hA2, hq1, _, hq3, hlam⟩ := hH
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hA_low : (N : ℝ) ^ (2 / 5 : ℝ) ≤ A := by
    calc (N : ℝ) ^ (2 / 5 : ℝ)
        = (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          norm_num
      _ ≤ (N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3 :=
          mul_le_mul_of_nonneg_left hLc3_low (Real.rpow_nonneg hNpos.le _)
      _ ≤ A := hA1
  have hAge1 : (1 : ℝ) ≤ A := by
    have h := Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 2 / 5 by norm_num)
    exact le_trans h hA_low
  have hH_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hApos]
    calc (N : ℝ) ^ (1 / 3 : ℝ) * A ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hA2 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]
          norm_num
  have hH_le : (N : ℝ) / A ≤ (N : ℝ) ^ (3 / 5 : ℝ) := by
    rw [div_le_iff₀ hApos]
    calc (N : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_add hNpos]
          norm_num
      _ ≤ (N : ℝ) ^ (3 / 5 : ℝ) * A :=
          mul_le_mul_of_nonneg_left hA_low (Real.rpow_nonneg hNpos.le _)
  have hq_le : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * L ^ (-c1) := by
    refine hq3.trans ?_
    have hpow : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (N : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
      congr 1
      norm_num
    have hA2sq : A ^ 2 ≤ (N : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← hpow]
      exact pow_le_pow_left₀ hApos.le hA2 2
    have hLnegpos : 0 < L ^ (-c1) := Real.rpow_pos_of_pos hLpos _
    calc A ^ 2 / (N : ℝ) * L ^ (-c1)
        ≤ (N : ℝ) ^ (4 / 3 : ℝ) / (N : ℝ) * L ^ (-c1) := by
          gcongr
      _ = (N : ℝ) ^ (1 / 3 : ℝ) * L ^ (-c1) := by
          have hdiv : (N : ℝ) ^ (4 / 3 : ℝ) / (N : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) := by
            rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hNpos, Real.rpow_one]
            field_simp [hNpos.ne']
          rw [hdiv]
  have hq_le2 : (q : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ) := by
    calc (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * L ^ (-c1) := hq_le
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) :=
          mul_le_mul_of_nonneg_left hLc1' (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (5 / 12 : ℝ) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          norm_num
  have hlam_bnd : |lam| * (N : ℝ) ≤ (N : ℝ) := by
    set τ : ℝ := A ^ 2 / (N : ℝ) * L ^ (-c1) with hτdef
    have hτpos : 0 < τ := by
      rw [hτdef]
      have : 0 < L ^ (-c1) := Real.rpow_pos_of_pos hLpos _
      positivity
    have hlam_le : |lam| ≤ 1 / ((q : ℝ) * τ) := hlam
    have hqτ_ge : τ ≤ (q : ℝ) * τ := by nlinarith [hqge1, hτpos]
    have hlam_le' : |lam| ≤ 1 / τ := by
      calc |lam| ≤ 1 / ((q : ℝ) * τ) := hlam_le
        _ ≤ 1 / τ := one_div_le_one_div_of_le hτpos hqτ_ge
    have hNτ : (N : ℝ) / τ = (N : ℝ) ^ 2 / A ^ 2 * L ^ c1 := by
      rw [hτdef]
      have hLc1pos : 0 < L ^ c1 := Real.rpow_pos_of_pos hLpos _
      field_simp [hApos.ne', hLpos.ne']
      rw [Real.rpow_neg hLpos.le]
      field_simp [hLc1pos.ne']
    have hstep1 : |lam| * (N : ℝ) ≤ (N : ℝ) / τ := by
      calc |lam| * (N : ℝ) ≤ (1 / τ) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hlam_le' hNpos.le
        _ = (N : ℝ) / τ := by ring
    rw [hNτ] at hstep1
    have hN2_le : (N : ℝ) ^ 2 / A ^ 2 * L ^ c1 ≤ (N : ℝ) := by
      have hA2pos : 0 < A ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hA2pos]
      have hA2low : (N : ℝ) ^ (6 / 5 : ℝ) * L ^ (2 * c3) ≤ A ^ 2 := by
        have hA1sq : ((N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3) ^ 2 ≤ A ^ 2 :=
          pow_le_pow_left₀ (by positivity) hA1 2
        have hEq : ((N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3) ^ 2 =
            (N : ℝ) ^ (6 / 5 : ℝ) * L ^ (2 * c3) := by
          rw [mul_pow]
          congr 1
          · rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
            congr 1; norm_num
          · rw [← Real.rpow_natCast (L ^ c3) 2, ← Real.rpow_mul hLpos.le]
            congr 1; ring
        rwa [← hEq]
      have hEq : (N : ℝ) ^ 2 * L ^ c1 = (N : ℝ) ^ (11 / 5 : ℝ) * L ^ (2 * c3) *
          ((N : ℝ) ^ (-(1 / 5 : ℝ)) * L ^ (c1 - 2 * c3)) := by
        have h1 : (N : ℝ) ^ (11 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) = (N : ℝ) ^ 2 := by
          rw [← Real.rpow_add hNpos]
          have h2 : (11 / 5 : ℝ) + -(1 / 5 : ℝ) = (2 : ℝ) := by norm_num
          rw [h2]
          exact Real.rpow_natCast (N : ℝ) 2
        have h2 : L ^ (2 * c3) * L ^ (c1 - 2 * c3) = L ^ c1 := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        calc (N : ℝ) ^ 2 * L ^ c1
            = ((N : ℝ) ^ (11 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
                (L ^ (2 * c3) * L ^ (c1 - 2 * c3)) := by rw [h1, h2]
          _ = (N : ℝ) ^ (11 / 5 : ℝ) * L ^ (2 * c3) *
                ((N : ℝ) ^ (-(1 / 5 : ℝ)) * L ^ (c1 - 2 * c3)) := by ring
      rw [hEq]
      have hbnd : (N : ℝ) ^ (-(1 / 5 : ℝ)) * L ^ (c1 - 2 * c3) ≤ 1 := by
        have h1 : L ^ (c1 - 2 * c3) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by simpa using hX1 N hNX1
        have h2 : (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) ^ (1 / 5 : ℝ) = 1 := by
          rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]
        calc (N : ℝ) ^ (-(1 / 5 : ℝ)) * L ^ (c1 - 2 * c3)
            ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) ^ (1 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le _)
          _ = 1 := h2
      have hnonneg : 0 ≤ (N : ℝ) ^ (11 / 5 : ℝ) * L ^ (2 * c3) := by
        have : 0 < L ^ (2 * c3) := Real.rpow_pos_of_pos hLpos _
        positivity
      have hNp : (N : ℝ) ^ (6 / 5 : ℝ) * (N : ℝ) = (N : ℝ) ^ (11 / 5 : ℝ) := by
        calc (N : ℝ) ^ (6 / 5 : ℝ) * (N : ℝ)
            = (N : ℝ) ^ (6 / 5 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (6 / 5 + 1) := (Real.rpow_add hNpos _ _).symm
          _ = (N : ℝ) ^ (11 / 5 : ℝ) := by congr 1; norm_num
      have hlowN := mul_le_mul_of_nonneg_right hA2low hNpos.le
      calc (N : ℝ) ^ (11 / 5 : ℝ) * L ^ (2 * c3) *
            ((N : ℝ) ^ (-(1 / 5 : ℝ)) * L ^ (c1 - 2 * c3))
          ≤ (N : ℝ) ^ (11 / 5 : ℝ) * L ^ (2 * c3) * 1 :=
            mul_le_mul_of_nonneg_left hbnd hnonneg
        _ = (N : ℝ) ^ (11 / 5 : ℝ) * L ^ (2 * c3) := by ring
        _ = ((N : ℝ) ^ (6 / 5 : ℝ) * L ^ (2 * c3)) * (N : ℝ) := by
            rw [← hNp]; ring
        _ ≤ A ^ 2 * (N : ℝ) := hlowN
        _ = (N : ℝ) * A ^ 2 := by ring
    exact hstep1.trans hN2_le
  have hHleN : (N : ℝ) / A ≤ (N : ℝ) := by
    refine hH_le.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show (3 / 5 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have hT0 : T0cut N A lam ≤ 33 * (N : ℝ) := by
    unfold T0cut
    have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
    have hsum : |lam| * (N : ℝ) + (N : ℝ) / A ≤ 2 * (N : ℝ) := by linarith [hlam_bnd, hHleN]
    calc 4 * Real.pi * (|lam| * (N : ℝ) + (N : ℝ) / A)
        ≤ 4 * Real.pi * (2 * (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hsum
          positivity
      _ ≤ 4 * 4 * (2 * (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpi (by norm_num)
      _ = 32 * (N : ℝ) := by ring
      _ ≤ 33 * (N : ℝ) := by linarith [hNpos]
  have hLex : L ^ (-(3 * c1) / 4 - 3) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
    have he : (-(3 * c1) / 4 - 3) ≤ D := by
      dsimp [D]
      have h3 : 0 ≤ |c3| := abs_nonneg c3
      by_cases hc : 0 ≤ c1
      · have h1 : |c1| = c1 := abs_of_nonneg hc
        linarith
      · have hc' : c1 ≤ 0 := le_of_not_ge hc
        have h1 : |c1| = -c1 := abs_of_nonpos hc'
        linarith
    exact (Real.rpow_le_rpow_of_exponent_le hL1 he).trans hLD
  have hqH : (q : ℝ) * ((N : ℝ) / A) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h2 : (q : ℝ) * ((N : ℝ) / A) ≤ A * L ^ (-c1) := by
      calc (q : ℝ) * ((N : ℝ) / A) ≤ (A ^ 2 / (N : ℝ) * L ^ (-c1)) * ((N : ℝ) / A) :=
            mul_le_mul_of_nonneg_right hq3 (div_nonneg hNpos.le hApos.le)
        _ = A * L ^ (-c1) := by field_simp [hApos.ne', hNpos.ne']
    have h3 : A * L ^ (-c1) ≤ (N : ℝ) ^ (2 / 3 : ℝ) * L ^ (-c1) :=
      mul_le_mul_of_nonneg_right hA2 (Real.rpow_pos_of_pos hLpos _).le
    have h5 : (N : ℝ) ^ (2 / 3 : ℝ) * L ^ (-c1) ≤
        (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_left hLc1' (Real.rpow_nonneg hNpos.le _)
    have h6 : (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    exact (h2.trans h3).trans (le_trans h5 (le_of_eq h6))
  have h5N : 5 * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hNpow : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hNpow2 : (N : ℝ) ≤ (N : ℝ) ^ (5 / 4 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hN1 (show (1 : ℝ) ≤ 5 / 4 by norm_num)
      simpa using this
    have h1 : 5 * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNpos.le _)
    have h2 : (N : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (7 / 4 : ℝ) := by
      calc (N : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + 3 / 4 : ℝ) := (Real.rpow_add hNpos _ _).symm
        _ = (N : ℝ) ^ (7 / 4 : ℝ) := by congr 1; norm_num
    have h3 : (N : ℝ) ^ (7 / 4 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [h2] at h1
    have h4 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4] at h3
    exact h1.trans h3
  exact ⟨hL1, hAge1, hH_ge, hH_le, hlam_bnd, hT0, hq_le, hq_le2, hLex, hqH, h5N⟩

private theorem Lk_sq_cont_S9 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (k : ℕ) : Continuous (fun t : ℝ =>
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) := by
  have hd := DirichletCharacter.differentiable_LFunction hχ
  have hc : Continuous (iteratedDeriv k (DirichletCharacter.LFunction χ)) :=
    (hd.contDiff (n := ⊤)).continuous_iteratedDeriv k (by simp)
  exact ((hc.comp (by fun_prop)).norm).pow 2

/-- Lemma 2 (`zhan_lemma2_leaf`) on a shifted window, with the window enlarged to length
`max H (U^{1/3})` so that Lemma 2's `T^{1/3} ≤ H` can be met: for `U ≥ T₀`, `0 ≤ U`,
`U ≤ 128H³`, `1 ≤ qH`, `1 ≤ L`, `log (8qH) ≤ 2L`,
`Σ_{χ≠χ₀} ∫_U^{U+H} |L^{(k)}(1/2+it,χ)|² ≤ 64 max(K,0) qH L³`. -/
private theorem Lk_window_above_S9 (K T₀ : ℝ)
    (hL2 : ∀ (q : ℕ) [NeZero q] (T Hh : ℝ) (k : ℕ), k ≤ 1 → T₀ ≤ T →
      T ^ (1 / 3 : ℝ) ≤ Hh →
      ∑ χ : DirichletCharacter ℂ q, ∫ t in T..(T + Hh),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ K * q * Hh * Real.log (q * Hh) ^ (2 * k + 1))
    (q : ℕ) [NeZero q] (k : ℕ) (U H L : ℝ)
    (hk : k ≤ 1) (hT : T₀ ≤ U) (hU0 : 0 ≤ U) (hH0 : 0 < H)
    (henl : U ≤ 128 * H ^ 3) (hone : 1 ≤ (q : ℝ) * H)
    (hL1 : 1 ≤ L) (hLlog : Real.log (8 * ((q : ℝ) * H)) ≤ 2 * L) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc U (U + H),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ 64 * max K 0 * ((q : ℝ) * H) * L ^ 3 := by
  classical
  set H' : ℝ := max H (U ^ (1 / 3 : ℝ)) with hH'def
  have hHle : H ≤ H' := le_max_left _ _
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have henl' : U ≤ (8 * H) ^ 3 := by
    rw [show (8 * H) ^ 3 = 512 * H ^ 3 by ring]
    linarith
  have hU13 : U ^ (1 / 3 : ℝ) ≤ 8 * H := by
    calc U ^ (1 / 3 : ℝ) ≤ ((8 * H) ^ 3 : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hU0 henl' (by norm_num)
      _ = 8 * H := by
          rw [show ((8 * H) ^ 3 : ℝ) = (8 * H) ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast _ 3).symm,
            ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 8 * H)]
          norm_num
  have hH'le8 : H' ≤ 8 * H := max_le (by linarith) hU13
  have hH'pos : 0 < H' := lt_of_lt_of_le hH0 hHle
  have hqH'1 : 1 ≤ (q : ℝ) * H' := le_trans hone (by
    have := mul_le_mul_of_nonneg_left hHle hq0; linarith)
  -- (1) enlarge the window, character by character
  have step1 : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc U (U + H),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc U (U + H'),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
    refine Finset.sum_le_sum (fun χ hχ => ?_)
    have hmem : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hcont : Continuous (fun t : ℝ =>
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) := by
      have hd := DirichletCharacter.differentiable_LFunction hmem
      have hc : Continuous (iteratedDeriv k (DirichletCharacter.LFunction χ)) :=
        (hd.contDiff (n := ⊤)).continuous_iteratedDeriv k (by simp)
      exact ((hc.comp (by fun_prop)).norm).pow 2
    refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
    · exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun t => by positivity)
    · exact Filter.Eventually.of_forall (fun t ht => ⟨ht.1, le_trans ht.2 (by linarith)⟩)
  -- (2) drop the principal character
  have step2 : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc U (U + H'),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t in Set.Ioc U (U + H'),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => integral_nonneg (fun t => by positivity))
  -- (3) Lemma 2 on the shifted, enlarged window
  have hH'13 : U ^ (1 / 3 : ℝ) ≤ H' := le_max_right _ _
  have hbig : ∑ χ : DirichletCharacter ℂ q, ∫ t in Set.Ioc U (U + H'),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ K * q * H' * Real.log (q * H') ^ (2 * k + 1) := by
    refine le_trans (le_of_eq ?_) (hL2 q U H' k hk hT hH'13)
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    exact (intervalIntegral.integral_of_le (by linarith)).symm
  -- (4) the logarithms
  have hlogle : Real.log (q * H') ≤ 2 * L := by
    have hmul : (q : ℝ) * H' ≤ 8 * ((q : ℝ) * H) := by
      have := mul_le_mul_of_nonneg_left hH'le8 hq0; linarith
    calc Real.log (q * H') ≤ Real.log (8 * ((q : ℝ) * H)) :=
          Real.log_le_log (by positivity) hmul
      _ ≤ 2 * L := hLlog
  have hlog0 : 0 ≤ Real.log (q * H') := Real.log_nonneg hqH'1
  have hpow : Real.log (q * H') ^ (2 * k + 1) ≤ 8 * L ^ 3 := by
    by_cases hsmall : Real.log (q * H') ≤ 1
    · have h1 : Real.log (q * H') ^ (2 * k + 1) ≤ 1 := pow_le_one₀ hlog0 hsmall
      have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
      linarith [h1, hL3]
    · have hlarge : (1 : ℝ) ≤ Real.log (q * H') := by
        have h2 := not_le.mp hsmall
        linarith
      have h1 : Real.log (q * H') ^ (2 * k + 1) ≤ Real.log (q * H') ^ 3 :=
        pow_le_pow_right₀ hlarge (by omega)
      have h2 : Real.log (q * H') ^ 3 ≤ (2 * L) ^ 3 :=
        pow_le_pow_left₀ hlog0 hlogle 3
      have h3 : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
      linarith [h1, h2, h3]
  -- (5) constants
  have hK'0 : 0 ≤ max K 0 := le_max_right _ _
  have hX : 0 ≤ Real.log (q * H') ^ (2 * k + 1) := by positivity
  have hstep : K * q * H' * Real.log (q * H') ^ (2 * k + 1) ≤
      max K 0 * q * H' * (8 * L ^ 3) := by
    have hKq : K * q * H' ≤ max K 0 * q * H' := by
      have h1 : K * (q : ℝ) ≤ max K 0 * q :=
        mul_le_mul_of_nonneg_right (le_max_left K 0) hq0
      nlinarith [h1, hH'pos.le]
    calc K * q * H' * Real.log (q * H') ^ (2 * k + 1)
        ≤ max K 0 * q * H' * Real.log (q * H') ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_right hKq hX
      _ ≤ max K 0 * q * H' * (8 * L ^ 3) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hfin : max K 0 * q * H' * (8 * L ^ 3) ≤ 64 * max K 0 * ((q : ℝ) * H) * L ^ 3 := by
    have h1 : max K 0 * q * H' ≤ max K 0 * q * (8 * H) := by
      have := mul_le_mul_of_nonneg_left hH'le8 (by positivity : (0 : ℝ) ≤ max K 0 * q)
      nlinarith [this]
    have h2 : max K 0 * q * H' * (8 * L ^ 3) ≤ max K 0 * q * (8 * H) * (8 * L ^ 3) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith [h2]
  exact le_trans (le_trans (le_trans step1 step2) hbig) (le_trans hstep hfin)

private theorem Lk_line_bound_S9 (q : ℕ) [NeZero q] (hq : 2 ≤ q) (k : ℕ) (hk : k ≤ 1) (t : ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
    ≤ 20000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have hsre : (1 / 2 + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    have h := LFunction_sq_sum_strip_S9 q hq (1 / 2 + (t : ℂ) * Complex.I) (by rw [hsre]; norm_num)
    simp only [iteratedDeriv_zero]
    refine h.trans ?_
    have hnorm : ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 / 2 + |t| := by
      have h1 : ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ :=
        norm_add_le _ _
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have h3 : ‖(t : ℂ) * Complex.I‖ = |t| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      linarith
    have h1 : 1 + ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 2 + |t| := by
      linarith [norm_nonneg ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)]
    have h2 : (1 + ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 ≤ (2 + |t|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 1000 * (1 + ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 ≤ 20000 * (2 + |t|) ^ 2 := by
      nlinarith [h2]
    have hqpow : 0 ≤ (q : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hlogp : 0 ≤ (1 + Real.log q) ^ 10 := by positivity
    calc 1000 * (1 + ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖) ^ 2 *
            (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10
        = (1000 * (1 + ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖) ^ 2) *
            ((q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by ring
      _ ≤ (20000 * (2 + |t|) ^ 2) *
            ((q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by
          apply mul_le_mul_of_nonneg_right h3
          exact mul_nonneg hqpow hlogp
      _ = 20000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by ring
  · simp only [iteratedDeriv_one]
    exact LFunction_deriv_sq_sum_line_S9 q hq t

private theorem Lk_line_bound_T_S9 (q : ℕ) [NeZero q] (hq : 2 ≤ q) (k : ℕ) (hk : k ≤ 1)
    (T t : ℝ) (hT : 0 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
    ≤ 20000 * (2 + T) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by
  have h := Lk_line_bound_S9 q hq k hk t
  have habs : |t| ≤ T := abs_le.mpr ⟨by linarith, htT⟩
  have hsq : (2 + |t|) ^ 2 ≤ (2 + T) ^ 2 := by
    have h0 : 0 ≤ 2 + |t| := by positivity
    exact pow_le_pow_left₀ h0 (by linarith) 2
  have hqpow : 0 ≤ (q : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hlogp : 0 ≤ (1 + Real.log q) ^ 10 := by positivity
  calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ 20000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := h
    _ ≤ 20000 * (2 + T) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by
        have h1 : 20000 * (2 + |t|) ^ 2 ≤ 20000 * (2 + T) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
        calc 20000 * (2 + |t|) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10
            = (20000 * (2 + |t|) ^ 2) * ((q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by ring
          _ ≤ (20000 * (2 + T) ^ 2) * ((q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg hqpow hlogp)
          _ = 20000 * (2 + T) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 := by ring

private theorem Lk_integral_bounded_S9 (q : ℕ) [NeZero q] (hq : 2 ≤ q) (k : ℕ) (hk : k ≤ 1)
    (A B T : ℝ) (hA0 : 0 ≤ A) (hAB : A ≤ B) (hBT : B ≤ T) (hT0 : 0 ≤ T) :
    ∫ t in Set.Ioc A B,
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2)
    ≤ T * (20000 * (2 + T) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by
  set C : ℝ := 20000 * (2 + T) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    have hq0 : (0 : ℝ) ≤ q := by positivity
    have hqpow : 0 ≤ (q : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_nonneg hq0 _
    have hlogp : 0 ≤ (1 + Real.log q) ^ 10 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 2)) hqpow) hlogp
  have hcont : Continuous (fun t : ℝ =>
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) := by
    apply continuous_finsetSum
    intro χ hχ
    exact Lk_sq_cont_S9 χ (Finset.mem_filter.mp hχ).2 k
  have hmono : ∫ t in Set.Ioc A B,
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2)
      ≤ ∫ t in Set.Ioc A B, C := by
    apply MeasureTheory.setIntegral_mono_on
    · exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact measurableSet_Ioc
    · intro t ht
      exact Lk_line_bound_T_S9 q hq k hk T t hT0 (le_trans hA0 ht.1.le) (le_trans ht.2 hBT)
  refine hmono.trans ?_
  rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  have hvol : volume.real (Set.Ioc A B) = B - A := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [hvol]
  have hBA : 0 ≤ B - A := by linarith
  have hBAT : B - A ≤ T := by linarith
  have := mul_le_mul_of_nonneg_right hBAT hC0
  calc (B - A) * C ≤ T * C := this
    _ = T * (20000 * (2 + T) ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by rw [hCdef]

private theorem Lk_absorb_S9 (q N H L : ℝ) (hq1 : 1 ≤ q) (hN1 : 1 ≤ N) (hL1 : 1 ≤ L)
    (hHpos : 0 < H) (hHge : N ^ (1 / 3 : ℝ) ≤ H)
    (hqle : q ≤ N ^ (5 / 12 : ℝ)) (hL7 : L ^ 7 ≤ N ^ (1 / 48 : ℝ))
    (hlogq : Real.log q ≤ L) :
    q ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10 ≤ 1024 * q * H * L ^ 3 := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hbase : q ^ (7 / 4 : ℝ) = q * q ^ (3 / 4 : ℝ) := by
    calc q ^ (7 / 4 : ℝ) = q ^ (1 + 3 / 4 : ℝ) := by congr 1; norm_num
      _ = q ^ (1 : ℝ) * q ^ (3 / 4 : ℝ) := Real.rpow_add hqpos 1 (3 / 4)
      _ = q * q ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
  have hq34 : q ^ (3 / 4 : ℝ) ≤ N ^ (5 / 16 : ℝ) := by
    calc q ^ (3 / 4 : ℝ) ≤ (N ^ (5 / 12 : ℝ)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow hqpos.le hqle (by norm_num)
      _ = N ^ (5 / 16 : ℝ) := by
          rw [← Real.rpow_mul hNpos.le]
          congr 1
          norm_num
  have hsplit : N ^ (5 / 16 : ℝ) = N ^ (1 / 3 : ℝ) * N ^ (-(1 / 48) : ℝ) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    norm_num
  have hN516 : N ^ (5 / 16 : ℝ) ≤ H * N ^ (-(1 / 48) : ℝ) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hHge (Real.rpow_nonneg hNpos.le _)
  have hNinv_le : N ^ (-(1 / 48) : ℝ) ≤ L ^ (-(7 : ℝ)) := by
    have hLp : 0 < L ^ 7 := pow_pos hLpos 7
    have h1 := inv_anti₀ hLp hL7
    have h2 : (N ^ (1 / 48 : ℝ))⁻¹ = N ^ (-(1 / 48) : ℝ) :=
      (Real.rpow_neg hNpos.le _).symm
    have h3 : (L ^ 7)⁻¹ = L ^ (-(7 : ℝ)) := by
      rw [← Real.rpow_natCast L 7]
      exact (Real.rpow_neg hLpos.le _).symm
    rwa [h2, h3] at h1
  have hpowL : L ^ (-(7 : ℝ)) * L ^ 10 ≤ L ^ 3 := by
    have hval : L ^ (-(7 : ℝ)) = (L ^ 7)⁻¹ := by
      rw [← Real.rpow_natCast L 7]
      exact Real.rpow_neg hLpos.le _
    have h10 : L ^ 10 = L ^ 7 * L ^ 3 := by
      rw [show (10 : ℕ) = 7 + 3 by norm_num, pow_add]
    have heq : L ^ (-(7 : ℝ)) * L ^ 10 = L ^ 3 := by
      calc L ^ (-(7 : ℝ)) * L ^ 10 = (L ^ 7)⁻¹ * (L ^ 7 * L ^ 3) := by rw [hval, h10]
        _ = ((L ^ 7)⁻¹ * L ^ 7) * L ^ 3 := (mul_assoc _ _ _).symm
        _ = L ^ 3 := by rw [inv_mul_cancel₀ (ne_of_gt (pow_pos hLpos 7)), one_mul]
    exact le_of_eq heq
  have h1logq0 : 0 ≤ 1 + Real.log q := by
    have : 0 ≤ Real.log q := Real.log_nonneg hq1
    linarith
  have h1logq : 1 + Real.log q ≤ 2 * L := by linarith
  have hlogpow : (1 + Real.log q) ^ 10 ≤ 1024 * L ^ 10 := by
    have h := pow_le_pow_left₀ h1logq0 h1logq 10
    have h2 : (2 * L) ^ 10 = 1024 * L ^ 10 := by ring
    rwa [h2] at h
  calc q ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10
      = (q * q ^ (3 / 4 : ℝ)) * (1 + Real.log q) ^ 10 := by rw [hbase]
    _ = q * (q ^ (3 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by ring
    _ ≤ q * (q ^ (3 / 4 : ℝ) * (1024 * L ^ 10)) := by
        apply mul_le_mul_of_nonneg_left _ hqpos.le
        exact mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg hqpos.le _)
    _ = 1024 * q * (q ^ (3 / 4 : ℝ) * L ^ 10) := by ring
    _ ≤ 1024 * q * (H * L ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hqpos.le)
        calc q ^ (3 / 4 : ℝ) * L ^ 10
            ≤ (H * N ^ (-(1 / 48) : ℝ)) * L ^ 10 :=
              mul_le_mul_of_nonneg_right (hq34.trans hN516) (pow_nonneg hLpos.le 10)
          _ = H * (N ^ (-(1 / 48) : ℝ) * L ^ 10) := by ring
          _ ≤ H * (L ^ (-(7 : ℝ)) * L ^ 10) := by
              apply mul_le_mul_of_nonneg_left _ hHpos.le
              exact mul_le_mul_of_nonneg_right hNinv_le (pow_nonneg hLpos.le 10)
          _ ≤ H * L ^ 3 := mul_le_mul_of_nonneg_left hpowL hHpos.le
    _ = 1024 * q * H * L ^ 3 := by ring

set_option maxHeartbeats 1000000 in
/-- LEAF: page 266, last line, Lemma 2 of page 261, display (2.1), on the windows
`(T₁ + v, T₁ + v + H]`, `|T₁| ≤ 2T₀`, `|v| ≤ N`, `H = N A⁻¹`:
`Σ_{χ≠χ₀} ∫ |L^{(k)}(1/2+it, χ)|² dt ≪ qH L³`, `k ≤ 1`. Negative `t` reduce to positive ones by
`L(1/2 - it, χ) = conj L(1/2 + it, χ̄)`, a bounded range of `t` costs `≪ q L`, and a window shorter
than `T^{1/3}` is enlarged to length `T^{1/3} ≪ H`. Class MEDIUM. -/
theorem Lk_window_leaf_S9 : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (k : ℕ) (U : ℝ),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → k ≤ 1 → |U| ≤ 3 * T0cut N A lam + N →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc U (U + N / A),
            ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
        ≤ K * q * (N / A) * Real.log N ^ 3 := by
  intro c1 c2 c3
  obtain ⟨K0, T0, hL2⟩ := zhan_lemma2_leaf
  set T0' : ℝ := max T0 0 with hT0'def
  have hT0'0 : 0 ≤ T0' := le_max_right _ _
  have hT0le : T0 ≤ T0' := le_max_left _ _
  obtain ⟨Xabs, hXabs_exp, hXabs⟩ :=
    exists_log_rpow_le_mul_rpow_S9 7 (1 / 48 : ℝ) 1 (by norm_num) (by norm_num)
  obtain ⟨Nhyp, hNhyp3, hNhyp⟩ := hyp2_bounds_S9 c1 c2 c3
  set Cpt : ℝ := 20000 * (2 + T0') ^ 2 * T0' * 1024 with hCptdef
  have hCpt0 : 0 ≤ Cpt := by
    rw [hCptdef]
    have h2 : 0 ≤ 2 + T0' := by linarith [hT0'0]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg h2 2)) hT0'0) (by norm_num)
  set Cpos : ℝ := 64 * max K0 0 + Cpt + max K0 0 + 1 with hCposdef
  have hCpos0 : 0 ≤ Cpos := by
    rw [hCposdef]
    nlinarith [le_max_right K0 0, hCpt0]
  set Nbig : ℝ := max (max Nhyp 4096) (max (max ((2 * T0') ^ 3) (8 * T0')) (max Xabs 3)) with hNbigdef
  refine ⟨4 * Cpos, Nbig, ?_⟩
  intro N A lam q _ k U hN hHyp hk hUabs
  have hNhyp_le : Nhyp ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4096 : (4096 : ℝ) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2T0 : (2 * T0') ^ 3 ≤ N :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hN8T0 : 8 * T0' ≤ N :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNXabs : Xabs ≤ N :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN3 : (3 : ℝ) ≤ N :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  obtain ⟨hlog1, hAge1, hHge, hHle, hlamN, hT0cut, hqle1, hqle2, hLex, hqH, h5N⟩ :=
    hNhyp N A lam q hNhyp_le hHyp
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef]; exact hlog1
  have hLpos : 0 < L := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN0 : 0 ≤ Real.log N := by rw [← hLdef]; linarith
  by_cases hq1 : q = 1
  · subst hq1
    have hempty : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (· ≠ 1) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro χ _
      intro h
      exact h (Subsingleton.elim χ 1)
    rw [hempty]
    simp only [Finset.sum_empty, Nat.cast_one, mul_one]
    have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hAge1
    have hHpos : 0 < (N : ℝ) / A := div_pos hNpos hApos
    have hC4 : 0 ≤ 4 * Cpos := by linarith [hCpos0]
    exact mul_nonneg (mul_nonneg hC4 hHpos.le) (pow_nonneg hlogN0 3)
  have hqge2 : 2 ≤ q := by
    have h : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
    omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hAge1
  set H : ℝ := (N : ℝ) / A with hHdef
  have hHpos : 0 < H := by rw [hHdef]; exact div_pos hNpos hApos
  have hHge' : (N : ℝ) ^ (1 / 3 : ℝ) ≤ H := by rw [hHdef]; exact hHge
  have hHle' : H ≤ (N : ℝ) ^ (3 / 5 : ℝ) := by rw [hHdef]; exact hHle
  have hqH_bound : (q : ℝ) * H ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hHdef]; exact hqH
  have hHleN : H ≤ (N : ℝ) := by
    refine hHle'.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le hN1 (show (3 / 5 : ℝ) ≤ 1 by norm_num)
    simpa using h
  have hH3 : (N : ℝ) ≤ H ^ 3 := by
    have h1 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    rw [← h1]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hHge' 3
  have hHge1 : 1 ≤ H := by
    have h := Real.one_le_rpow hN1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    exact le_trans h hHge'
  have hUbound : |U| ≤ 100 * (N : ℝ) := by
    have h1 : 3 * T0cut N A lam ≤ 99 * (N : ℝ) := by linarith
    linarith
  have hT0'_le_H2 : T0' ≤ H / 2 := by
    have h2T0 : 2 * T0' ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      calc 2 * T0' = ((2 * T0') ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast (2 * T0') 3, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hN2T0 (by norm_num)
    linarith [hHge']
  have hT0'_rpow_le_H2 : T0' ^ (1 / 3 : ℝ) ≤ H / 2 := by
    have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hleft : (8 * T0') ^ (1 / 3 : ℝ) = 2 * T0' ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hT0'0, h8]
    have h2 : 2 * T0' ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← hleft]
      exact Real.rpow_le_rpow (by positivity) hN8T0 (by norm_num)
    linarith [hHge']
  have hq_le_N : (q : ℝ) ≤ N := by
    calc (q : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ) := hqle2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := by rw [Real.rpow_one]
  have hlogq_le : Real.log q ≤ L := by
    have h := Real.log_le_log hqpos hq_le_N
    rwa [hLdef]
  have hL7 : L ^ 7 ≤ (N : ℝ) ^ (1 / 48 : ℝ) := by
    have h := hXabs N hNXabs
    have hlogN_eq : Real.log N = L := hLdef.symm
    rw [hlogN_eq] at h
    have h7 : L ^ (7 : ℝ) = L ^ 7 := Real.rpow_natCast L 7
    rw [h7] at h
    simpa using h
  have hNquarter : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : (8 : ℝ) ^ 4 ≤ (N : ℝ) := by
      have : ((8 : ℝ) ^ 4) = 4096 := by norm_num
      rw [this]; exact hN4096
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ 4) hpow
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hl : ((8 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 8 := by
      rw [← Real.rpow_natCast (8 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
    rwa [hl] at h
  have hmulN : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have h8N34 : 8 * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) := by
    calc 8 * (N : ℝ) ^ (3 / 4 : ℝ)
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hNquarter (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) := hmulN
  have h8qH_le_N : 8 * ((q : ℝ) * H) ≤ (N : ℝ) := by
    calc 8 * ((q : ℝ) * H) ≤ 8 * (N : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hqH_bound (by norm_num)
      _ ≤ (N : ℝ) := h8N34
  have hqH_le_N : (q : ℝ) * H ≤ (N : ℝ) := by
    have hqH0 : 0 ≤ (q : ℝ) * H := mul_nonneg hqpos.le hHpos.le
    linarith
  have hqH_ge1 : 1 ≤ (q : ℝ) * H := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (q : ℝ) * H := mul_le_mul hq1R hHge1 (by norm_num) hqpos.le
  have hlogqH_nonneg : 0 ≤ Real.log ((q : ℝ) * H) := Real.log_nonneg hqH_ge1
  have hlogqH_le_L : Real.log ((q : ℝ) * H) ≤ L := by
    have h := Real.log_le_log (mul_pos hqpos hHpos) hqH_le_N
    rwa [← hLdef] at h
  have hlog8qH : Real.log (8 * ((q : ℝ) * H)) ≤ 2 * L := by
    have hpos : (0 : ℝ) < 8 * ((q : ℝ) * H) := mul_pos (by norm_num) (mul_pos hqpos hHpos)
    have h := Real.log_le_log hpos h8qH_le_N
    rw [← hLdef] at h
    linarith
  have hAbs := Lk_absorb_S9 q N H L hq1R hN1 hL1 hHpos hHge' hqle2 hL7 hlogq_le
  set s : Finset (DirichletCharacter ℂ q) :=
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hs
  set f : ℝ → ℝ := fun t => ∑ χ ∈ s,
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 with hfdef
  have hf_cont : Continuous f := by
    rw [hfdef, hs]
    apply continuous_finsetSum
    intro χ hχ
    exact Lk_sq_cont_S9 χ (Finset.mem_filter.mp hχ).2 k
  have hf_nonneg : ∀ t, 0 ≤ f t := by
    intro t
    rw [hfdef]
    exact Finset.sum_nonneg (fun χ hχ => by positivity)
  have hint : ∀ a b : ℝ, IntegrableOn f (Set.Ioc a b) := by
    intro a b
    exact hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf_neg : ∀ t : ℝ, f (-t) = f t := by
    intro t
    rw [hfdef, hs]
    have harg : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
        starRingEnd ℂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    dsimp only
    rw [harg]
    exact sum_norm_iteratedDeriv_conj_S9 q k hk ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
  have hf_integral_eq : ∀ a b : ℝ, ∫ t in Set.Ioc a b, f t =
      ∑ χ ∈ s, ∫ t in Set.Ioc a b,
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
    intro a b
    rw [hfdef]
    rw [MeasureTheory.integral_finsetSum]
    intro χ hχ
    rw [hs] at hχ
    exact (Lk_sq_cont_S9 χ (Finset.mem_filter.mp hχ).2 k).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hsmall_bound : ∀ A0 B0 : ℝ, 0 ≤ A0 → A0 ≤ B0 → B0 ≤ T0' →
      ∫ t in Set.Ioc A0 B0, f t ≤ Cpos * (q : ℝ) * H * L ^ 3 := by
    intro A0 B0 hA0 hAB hBT
    have hb := Lk_integral_bounded_S9 q hqge2 k hk A0 B0 T0' hA0 hAB hBT hT0'0
    have hb' : ∫ t in Set.Ioc A0 B0, f t ≤
        T0' * (20000 * (2 + T0') ^ 2 * (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by
      rw [hfdef, hs]
      exact hb
    refine hb'.trans ?_
    have hCpre0 : 0 ≤ T0' * (20000 * (2 + T0') ^ 2) := by
      have h1 : 0 ≤ 2 + T0' := by linarith [hT0'0]
      have h2 : 0 ≤ (2 + T0') ^ 2 := pow_nonneg h1 2
      exact mul_nonneg hT0'0 (mul_nonneg (by norm_num) h2)
    have h1 : T0' * (20000 * (2 + T0') ^ 2 *
          (q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10)
        = (T0' * (20000 * (2 + T0') ^ 2)) *
            ((q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10) := by ring
    rw [h1]
    have h2 : (T0' * (20000 * (2 + T0') ^ 2)) *
          ((q : ℝ) ^ (7 / 4 : ℝ) * (1 + Real.log q) ^ 10)
        ≤ (T0' * (20000 * (2 + T0') ^ 2)) * (1024 * (q : ℝ) * H * L ^ 3) :=
      mul_le_mul_of_nonneg_left hAbs hCpre0
    refine h2.trans ?_
    have h3 : (T0' * (20000 * (2 + T0') ^ 2)) * (1024 * (q : ℝ) * H * L ^ 3)
        = Cpt * (q : ℝ) * H * L ^ 3 := by rw [hCptdef]; ring
    rw [h3]
    have hle : Cpt ≤ Cpos := by
      rw [hCposdef]
      have h1 : 0 ≤ max K0 0 := le_max_right K0 0
      linarith
    calc Cpt * (q : ℝ) * H * L ^ 3 = Cpt * ((q : ℝ) * H * L ^ 3) := by ring
      _ ≤ Cpos * ((q : ℝ) * H * L ^ 3) := by
          apply mul_le_mul_of_nonneg_right hle
          exact mul_nonneg (mul_nonneg hqpos.le hHpos.le) (pow_nonneg hLpos.le 3)
      _ = Cpos * (q : ℝ) * H * L ^ 3 := by ring
  have hpos_window : ∀ A0 : ℝ, 0 ≤ A0 → A0 ≤ 128 * H ^ 3 →
      ∫ t in Set.Ioc A0 (A0 + H), f t ≤ 2 * Cpos * (q : ℝ) * H * L ^ 3 := by
    intro A0 hA0 hA128
    by_cases hAT : T0' ≤ A0
    · have h := Lk_window_above_S9 K0 T0 hL2 q k A0 H L hk (le_trans hT0le hAT) hA0 hHpos hA128 hqH_ge1 hL1 hlog8qH
      rw [hf_integral_eq A0 (A0 + H), hs]
      refine h.trans ?_
      have hle : 64 * max K0 0 ≤ 2 * Cpos := by
        rw [hCposdef]
        have h1 := le_max_right K0 0
        have h2 := hCpt0
        nlinarith
      have hfac0 : 0 ≤ (q : ℝ) * H * L ^ 3 :=
        mul_nonneg (mul_nonneg hqpos.le hHpos.le) (pow_nonneg hLpos.le 3)
      calc 64 * max K0 0 * ((q : ℝ) * H) * L ^ 3
          = (64 * max K0 0) * ((q : ℝ) * H * L ^ 3) := by ring
        _ ≤ (2 * Cpos) * ((q : ℝ) * H * L ^ 3) := mul_le_mul_of_nonneg_right hle hfac0
        _ = 2 * Cpos * (q : ℝ) * H * L ^ 3 := by ring
    · have hAT' : A0 < T0' := lt_of_not_ge hAT
      have hA0T : A0 ≤ T0' := le_of_lt hAT'
      by_cases hB : A0 + H ≤ T0'
      · have h := hsmall_bound A0 (A0 + H) hA0 (by linarith [hHpos]) hB
        refine h.trans ?_
        have hfac0 : 0 ≤ (q : ℝ) * H * L ^ 3 :=
          mul_nonneg (mul_nonneg hqpos.le hHpos.le) (pow_nonneg hLpos.le 3)
        have hle : Cpos ≤ 2 * Cpos := by linarith [hCpos0]
        calc Cpos * (q : ℝ) * H * L ^ 3 = Cpos * ((q : ℝ) * H * L ^ 3) := by ring
          _ ≤ (2 * Cpos) * ((q : ℝ) * H * L ^ 3) := mul_le_mul_of_nonneg_right hle hfac0
          _ = 2 * Cpos * (q : ℝ) * H * L ^ 3 := by ring
      · push Not at hB
        have hsplit : ∫ t in Set.Ioc A0 (A0 + H), f t =
            (∫ t in Set.Ioc A0 T0', f t) + (∫ t in Set.Ioc T0' (A0 + H), f t) := by
          rw [← Set.Ioc_union_Ioc_eq_Ioc hA0T (le_of_lt hB)]
          exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl T0'))
            measurableSet_Ioc (hint A0 T0') (hint T0' (A0 + H))
        have hfirst : ∫ t in Set.Ioc A0 T0', f t ≤ Cpos * (q : ℝ) * H * L ^ 3 :=
          hsmall_bound A0 T0' hA0 hA0T le_rfl
        have hsecond : ∫ t in Set.Ioc T0' (A0 + H), f t ≤ Cpos * (q : ℝ) * H * L ^ 3 := by
          have hHh_ge : T0' ^ (1 / 3 : ℝ) ≤ A0 + H - T0' := by
            have h1 : H / 2 ≤ A0 + H - T0' := by linarith
            linarith [hT0'_rpow_le_H2]
          have hL2' := hL2 q T0' (A0 + H - T0') k hk hT0le hHh_ge
          have hHh_eq : T0' + (A0 + H - T0') = A0 + H := by ring
          rw [hHh_eq] at hL2'
          have hL2'' : ∑ χ : DirichletCharacter ℂ q, ∫ t in Set.Ioc T0' (A0 + H),
                ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
              ≤ K0 * q * (A0 + H - T0') * Real.log (q * (A0 + H - T0')) ^ (2 * k + 1) := by
            have hconv : (∑ χ : DirichletCharacter ℂ q, ∫ t in T0'..(A0 + H),
                  ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2)
                = ∑ χ : DirichletCharacter ℂ q, ∫ t in Set.Ioc T0' (A0 + H),
                  ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro χ _
              exact intervalIntegral.integral_of_le (by linarith)
            rw [← hconv]
            exact hL2'
          set Hh : ℝ := A0 + H - T0' with hHhdef
          have hHh_pos : 0 < Hh := by
            have hT0'pos : 0 < T0' := lt_of_le_of_lt hA0 hAT'
            have hpowpos : 0 < T0' ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hT0'pos _
            rw [hHhdef]
            linarith [hHh_ge]
          have hHh_le_H : Hh ≤ H := by rw [hHhdef]; linarith [hA0T]
          have hHh_ge_H2 : H / 2 ≤ Hh := by rw [hHhdef]; linarith [hT0'_le_H2]
          have hqHh_ge1 : 1 ≤ (q : ℝ) * Hh := by
            have hq2R : (2 : ℝ) ≤ q := by exact_mod_cast hqge2
            have hmul := mul_le_mul hq2R hHh_ge_H2 (by linarith [hHpos] : (0 : ℝ) ≤ H / 2) hqpos.le
            have hH2 : (2 : ℝ) * (H / 2) = H := by ring
            rw [hH2] at hmul
            linarith [hHge1]
          have hqHh_le_N : (q : ℝ) * Hh ≤ (N : ℝ) := by
            have := mul_le_mul_of_nonneg_left hHh_le_H hqpos.le
            linarith [hqH_le_N]
          have hlogHh0 : 0 ≤ Real.log ((q : ℝ) * Hh) := Real.log_nonneg hqHh_ge1
          have hlogHh_le : Real.log ((q : ℝ) * Hh) ≤ L := by
            have h := Real.log_le_log (mul_pos hqpos hHh_pos) hqHh_le_N
            rwa [← hLdef] at h
          have hpowHh : Real.log ((q : ℝ) * Hh) ^ (2 * k + 1) ≤ L ^ 3 := by
            have h1 : Real.log ((q : ℝ) * Hh) ^ (2 * k + 1) ≤ L ^ (2 * k + 1) :=
              pow_le_pow_left₀ hlogHh0 hlogHh_le (2 * k + 1)
            have h2 : L ^ (2 * k + 1) ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by omega)
            exact h1.trans h2
          have hfilt : ∑ χ ∈ s, ∫ t in Set.Ioc T0' (A0 + H),
                ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
              ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t in Set.Ioc T0' (A0 + H),
                ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
            rw [hs]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => integral_nonneg (fun t => by positivity))
          have hL2''' := hL2''
          calc ∫ t in Set.Ioc T0' (A0 + H), f t
              = ∑ χ ∈ s, ∫ t in Set.Ioc T0' (A0 + H),
                  ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 :=
                hf_integral_eq _ _
            _ ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t in Set.Ioc T0' (A0 + H),
                  ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 :=
                hfilt
            _ ≤ K0 * q * Hh * Real.log (q * Hh) ^ (2 * k + 1) := hL2'''
            _ ≤ max K0 0 * q * Hh * Real.log (q * Hh) ^ (2 * k + 1) := by
                have hX0 : 0 ≤ Real.log (q * Hh) ^ (2 * k + 1) := pow_nonneg hlogHh0 _
                have hfac : 0 ≤ (q : ℝ) * Hh * Real.log (q * Hh) ^ (2 * k + 1) :=
                  mul_nonneg (mul_nonneg hqpos.le hHh_pos.le) hX0
                calc K0 * q * Hh * Real.log (q * Hh) ^ (2 * k + 1)
                    = K0 * ((q : ℝ) * Hh * Real.log (q * Hh) ^ (2 * k + 1)) := by ring
                  _ ≤ max K0 0 * ((q : ℝ) * Hh * Real.log (q * Hh) ^ (2 * k + 1)) :=
                      mul_le_mul_of_nonneg_right (le_max_left K0 0) hfac
                  _ = max K0 0 * q * Hh * Real.log (q * Hh) ^ (2 * k + 1) := by ring
            _ ≤ max K0 0 * q * Hh * L ^ 3 := by
                have hfac : 0 ≤ max K0 0 * q * Hh :=
                  mul_nonneg (mul_nonneg (le_max_right K0 0) hqpos.le) hHh_pos.le
                calc max K0 0 * q * Hh * Real.log (q * Hh) ^ (2 * k + 1)
                    = (max K0 0 * q * Hh) * Real.log (q * Hh) ^ (2 * k + 1) := by ring
                  _ ≤ (max K0 0 * q * Hh) * L ^ 3 := mul_le_mul_of_nonneg_left hpowHh hfac
                  _ = max K0 0 * q * Hh * L ^ 3 := by ring
            _ ≤ max K0 0 * q * H * L ^ 3 := by
                have hfac : 0 ≤ max K0 0 * q * L ^ 3 :=
                  mul_nonneg (mul_nonneg (le_max_right K0 0) hqpos.le) (pow_nonneg hLpos.le 3)
                calc max K0 0 * q * Hh * L ^ 3
                    = (max K0 0 * q * L ^ 3) * Hh := by ring
                  _ ≤ (max K0 0 * q * L ^ 3) * H := mul_le_mul_of_nonneg_left hHh_le_H hfac
                  _ = max K0 0 * q * H * L ^ 3 := by ring
            _ ≤ Cpos * q * H * L ^ 3 := by
                have hfac : 0 ≤ (q : ℝ) * H * L ^ 3 :=
                  mul_nonneg (mul_nonneg hqpos.le hHpos.le) (pow_nonneg hLpos.le 3)
                have hle : max K0 0 ≤ Cpos := by
                  rw [hCposdef]
                  have h1 : 0 ≤ max K0 0 := le_max_right K0 0
                  linarith
                calc max K0 0 * q * H * L ^ 3
                    = max K0 0 * ((q : ℝ) * H * L ^ 3) := by ring
                  _ ≤ Cpos * ((q : ℝ) * H * L ^ 3) := mul_le_mul_of_nonneg_right hle hfac
                  _ = Cpos * q * H * L ^ 3 := by ring
        calc ∫ t in Set.Ioc A0 (A0 + H), f t
            = (∫ t in Set.Ioc A0 T0', f t) + (∫ t in Set.Ioc T0' (A0 + H), f t) := hsplit
          _ ≤ Cpos * (q : ℝ) * H * L ^ 3 + Cpos * (q : ℝ) * H * L ^ 3 := add_le_add hfirst hsecond
          _ = 2 * Cpos * (q : ℝ) * H * L ^ 3 := by ring
  have hrewrite : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc U (U + N / A),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
      = ∫ t in Set.Ioc U (U + H), f t := by
    rw [← hHdef, hf_integral_eq U (U + H), hs]
  rw [hrewrite]
  have hfac0 : 0 ≤ (q : ℝ) * H * L ^ 3 :=
    mul_nonneg (mul_nonneg hqpos.le hHpos.le) (pow_nonneg hLpos.le 3)
  have h2to4 : 2 * Cpos * (q : ℝ) * H * L ^ 3 ≤ 4 * Cpos * (q : ℝ) * H * L ^ 3 := by
    have hle : 2 * Cpos ≤ 4 * Cpos := by linarith [hCpos0]
    calc 2 * Cpos * (q : ℝ) * H * L ^ 3
        = (2 * Cpos) * ((q : ℝ) * H * L ^ 3) := by ring
      _ ≤ (4 * Cpos) * ((q : ℝ) * H * L ^ 3) := mul_le_mul_of_nonneg_right hle hfac0
      _ = 4 * Cpos * (q : ℝ) * H * L ^ 3 := by ring
  by_cases hU0 : 0 ≤ U
  · have hUle : U ≤ 100 * (N : ℝ) := (abs_le.mp hUbound).2
    have hU128 : U ≤ 128 * H ^ 3 := by
      have h1 : 100 * (N : ℝ) ≤ 100 * H ^ 3 :=
        mul_le_mul_of_nonneg_left hH3 (by norm_num)
      have h2 : 100 * H ^ 3 ≤ 128 * H ^ 3 := by
        have hH30 : 0 ≤ H ^ 3 := pow_nonneg hHpos.le 3
        linarith
      linarith
    exact (hpos_window U hU0 hU128).trans h2to4
  · push Not at hU0
    by_cases hB0 : U + H ≤ 0
    · have hsub : ∫ t in Set.Ioc U (U + H), f t = ∫ t in Set.Ioc (-(U + H)) (-U), f t := by
        have h2 := intervalIntegral.integral_comp_neg (a := -(U + H)) (b := -U) (f := f)
        simp only [neg_neg] at h2
        have h3 : ∫ x in (-(U + H))..(-U), f (-x) = ∫ x in (-(U + H))..(-U), f x := by
          apply intervalIntegral.integral_congr
          intro x hx
          exact hf_neg x
        have h4 : ∫ x in (-(U + H))..(-U), f x = ∫ x in U..(U + H), f x := h3.symm.trans h2
        calc ∫ t in Set.Ioc U (U + H), f t
            = ∫ t in U..(U + H), f t := (intervalIntegral.integral_of_le (by linarith)).symm
          _ = ∫ t in (-(U + H))..(-U), f t := h4.symm
          _ = ∫ t in Set.Ioc (-(U + H)) (-U), f t :=
              intervalIntegral.integral_of_le (by linarith)
      rw [hsub]
      have hA0 : 0 ≤ -(U + H) := by linarith
      have hAle : -(U + H) ≤ 128 * H ^ 3 := by
        have hUle : -U ≤ 100 * (N : ℝ) := by
          have := (abs_le.mp hUbound).1
          linarith
        have h1 : -(U + H) ≤ -U := by linarith [hHpos]
        have h2 : -U ≤ 100 * H ^ 3 := by
          have := mul_le_mul_of_nonneg_left hH3 (by norm_num : (0 : ℝ) ≤ 100)
          linarith [hUle, this]
        have h3 : 100 * H ^ 3 ≤ 128 * H ^ 3 := by
          have hH30 : 0 ≤ H ^ 3 := pow_nonneg hHpos.le 3
          linarith
        linarith
      have h := hpos_window (-(U + H)) hA0 hAle
      have hAH : -(U + H) + H = -U := by ring
      rw [hAH] at h
      exact h.trans h2to4
    · push Not at hB0
      have hsplit0 : ∫ t in Set.Ioc U (U + H), f t =
          (∫ t in Set.Ioc U 0, f t) + (∫ t in Set.Ioc 0 (U + H), f t) := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc hU0.le hB0.le]
        exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl 0))
          measurableSet_Ioc (hint U 0) (hint 0 (U + H))
      rw [hsplit0]
      have hneg_eq : ∫ t in Set.Ioc U 0, f t = ∫ t in Set.Ioc 0 (-U), f t := by
        have h2 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -U) (f := f)
        simp only [neg_neg, neg_zero] at h2
        have h3 : ∫ x in (0 : ℝ)..(-U), f (-x) = ∫ x in (0 : ℝ)..(-U), f x := by
          apply intervalIntegral.integral_congr
          intro x hx
          exact hf_neg x
        have h4 : ∫ x in (0 : ℝ)..(-U), f x = ∫ x in U..0, f x := h3.symm.trans h2
        calc ∫ t in Set.Ioc U 0, f t
            = ∫ t in U..0, f t := (intervalIntegral.integral_of_le (by linarith)).symm
          _ = ∫ t in (0 : ℝ)..(-U), f t := h4.symm
          _ = ∫ t in Set.Ioc 0 (-U), f t :=
              intervalIntegral.integral_of_le (by linarith)
      rw [hneg_eq]
      have hneg_le : ∫ t in Set.Ioc 0 (-U), f t ≤ ∫ t in Set.Ioc 0 H, f t := by
        have hle : -U ≤ H := by linarith
        refine MeasureTheory.setIntegral_mono_set (hint 0 H)
          (Filter.Eventually.of_forall (fun t => hf_nonneg t)) ?_
        exact Filter.Eventually.of_forall (fun t ht => ⟨ht.1, le_trans ht.2 hle⟩)
      have hpos_le : ∫ t in Set.Ioc 0 (U + H), f t ≤ ∫ t in Set.Ioc 0 H, f t := by
        have hle : U + H ≤ H := by linarith
        refine MeasureTheory.setIntegral_mono_set (hint 0 H)
          (Filter.Eventually.of_forall (fun t => hf_nonneg t)) ?_
        exact Filter.Eventually.of_forall (fun t ht => ⟨ht.1, le_trans ht.2 hle⟩)
      have hwin0 : ∫ t in Set.Ioc (0 : ℝ) H, f t ≤ 2 * Cpos * (q : ℝ) * H * L ^ 3 := by
        have h := hpos_window 0 (le_refl 0) (by
          have hH30 : 0 ≤ H ^ 3 := pow_nonneg hHpos.le 3
          linarith)
        simpa using h
      calc (∫ t in Set.Ioc 0 (-U), f t) + (∫ t in Set.Ioc 0 (U + H), f t)
          ≤ 2 * Cpos * (q : ℝ) * H * L ^ 3 + 2 * Cpos * (q : ℝ) * H * L ^ 3 :=
            add_le_add (hneg_le.trans hwin0) (hpos_le.trans hwin0)
        _ = 4 * Cpos * ((q : ℝ) * H * L ^ 3) := by ring
        _ = 4 * Cpos * (q : ℝ) * H * L ^ 3 := by ring


/-- PROVED: `∫_{-R}^{R} dv/(1+|v|) = 2 log(1+R)`, the `≪ L` of the `v` integral on page 266. -/
theorem int_inv_one_add_abs_S9 (R : ℝ) (hR : 0 ≤ R) :
    ∫ v in Set.Ioc (-R) R, 1 / (1 + |v|) = 2 * Real.log (1 + R) := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (by apply Continuous.intervalIntegrable
        exact continuous_const.div (by fun_prop) (fun v => by positivity))
    (by apply Continuous.intervalIntegrable
        exact continuous_const.div (by fun_prop) (fun v => by positivity))]
  have h1 : ∫ v in (0:ℝ)..R, 1 / (1 + |v|) = Real.log (1 + R) := by
    have : ∫ v in (0:ℝ)..R, 1 / (1 + |v|) = ∫ v in (0:ℝ)..R, 1 / (1 + v) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hR] at hv
      simp [abs_of_nonneg hv.1]
    rw [this, intervalIntegral.integral_comp_add_left (fun x => 1 / x)]
    rw [integral_one_div_of_pos (by norm_num) (by linarith)]
    simp
  have h2 : ∫ v in (-R)..0, 1 / (1 + |v|) = ∫ v in (0:ℝ)..R, 1 / (1 + |v|) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := R) (fun v : ℝ => 1 / (1 + |v|))
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  rw [h2, h1]; ring

/-- PROVED: `t ↦ |L^{(k)}(1/2+it, χ)|²` is continuous for `χ ≠ χ₀`, `L(s, χ)` being entire. -/
theorem Lk_sq_continuous_S9 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (k : ℕ) : Continuous (fun t : ℝ =>
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) := by
  have hd := DirichletCharacter.differentiable_LFunction hχ
  have hc : Continuous (iteratedDeriv k (DirichletCharacter.LFunction χ)) :=
    (hd.contDiff (n := ⊤)).continuous_iteratedDeriv k (by simp)
  exact ((hc.comp (by fun_prop)).norm).pow 2

/-- PROVED: `t ↦ |f_j(1/2+it, χ)|²` is continuous. -/
theorem fj_sq_continuous_S9 {q : ℕ} (j : ℕ) (x : ℝ) (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => ‖fj j x χ (1 / 2 + t * Complex.I)‖ ^ 2) := by
  refine Continuous.pow (Continuous.norm ?_) 2
  unfold fj
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

/-- PROVED from the three LEAFs: the statement of `f_j0_moment_311_leaf_S9`, page 266, with
`c₅' = 1`, `c₁' = c₂' = 0`, `c₃ = 1`, `N₀ = max(N₀', N₀'', 3)` and
`K = max(K_p, 0) (4 max(K_w, 0) + 1)`. -/
theorem fj0_moment_of_leaves_S9 : ∃ c5m : ℝ, 0 < c5m ∧ ∀ c5 ≥ c5m, ∃ c1m : ℝ, ∀ c1 ≥ c1m,
    ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T1 : ℝ) (j : Fin 20),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → |T1| ≤ 2 * T0cut N A lam →
      j.val < 10 → (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + N / A), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * Real.log N ^ (5 : ℝ) * q * (N / A) := by
  refine ⟨1, one_pos, fun c5 _ => ⟨0, fun c1 _ => ⟨0, fun c2 _ => ⟨1, one_pos, ?_⟩⟩⟩⟩
  obtain ⟨Kp, Np, hP⟩ := fj0_pointwise_leaf_S9 c1 c2 1
  obtain ⟨Kw, Nw, hW⟩ := Lk_window_leaf_S9 c1 c2 1
  set Kp' := max Kp 0 with hKp'
  set Kw' := max Kw 0 with hKw'
  have hKp0 : 0 ≤ Kp' := le_max_right _ _
  have hKw0 : 0 ≤ Kw' := le_max_right _ _
  refine ⟨Kp' * (4 * Kw' + 1), max (max Np Nw) 3, ?_⟩
  intro N A lam q _ Nv T1 j hN0 hH hC hT1 hj _
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hNP : Np ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
  have hNW : Nw ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN0
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hH' := hH
  obtain ⟨hA1, _, _, _, _, _⟩ := hH'
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  set H : ℝ := N / A with hHdef
  have hH0 : 0 ≤ H := by positivity
  have hHT0 : H ≤ T0cut N A lam := by
    unfold T0cut
    have : 0 ≤ |lam| * N := by positivity
    have := Real.pi_gt_three
    nlinarith
  set k : ℕ := if j.val = 0 then 1 else 0 with hk
  have hk1 : k ≤ 1 := by rw [hk]; split_ifs <;> norm_num
  set s := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hs
  set g : DirichletCharacter ℂ q → ℝ → ℝ := fun χ t =>
    ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
    with hgdef
  have hmem : ∀ χ ∈ s, χ ≠ 1 := fun χ hχ => (Finset.mem_filter.mp hχ).2
  -- step 1: the pointwise LEAF, with `K_p` replaced by `max(K_p, 0)`
  have hpt : ∀ χ ∈ s, ∀ t ∈ Set.Ioc T1 (T1 + H),
      ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ Kp' * (L * (∫ v in Set.Ioc (-(N : ℝ)) N, g χ (t + v) / (1 + |v|)) + 1) := by
    intro χ hχ t ht
    have htT : |t| ≤ 3 * T0cut N A lam := by
      have h1 : |t| ≤ |T1| + H := by
        rw [abs_le] at hT1 ⊢
        constructor <;> linarith [ht.1, ht.2, abs_le.mp (le_refl |T1|)]
      linarith
    have h := hP N A lam q Nv j χ t hNP hH hC hj (hmem χ hχ) htT
    have hI : 0 ≤ ∫ v in Set.Ioc (-(N : ℝ)) N, g χ (t + v) / (1 + |v|) :=
      MeasureTheory.integral_nonneg (fun v => by
        have : 0 ≤ 1 + |v| := by positivity
        simp only [hgdef]; positivity)
    refine le_trans h ?_
    have hX : 0 ≤ L * (∫ v in Set.Ioc (-(N : ℝ)) N, g χ (t + v) / (1 + |v|)) + 1 := by positivity
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  -- step 2: the exchange LEAF
  have hsw := moment_swap_leaf_S9 s (fun χ t => ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2)
    g (fun χ _ => fj_sq_continuous_S9 _ _ χ) (fun χ hχ => Lk_sq_continuous_S9 χ (hmem χ hχ) k)
    (fun χ _ t => by simp only [hgdef]; positivity) Kp' L N T1 H (by positivity) hH0 hpt
  refine le_trans hsw ?_
  -- step 3: the window LEAF inside the `v` integral
  set C : ℝ := Kw' * q * H * L ^ 3 with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hvint : ∫ v in Set.Ioc (-(N : ℝ)) N,
      (∑ χ ∈ s, ∫ t in Set.Ioc (T1 + v) (T1 + v + H), g χ t) / (1 + |v|)
      ≤ ∫ v in Set.Ioc (-(N : ℝ)) N, C * (1 / (1 + |v|)) := by
    apply MeasureTheory.integral_mono_of_nonneg
    · refine Filter.Eventually.of_forall (fun v => ?_)
      apply div_nonneg
      · apply Finset.sum_nonneg; intro χ _
        exact MeasureTheory.integral_nonneg (fun t => by simp only [hgdef]; positivity)
      · positivity
    · exact ((continuous_const.mul (continuous_const.div (by fun_prop)
        (fun v => by positivity))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall (fun v hv => ?_))
      have hU : |T1 + v| ≤ 3 * T0cut N A lam + N := by
        have hv' : |v| ≤ N := abs_le.mpr ⟨hv.1.le, hv.2⟩
        have := abs_add_le T1 v
        have h0 : 0 ≤ T0cut N A lam := le_trans hH0 hHT0
        linarith
      have hw := hW N A lam q k (T1 + v) hNW hH hk1 hU
      have hw' : ∑ χ ∈ s, ∫ t in Set.Ioc (T1 + v) (T1 + v + H), g χ t ≤ C := by
        refine le_trans hw ?_
        rw [hCdef]
        have : 0 ≤ (q : ℝ) * (N / A) * L ^ 3 := by positivity
        calc Kw * q * (N / A) * L ^ 3 = Kw * ((q : ℝ) * (N / A) * L ^ 3) := by ring
          _ ≤ Kw' * ((q : ℝ) * (N / A) * L ^ 3) := mul_le_mul_of_nonneg_right (le_max_left _ _) this
          _ = Kw' * q * H * L ^ 3 := by rw [hHdef]; ring
      have hpos : 0 < 1 + |v| := by positivity
      beta_reduce
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hw' hpos.le
  rw [MeasureTheory.integral_const_mul, int_inv_one_add_abs_S9 N (by positivity)] at hvint
  -- step 4: constants
  have hlog : Real.log (1 + N) ≤ 2 * L := by
    rw [hLdef, ← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [show ((N : ℝ) ^ (2 : ℝ)) = (N : ℝ) * N by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    nlinarith
  have hcard : (s.card : ℝ) ≤ q := by
    have h1 : s.card ≤ Fintype.card (DirichletCharacter ℂ q) := by
      rw [hs]; exact Finset.card_filter_le _ _
    have h2 : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have h3 : Nat.totient q ≤ q := Nat.totient_le q
    exact_mod_cast le_trans h1 (h2 ▸ h3)
  have hL5 : L ^ (5 : ℝ) = L ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hL5]
  have hL4 : L ^ 3 * L * L ≤ L ^ 5 := le_of_eq (by ring)
  have hL5' : 1 ≤ L ^ 5 := one_le_pow₀ hL
  have hqH : 0 ≤ (q : ℝ) * H := by positivity
  have e1 : L * (C * (2 * Real.log (1 + N))) ≤ 4 * Kw' * ((q : ℝ) * H) * L ^ 5 := by
    have : C * (2 * Real.log (1 + N)) ≤ C * (2 * (2 * L)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0
    calc L * (C * (2 * Real.log (1 + N))) ≤ L * (C * (2 * (2 * L))) :=
          mul_le_mul_of_nonneg_left this hL0.le
      _ = 4 * Kw' * ((q : ℝ) * H) * (L ^ 3 * L * L) := by rw [hCdef]; ring
      _ ≤ 4 * Kw' * ((q : ℝ) * H) * L ^ 5 := by
          apply mul_le_mul_of_nonneg_left hL4; positivity
  have e2 : (s.card : ℝ) * H ≤ (q : ℝ) * H * L ^ 5 := by
    calc (s.card : ℝ) * H ≤ q * H := mul_le_mul_of_nonneg_right hcard hH0
      _ ≤ (q : ℝ) * H * L ^ 5 := le_mul_of_one_le_right hqH hL5'
  calc Kp' * (L * (∫ v in Set.Ioc (-(N : ℝ)) N,
          (∑ χ ∈ s, ∫ t in Set.Ioc (T1 + v) (T1 + v + H), g χ t) / (1 + |v|)) + s.card * H)
      ≤ Kp' * (L * (C * (2 * Real.log (1 + N))) + s.card * H) := by
        have h1 := mul_le_mul_of_nonneg_left hvint hL0.le
        exact mul_le_mul_of_nonneg_left (by linarith) hKp0
    _ ≤ Kp' * (4 * Kw' * ((q : ℝ) * H) * L ^ 5 + (q : ℝ) * H * L ^ 5) := by
        gcongr
    _ = Kp' * (4 * Kw' + 1) * L ^ 5 * q * (N / A) := by rw [hHdef]; ring

/-- The LEAF `f_j0_moment_311_leaf_S9` of SPLIT_prop1_311_S9.lean, wired through the split. -/
theorem fj0_moment_split_S9 : ∃ c5m : ℝ, 0 < c5m ∧ ∀ c5 ≥ c5m, ∃ c1m : ℝ, ∀ c1 ≥ c1m,
    ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T1 : ℝ) (j : Fin 20),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → |T1| ≤ 2 * T0cut N A lam →
      j.val < 10 → (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + N / A), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * Real.log N ^ (5 : ℝ) * q * (N / A) :=
  fj0_moment_of_leaves_S9

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.int_inv_one_add_abs_S9
#print axioms LeanLab.Zhan1991.Lk_sq_continuous_S9
#print axioms LeanLab.Zhan1991.fj_sq_continuous_S9
#print axioms LeanLab.Zhan1991.fj0_moment_of_leaves_S9
