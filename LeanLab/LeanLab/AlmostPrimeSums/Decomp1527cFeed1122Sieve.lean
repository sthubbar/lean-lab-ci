/-
P0002 J.-R. Chen 1973, unit U-1527 file c, burst-20261122 feed1122 split of the three sieve
estimates `Decomp1527c.SA_lower`, `Decomp1527c.sumSAq_upper`, `Decomp1527c.SB_upper`.

Each estimate is split, as in Bordignon-Johnston-Starichkova arXiv 2207.09452 Theorems 44, 50,
51 and Lemma 52, and Halberstam-Richert Chapter 11, into the linear sieve application with the
level of distribution, stated with the twin Euler product
`V_θ(N) = ∏_{2<p<N^θ, p∤N} (1 - 1/(p-1))` still in place, plus the counting inputs, and the
PROVED Mertens step `Decomp1527c.mertens_twin`, `V_θ(N) log N^θ / U_N → 1`, which turns
`V_θ(N)` into `U_N / (θ log N)` and so into the normalisation `M(N) = 2 e^γ U_N N / log² N`.

This file imports `Decomp1527c`, which defines `LevelBV`, `LevelBVTriples`, `TSet` and `Mchen`,
so the original file cannot import it back; the parents are proved here as `*_of_leaves`
theorems with exactly the parents' statements, CONDITIONAL ON `LevelBV`, respectively
`LevelBVTriples`, as the parents are.

AI-written Lean code, Claude, 2026-11-23. Binary Goldbach is OPEN; nothing here is progress on it.
-/
import LeanLab.AlmostPrimeSums.Decomp1527c
import LeanLab.AlmostPrimeSums.Double243
import LeanLab.AlmostPrimeSums.Lower243
import LeanLab.AlmostPrimeSums.S146PiBounds

namespace LeanLab.AlmostPrimeSums.Decomp1527cFeed1122Sieve
open Finset Real Filter Topology LeanLab.ChenExplicit LeanLab.AlmostPrimeSums.Decomp1527c
open LeanLab.AlmostPrimeSums.Decomp243a
attribute [local instance] Classical.propDecidable

/-! ### The proved Mertens step in two-sided form -/

/-- Two-sided eventual bounds from a limit `f(N) log N^θ / U_N → 1`. -/
theorem eventually_bounds_of_tendsto {θ : ℝ} (h0 : 0 < θ) {f : ℕ → ℝ}
    (hf : Tendsto (fun N : ℕ => f N * log ((N : ℝ) ^ θ) / U N) atTop (𝓝 1))
    (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * U N / (θ * log N) ≤ f N ∧ f N ≤ (1 + ε) * U N / (θ * log N) := by
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hf ε hε
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have h := hN₁ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, abs_lt] at h
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < U N := lt_of_lt_of_le (by norm_num) (U_ge N)
  rw [Real.log_rpow hNpos] at h
  have hL : 0 < θ * log N := mul_pos h0 hlog
  constructor
  · rw [div_le_iff₀ hL]
    have h' : 1 - ε < f N * (θ * log N) / U N := by linarith [h.1]
    have := (lt_div_iff₀ hu).mp h'
    linarith
  · rw [le_div_iff₀ hL]
    have h' : f N * (θ * log N) / U N < 1 + ε := by linarith [h.2]
    have := (div_lt_iff₀ hu).mp h'
    linarith

/-- `V_θ(N)` is eventually within a factor `1 ± ε` of `U_N / (θ log N)`; from the PROVED
`Decomp1527c.mertens_twin`. -/
theorem twinV_bounds (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * U N / (θ * log N) ≤
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1)) ∧
      ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1)) ≤ (1 + ε) * U N / (θ * log N) :=
  eventually_bounds_of_tendsto h0 (mertens_twin θ h0 h1) ε hε

/-- `F(3/2) = 4 e^γ / 3`, from the closed form of `Decomp1527a.Fsieve` on `s ≤ 3`. -/
theorem Fsieve_three_halves :
    Decomp1527a.Fsieve (3 / 2) = 4 * exp eulerMascheroniConstant / 3 := by
  unfold Decomp1527a.Fsieve
  rw [if_pos (show (3 / 2 : ℝ) ≤ 3 by norm_num)]
  ring

theorem one_le_exp_gamma : 1 ≤ exp eulerMascheroniConstant :=
  Real.one_le_exp (by linarith [Real.one_half_lt_eulerMascheroniConstant])

/-! ### Private helpers for the sieve leaves (this chat) -/

/-- `exp (-c (log x)^(1/10)) → 0` at infinity. -/
private theorem s1_exp_neg_log_rpow_tendsto_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => exp (-c * log x ^ ((1 : ℝ) / 10))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_log_atTop
  have h2 : Tendsto (fun x : ℝ => c * log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    h1.const_mul_atTop hc
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).congr (fun x => ?_)
  simp only [Function.comp_apply, neg_mul]

/-- The medium prime number theorem `ψ ~ x` gives `ψ x ≥ (1 - δ) x` eventually. -/
private theorem s1_psi_eventually_ge (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1 - δ) * x ≤ Chebyshev.psi x := by
  obtain ⟨c, hc, hO⟩ := MediumPNT
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hD : (0 : ℝ) < δ / (|C| + 1) := by positivity
  have hev : ∀ᶠ x : ℝ in atTop, exp (-c * log x ^ ((1 : ℝ) / 10)) ≤ δ / (|C| + 1) :=
    (s1_exp_neg_log_rpow_tendsto_zero c hc).eventually (eventually_le_nhds hD)
  filter_upwards [hC, hev, eventually_ge_atTop (2 : ℝ)] with x hx hxe hx2
  simp only [Pi.sub_apply, id_eq] at hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hgn : ‖x * exp (-c * log x ^ ((1 : ℝ) / 10))‖ =
      x * exp (-c * log x ^ ((1 : ℝ) / 10)) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hgn, Real.norm_eq_abs] at hx
  have hCe : (|C| + 1) * exp (-c * log x ^ ((1 : ℝ) / 10)) ≤ δ := by
    have hm := mul_le_mul_of_nonneg_left hxe (by positivity : (0 : ℝ) ≤ |C| + 1)
    have hne : (|C| + 1) ≠ 0 := by positivity
    rwa [mul_div_cancel₀ _ hne] at hm
  have hCnn : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hbx : C * (x * exp (-c * log x ^ ((1 : ℝ) / 10))) ≤ δ * x := by
    have h1 : C * (x * exp (-c * log x ^ ((1 : ℝ) / 10))) ≤
        (|C| + 1) * (x * exp (-c * log x ^ ((1 : ℝ) / 10))) :=
      mul_le_mul_of_nonneg_right hCnn (by positivity)
    have h2 : (|C| + 1) * (x * exp (-c * log x ^ ((1 : ℝ) / 10))) =
        ((|C| + 1) * exp (-c * log x ^ ((1 : ℝ) / 10))) * x := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCe hx0)
  have hlow : -(C * (x * exp (-c * log x ^ ((1 : ℝ) / 10)))) ≤
      Chebyshev.psi x - x := (abs_le.mp hx).1
  linarith

/-- `θ x ≥ (1 - δ) x` eventually, since `ψ - θ ≤ 2 √x log x`. -/
private theorem s1_theta_eventually_ge (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1 - δ) * x ≤ Chebyshev.theta x := by
  obtain ⟨K, hK, hlog⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow (1 : ℝ) (1 / 4) (by norm_num)
  have hψ := s1_psi_eventually_ge (δ / 2) (by linarith)
  have hbig : ∀ᶠ x : ℝ in atTop, 2 * √x * log x ≤ δ / 2 * x := by
    filter_upwards [eventually_ge_atTop ((4 * K / δ) ^ (4 : ℝ)), eventually_ge_atTop (2 : ℝ)]
      with x hx hx2
    have hx0 : (0 : ℝ) < x := by linarith
    have hl : log x ≤ K * x ^ ((1 : ℝ) / 4) := by
      have := hlog x hx2
      simpa using this
    have h4K : (0 : ℝ) < 4 * K / δ := by positivity
    have hxq : 4 * K / δ ≤ x ^ ((1 : ℝ) / 4) := by
      have hroot : ((4 * K / δ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) = 4 * K / δ := by
        rw [← Real.rpow_mul h4K.le, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
      rw [← hroot]
      exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
    have hd : 2 * K ≤ δ / 2 * x ^ ((1 : ℝ) / 4) := by
      have hm := mul_le_mul_of_nonneg_left hxq (by positivity : (0 : ℝ) ≤ δ / 2)
      have he : δ / 2 * (4 * K / δ) = 2 * K := by
        field_simp
        norm_num
      rwa [he] at hm
    have hsx : √x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
    have hswap : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) =
        x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2) := by ring
    have h34 : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2) = x ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hx0]; norm_num
    have h1 : 2 * √x * log x ≤ (2 * K) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) := by
      rw [hsx]
      calc 2 * x ^ ((1 : ℝ) / 2) * log x
          ≤ 2 * x ^ ((1 : ℝ) / 2) * (K * x ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hl (by positivity)
        _ = (2 * K) * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4)) := by ring
        _ = (2 * K) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) := by rw [hswap]
    have hx14 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (2 * K) * x ^ ((1 : ℝ) / 4) ≤
        (δ / 2 * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 4) := by
      exact mul_le_mul_of_nonneg_right hd (le_of_lt (Real.rpow_pos_of_pos hx0 _))
    have hx1 : x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) = x := by
      rw [← Real.rpow_add hx0, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one]
    have h3 : (2 * K) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) ≤ δ / 2 * x := by
      have hmul : (2 * K) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)) =
          ((2 * K) * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 2) := by ring
      rw [hmul]
      calc ((2 * K) * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 2)
          ≤ ((δ / 2 * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 4)) * x ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = δ / 2 * (x ^ ((1 : ℝ) / 4) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2))) := by ring
        _ = δ / 2 * (x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4)) := by rw [h34]
        _ = δ / 2 * x := by rw [hx1]
    exact h1.trans h3
  filter_upwards [hψ, hbig, eventually_ge_atTop (1 : ℝ)] with x h1 h2 hx1
  have hstr := Chebyshev.psi_sub_theta_le hx1
  linarith

/-- `π N ≥ (1 - ε) N / log N` eventually, from the medium prime number theorem. -/
private theorem s1_pi_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * (N : ℝ) / log N ≤ (Nat.primeCounting N : ℝ) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (s1_theta_eventually_ge (ε / 2) (by linarith))
  have hlog : Tendsto (fun x : ℝ => log x) atTop atTop := tendsto_log_atTop
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop (max 1 (Real.log 4)))
  refine ⟨max (max ⌈X⌉₊ ⌈Y⌉₊) 4, fun N hN => ?_⟩
  have hAX : ⌈X⌉₊ ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hAY : ⌈Y⌉₊ ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hA4 : 4 ≤ N := (le_max_right _ _).trans hN
  have hNX : X ≤ (N : ℝ) := by
    have h1 := Nat.ceil_le.mp hAX
    have h2 : (⌈X⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAX
    linarith
  have hNY : max 1 (Real.log 4) ≤ log (N : ℝ) := hY (N : ℝ) (Nat.ceil_le.mp hAY)
  have hlogN : 0 < log (N : ℝ) := by
    have := le_max_left (1 : ℝ) (Real.log 4)
    linarith
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hθ := hX (N : ℝ) hNX
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hN2
  simp only [Nat.floor_natCast] at hpi
  have hint : 0 ≤ ∫ t in (2 : ℝ)..(N : ℝ), Chebyshev.theta t / (t * log t ^ 2) := by
    apply intervalIntegral.integral_nonneg hN2
    intro t ht
    exact div_nonneg (Chebyshev.theta_nonneg t)
      (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hdiv : (1 - ε / 2) * (N : ℝ) / log N ≤ Chebyshev.theta (N : ℝ) / log N :=
    div_le_div_of_nonneg_right hθ hlogN.le
  rw [hpi]
  have hfin : (1 - ε) * (N : ℝ) / log N ≤ (1 - ε / 2) * (N : ℝ) / log N := by
    apply div_le_div_of_nonneg_right _ hlogN.le
    have hN0 : (0 : ℝ) ≤ N := by positivity
    nlinarith
  linarith
private theorem s2_sieve_instance (N : ℕ) (hN : Even N) (P : ℕ)
    (hP : P = ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p) :
    ∃ s : BoundingSieve, s.prodPrimes = P ∧
      s.totalMass = (Nat.primeCounting N : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      s.siftedSum = (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ) ∧
      ∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ) := by
  classical
  have hpf : P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
    rw [hP]
    exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)
  have hsq : Squarefree P := by
    rw [hP]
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
  have hmemP : ∀ p, p.Prime → p ∣ P → 2 < p := by
    intro p hp hd
    have : p ∈ (P).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
    rw [hpf] at this
    exact (mem_filter.mp this).2.2.1
  set Q := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) with hQ
  have hinj : Set.InjOn (fun p => N - p) (Q : Set ℕ) := by
    intro p hp q hq h
    have h1 := mem_range.mp (mem_filter.mp hp).1
    have h2 := mem_range.mp (mem_filter.mp hq).1
    simp only at h; omega
  refine ⟨BoundingSieve.mk (Q.image (fun p => N - p)) (P) hsq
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
        if Nat.Coprime (P) d then (1 : ℝ) else 0) = _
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
      rw [hP] at h3
      have := Nat.coprime_prod_left_iff.mp h3 r hrT
      exact (Nat.Prime.coprime_iff_not_dvd hr).mp this hdvd
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [hP]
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

/-- LEAF: Mertens' third theorem in block form, Iwaniec Kowalski equation 6.34 with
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

/-- LEAF: the tail of the convergent product `∏_{p ≥ w, p > 2} (1 + 1/(p(p-2)))` is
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

/-- `#(N.primeFactors) ≤ 2 log N`, by `2 ^ ω(N) ≤ N`. -/
private theorem s4_primeFactors_card_le (N : ℕ) (hN : 1 ≤ N) :
    (#N.primeFactors : ℝ) ≤ 2 * log N := by
  have h2 : 2 ^ #N.primeFactors ≤ N := by
    calc 2 ^ #N.primeFactors = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod (fun p _ => (Nat.prime_of_mem_primeFactors ‹p ∈ N.primeFactors›).two_le)
      _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have h2r : (2 : ℝ) ^ #N.primeFactors ≤ N := by exact_mod_cast h2
  have hlog : (#N.primeFactors : ℝ) * log 2 ≤ log N := by
    rw [← Real.log_pow]; exact log_le_log (by positivity) h2r
  have hl2 : (1 : ℝ) / 2 < log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

/-- `|π N - π (N-1)| ≤ 1`. -/
private theorem s4_primeCounting_step (N : ℕ) (hN : 1 ≤ N) :
    |(Nat.primeCounting N : ℝ) - (Nat.primeCounting (N - 1) : ℝ)| ≤ 1 := by
  have hmono : Nat.primeCounting (N - 1) ≤ Nat.primeCounting N := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (Nat.primesLE_mono (by omega))
  have hstep : Nat.primeCounting N ≤ Nat.primeCounting (N - 1) + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    have hs : Nat.primesLE N = Nat.primesLE ((N - 1) + 1) := by rw [Nat.sub_add_cancel hN]
    rw [hs, Nat.primesLE_succ]
    split_ifs with hp
    · rw [Nat.sub_add_cancel hN]
      exact Finset.card_insert_le _ _
    · exact Nat.le_succ _
  rw [abs_le]
  constructor
  · have : (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) := by
      have : Nat.primeCounting (N - 1) ≤ Nat.primeCounting N := hmono
      have : (Nat.primeCounting (N - 1) : ℝ) ≤ (Nat.primeCounting N : ℝ) := by exact_mod_cast hmono
      linarith
    linarith
  · have : (Nat.primeCounting N : ℝ) ≤ (Nat.primeCounting (N - 1) : ℝ) + 1 := by
      have : (Nat.primeCounting N : ℝ) ≤ ((Nat.primeCounting (N - 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hstep
      push_cast at this
      linarith
    linarith

/-- Remainder bound for the `A`-sieve: `Σ_{d ∣ P(z), d < D} |#A_d - π(N)/φ(d)| ≤ C N / log³ N`,
from `LevelBV` via the proved `Decomp1527c.remainder_of_levelBV`. -/
private theorem s4_remainder (h : LevelBV) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤ C * N / log N ^ 3 := by
  obtain ⟨B0, C0, hBV⟩ := remainder_of_levelBV h 3 (by norm_num)
  refine ⟨max B0 4, |C0| + 2, by positivity, by positivity, 16, fun N hN => ?_⟩
  have hNr : (3 : ℝ) ≤ N := by
    have : (3 : ℕ) ≤ N := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set L := log (N : ℝ) with hL
  have hL3pos : (0 : ℝ) < L ^ 3 := by positivity
  set B : ℝ := max B0 4 with hBdef
  set D : ℝ := √(N : ℝ) / L ^ B with hDdef
  set P : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPdef
  have hcop : Nat.Coprime P N := by
    rw [hPdef]
    apply Nat.Coprime.prod_left
    intro p hp
    exact (Nat.Prime.coprime_iff_not_dvd (mem_filter.mp hp).2.1).mpr (mem_filter.mp hp).2.2.2.2
  have hLB : L ^ B0 ≤ L ^ B := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hLBpos : 0 < L ^ B := rpow_pos_of_pos hLpos _
  have hDle : D ≤ √(N : ℝ) / L ^ B0 :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _) hLB
  -- the divisor set is contained in the BV range
  have hsub : P.divisors.filter (fun d : ℕ => (d : ℝ) < D) ⊆
      (Icc 1 ⌊√(N : ℝ) / L ^ B0⌋₊).filter (fun d => Nat.Coprime d N) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, Nat.le_floor ?_⟩, ?_⟩
    · linarith
    · exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1) hcop
  -- cardinality of the divisor set
  have hScard : (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) ≤ D := by
    have hsub' : P.divisors.filter (fun d : ℕ => (d : ℝ) < D) ⊆ Icc 1 ⌊D⌋₊ := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd1, Nat.le_floor (by linarith)⟩
    have hcard : #(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) ≤ ⌊D⌋₊ := by
      have := Finset.card_le_card hsub'
      simpa using this
    have hcard' : (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) ≤ (⌊D⌋₊ : ℝ) := by
      exact_mod_cast hcard
    have hD0 : (0 : ℝ) ≤ D := by
      apply div_nonneg (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _).le
    linarith [Nat.floor_le hD0]
  -- per-term comparison
  have hterm : ∀ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤
      |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
        + ((#N.primeFactors : ℝ) + 1) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd1
    obtain ⟨hA1, hA2⟩ := card_A_dvd N d
    have hphi1 : (1 : ℝ) ≤ (d.totient : ℝ) := by
      have := Nat.totient_pos.mpr hdpos
      exact_mod_cast this
    have hXY : |(Nat.primeCounting N : ℝ) / (d.totient : ℝ) -
        (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)| ≤ 1 := by
      have hstep := s4_primeCounting_step N (by omega)
      rw [div_sub_div_same, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d.totient : ℝ))]
      rw [div_le_one (by linarith)]
      linarith [abs_nonneg ((Nat.primeCounting N : ℝ) - (Nat.primeCounting (N - 1) : ℝ))]
    have htri1 : |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
        - (primesAP (N - 1) d N : ℝ)| ≤ (#N.primeFactors : ℝ) := by
      have h1 : (#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ) ≤
          (primesAP (N - 1) d N : ℝ) := by exact_mod_cast hA1
      have h2 : (primesAP (N - 1) d N : ℝ) ≤
          (#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ) +
            (#N.primeFactors : ℝ) := by
        have := hA2
        have h3 : (primesAP (N - 1) d N : ℝ) ≤
            ((#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) +
              N.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h3
        linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    calc |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
        ≤ |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
            - (primesAP (N - 1) d N : ℝ)| +
          |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| := by
          have h := abs_add_le
            ((#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
              - (primesAP (N - 1) d N : ℝ))
            ((primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ))
          simpa only [sub_add_sub_cancel] using h
      _ ≤ (#N.primeFactors : ℝ) +
          (|(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)| + 1) := by
          have h := abs_add_le
            ((primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ))
            ((Nat.primeCounting N : ℝ) / (d.totient : ℝ) -
              (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ))
          have h4 : |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
              ≤ |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)| + 1 := by
            have h5 : ((primesAP (N - 1) d N : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)) =
                ((primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)) +
                ((Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)) := by
              ring
            rw [h5]
            have habs : |(Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ) -
                (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤ 1 := by
              rw [abs_sub_comm]; exact hXY
            linarith [abs_add_le ((primesAP (N - 1) d N : ℝ) -
              (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ))
              ((Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ) -
                (Nat.primeCounting N : ℝ) / (d.totient : ℝ))]
          linarith
      _ = |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
          + ((#N.primeFactors : ℝ) + 1) := by ring
  -- sum
  have hsum1 : ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        (|(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
          + ((#N.primeFactors : ℝ) + 1)) := Finset.sum_le_sum hterm
  have hsum2 : ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
      |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
      ≤ C0 * N / L ^ 3 := by
    have hB0 := hBV N (by omega)
    have h3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
    rw [h3] at hB0
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans hB0
  have h3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
  have hC0le : C0 * N / L ^ 3 ≤ |C0| * N / L ^ 3 := by
    gcongr
    exact le_abs_self C0
  have h4B : L ^ (4 : ℕ) ≤ L ^ B := by
    rw [← Real.rpow_natCast L 4]
    exact rpow_le_rpow_of_exponent_le hL1 (by
      rw [hBdef]
      exact le_trans (by norm_num) (le_max_right _ _))
  have hD4 : D ≤ √(N : ℝ) / L ^ (4 : ℕ) := by
    calc D = √(N : ℝ) / L ^ B := hDdef
      _ ≤ √(N : ℝ) / L ^ (4 : ℕ) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) h4B
  have hrest : (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) *
      ((#N.primeFactors : ℝ) + 1) ≤ N / L ^ 3 := by
    have hpf := s4_primeFactors_card_le N (by omega)
    have hbnn : (0 : ℝ) ≤ (#N.primeFactors : ℝ) + 1 := by positivity
    have hD0 : (0 : ℝ) ≤ D :=
      div_nonneg (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _).le
    have hmul : (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) *
        ((#N.primeFactors : ℝ) + 1) ≤ D * (2 * L + 1) :=
      mul_le_mul hScard (by linarith) hbnn hD0
    have hstep1 : D * (2 * L + 1) ≤ (√(N : ℝ) / L ^ (4 : ℕ)) * (2 * L + 1) :=
      mul_le_mul_of_nonneg_right hD4 (by linarith)
    have hstep2 : (√(N : ℝ) / L ^ (4 : ℕ)) * (2 * L + 1) =
        (2 + 1 / L) * (√(N : ℝ) / L ^ 3) := by
      field_simp
    have hstep3 : (2 + 1 / L) * (√(N : ℝ) / L ^ 3) ≤ 1 * (√(N : ℝ) * √(N : ℝ) / L ^ 3) := by
      have hN9 : (9 : ℝ) ≤ N := by
        have : (9 : ℕ) ≤ N := by omega
        exact_mod_cast this
      have hsqrt3 : (3 : ℝ) ≤ √(N : ℝ) := by
        have h := Real.sqrt_le_sqrt hN9
        rwa [show Real.sqrt (9 : ℝ) = 3 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      have h1 : 1 / L ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have htwo : (2 + 1 / L) ≤ √(N : ℝ) := by linarith
      calc (2 + 1 / L) * (√(N : ℝ) / L ^ 3) ≤ √(N : ℝ) * (√(N : ℝ) / L ^ 3) :=
            mul_le_mul_of_nonneg_right htwo (by positivity)
        _ = 1 * (√(N : ℝ) * √(N : ℝ) / L ^ 3) := by ring
    have hstep4 : (1 : ℝ) * (√(N : ℝ) * √(N : ℝ) / L ^ 3) = N / L ^ 3 := by
      rw [Real.mul_self_sqrt hNpos.le]
      ring
    calc (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) *
          ((#N.primeFactors : ℝ) + 1) ≤ D * (2 * L + 1) := hmul
      _ ≤ (√(N : ℝ) / L ^ (4 : ℕ)) * (2 * L + 1) := hstep1
      _ = (2 + 1 / L) * (√(N : ℝ) / L ^ 3) := hstep2
      _ ≤ 1 * (√(N : ℝ) * √(N : ℝ) / L ^ 3) := hstep3
      _ = N / L ^ 3 := hstep4
  have hsum3 : ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        (|(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
          + ((#N.primeFactors : ℝ) + 1)) =
      (∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        |(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|) +
      (#(P.divisors.filter (fun d : ℕ => (d : ℝ) < D)) : ℝ) * ((#N.primeFactors : ℝ) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  calc ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
      ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        (|(primesAP (N - 1) d N : ℝ) - (Nat.primeCounting (N - 1) : ℝ) / (d.totient : ℝ)|
          + ((#N.primeFactors : ℝ) + 1)) := hsum1
    _ = _ := hsum3
    _ ≤ C0 * N / L ^ 3 + N / L ^ 3 := by
        have := hsum2
        nlinarith [hrest, hsum2]
    _ ≤ (|C0| + 2) * N / L ^ 3 := by
        have heq : C0 * N / L ^ 3 + N / L ^ 3 = (C0 + 1) * N / L ^ 3 := by
          rw [← add_div]
          congr 1
          ring
        rw [heq]
        apply div_le_div_of_nonneg_right _ hL3pos.le
        apply mul_le_mul_of_nonneg_right _ hNpos.le
        have hle := le_abs_self C0
        linarith

/-- If `z^2 ≤ D` with `z = N^{1/8}` then `(log D)^{-1/3} ≤ 2 (log N)^{-1/3}`. -/
private theorem s5_logD_rpow_le (N : ℕ) (D : ℝ) (hN : 1 < N)
    (hD : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 ≤ D) :
    log D ^ (-(1 / 3 : ℝ)) ≤ 2 / log N ^ ((1 : ℝ) / 3) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < log (N : ℝ) := log_pos hNr
  have hz2 : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  rw [hz2] at hD
  have hpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hlog : log N / 8 ≤ log D := by
    have h := log_le_log hpos hD
    rw [Real.log_rpow (by linarith)] at h
    linarith
  have h8 : 0 < log (N : ℝ) / 8 := by positivity
  have h1 : (log N / 8) ^ ((1 : ℝ) / 3) ≤ log D ^ ((1 : ℝ) / 3) :=
    rpow_le_rpow h8.le hlog (by norm_num)
  have h2 : (log N / 8) ^ ((1 : ℝ) / 3) = log N ^ ((1 : ℝ) / 3) / 2 := by
    rw [div_rpow hL.le (by norm_num)]
    congr 1
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hLD : 0 < log D := lt_of_lt_of_le h8 hlog
  have hA : 0 < log N ^ ((1 : ℝ) / 3) := by positivity
  rw [Real.rpow_neg hLD.le, ← one_div]
  rw [h2] at h1
  rw [div_le_div_iff₀ (by positivity) hA]
  nlinarith

/-- BJS p. 43 equation 142: the lower linear sieve applied to `A = {N - p}`, with the
statement's own product, level and remainder, at a fixed level exponent `B`. -/
private theorem s5_lower_application (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (Nat.primeCounting N : ℝ) *
          (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
          Decomp1527a.fsieve (log (√(N : ℝ) / log N ^ B) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
        - C * ((Nat.primeCounting N : ℝ) *
            (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N),
                (1 - 1 / ((p : ℝ) - 1)))) / log N ^ ((1 : ℝ) / 3)
        - (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|)
        ≤ (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ) := by
  obtain ⟨K, hK, hden⟩ := s3_linearDensity
  obtain ⟨C, hC, hjr⟩ := Decomp1527b.jr_lower K hK
  obtain ⟨K2, hK2, hlog⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow B (1 / 8) (by norm_num)
  refine ⟨2 * C, by positivity, max (max ⌈K2 ^ (8 : ℕ)⌉₊ 2) 256, fun N hEven hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNK, hN2⟩, hN256⟩ := hN
  have hNr : (256 : ℝ) ≤ N := by exact_mod_cast hN256
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  set D : ℝ := √(N : ℝ) / log N ^ B with hDdef
  set V : ℝ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) with hVdef
  set P : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPdef
  set R : ℝ := ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) < D),
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
        - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)| with hRdef
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) by
      rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num]
    exact rpow_le_rpow (by norm_num) hNr (by norm_num)
  have hzsq : z ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hz4 : z ^ 4 = √(N : ℝ) := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, Real.sqrt_eq_rpow]; norm_num
  have hLB1 : 1 ≤ log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
  have hLBpos : 0 < log (N : ℝ) ^ B := by linarith
  have hbound : log (N : ℝ) ^ B ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : log (N : ℝ) ^ B ≤ K2 * (N : ℝ) ^ ((1 : ℝ) / 8) := hlog (N : ℝ) (by linarith)
    have hK8 : K2 ^ (8 : ℕ) ≤ N := by
      have := Nat.ceil_le.mp hNK
      exact le_trans this (by exact_mod_cast (le_refl N))
    have hK8r : K2 ^ (8 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hK8
    have hK0 : 0 ≤ K2 := hK2.le
    have hKle : K2 ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
      have hroot : ((K2 ^ (8 : ℕ) : ℝ)) ^ ((1 : ℝ) / 8) = K2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK0]
        norm_num
      rw [← hroot]
      exact Real.rpow_le_rpow (by positivity) hK8r (by norm_num)
    have h2 : K2 * (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_right hKle (by positivity)
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 8) * (N : ℝ) ^ ((1 : ℝ) / 8) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hN0]; norm_num
    linarith
  have hzD : z ^ 2 ≤ D := by
    rw [hzsq, hDdef, le_div_iff₀ hLBpos]
    have hsq : √(N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hN0, Real.sqrt_eq_rpow]; norm_num
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hDz : D ≤ z ^ 4 := by
    rw [hz4, hDdef]
    exact div_le_self (Real.sqrt_nonneg _) hLB1
  -- the sieve instance
  obtain ⟨s, hsP, hsX, hsnu, hsS, hsrem⟩ := s2_sieve_instance N hEven P hPdef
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
  have hX : 0 ≤ s.totalMass := by rw [hsX]; positivity
  have hmain := hjr s z D hz2 hzD hDz hPsmall hLD hX
  have hVs : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = V := by
    have hsp : s.prodPrimes.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N) := by
      rw [hsP]; exact hprime
    rw [hsp, hVdef]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsp]; exact hp
    rw [hsnu p hp']
  have hRs : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d| = R := by
    rw [hRdef, ← hsP]
    apply sum_congr rfl
    intro d hd
    rw [hsrem d (mem_filter.mp hd).1]
  rw [hVs, hRs, hsX, hsS] at hmain
  have herr := s5_logD_rpow_le N D (by omega) (by rw [← hz]; exact hzD)
  have hXV : 0 ≤ (Nat.primeCounting N : ℝ) * V :=
    mul_nonneg (by positivity) (by
      rw [hVdef]
      exact (prod_pos (fun p hp => by
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
        exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))).le)
  have hL13 : 0 < log (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have key : C * ((Nat.primeCounting N : ℝ) * V) * log D ^ (-(1 / 3 : ℝ)) ≤
      2 * C * ((Nat.primeCounting N : ℝ) * V) / log N ^ ((1 : ℝ) / 3) := by
    calc C * ((Nat.primeCounting N : ℝ) * V) * log D ^ (-(1 / 3 : ℝ))
        ≤ C * ((Nat.primeCounting N : ℝ) * V) * (2 / log N ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left herr (mul_nonneg hC.le hXV)
      _ = 2 * C * ((Nat.primeCounting N : ℝ) * V) / log N ^ ((1 : ℝ) / 3) := by ring
  have hfs : Decomp1527a.fsieve (log D / log z) = Decomp1527a.fsieve (log D / log ((N : ℝ) ^ ((1 : ℝ) / 8))) := by
    rw [hz]
  have hexp : (Nat.primeCounting N : ℝ) * (V *
      (Decomp1527a.fsieve (log D / log z) - C * log D ^ (-(1 / 3 : ℝ)))) =
      (Nat.primeCounting N : ℝ) * V * Decomp1527a.fsieve (log D / log z)
        - C * ((Nat.primeCounting N : ℝ) * V) * log D ^ (-(1 / 3 : ℝ)) := by ring
  rw [hexp] at hmain
  rw [hfs]
  linarith

/-- `f` is continuous at `4` from the left, from its closed form there. -/
private theorem s6_fsieve_cont :
    Tendsto Decomp1527a.fsieve (𝓝 4) (𝓝 (Decomp1527a.fsieve 4)) := by
  have hev : Decomp1527a.fsieve =ᶠ[𝓝 (4 : ℝ)]
      (fun s => 2 * exp eulerMascheroniConstant * log (s - 1) / s) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (2 : ℝ) < 4 by norm_num)] with s hs
    rw [Decomp1527a.fsieve, if_neg (not_le.mpr hs)]
  have hval : Decomp1527a.fsieve 4 =
      2 * exp eulerMascheroniConstant * log 3 / 4 := by
    rw [Decomp1527a.fsieve_four]; norm_num; ring
  rw [hval]
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝 4) (𝓝 3) := by
    have h := (tendsto_id.sub tendsto_const_nhds :
      Tendsto (fun s : ℝ => s - 1) (𝓝 (4 : ℝ)) (𝓝 (4 - 1)))
    have h3 : (4 : ℝ) - 1 = 3 := by norm_num
    rwa [h3] at h
  have h2 : Tendsto (fun s : ℝ => log (s - 1)) (𝓝 4) (𝓝 (log 3)) :=
    (Real.continuousAt_log (by norm_num : (3 : ℝ) ≠ 0)).tendsto.comp h1
  have h3 : Tendsto (fun s : ℝ => s) (𝓝 4) (𝓝 4) := tendsto_id
  have h4 := (h2.const_mul (2 * exp eulerMascheroniConstant)).div h3 (by norm_num)
  have h5 : (fun s : ℝ => 2 * exp eulerMascheroniConstant * log (s - 1) / s) =
      ((fun x : ℝ => 2 * exp eulerMascheroniConstant * log (x - 1)) / fun s => s) := by
    funext s
    simp [Pi.div_apply]
  rw [h5]
  exact h4

/-- `log D / log (N^{1/8})` in closed form. -/
private theorem s6_sN_eq (N : ℕ) (hN : 1 < N) (B' : ℝ) :
    log (√(N : ℝ) / log N ^ B') / log ((N : ℝ) ^ ((1 : ℝ) / 8)) =
      4 - 8 * B' * log (log (N : ℝ)) / log N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < log (N : ℝ) := log_pos hN1
  have hsqrt : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hLB : (0 : ℝ) < log (N : ℝ) ^ B' := rpow_pos_of_pos hL _
  rw [Real.log_div hsqrt.ne' hLB.ne', Real.log_sqrt hN0.le, Real.log_rpow hL,
    Real.log_rpow hN0]
  field_simp
  ring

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

/-! ### Leaves -/

/-- LEAF: BJS Theorem 44 and Halberstam-Richert Theorem 11.1 proof, the lower linear sieve
applied to `A = {N - p : p < N}`, before the Mertens step. Class HARD. CONDITIONAL ON
`LevelBV`: for every `η > 0` and large even `N`,
`S(A, P(N^{1/8})) ≥ (f(4) - η) (N / log N) V_{1/8}(N)`. Ingredients: `Decomp1527b.jr_lower`
with `X = π(N)`, `g(d) = 1/φ(d)`, `D = N^{1/2}/(log N)^B`, `s_N = log D / log z → 4` from
below and continuity of `f` at `4`; `card_A_dvd`, `remainder_of_levelBV`; the prime number
theorem `π(N) ~ N / log N`; the primes `p ∣ N` excluded from `A` number `O(log N)`. -/
theorem SA_sieve_lower (h : LevelBV) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (Decomp1527a.fsieve 4 - η) * ((N : ℝ) / log N) *
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
      ≤ (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ) := by
  intro η hη
  obtain ⟨B, C, hB, hC, N1, h1⟩ := s4_remainder h
  obtain ⟨C2, hC2, N2, h2⟩ := s5_lower_application (max B 4) (by positivity)
  obtain ⟨N3, h3⟩ := s1_pi_lower (η / 8) (by linarith)
  obtain ⟨N4, h4⟩ := twinV_bounds (1 / 8) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp
    (LeanLab.AlmostPrimeSums.PrimeCount243.primeCounting_real_upper 1 (by norm_num))
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp
    (s6_fsieve_cont.eventually (isOpen_Ioi.mem_nhds
      (show Decomp1527a.fsieve 4 - η / 8 < Decomp1527a.fsieve 4 by linarith)))
  have hlogdiv : Tendsto (fun N : ℕ => log (log (N : ℝ)) / log (N : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have a1 : ∀ᶠ N : ℕ in atTop,
      (1 - η / 8) * (N : ℝ) / log N ≤ (Nat.primeCounting N : ℝ) := eventually_atTop.2 ⟨N3, h3⟩
  have a2 : ∀ᶠ N : ℕ in atTop,
      (Nat.primeCounting N : ℝ) ≤ 2 * (N : ℝ) / log N := by
    refine eventually_atTop.2 ⟨⌈X0⌉₊, fun N hN => ?_⟩
    have hx : X0 ≤ (N : ℝ) := by
      have h1 := Nat.ceil_le.mp hN
      have h2 : (⌈X0⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h := hX0 (N : ℝ) hx
    simpa only [Nat.floor_natCast, one_add_one_eq_two] using h
  have a3 : ∀ᶠ N : ℕ in atTop, (16 * C2 / η) ^ 3 ≤ log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have a4 : ∀ᶠ N : ℕ in atTop, 2000 * C / η ≤ log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have a5 : ∀ᶠ N : ℕ in atTop,
      log (log (N : ℝ)) / log (N : ℝ) < ε / (8 * |max B 4| + 1) :=
    hlogdiv.eventually (eventually_lt_nhds (by positivity))
  have a6 : ∀ᶠ N : ℕ in atTop, (256 : ℕ) ≤ N := eventually_ge_atTop _
  have a7 : ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|) ≤ C * N / log N ^ 3 :=
    eventually_atTop.2 ⟨N1, h1⟩
  have a8 : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) / (250 * log N) ≤
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) := by
    refine eventually_atTop.2 ⟨max N4 3, fun N hN => ?_⟩
    have hN4 : N4 ≤ N := le_trans (le_max_left _ _) hN
    have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
    have hlow := (h4 N hN4).1
    have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hL1 : 1 ≤ log (N : ℝ) := by
      rw [← log_exp 1]
      exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
    have hLpos : 0 < log (N : ℝ) := by linarith
    have hu := U_ge N
    have e : (1 - 1 / 2) * U N / (1 / 8 * log N) = 4 * U N / log N := by
      field_simp
      ring
    rw [e] at hlow
    have hthis : (1 : ℝ) / (250 * log N) = 4 * (1 / 1000 : ℝ) / log N := by
      field_simp
      ring
    rw [hthis]
    have h8 : 4 * (1 / 1000 : ℝ) ≤ 4 * U N := by linarith
    exact le_trans (div_le_div_of_nonneg_right h8 hLpos.le) hlow
  have a9 : ∀ᶠ N : ℕ in atTop,
      Even N → (Nat.primeCounting N : ℝ) *
          (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
          Decomp1527a.fsieve (log (√(N : ℝ) / log N ^ (max B 4)) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))
        - C2 * ((Nat.primeCounting N : ℝ) *
            (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N),
                (1 - 1 / ((p : ℝ) - 1)))) / log N ^ ((1 : ℝ) / 3)
        - (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
              (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ (max B 4)),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|)
        ≤ (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ) :=
    eventually_atTop.2 ⟨N2, fun N hN hEven => h2 N hEven hN⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (a1.and (a2.and (a3.and (a4.and (a5.and (a6.and (a7.and (a8.and a9))))))))
  refine ⟨N₀, fun N hEven hN => ?_⟩
  obtain ⟨hPlow, hPup, hL3, hL2, hlogd, hN256, hR, hVlow, hS⟩ := hN₀ N hN
  have hSb := hS hEven
  have hN0 : (0 : ℝ) < N := by
    have : (1 : ℕ) ≤ N := by omega
    exact_mod_cast this
  have hN256r : (256 : ℝ) ≤ N := by exact_mod_cast hN256
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  have hL13pos : 0 < log (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hL2pos : 0 < log (N : ℝ) ^ 2 := by positivity
  have hL3pos : 0 < log (N : ℝ) ^ 3 := by positivity
  set f4 : ℝ := Decomp1527a.fsieve 4 with hf4
  set V : ℝ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) with hVdef
  have hVpos : 0 < V := by
    rw [hVdef]
    exact prod_pos (fun p hp => by
      have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))
  have hf4one : f4 < 1 := by rw [hf4]; exact Decomp1527a.fsieve_four_lt_one
  set B' : ℝ := max B 4 with hB'def
  have hB'pos : 0 < B' := by rw [hB'def]; positivity
  have hBB' : B ≤ B' := by rw [hB'def]; exact le_max_left _ _
  -- the remainder at the raised level
  have hR' : (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B'),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|) ≤ C * N / log N ^ 3 := by
    have hsub : (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
          (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B') ⊆
        (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
          (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨hd1, ?_⟩
      have hLB : log (N : ℝ) ^ B ≤ log (N : ℝ) ^ B' :=
        rpow_le_rpow_of_exponent_le hL1 hBB'
      have := div_le_div_of_nonneg_left (Real.sqrt_nonneg (N : ℝ))
        (rpow_pos_of_pos hLpos _) hLB
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans hR
  -- the lower sieve function at s_N
  have hsNdist : |log (√(N : ℝ) / log N ^ B') / log ((N : ℝ) ^ ((1 : ℝ) / 8)) - 4| < ε := by
    rw [s6_sN_eq N (by omega) B']
    have hlogLn : 0 ≤ log (log (N : ℝ)) := log_nonneg hL1
    have hkey : log (log (N : ℝ)) / log (N : ℝ) < ε / (8 * |B'| + 1) := by
      have := hlogd
      rw [hB'def] at this
      exact this
    have hcoef : 0 ≤ 8 * B' * log (log (N : ℝ)) / log (N : ℝ) := by positivity
    rw [show (4 - 8 * B' * log (log (N : ℝ)) / log (N : ℝ)) - 4 =
      -(8 * B' * log (log (N : ℝ)) / log (N : ℝ)) by ring, abs_neg, abs_of_nonneg hcoef]
    have hB'le : B' ≤ |B'| := le_abs_self B'
    have hB'nn : 0 ≤ B' := hB'pos.le
    have hstep : 8 * B' * (log (log (N : ℝ)) / log (N : ℝ)) <
        8 * |B'| * (ε / (8 * |B'| + 1)) := by
      have ht : 0 ≤ log (log (N : ℝ)) / log (N : ℝ) := by positivity
      have h1 : 8 * B' ≤ 8 * |B'| := by linarith [le_abs_self B']
      calc 8 * B' * (log (log (N : ℝ)) / log (N : ℝ))
          ≤ 8 * |B'| * (log (log (N : ℝ)) / log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 ht
        _ < 8 * |B'| * (ε / (8 * |B'| + 1)) :=
            mul_lt_mul_of_pos_left hkey (by positivity)
    have hden : (0 : ℝ) < 8 * |B'| + 1 := by positivity
    have hfin : 8 * |B'| * (ε / (8 * |B'| + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith [abs_nonneg B', hεpos]
    have he : 8 * B' * log (log (N : ℝ)) / log (N : ℝ) =
        8 * B' * (log (log (N : ℝ)) / log (N : ℝ)) := by ring
    rw [he]
    linarith
  have hfs : f4 - η / 8 ≤ Decomp1527a.fsieve
      (log (√(N : ℝ) / log N ^ B') / log ((N : ℝ) ^ ((1 : ℝ) / 8))) :=
    le_of_lt (hε hsNdist)
  -- error estimates
  have hL13 : 16 * C2 / η ≤ log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hc : 0 < 16 * C2 / η := by positivity
    calc 16 * C2 / η = ((16 * C2 / η) ^ (3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
            show (((3 : ℕ) : ℝ) * (1 / 3)) = 1 by norm_num, Real.rpow_one]
      _ ≤ (log (N : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hL3 (by norm_num)
  have herr1 : C2 * ((Nat.primeCounting N : ℝ) * V) / log N ^ ((1 : ℝ) / 3) ≤
      η / 8 * ((N : ℝ) / log N) * V := by
    have h1 : C2 * ((Nat.primeCounting N : ℝ) * V) / log N ^ ((1 : ℝ) / 3) ≤
        C2 * (2 * (N : ℝ) / log N * V) / log N ^ ((1 : ℝ) / 3) := by
      apply div_le_div_of_nonneg_right _ hL13pos.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPup hVpos.le) hC2.le
    have hcoef : 2 * C2 ≤ η / 8 * log N ^ ((1 : ℝ) / 3) := by
      have hm := mul_le_mul_of_nonneg_left hL13 (by positivity : (0 : ℝ) ≤ η / 8)
      have he : η / 8 * (16 * C2 / η) = 2 * C2 := by
        field_simp
        norm_num
      rwa [he] at hm
    have h2 : C2 * (2 * (N : ℝ) / log N * V) / log N ^ ((1 : ℝ) / 3) ≤
        η / 8 * ((N : ℝ) / log N) * V := by
      rw [div_le_iff₀ hL13pos]
      have hnn : 0 ≤ (N : ℝ) / log N * V := by positivity
      have hA : C2 * (2 * (N : ℝ) / log N * V) = 2 * C2 * ((N : ℝ) / log N * V) := by ring
      have hB : η / 8 * ((N : ℝ) / log N) * V * log N ^ ((1 : ℝ) / 3) =
          (η / 8 * log N ^ ((1 : ℝ) / 3)) * ((N : ℝ) / log N * V) := by ring
      rw [hA, hB]
      exact mul_le_mul_of_nonneg_right hcoef hnn
    linarith
  have herr2 : (∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
          (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B'),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|) ≤
      η / 8 * ((N : ℝ) / log N) * V := by
    have hCpos : 0 < C := hC
    have hCL : C / log N ^ 2 ≤ η / 8 * (1 / (250 * log N)) := by
      rw [div_le_iff₀ hL2pos]
      have heq : η / 8 * (1 / (250 * log N)) * log N ^ 2 = η / 2000 * log N := by
        field_simp
        ring
      have h2000 : 2000 * C ≤ log N * η := by
        have h := (div_le_iff₀ (by positivity : (0 : ℝ) < η)).mp hL2
        linarith
      have hgoal : C ≤ η / 8 * (1 / (250 * log N)) * log N ^ 2 := by
        rw [heq]
        nlinarith [h2000, hη]
      exact hgoal
    have hstep1 : C * N / log N ^ 3 = (C / log N ^ 2) * ((N : ℝ) / log N) := by
      field_simp
    have hstep2 : (C / log N ^ 2) * ((N : ℝ) / log N) ≤
        (η / 8 * (1 / (250 * log N))) * ((N : ℝ) / log N) :=
      mul_le_mul_of_nonneg_right hCL (by positivity)
    have hstep3 : (η / 8 * (1 / (250 * log N))) * ((N : ℝ) / log N) ≤
        η / 8 * ((N : ℝ) / log N) * V := by
      have hn : 0 ≤ η / 8 * ((N : ℝ) / log N) := by positivity
      have := mul_le_mul_of_nonneg_left hVlow hn
      calc (η / 8 * (1 / (250 * log N))) * ((N : ℝ) / log N)
          = (η / 8 * ((N : ℝ) / log N)) * (1 / (250 * log N)) := by ring
        _ ≤ (η / 8 * ((N : ℝ) / log N)) * V := this
    linarith
  have hPlow' : (1 - η / 8) * ((N : ℝ) / log N) ≤ (Nat.primeCounting N : ℝ) := by
    have h := hPlow
    rwa [mul_div_assoc] at h
  -- coefficient bookkeeping and the final assembly
  have hcoef2 : f4 - η / 4 ≤ (1 - η / 8) * (f4 - η / 8) := by
    nlinarith [mul_pos hη hη, hf4one, sq_nonneg η]
  have hchain : f4 - η ≤ f4 - η / 4 := by linarith
  have hposN : (0 : ℝ) ≤ (N : ℝ) / log N := by positivity
  have hfin1 : (f4 - η) * ((N : ℝ) / log N) * V ≤
      (f4 - η / 4) * ((N : ℝ) / log N) * V := by
    have h := mul_le_mul_of_nonneg_right hchain hposN
    exact mul_le_mul_of_nonneg_right h hVpos.le
  have hfin2 : (f4 - η / 4) * ((N : ℝ) / log N) * V ≤
      (1 - η / 8) * ((N : ℝ) / log N) * V * (f4 - η / 8) := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) / log N * V := by positivity
    have e1 : (f4 - η / 4) * ((N : ℝ) / log N) * V =
        (f4 - η / 4) * ((N : ℝ) / log N * V) := by ring
    have e2 : (1 - η / 8) * ((N : ℝ) / log N) * V * (f4 - η / 8) =
        ((1 - η / 8) * (f4 - η / 8)) * ((N : ℝ) / log N * V) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hcoef2 hnn
  rcases lt_or_ge η (8 * f4) with hsmall | hbig
  · have hfnn : (0 : ℝ) ≤ f4 - η / 8 := by linarith
    have h1 : (1 - η / 8) * ((N : ℝ) / log N) * V ≤ (Nat.primeCounting N : ℝ) * V :=
      mul_le_mul_of_nonneg_right hPlow' hVpos.le
    have hmain1 : (1 - η / 8) * ((N : ℝ) / log N) * V * (f4 - η / 8) ≤
        (Nat.primeCounting N : ℝ) * V * Decomp1527a.fsieve
          (log (√(N : ℝ) / log N ^ B') / log ((N : ℝ) ^ ((1 : ℝ) / 8))) :=
      mul_le_mul h1 hfs hfnn (by positivity)
    linarith [hfin1, hfin2, hmain1, herr1, herr2, hSb]
  · have hle : f4 - η ≤ 0 := by linarith [hf4one]
    have hzero : (f4 - η) * ((N : ℝ) / log N) * V ≤ 0 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hposN) hVpos.le
      simpa using h
    exact hzero.trans (Nat.cast_nonneg _)


/-! ### The `q`-summed Bombieri-Vinogradov remainder for the `A_q` sieves (this chat) -/

/-- BJS p. 53 equation 171 for the middle-prime sieves: the remainder of the `A_q` sieve,
summed over the middle primes `q` and over the sieve divisors `d < D/q`, is `O(N / log³ N)` for
some level exponent `B`. Every modulus `q * d < D` is squarefree and coprime to `N`, and is
counted at most `ω(q d)` times, which `LevelBV` at `A = 3` absorbs. -/
private theorem s7_remainder_sum (h : LevelBV) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|)
        ≤ C * N / log N ^ 3 := by
  obtain ⟨B0, C0, hBV⟩ := h 3 (by norm_num)
  refine ⟨max B0 4, |C0| + 2, by positivity, by positivity, 3, fun N hN => ?_⟩
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  set L := log (N : ℝ) with hL
  have hLpos : 0 < L := by linarith
  set B : ℝ := max B0 4 with hBdef
  let a : ℕ → ℕ := fun q => if Nat.Coprime N q then N else 1
  have ha : ∀ q, Nat.Coprime (a q) q := by
    intro q; simp only [a]; split_ifs with hq
    · exact hq
    · exact Nat.coprime_one_left q
  have hBV' := hBV N (by omega) (fun _ => N) a (fun _ => le_rfl) ha
  have h3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
  rw [h3] at hBV'
  set P : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPdef
  have hcop : Nat.Coprime P N := by
    rw [hPdef]
    apply Nat.Coprime.prod_left
    intro p hp
    have hp' := (mem_filter.mp hp).2
    exact (Nat.Prime.coprime_iff_not_dvd hp'.1).mpr hp'.2.2.2
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) < z := by
    intro p hp hpd
    rw [hPdef] at hpd
    obtain ⟨r, hr, hpr⟩ := (Nat.Prime.prime hp).dvd_finset_prod_iff _ |>.mp hpd
    have hr' := (mem_filter.mp hr).2
    have : p = r := (Nat.prime_dvd_prime_iff_eq hp hr'.1).mp hpr
    subst this; exact hr'.2.2.1
  set D : ℝ := √(N : ℝ) / L ^ B with hDdef
  set S := ((qSet N z ((N : ℝ) ^ ((1 : ℝ) / 3))).sigma (fun q => P.divisors.filter
      (fun d : ℕ => (d : ℝ) < D / q))).image (fun x => x.1 * x.2) with hS
  have hrw : (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|)
      = ∑ m ∈ S,
      |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ m ∣ N - p)) : ℝ)
        - (Nat.primeCounting N : ℝ) / (m.totient : ℝ)| := by
    rw [← hz, ← hPdef, ← hDdef, hS, Finset.sum_sigma', Finset.sum_image]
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
  have hmem : ∀ m ∈ S, 0 < m ∧ (m : ℝ) < D ∧ Nat.Coprime N m := by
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
  have hDle : D ≤ √(N : ℝ) / L ^ B0 :=
    div_le_div_of_nonneg_left hsqrt (rpow_pos_of_pos hLpos _) hLB
  have hSsub : S ⊆ Icc 1 ⌊√(N : ℝ) / L ^ B0⌋₊ := by
    intro d hd
    obtain ⟨hdpos, hd2, -⟩ := hmem d hd
    refine mem_Icc.mpr ⟨hdpos, Nat.le_floor ?_⟩
    linarith
  have hScard : (#S : ℝ) ≤ D := by
    have h1 : #S ≤ ⌊D⌋₊ := by
      have : S ⊆ Icc 1 ⌊D⌋₊ := by
        intro d hd
        obtain ⟨hdpos, hd2, -⟩ := hmem d hd
        exact mem_Icc.mpr ⟨hdpos, Nat.le_floor hd2.le⟩
      simpa using card_le_card this
    have hD0 : 0 ≤ D := by
      rw [hDdef]; exact div_nonneg (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _).le
    calc (#S : ℝ) ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ _ := Nat.floor_le hD0
  -- prime divisors of `N`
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
  -- termwise comparison with the arithmetic-progression count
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
    have hdiff : |(#Ad : ℝ) - #AP| ≤ #E := by
      rw [abs_sub_le_iff]; constructor <;> linarith [(Nat.cast_nonneg (#E) : (0:ℝ) ≤ #E)]
    have := abs_sub_le (#Ad : ℝ) (#AP) ((Nat.primeCounting N : ℝ) / (d.totient : ℝ))
    linarith
  have hsum1 : (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) ≤
      ∑ d ∈ S, (|(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
        + 2 * L) := by
    rw [hrw]; exact sum_le_sum hterm
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum1
  have hsum2 : ∑ d ∈ S, |(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|
      ≤ C0 * N / L ^ 3 :=
    (sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => abs_nonneg _)).trans hBV'
  have hL3 : 0 < L ^ 3 := by positivity
  have hD2 : D * (2 * L) ≤ 2 * N / L ^ 3 := by
    have hLBpos : 0 < L ^ B := rpow_pos_of_pos hLpos _
    have hsq : √(N : ℝ) ≤ N := Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩
    rw [hDdef, div_mul_eq_mul_div, div_le_div_iff₀ hLBpos hL3]
    have h4B : L ^ (4 : ℕ) ≤ L ^ B := by
      rw [← Real.rpow_natCast]; exact rpow_le_rpow_of_exponent_le hL1 (by simp [hBdef])
    calc √(N : ℝ) * (2 * L) * L ^ 3 = 2 * √(N : ℝ) * L ^ 4 := by ring
      _ ≤ 2 * N * L ^ B := by
          have h1 : (2 : ℝ) * √(N : ℝ) ≤ 2 * N := by linarith
          have h2 : (0 : ℝ) ≤ 2 * √(N : ℝ) := by positivity
          calc 2 * √(N : ℝ) * L ^ 4 ≤ 2 * √(N : ℝ) * L ^ B :=
                mul_le_mul_of_nonneg_left h4B h2
            _ ≤ 2 * N * L ^ B := by
                have := mul_le_mul_of_nonneg_right h1 (rpow_pos_of_pos hLpos B).le
                linarith
  have hSL : (#S : ℝ) * (2 * L) ≤ D * (2 * L) :=
    mul_le_mul_of_nonneg_right hScard (by linarith)
  calc (∑ q ∈ qSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p).divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / log N ^ B / q),
          |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
            - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|)
      ≤ (∑ d ∈ S, |(primesAP N d (a d) : ℝ) - (Nat.primeCounting N : ℝ) / (d.totient : ℝ)|)
        + (#S : ℝ) * (2 * L) := by linarith
    _ ≤ C0 * N / L ^ 3 + 2 * N / L ^ 3 := by linarith
    _ ≤ (|C0| + 2) * N / L ^ 3 := by
        have heq : C0 * N / L ^ 3 + 2 * N / L ^ 3 = (C0 + 2) * N / L ^ 3 := by
          rw [← add_div]; congr 1; ring
        rw [heq]
        apply div_le_div_of_nonneg_right _ hL3.le
        apply mul_le_mul_of_nonneg_right _ hNpos.le
        linarith [le_abs_self C0]

/-- BJS pp. 52 to 53 equations 164 to 170 for one middle prime `q`: the upper linear sieve
(BJS Theorem 50) applied to `A_q` at `z = N^{1/8}`, level `D/q`, mass `π(N)/φ(q)` and density
`1/φ`, before the Mertens step. From `Decomp1527b.jr_upper` through `s7_aq_instance`. -/
private theorem s7_upper_application (B : ℝ) (hB : 0 < B) :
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
        have h5 := hpqd.symm.mul_dvd_of_dvd_of_dvd h4 h3
        exact ⟨h1, h2, by simpa [mul_comm] using h5⟩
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

/-- `π(N) ≤ (1 + δ) N / log N` eventually, from the PROVED `PrimeCount243`. -/
private theorem s7_pi_upper (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (Nat.primeCounting N : ℝ) ≤ (1 + δ) * (N : ℝ) / log N := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (LeanLab.AlmostPrimeSums.PrimeCount243.primeCounting_real_upper δ hδ)
  refine ⟨max ⌈X⌉₊ 4, fun N hN => ?_⟩
  have h1 : ⌈X⌉₊ ≤ N := le_trans (le_max_left _ _) hN
  have hNX : X ≤ (N : ℝ) := Nat.ceil_le.mp h1
  have h := hX (N : ℝ) hNX
  simpa using h

/-- `V_z(N) ≥ 1 / log N` eventually, from the PROVED two-sided `twinV_bounds` and `U_ge`. -/
private theorem s7_V_lower (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 / 1000 : ℝ) / log N ≤
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) := by
  obtain ⟨N₁, hV⟩ := twinV_bounds (1 / 8) (by norm_num) (by norm_num) δ hδ0
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < log (N : ℝ) := log_pos hN1r
  have h1 := (hV N (le_trans (le_max_left _ _) hN)).1
  have h2 : (1 / 1000 : ℝ) ≤ U N := U_ge N
  have h3 : (1 / 2 : ℝ) * (1 / 1000) ≤ (1 - δ) * U N := by
    have h4 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
    have h5 := mul_le_mul h4 h2 (by norm_num) (by linarith)
    norm_num at h5 ⊢
    linarith
  have h4 : (1 - δ) * U N / (1 / 8 * log N) =
      8 * ((1 - δ) * U N) / log N := by
    field_simp
  rw [h4] at h1
  have h5 : (1 / 250 : ℝ) / log (N : ℝ) ≤ 8 * ((1 - δ) * U N) / log (N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hlog.le
    linarith
  have h6 : (1 / 1000 : ℝ) / log (N : ℝ) ≤ (1 / 250 : ℝ) / log (N : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hlog.le
  linarith

/-- The middle-prime reciprocal sum over `[N^{1/8}, N^{1/3})` weighted by `1/(4 - 8 log q/log N)`
is bounded below by an absolute constant, from the PROVED two-sided `mertens2_block`. -/
private theorem s7_S_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 / 8 : ℝ) ≤
        ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧
            (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
          1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) := by
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (tendsto_log_atTop.eventually_ge_atTop (1000 : ℝ))
  refine ⟨max ⌈X0⌉₊ 1000, fun N hN => ?_⟩
  have hN1000 : 1000 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNX0 : X0 ≤ (N : ℝ) := Nat.ceil_le.mp (le_trans (le_max_left _ _) hN)
  have hL1000 : 1000 ≤ log (N : ℝ) := hX0 (N : ℝ) hNX0
  have hLpos : 0 < log (N : ℝ) := by linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  set y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hy
  have hzy : z ≤ y := by
    rw [hz, hy]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 8) by
      rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hlogz : log z = log (N : ℝ) / 8 := by
    rw [hz, Real.log_rpow hN0]
    ring
  have hlogy : log y = log (N : ℝ) / 3 := by
    rw [hy, Real.log_rpow hN0]
    ring
  have hlogpos_z : 0 < log z := by rw [hlogz]; positivity
  have hlogpos_y : 0 < log y := by rw [hlogy]; positivity
  -- `log log y - log log z = log (8/3) ≥ 0.97`
  have hkey : log (log y) - log (log z) = log (8 / 3) := by
    have h := Real.log_div hlogpos_y.ne' hlogpos_z.ne'
    rw [← h, hlogy, hlogz]
    congr 1
    field_simp
  have h97 : (0.97 : ℝ) ≤ log (log y) - log (log z) := by
    rw [hkey]
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_lt_d9
    have e : log (8 / 3) = 3 * log 2 - log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow]
      push_cast
      ring
    rw [e]
    linarith
  have h4small : 4 / log z ≤ 0.032 := by
    rw [div_le_iff₀ hlogpos_z, hlogz]
    nlinarith [hL1000]
  -- the Mertens block estimate on `(z, y]`
  set J := (Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime with hJdef
  have hm := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block (y := z) (x := y) hz2 hzy
  have hm' := (abs_le.mp hm).1
  have hJsum : (0.6 : ℝ) ≤ ∑ p ∈ J, (1 : ℝ) / p := by linarith
  set FY := (range N).filter (fun q : ℕ => q.Prime ∧
      (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)) with hFY
  -- the primes of `J` below `y` lie in `FY`
  have hsubJ : ∀ p ∈ J.filter (fun p : ℕ => (p : ℝ) < y), p ∈ FY := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hpJ, hpp⟩ := mem_filter.mp hp1
    obtain ⟨hpzlo, hpyhi⟩ := mem_Ioc.mp hpJ
    have hpz : z ≤ (p : ℝ) := by
      have h1 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      have h2 : ((⌊z⌋₊ : ℝ) + 1) ≤ (p : ℝ) := by
        have h3 : ⌊z⌋₊ + 1 ≤ p := hpzlo
        exact_mod_cast h3
      linarith
    have hpN : p < N := by
      have h1 : (p : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hpyhi
      have h1' : (p : ℝ) ≤ y := le_trans h1 (Nat.floor_le (by linarith))
      have h2 : y ≤ (N : ℝ) := by
        rw [hy]
        calc (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = N := Real.rpow_one _
      have hlt : (p : ℝ) < (N : ℝ) := lt_of_lt_of_le hp2 h2
      exact_mod_cast hlt
    exact mem_filter.mpr ⟨mem_range.mpr hpN, hpp, hpz, hp2⟩
  -- the primes of `J` below `y` include `Ioc (⌊z⌋) (⌊y⌋ - 1)`
  have hsubJ' : ∀ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, (p : ℝ) < y := by
    intro p hp
    obtain ⟨hpJ, hpp⟩ := mem_filter.mp hp
    obtain ⟨-, hpyhi⟩ := mem_Ioc.mp hpJ
    have h3 : ((p : ℝ)) ≤ ((⌊y⌋₊ : ℝ) - 1) := by
      have h4 : p ≤ ⌊y⌋₊ - 1 := hpyhi
      have h5 : (1 : ℕ) ≤ ⌊y⌋₊ := by
        have h6 : (2 : ℝ) ≤ y := le_trans hz2 hzy
        exact Nat.le_floor (α := ℝ) (show ((1 : ℕ) : ℝ) ≤ y by push_cast; linarith)
      calc ((p : ℝ)) ≤ ((⌊y⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast h4
        _ = ((⌊y⌋₊ : ℝ) - 1) := by push_cast [h5]; ring
    have h7 : ((⌊y⌋₊ : ℝ)) ≤ y := Nat.floor_le (by linarith)
    linarith
  have hsub' : ∀ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, p ∈ FY := by
    intro p hp
    obtain ⟨hpJ, hpp⟩ := mem_filter.mp hp
    obtain ⟨hpzlo, hpyhi⟩ := mem_Ioc.mp hpJ
    have hpz : z ≤ (p : ℝ) := by
      have h1 : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
      have h2 : ((⌊z⌋₊ : ℝ) + 1) ≤ (p : ℝ) := by
        have h3 : ⌊z⌋₊ + 1 ≤ p := hpzlo
        exact_mod_cast h3
      linarith
    have hpy : (p : ℝ) < y := hsubJ' p hp
    have hpN : p < N := by
      have h2 : y ≤ (N : ℝ) := by
        rw [hy]
        calc (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = N := Real.rpow_one _
      have hlt : (p : ℝ) < (N : ℝ) := lt_of_lt_of_le hpy h2
      exact_mod_cast hlt
    exact mem_filter.mpr ⟨mem_range.mpr hpN, hpp, hpz, hpy⟩
  -- dropping the single endpoint `⌊y⌋` from `J`
  have hy1 : (1 : ℕ) ≤ ⌊y⌋₊ := by
    have h6 : (2 : ℝ) ≤ y := le_trans hz2 hzy
    exact Nat.le_floor (α := ℝ) (show ((1 : ℕ) : ℝ) ≤ y by push_cast; linarith)
  have hsubIns : ∀ p ∈ J, p ∈ insert ⌊y⌋₊ ((Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hpJ, hpp⟩ := mem_filter.mp hp
    obtain ⟨hpzlo, hpyhi⟩ := mem_Ioc.mp hpJ
    rw [mem_insert]
    by_cases hpe : p = ⌊y⌋₊
    · exact Or.inl hpe
    · refine Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpzlo, ?_⟩, hpp⟩)
      omega
  have hnotmem : ⌊y⌋₊ ∉ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime := by
    intro hmem
    have h4 : ⌊y⌋₊ ≤ ⌊y⌋₊ - 1 := (mem_Ioc.mp (mem_filter.mp hmem).1).2
    omega
  have hJle : ∑ p ∈ J, (1 : ℝ) / p ≤
      (1 : ℝ) / (⌊y⌋₊ : ℝ) + ∑ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, (1 : ℝ) / p := by
    calc ∑ p ∈ J, (1 : ℝ) / p
        ≤ ∑ p ∈ insert ⌊y⌋₊ ((Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime), (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubIns (fun _ _ _ => by positivity)
      _ = (1 : ℝ) / (⌊y⌋₊ : ℝ) +
            ∑ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, (1 : ℝ) / p := by
          rw [sum_insert hnotmem]
  have hfloorInv : (1 : ℝ) / (⌊y⌋₊ : ℝ) ≤ 0.1 := by
    have h1 : (10 : ℝ) ≤ y := by
      rw [hy, show (10 : ℝ) = (1000 : ℝ) ^ ((1 : ℝ) / 3) by
        rw [show (1000 : ℝ) = 10 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num]
      exact Real.rpow_le_rpow (by norm_num) hNr (by norm_num)
    have h10 : (10 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      have h11 : (10 : ℕ) ≤ ⌊y⌋₊ := Nat.le_floor (α := ℝ) (show ((10 : ℕ) : ℝ) ≤ y by push_cast; exact h1)
      exact_mod_cast h11
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hwithin : ∑ p ∈ (Ioc ⌊z⌋₊ (⌊y⌋₊ - 1)).filter Nat.Prime, (1 : ℝ) / p ≤
      ∑ q ∈ FY, (1 : ℝ) / q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by positivity)
  have hFYsum : (0.6 : ℝ) ≤ ∑ q ∈ FY, (1 : ℝ) / q := by linarith
  -- the weighted sum is at least a quarter of the reciprocal sum
  have hpt : ∀ q ∈ FY, (1 / 4 : ℝ) * (1 / (q : ℝ)) ≤
      1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) := by
    intro q hq
    obtain ⟨-, hqp, hzq, hqy⟩ := mem_filter.mp hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_le
    have hq2 : (1 : ℝ) < (q : ℝ) := by
      have h3 := hqp.two_le
      exact_mod_cast (by omega : 1 < q)
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hlq : log (q : ℝ) < log y := Real.log_lt_log (by linarith) hqy
    rw [hlogy] at hlq
    have hbeta_pos : 0 < 4 - 8 * log (q : ℝ) / log (N : ℝ) := by
      have h8 : 8 * log (q : ℝ) / log (N : ℝ) < 8 / 3 := by
        rw [div_lt_iff₀ hLpos]
        nlinarith
      linarith
    have hbeta_le : 4 - 8 * log (q : ℝ) / log (N : ℝ) ≤ 4 := by
      have h8 : 0 ≤ 8 * log (q : ℝ) / log (N : ℝ) :=
        div_nonneg (by positivity) hLpos.le
      linarith
    have h1 : (1 : ℝ) / (q : ℝ) ≤ 1 / ((q : ℝ) - 1) :=
      one_div_le_one_div_of_le (a := (q : ℝ) - 1) (b := (q : ℝ)) hqm1 (by linarith)
    have h2 : (1 / 4 : ℝ) ≤ 1 / (4 - 8 * log (q : ℝ) / log (N : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) hbeta_pos]
      linarith
    have h3 : (1 / (q : ℝ)) * (1 / 4) ≤
        (1 / ((q : ℝ) - 1)) * (1 / (4 - 8 * log (q : ℝ) / log (N : ℝ))) :=
      mul_le_mul h1 h2 (by norm_num) (by positivity)
    have e : (1 / ((q : ℝ) - 1)) * (1 / (4 - 8 * log (q : ℝ) / log (N : ℝ))) =
        1 / (((q : ℝ) - 1) * (4 - 8 * log (q : ℝ) / log (N : ℝ))) :=
      one_div_mul_one_div _ _
    rw [e] at h3
    calc (1 / 4 : ℝ) * (1 / (q : ℝ)) = (1 / (q : ℝ)) * (1 / 4) := by ring
      _ ≤ _ := h3
  have hsum_pt := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum] at hsum_pt
  have hfin : (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * ∑ q ∈ FY, (1 : ℝ) / (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hFYsum (by norm_num : (0:ℝ) ≤ 1/4)
    linarith
  exact hfin.trans hsum_pt


/-- `8 B log log N / log N ≤ 2 δ / 3` eventually. -/
private theorem s7_loglog_small (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      8 * B * log (log (N : ℝ)) / log (N : ℝ) ≤ 2 * δ / 3 := by
  obtain ⟨KL, hKL, hlogK⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow (1 : ℝ) (1 / 2) (by norm_num)
  have hc : (0 : ℝ) < 12 * B * KL / δ := by positivity
  have hthr : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hthr.eventually_ge_atTop (max 16 ((12 * B * KL / δ) ^ 2)))
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  have hL16 : (16 : ℝ) ≤ log (N : ℝ) := le_trans (le_max_left _ _) h1
  have hLpos : 0 < log (N : ℝ) := by linarith
  have hlogl : log (log (N : ℝ)) ≤ KL * log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h4 := hlogK (log (N : ℝ)) (by linarith)
    rwa [Real.rpow_one] at h4
  have hsq : (12 * B * KL / δ) ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h5 : (12 * B * KL / δ) ^ 2 ≤ log (N : ℝ) := le_trans (le_max_right _ _) h1
    calc (12 * B * KL / δ) = ((12 * B * KL / δ) ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
          norm_num
      _ ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h5 (by norm_num)
  have h6 : log (log (N : ℝ)) / log (N : ℝ) ≤ KL / log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h7 : KL * log (N : ℝ) ^ ((1 : ℝ) / 2) / log (N : ℝ) =
        KL / log (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h8 : log (N : ℝ) ^ ((1 : ℝ) / 2) * log (N : ℝ) ^ ((1 : ℝ) / 2) = log (N : ℝ) := by
        rw [← Real.rpow_add hLpos]
        norm_num
      rw [div_eq_div_iff (ne_of_gt hLpos) (ne_of_gt (Real.rpow_pos_of_pos hLpos _)),
        mul_assoc, h8]
    calc log (log (N : ℝ)) / log (N : ℝ)
        ≤ KL * log (N : ℝ) ^ ((1 : ℝ) / 2) / log (N : ℝ) :=
          div_le_div_of_nonneg_right hlogl hLpos.le
      _ = KL / log (N : ℝ) ^ ((1 : ℝ) / 2) := h7
  have h9 : KL / log (N : ℝ) ^ ((1 : ℝ) / 2) ≤ KL / (12 * B * KL / δ) :=
    div_le_div_of_nonneg_left hKL.le hc hsq
  have h10 : KL / (12 * B * KL / δ) = δ / (12 * B) := by
    field_simp
  have h11 : 8 * B * (δ / (12 * B)) = 2 * δ / 3 := by
    field_simp
    ring
  calc 8 * B * log (log (N : ℝ)) / log (N : ℝ)
      = 8 * B * (log (log (N : ℝ)) / log (N : ℝ)) := by ring
    _ ≤ 8 * B * (KL / log (N : ℝ) ^ ((1 : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ 8 * B * (KL / (12 * B * KL / δ)) := by
        apply mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = 8 * B * (δ / (12 * B)) := by rw [h10]
    _ = 2 * δ / 3 := h11


/-- `B log log N ≤ log N / 24` eventually. -/
private theorem s7_BlogL_le (B : ℝ) (hB : 0 < B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → B * log (log (N : ℝ)) ≤ log (N : ℝ) / 24 := by
  obtain ⟨KL, hKL, hlogK⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow (1 : ℝ) (1 / 2) (by norm_num)
  have hc : (0 : ℝ) < 24 * B * KL := by positivity
  have hthr : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hthr.eventually_ge_atTop (max 16 ((24 * B * KL) ^ 2)))
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  have hL16 : (16 : ℝ) ≤ log (N : ℝ) := le_trans (le_max_left _ _) h1
  have hLpos : 0 < log (N : ℝ) := by linarith
  have hlogl : log (log (N : ℝ)) ≤ KL * log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h4 := hlogK (log (N : ℝ)) (by linarith)
    rwa [Real.rpow_one] at h4
  have hsq : (24 * B * KL) ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h5 : (24 * B * KL) ^ 2 ≤ log (N : ℝ) := le_trans (le_max_right _ _) h1
    calc (24 * B * KL) = ((24 * B * KL) ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
          norm_num
      _ ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h5 (by norm_num)
  have hs2 : log (N : ℝ) ^ ((1 : ℝ) / 2) * log (N : ℝ) ^ ((1 : ℝ) / 2) = log (N : ℝ) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have h6 : KL * log (N : ℝ) ^ ((1 : ℝ) / 2) ≤ log (N : ℝ) / (24 * B) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * B)]
    have h7 : (24 * B * KL) * log (N : ℝ) ^ ((1 : ℝ) / 2) ≤ log (N : ℝ) := by
      calc (24 * B * KL) * log (N : ℝ) ^ ((1 : ℝ) / 2)
          ≤ log (N : ℝ) ^ ((1 : ℝ) / 2) * log (N : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = log (N : ℝ) := hs2
    nlinarith
  calc B * log (log (N : ℝ)) ≤ B * (KL * log (N : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hlogl hB.le
    _ = B * (KL * log (N : ℝ) ^ ((1 : ℝ) / 2)) := rfl
    _ ≤ B * (log (N : ℝ) / (24 * B)) := mul_le_mul_of_nonneg_left h6 hB.le
    _ = log (N : ℝ) / 24 := by field_simp

set_option maxHeartbeats 2000000

/-- LEAF: BJS Theorem 50, the upper linear sieve applied to each `A_q`, before the Mertens
step and before the prime sum is evaluated. Class HARD. CONDITIONAL ON `LevelBV`: for every
`η > 0` and large even `N`, `Σ_{z≤q<y, q∤N} S(A_q, P(z)) ≤ (2e^γ + η)(N / log N) V_{1/8}(N)
Σ_{N^{1/8}≤q<N^{1/3}} 1/((q - 1)(4 - 8 log q / log N))`, `z = N^{1/8}`, `y = N^{1/3}`.
Ingredients: `Decomp1527b.jr_upper` for `A_q` at level `D/q`, `X_q = π(N)/φ(q)`,
`s_q = log(D/q)/log z ∈ (4/3 - o(1), 3]` so `F(s_q) = 2e^γ/s_q`; the remainders summed over
`q` by `LevelBV` and Cauchy-Schwarz; the prime number theorem. -/
theorem sumSAq_sieve_upper (h : LevelBV) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ (2 * exp eulerMascheroniConstant + η) * ((N : ℝ) / log N) *
        (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
        ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
            (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
          1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) := by
  intro η hη
  set E : ℝ := exp eulerMascheroniConstant with hEdef
  have hEpos : 0 < E := by rw [hEdef]; positivity
  have hE1 : 1 ≤ E := by rw [hEdef]; exact one_le_exp_gamma
  set δ : ℝ := min (min (η / (100 * (E + 1))) (1 / 100)) (1 / 2) with hδdef
  have hδ0 : 0 < δ := by
    rw [hδdef]; exact lt_min (lt_min (by positivity) (by norm_num)) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := le_trans (min_le_right _ _) le_rfl
  have hδ2 : δ ≤ 1 / 100 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδη : δ ≤ η / (100 * (E + 1)) := le_trans (min_le_left _ _) (min_le_left _ _)
  obtain ⟨B, C2, hB, hC2, NR, hrem⟩ := s7_remainder_sum h
  obtain ⟨C1, hC1, NA, happ⟩ := s7_upper_application B hB
  obtain ⟨NP, hPi⟩ := s7_pi_upper δ hδ0
  obtain ⟨NV, hVlow⟩ := s7_V_lower δ hδ0 hδ1
  obtain ⟨NS, hSlow⟩ := s7_S_lower
  obtain ⟨NLg, hNLg⟩ := s7_loglog_small B hB δ hδ0
  obtain ⟨NBL, hNBL⟩ := s7_BlogL_le B hB
  have hexists : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1000 : ℝ) ≤ log (N : ℝ) ∧ 24000 * C2 / η ≤ log (N : ℝ) ∧
      (24 * C1 * (1 + δ) / η) ^ 3 ≤ log (N : ℝ) := by
    have hthr : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hthr.eventually_ge_atTop
      (max 1000 (max (24000 * C2 / η) ((24 * C1 * (1 + δ) / η) ^ 3))))
    refine ⟨N₀, fun N hN => ?_⟩
    have h := hN₀ N hN
    exact ⟨le_trans (le_max_left _ _) h,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h⟩
  obtain ⟨NB, hNB⟩ := hexists
  refine ⟨NR + NA + NP + NV + NS + NLg + NBL + NB + 1000, fun N hEven hN => ?_⟩
  have hNR' : NR ≤ N := by omega
  have hNA' : NA ≤ N := by omega
  have hNP' : NP ≤ N := by omega
  have hNV' : NV ≤ N := by omega
  have hNS' : NS ≤ N := by omega
  have hNLg' : NLg ≤ N := by omega
  have hNBL' : NBL ≤ N := by omega
  have hNB' : NB ≤ N := by omega
  have hN1000 : 1000 ≤ N := by omega
  obtain ⟨hL1000, hLC2, hLC1⟩ := hNB N hNB'
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hLpos : 0 < log (N : ℝ) := by linarith
  set L : ℝ := log (N : ℝ) with hL
  have hLp : 0 < L := by rw [hL]; linarith
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hz
  set Y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hY
  set V : ℝ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) with hVdef
  set Pb : ℕ := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), p with hPbdef
  set FY : Finset ℕ := (range N).filter (fun q : ℕ => q.Prime ∧
      (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)) with hFY
  set S : ℝ := ∑ q ∈ FY, 1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) with hS
  have hS8 : (1 / 8 : ℝ) ≤ S := hSlow N hNS'
  have hVpos : 0 < V := by
    rw [hVdef]
    apply prod_pos
    intro p hp
    obtain ⟨-, hp1, hp2, -⟩ := mem_filter.mp hp
    have h3 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have h4 : (1 : ℝ) < (p : ℝ) - 1 := by linarith
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hV1 : (1 / 1000 : ℝ) / L ≤ V := by
    rw [hL]; exact hVlow N hNV'
  -- the sieve parameter
  have hsform : ∀ q : ℕ, 0 < (q : ℝ) →
      log (√(N : ℝ) / L ^ B / q) / log z =
        4 - 8 * log q / L - 8 * B * log L / L := by
    intro q hq
    have hlogz : log z = L / 8 := by
      rw [hz, hL, Real.log_rpow hN0]; ring
    have hLD : log (L ^ B) = B * log L := Real.log_rpow hLp B
    have hlogsqrt : log (√(N : ℝ)) = L / 2 := Real.log_sqrt hN0.le
    have hkey : log (√(N : ℝ) / L ^ B / q) = L / 2 - B * log L - log q := by
      rw [div_div, Real.log_div (by positivity) (by positivity),
        Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hLp B)) (ne_of_gt hq),
        hlogsqrt, hLD]
      ring
    rw [hkey, hlogz]
    field_simp
    try ring
  -- bounds on the sieve parameter `beta_q = 4 - 8 log q / L`
  have hbq : ∀ q : ℕ, q.Prime → z ≤ (q : ℝ) → (q : ℝ) < Y →
      (4 / 3 : ℝ) ≤ 4 - 8 * log q / L ∧ 4 - 8 * log q / L ≤ 4 := by
    intro q hq hzq hqy
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    have hlq : log (q : ℝ) < L / 3 := by
      have h1 : log (q : ℝ) < log Y := Real.log_lt_log hqpos hqy
      rw [hY, Real.log_rpow hN0] at h1
      linarith
    have hlq2 : L / 8 ≤ log (q : ℝ) := by
      have h1 : log z ≤ log (q : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hzq
      rw [hz, Real.log_rpow hN0] at h1
      linarith
    have hlq0 : (0 : ℝ) ≤ log (q : ℝ) := by
      apply log_nonneg
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      linarith
    constructor
    · have h8 : 8 * log (q : ℝ) / L ≤ 8 / 3 := by
        rw [div_le_iff₀ hLp]; linarith
      linarith
    · have h8 : 0 ≤ 8 * log (q : ℝ) / L := div_nonneg (by positivity) hLp.le
      linarith
  -- `F(s_q) = 2 e^γ / beta_q`
  have hFq : ∀ q : ℕ, q.Prime → z ≤ (q : ℝ) → (q : ℝ) < Y →
      Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z) =
        2 * E / (4 - 8 * log q / L - 8 * B * log L / L) := by
    intro q hq hzq hqy
    obtain ⟨hb1, hb2⟩ := hbq q hq hzq hqy
    have hsform' := hsform q (by exact_mod_cast hq.pos)
    have hs3 : log (√(N : ℝ) / L ^ B / q) / log z ≤ 3 := by
      have hlq2 : L / 8 ≤ log (q : ℝ) := by
        have h1 : log z ≤ log (q : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hzq
        rw [hz, Real.log_rpow hN0] at h1
        linarith
      have h4 : 1 ≤ 8 * log (q : ℝ) / L := by
        rw [le_div_iff₀ hLp]
        linarith
      have h2 : (0 : ℝ) ≤ 8 * B * log L / L := by
        apply div_nonneg _ hLp.le
        exact mul_nonneg (mul_nonneg (by norm_num) hB.le) (log_nonneg hL1)
      rw [hsform']
      linarith
    rw [Decomp1527a.Fsieve, if_pos hs3, hsform', ← hEdef]
  -- the per-`q` upper bound
  have hper : ∀ q ∈ qSet N z Y, (SAq N z q : ℝ) ≤
      (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          (Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z)
            + C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)))
        + ∑ d ∈ Pb.divisors.filter (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)| := by
    intro q hq
    obtain ⟨hqmem, hqp, hzq, hqN⟩ := mem_filter.mp hq
    have hqy : (q : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hqmem)
    exact happ N hEven hNA' q hqp hqN hzq hqy
  -- per-`q` main-term comparison
  have hperF : ∀ q ∈ qSet N z Y,
      (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z)
        ≤ (2 * E + η / 3) * ((N : ℝ) / L) * V *
            (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) := by
    intro q hq
    obtain ⟨hqmem, hqp, hzq, hqN⟩ := mem_filter.mp hq
    have hqy : (q : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hqmem)
    obtain ⟨hb1, hb2⟩ := hbq q hqp hzq hqy
    have hbeta : 0 < 4 - 8 * log q / L := by linarith
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    have hphiq : ((q.totient : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
    have hF' := hFq q hqp hzq hqy
    rw [hF', hphiq]
    have hγ : 8 * B * log L / L ≤ 2 * δ / 3 := hNLg N hNLg'
    have hpos : 0 < 4 - 8 * log q / L - 8 * B * log L / L := by linarith
    have hsinv : (4 - 8 * log q / L - 8 * B * log L / L)⁻¹ ≤
        (1 + δ) * (4 - 8 * log q / L)⁻¹ := by
      have hlow : (4 - 8 * log q / L) / (1 + δ) ≤
          4 - 8 * log q / L - 8 * B * log L / L := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + δ)]
        nlinarith
      calc (4 - 8 * log q / L - 8 * B * log L / L)⁻¹
          ≤ ((4 - 8 * log q / L) / (1 + δ))⁻¹ :=
            (inv_le_inv₀ hpos (by positivity)).mpr hlow
        _ = (1 + δ) * (4 - 8 * log q / L)⁻¹ := by
            rw [inv_div, div_eq_mul_inv]
    have hpi' : (Nat.primeCounting N : ℝ) ≤ (1 + δ) * ((N : ℝ) / L) := by
      have h9 := hPi N hNP'
      rw [← hL, mul_div_assoc] at h9
      exact h9
    have hcoef : 2 * E * ((1 + δ) * (1 + δ)) ≤ 2 * E + η / 3 := by
      have h3 : 0 ≤ δ * E := mul_nonneg hδ0.le hEpos.le
      have h4 : (0 : ℝ) < E + 1 := by linarith
      have h9 : δ * (E + 1) ≤ η / 100 := by
        have h10 := mul_le_mul_of_nonneg_right hδη (le_of_lt h4)
        have h11 : η / (100 * (E + 1)) * (E + 1) = η / 100 := by field_simp
        rw [h11] at h10
        exact h10
      have h12 : δ * E ≤ δ * (E + 1) := by nlinarith
      have h13 : 0 ≤ δ * δ := mul_nonneg hδ0.le hδ0.le
      nlinarith
    have hcan : (Nat.primeCounting N : ℝ) * (2 * E * (1 + δ)) ≤
        (2 * E + η / 3) * ((N : ℝ) / L) := by
      calc (Nat.primeCounting N : ℝ) * (2 * E * (1 + δ))
          ≤ ((1 + δ) * ((N : ℝ) / L)) * (2 * E * (1 + δ)) := by
              apply mul_le_mul_of_nonneg_right hpi' (by positivity)
        _ = ((N : ℝ) / L) * (2 * E * ((1 + δ) * (1 + δ))) := by ring
        _ ≤ ((N : ℝ) / L) * (2 * E + η / 3) := by
              apply mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = (2 * E + η / 3) * ((N : ℝ) / L) := by ring
    have hstep1 : (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (2 * E / (4 - 8 * log q / L - 8 * B * log L / L))
        ≤ (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (2 * E * ((1 + δ) * (4 - 8 * log q / L)⁻¹)) := by
      have hE2 : (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V := by positivity
      refine mul_le_mul_of_nonneg_left ?_ hE2
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsinv (by positivity)
    calc (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (2 * E / (4 - 8 * log q / L - 8 * B * log L / L))
        ≤ (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (2 * E * ((1 + δ) * (4 - 8 * log q / L)⁻¹)) := hstep1
      _ = (V / ((q : ℝ) - 1) / (4 - 8 * log q / L)) *
            ((Nat.primeCounting N : ℝ) * (2 * E * (1 + δ))) := by ring
      _ ≤ (V / ((q : ℝ) - 1) / (4 - 8 * log q / L)) *
            ((2 * E + η / 3) * ((N : ℝ) / L)) := by
          apply mul_le_mul_of_nonneg_left hcan
          positivity
      _ = (2 * E + η / 3) * ((N : ℝ) / L) * V *
            (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) := by
          have hq1 : ((q : ℝ) - 1) ≠ 0 := ne_of_gt hqm1
          have hq2 : (4 - 8 * log q / L) ≠ 0 := ne_of_gt hbeta
          field_simp [hq1, hq2]
  -- per-`q` error-term comparison
  have hperE : ∀ q ∈ qSet N z Y,
      (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)))
        ≤ (η / 3) * ((N : ℝ) / L) * V *
            (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) := by
    intro q hq
    obtain ⟨hqmem, hqp, hzq, hqN⟩ := mem_filter.mp hq
    have hqy : (q : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hqmem)
    obtain ⟨hb1, hb2⟩ := hbq q hqp hzq hqy
    have hbeta : 0 < 4 - 8 * log q / L := by linarith
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    have hlogDq : L / 8 ≤ log (√(N : ℝ) / L ^ B / q) := by
      have hBL : B * log L ≤ L / 24 := hNBL N hNBL'
      have hlq : log (q : ℝ) < L / 3 := by
        have h1 : log (q : ℝ) < log Y := Real.log_lt_log hqpos hqy
        rw [hY, Real.log_rpow hN0] at h1
        linarith
      have hkey : log (√(N : ℝ) / L ^ B / q) = L / 2 - B * log L - log q := by
        rw [div_div, Real.log_div (by positivity) (by positivity),
          Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hLp B)) (ne_of_gt hqpos),
          Real.log_sqrt hN0.le, Real.log_rpow hLp B]
        ring
      rw [hkey]
      linarith
    have hDqpos : 0 < log (√(N : ℝ) / L ^ B / q) := by linarith
    have hℓ : log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)) ≤ 2 / L ^ ((1 : ℝ) / 3) := by
      have hmono : log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)) ≤
          (L / 8) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hDqpos.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ L / 8)]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (Real.rpow_le_rpow (by positivity) hlogDq (by norm_num))
      have h8 : ((8 : ℝ)) ^ ((1 : ℝ) / 3) = 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hval : (L / 8) ^ (-(1 / 3 : ℝ)) = 2 / L ^ ((1 : ℝ) / 3) := by
        have hL8 : L / 8 = L * (8 : ℝ)⁻¹ := by ring
        rw [hL8, Real.mul_rpow hLp.le (by norm_num : (0 : ℝ) ≤ (8 : ℝ)⁻¹)]
        have h8' : ((8 : ℝ)⁻¹) ^ (-(1 / 3 : ℝ)) = 2 := by
          rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 8),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), h8]
          norm_num
        rw [h8', Real.rpow_neg hLp.le]
        ring
      linarith
    have hL13 : (24 * C1 * (1 + δ) / η) ≤ L ^ ((1 : ℝ) / 3) := by
      have h2 : ((24 * C1 * (1 + δ) / η) ^ 3) ≤ L := hLC1
      calc (24 * C1 * (1 + δ) / η) = (((24 * C1 * (1 + δ) / η) ^ 3)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ L ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have hL3pos : (0 : ℝ) < L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hLp _
    have hkey : C1 * (Nat.primeCounting N : ℝ) *
          log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))
        ≤ (η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L) := by
      have hpi' : (Nat.primeCounting N : ℝ) ≤ (1 + δ) * ((N : ℝ) / L) := by
        have h9 := hPi N hNP'
        rw [← hL, mul_div_assoc] at h9
        exact h9
      have h2 : C1 * (Nat.primeCounting N : ℝ) *
            log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))
          ≤ C1 * ((1 + δ) * ((N : ℝ) / L)) * (2 / L ^ ((1 : ℝ) / 3)) := by
        calc C1 * (Nat.primeCounting N : ℝ) *
              log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))
            ≤ C1 * ((1 + δ) * ((N : ℝ) / L)) *
              log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hDqpos.le _)
              apply mul_le_mul_of_nonneg_left hpi' hC1.le
          _ ≤ C1 * ((1 + δ) * ((N : ℝ) / L)) * (2 / L ^ ((1 : ℝ) / 3)) := by
              apply mul_le_mul_of_nonneg_left hℓ (by positivity)
      have h4 : C1 * ((1 + δ) * ((N : ℝ) / L)) * (2 / L ^ ((1 : ℝ) / 3))
          ≤ (η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L) := by
        have h5 : 2 * (C1 * (1 + δ)) / L ^ ((1 : ℝ) / 3) ≤ η / 12 := by
          rw [div_le_iff₀ hL3pos]
          have h6 : (24 * C1 * (1 + δ) / η) * (η / 12) ≤
              L ^ ((1 : ℝ) / 3) * (η / 12) :=
            mul_le_mul_of_nonneg_right hL13 (by positivity)
          have h6' : (24 * C1 * (1 + δ) / η) * (η / 12) = 2 * (C1 * (1 + δ)) := by
            field_simp
            ring
          rw [h6'] at h6
          linarith
        have h7 : ((N : ℝ) / L) * (2 * (C1 * (1 + δ)) / L ^ ((1 : ℝ) / 3)) ≤
            ((N : ℝ) / L) * (η / 12) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have h8 : ((N : ℝ) / L) * (η / 12) ≤
            (η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L) := by
          rw [le_div_iff₀ hbeta]
          calc ((N : ℝ) / L) * (η / 12) * (4 - 8 * log q / L)
              ≤ ((N : ℝ) / L) * (η / 12) * 4 := by
                apply mul_le_mul_of_nonneg_left hb2
                positivity
            _ = (η / 3) * ((N : ℝ) / L) := by ring
        calc C1 * ((1 + δ) * ((N : ℝ) / L)) * (2 / L ^ ((1 : ℝ) / 3))
            = ((N : ℝ) / L) * (2 * (C1 * (1 + δ)) / L ^ ((1 : ℝ) / 3)) := by ring
          _ ≤ ((N : ℝ) / L) * (η / 12) := h7
          _ ≤ (η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L) := h8
      linarith
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    have hphiq : ((q.totient : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_le, Nat.cast_one]
    rw [hphiq]
    have hfac : (0 : ℝ) ≤ V / ((q : ℝ) - 1) := by positivity
    calc (Nat.primeCounting N : ℝ) / ((q : ℝ) - 1) * V *
          (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)))
        = (V / ((q : ℝ) - 1)) * (C1 * (Nat.primeCounting N : ℝ) *
            log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ (V / ((q : ℝ) - 1)) * ((η / 3) * ((N : ℝ) / L) / (4 - 8 * log q / L)) :=
          mul_le_mul_of_nonneg_left hkey hfac
      _ = (η / 3) * ((N : ℝ) / L) * V *
            (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) := by
          field_simp [hqm1.ne', hbeta.ne']
  -- `qSet ⊆ FY`
  have hqsub : ∀ q ∈ qSet N z Y, q ∈ FY := by
    intro q hq
    obtain ⟨hqmem, hqp, hzq, hqN⟩ := mem_filter.mp hq
    have hqy : (q : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hqmem)
    have hqN' : q < N := by
      have h1 : (q : ℝ) < Y := hqy
      have h2 : Y ≤ (N : ℝ) := by
        rw [hY]
        calc (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = N := Real.rpow_one _
      have h3 : (q : ℝ) < (N : ℝ) := lt_of_lt_of_le h1 h2
      exact_mod_cast h3
    exact mem_filter.mpr ⟨mem_range.mpr hqN', hqp, hzq, hqy⟩
  -- the summand is nonnegative on `FY`
  have hnonneg : ∀ x ∈ FY, (0 : ℝ) ≤ (2 * E + η / 3) * ((N : ℝ) / L) * V *
      (1 / (((x : ℝ) - 1) * (4 - 8 * log x / L))) := by
    intro x hx
    obtain ⟨-, hxp, hzx, hxy⟩ := mem_filter.mp hx
    have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxp.two_le
    have hl : log (x : ℝ) < L / 3 := by
      have h1 : log (x : ℝ) < log Y := Real.log_lt_log (by linarith) hxy
      rw [hY, Real.log_rpow hN0] at h1
      linarith
    have hb : 0 < 4 - 8 * log (x : ℝ) / L := by
      have hl2 : 8 * log (x : ℝ) / L < 8 / 3 := by
        rw [div_lt_iff₀ hLp]
        linarith
      linarith
    have h1 : (0 : ℝ) < (x : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 4 - 8 * log (x : ℝ) / L := hb
    positivity
  -- the three summed bounds
  have hm : (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
        Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z))
      ≤ (2 * E + η / 3) * ((N : ℝ) / L) * V * S := by
    have h1 := Finset.sum_le_sum hperF
    have h2 : (∑ q ∈ qSet N z Y, (2 * E + η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))))
        ≤ ∑ q ∈ FY, (2 * E + η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hqsub (fun x hx _ => hnonneg x hx)
    have h3 : (∑ q ∈ FY, (2 * E + η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))))
        = (2 * E + η / 3) * ((N : ℝ) / L) * V * S := by
      rw [hS, Finset.mul_sum]
    linarith
  have he : (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
        (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))))
      ≤ (η / 3) * ((N : ℝ) / L) * V * S := by
    have h1 := Finset.sum_le_sum hperE
    have h2 : (∑ q ∈ qSet N z Y, (η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))))
        ≤ ∑ q ∈ FY, (η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hqsub (fun x hx _ => by
        have := hnonneg x hx
        nlinarith [this, hη, show (0 : ℝ) < 2 * E + η / 3 by positivity])
    have h3 : (∑ q ∈ FY, (η / 3) * ((N : ℝ) / L) * V *
          (1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))))
        = (η / 3) * ((N : ℝ) / L) * V * S := by
      rw [hS, Finset.mul_sum]
    linarith
  have hr : (∑ q ∈ qSet N z Y, ∑ d ∈ Pb.divisors.filter
        (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
        |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
          - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) ≤ C2 * N / L ^ 3 := by
    have h := hrem N hNR'
    simpa [hz, hY, hPbdef, hL] using h
  have hr2 : C2 * N / L ^ 3 ≤ (η / 3) * ((N : ℝ) / L) * V * S := by
    have hkey : 24000 * C2 ≤ η * L := by
      rw [div_le_iff₀ hη] at hLC2
      linarith
    have hVS : (1 / 8000 : ℝ) / L ≤ V * S := by
      have h3 := mul_le_mul hV1 hS8 (by norm_num) hVpos.le
      calc (1 / 8000 : ℝ) / L = ((1 / 1000 : ℝ) / L) * (1 / 8) := by ring
        _ ≤ V * S := h3
    have hb1 : C2 * N / L ^ 3 ≤ η * N / (24000 * L ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_right hkey (by positivity : (0 : ℝ) ≤ (N : ℝ) * L ^ 2)
      calc C2 * N * (24000 * L ^ 2) = (24000 * C2) * (N * L ^ 2) := by ring
        _ ≤ (η * L) * (N * L ^ 2) := h
        _ = η * N * L ^ 3 := by ring
    have hb2 : η * N / (24000 * L ^ 2) ≤ (η / 3) * ((N : ℝ) / L) * V * S := by
      have h3 : (η / 3) * ((N : ℝ) / L) * ((1 / 8000 : ℝ) / L) ≤
          (η / 3) * ((N : ℝ) / L) * (V * S) :=
        mul_le_mul_of_nonneg_left hVS (by positivity)
      have h4 : (η / 3) * ((N : ℝ) / L) * ((1 / 8000 : ℝ) / L) =
          η * N / (24000 * L ^ 2) := by
        field_simp
        ring
      rw [← h4]
      simpa [mul_assoc] using h3
    linarith
  -- assemble
  have hs1 : (sumSAq N z Y : ℝ) ≤
      (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z))
        + (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))))
        + (∑ q ∈ qSet N z Y, ∑ d ∈ Pb.divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) := by
    have h1 := Finset.sum_le_sum hper
    have hsum : (sumSAq N z Y : ℝ) = ∑ q ∈ qSet N z Y, (SAq N z q : ℝ) := by
      rw [sumSAq]; push_cast; rfl
    have hid : (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z))
        + (∑ q ∈ qSet N z Y, (Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
          (C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ))))
        + (∑ q ∈ qSet N z Y, ∑ d ∈ Pb.divisors.filter
            (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
            |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
              - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|)
        = ∑ q ∈ qSet N z Y, ((Nat.primeCounting N : ℝ) / (q.totient : ℝ) * V *
            (Decomp1527a.Fsieve (log (√(N : ℝ) / L ^ B / q) / log z)
              + C1 * log (√(N : ℝ) / L ^ B / q) ^ (-(1 / 3 : ℝ)))
          + ∑ d ∈ Pb.divisors.filter
              (fun d : ℕ => (d : ℝ) < √(N : ℝ) / L ^ B / q),
              |(#((range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q * d ∣ N - p)) : ℝ)
                - (Nat.primeCounting N : ℝ) / ((q * d).totient : ℝ)|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    refine le_trans (le_of_eq hsum) (h1.trans (le_of_eq hid.symm))
  have hfin : (sumSAq N z Y : ℝ) ≤ (2 * E + η) * ((N : ℝ) / L) * V * S := by
    linarith
  simpa [hVdef, hS, hL, hEdef, hz, hY] using hfin

/-- Helper for `prime_sum_sAq_le`, BJS Theorem 50: the reciprocal prime sum over a block
`y ≤ q < x`, from the PROVED explicit Mertens second theorem `Decomp1528b.mertens2_block`,
at most `1/y + log log x - log log y + 4/log y`. -/
theorem prime_sum_block_recip {y x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) (T : Finset ℕ)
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

/-- Helper for `prime_sum_sAq_le`: one step of the lower Riemann sum for
`∫ dα/(α(4-8α)) = F(b) - F(a)`, `F(α) = (log α - log(1-2α))/4`, on `1/8 ≤ a ≤ b ≤ 1/3`. -/
theorem prime_sum_step_F {a b : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 3) :
    1 / (4 - 8 * a) * (log b - log a) ≤
      (log b - log (1 - 2 * b)) / 4 - (log a - log (1 - 2 * a)) / 4 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1a : 0 < 1 - 2 * a := by linarith
  have h1b : 0 < 1 - 2 * b := by linarith
  have hl1 : log b - log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have e : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have hl2 : 2 * (b - a) / (1 - 2 * a) ≤ log (1 - 2 * a) - log (1 - 2 * b) := by
    have := Real.log_le_sub_one_of_pos (div_pos h1b h1a)
    rw [Real.log_div h1b.ne' h1a.ne'] at this
    have e : (1 - 2 * b) / (1 - 2 * a) - 1 = - (2 * (b - a) / (1 - 2 * a)) := by
      field_simp; ring
    linarith
  have hd0 : 0 ≤ log b - log a := by
    have := Real.log_le_log ha0 hab; linarith
  -- (log b - log a) * 2a/(1-2a) ≤ 2(b-a)/(1-2a)
  have hk : (log b - log a) * (2 * a / (1 - 2 * a)) ≤ 2 * (b - a) / (1 - 2 * a) := by
    have hc : 0 ≤ 2 * a / (1 - 2 * a) := by positivity
    calc (log b - log a) * (2 * a / (1 - 2 * a)) ≤ (b - a) / a * (2 * a / (1 - 2 * a)) :=
          mul_le_mul_of_nonneg_right hl1 hc
      _ = 2 * (b - a) / (1 - 2 * a) := by field_simp
  have e : 1 / (4 - 8 * a) * (log b - log a) =
      ((log b - log a) + (log b - log a) * (2 * a / (1 - 2 * a))) / 4 := by
    have : (4 - 8 * a) = 4 * (1 - 2 * a) := by ring
    rw [this]; field_simp; ring
  rw [e]
  linarith


/-- Helper for `prime_sum_sAq_le`: the upper Riemann sum on `K` equal steps of `[1/8, 1/3]` is at
most `(log 6)/4 + (5/12)(8h)`, `h = (5/24)/K`, by telescoping `F` and `1/(4-8α)`. -/
theorem prime_sum_riemann_upper (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ range K, 1 / (4 - 8 * (1 / 8 + ((k : ℝ) + 1) * (5 / 24 / K))) *
      (log (1 / 8 + ((k : ℝ) + 1) * (5 / 24 / K)) - log (1 / 8 + (k : ℝ) * (5 / 24 / K)))
      ≤ log 6 / 4 + 5 / 12 * (8 * (5 / 24 / K)) := by
  set h : ℝ := 5 / 24 / K with hh
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hh0 : 0 < h := by positivity
  set a : ℕ → ℝ := fun k => 1 / 8 + (k : ℝ) * h with ha
  have haK : a K = 1 / 3 := by
    simp only [ha, hh]; field_simp; ring
  have ha0 : a 0 = 1 / 8 := by simp [ha]
  have hmono : ∀ k : ℕ, a k ≤ a (k + 1) := by
    intro k; simp only [ha]; push_cast; nlinarith
  have hlo : ∀ k : ℕ, 1 / 8 ≤ a k := by
    intro k; simp only [ha]; have : (0:ℝ) ≤ k := k.cast_nonneg; nlinarith
  have hhi : ∀ k ∈ range K, a (k + 1) ≤ 1 / 3 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← haK]; simp only [ha]
    have : ((k : ℝ) + 1) ≤ K := by exact_mod_cast hk
    push_cast; nlinarith
  set g : ℝ → ℝ := fun x => 1 / (4 - 8 * x) with hg
  set F : ℝ → ℝ := fun x => (log x - log (1 - 2 * x)) / 4 with hF
  have hterm : ∀ k ∈ range K, g (a (k + 1)) * (log (a (k + 1)) - log (a k)) ≤
      (F (a (k + 1)) - F (a k)) + (g (a (k + 1)) - g (a k)) * (8 * h) := by
    intro k hk
    have hb := hhi k hk
    have h1 := prime_sum_step_F (hlo k) (hmono k) hb
    have hak : 0 < a k := by linarith [hlo k]
    have hd0 : 0 ≤ log (a (k + 1)) - log (a k) := by
      have := Real.log_le_log hak (hmono k); linarith
    have hd : log (a (k + 1)) - log (a k) ≤ 8 * h := by
      have hak1 : 0 < a (k + 1) := by linarith [hlo (k+1)]
      rw [← Real.log_div hak1.ne' hak.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hak1 hak)
      have e : a (k + 1) / a k - 1 = h / a k := by
        simp only [ha]; push_cast; field_simp; ring
      have : h / a k ≤ 8 * h := by
        rw [div_le_iff₀ hak]; nlinarith [hlo k]
      linarith
    have hgm : 0 ≤ g (a (k + 1)) - g (a k) := by
      simp only [hg]
      have h4 : 0 < 4 - 8 * a (k + 1) := by linarith
      have : 4 - 8 * a (k + 1) ≤ 4 - 8 * a k := by linarith [hmono k]
      have := one_div_le_one_div_of_le h4 this
      linarith
    have e : g (a (k + 1)) * (log (a (k + 1)) - log (a k)) =
        g (a k) * (log (a (k + 1)) - log (a k)) +
          (g (a (k + 1)) - g (a k)) * (log (a (k + 1)) - log (a k)) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hd hgm
    simp only [hF, hg] at h1 ⊢
    linarith
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub (fun k => F (a k)),
    Finset.sum_range_sub (fun k => g (a k))] at hs
  have hF1 : F (a K) - F (a 0) = log 6 / 4 := by
    rw [haK, ha0]; simp only [hF]
    have e1 : (1 : ℝ) - 2 * (1 / 3) = 1 / 3 := by norm_num
    have e2 : (1 : ℝ) - 2 * (1 / 8) = 3 / 4 := by norm_num
    rw [e1, e2]
    have : log (1 / 8 : ℝ) - log (3 / 4) = - log 6 := by
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
    linarith
  have hg1 : g (a K) - g (a 0) = 5 / 12 := by
    rw [haK, ha0]; simp only [hg]; norm_num
  rw [hF1, hg1] at hs
  simpa only [ha, hg, Nat.cast_add, Nat.cast_one] using hs

set_option maxHeartbeats 1000000 in
/-- LEAF: BJS Theorem 50, evaluation of the prime sum by Mertens' second theorem and partial
summation: `Σ_{N^{1/8}≤q<N^{1/3}} 1/((q-1)(4 - 8 log q/log N)) → ∫_{1/8}^{1/3} dα/(α(4-8α))
= (log 6)/4`. Class MEDIUM. Upper half: for every `η > 0`, eventually the sum is at most
`(log 6)/4 + η`. -/
theorem prime_sum_sAq_le :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
            (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
          1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) ≤ log 6 / 4 + η := by
  intro η hη
  set e : ℝ := min η 1 with he
  have he0 : 0 < e := lt_min hη one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heη : e ≤ η := min_le_left _ _
  set K : ℕ := ⌈25 / (9 * e)⌉₊ + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKe : 5 / 12 * (8 * (5 / 24 / (K : ℝ))) ≤ e / 4 := by
    have h1 : 25 / (9 * e) ≤ (K : ℝ) := by
      have := Nat.le_ceil (25 / (9 * e))
      have : ((⌈25 / (9 * e)⌉₊ : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈25 / (9 * e)⌉₊ ≤ K)
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e2 : 5 / 12 * (8 * (5 / 24 / (K : ℝ))) = 25 / 36 / K := by field_simp; ring
    rw [e2, div_le_iff₀ (by positivity)]
    nlinarith
  set M1 : ℝ := max 2 (8 * K / e) with hM1
  have hM1_2 : 2 ≤ M1 := le_max_left _ _
  have hM1_K : 8 * K / e ≤ M1 := le_max_right _ _
  have hM1_e : 8 / e ≤ M1 := by
    refine le_trans ?_ hM1_K
    exact div_le_div_of_nonneg_right (by nlinarith) he0.le
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ max (8 * log M1) (256 * K / e) ≤ log (N : ℝ) := by
    have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
    have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (max (8 * log M1) (256 * K / e))
    exact h1.and h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN2, hL⟩ := hN₀ N hN
  set L : ℝ := log (N : ℝ) with hLdef
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hL1 : 8 * log M1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 256 * K / e ≤ L := le_trans (le_max_right _ _) hL
  set y0 : ℝ := exp (L / 8) with hy0
  have hy0M : M1 ≤ y0 := by
    rw [hy0, ← Real.exp_log (by linarith : (0:ℝ) < M1)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hy02 : 2 ≤ y0 := le_trans hM1_2 hy0M
  have hy0pos : 0 < y0 := by linarith
  set ε0 : ℝ := 2 / y0 with hε0
  have hε0e : ε0 ≤ e / 4 := by
    rw [hε0, div_le_iff₀ hy0pos]
    have : 8 / e ≤ y0 := le_trans hM1_e hy0M
    rw [div_le_iff₀ he0] at this; nlinarith
  have hε00 : 0 ≤ ε0 := by positivity
  set E : ℝ := 1 / y0 + 32 / L with hE
  have hKE : (K : ℝ) * E ≤ e / 4 := by
    have a1 : (K : ℝ) * (1 / y0) ≤ e / 8 := by
      have : 8 * K / e ≤ y0 := le_trans hM1_K hy0M
      rw [div_le_iff₀ he0] at this
      rw [mul_one_div, div_le_iff₀ hy0pos]; nlinarith
    have a2 : (K : ℝ) * (32 / L) ≤ e / 8 := by
      rw [div_le_iff₀ he0] at hL2
      rw [mul_div_assoc', div_le_iff₀ hLpos]; nlinarith
    rw [hE, mul_add]; linarith
  have hE0 : 0 ≤ E := by positivity
  set h : ℝ := 5 / 24 / K with hh
  have hh0 : 0 < h := by positivity
  set a : ℕ → ℝ := fun k => 1 / 8 + (k : ℝ) * h with ha
  set S := (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
            (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)) with hS
  have hmemS : ∀ q ∈ S, q.Prime ∧ 1 / 8 ≤ log q / L ∧ log q / L < 1 / 3 := by
    intro q hq
    rw [hS, Finset.mem_filter] at hq
    obtain ⟨_, hp, hlo, hhi⟩ := hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
    rw [Real.rpow_def_of_pos hN0] at hlo hhi
    refine ⟨hp, ?_, ?_⟩
    · rw [le_div_iff₀ hLpos]
      have := Real.log_le_log (Real.exp_pos _) hlo
      rw [Real.log_exp] at this; linarith
    · rw [div_lt_iff₀ hLpos]
      have := Real.log_lt_log hq0 hhi
      rw [Real.log_exp] at this; linarith
  set φ : ℕ → ℕ := fun q => ⌊(log q / L - 1 / 8) / h⌋₊ with hφ
  have hmaps : ∀ q ∈ S, φ q ∈ range K := by
    intro q hq
    obtain ⟨_, h1, h2⟩ := hmemS q hq
    rw [Finset.mem_range, hφ]
    apply (Nat.floor_lt (div_nonneg (by linarith) hh0.le)).mpr
    rw [div_lt_iff₀ hh0, hh]
    have : (K : ℝ) * (5 / 24 / K) = 5 / 24 := by field_simp
    rw [this]; linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- fiber bound
  have hfib : ∀ k ∈ range K, ∑ q ∈ S.filter (fun q => φ q = k),
      1 / (((q : ℝ) - 1) * (4 - 8 * log q / L)) ≤
      (1 + ε0) * (1 / (4 - 8 * a (k + 1)) * (log (a (k + 1)) - log (a k)) + E) := by
    intro k hk
    have hkK : ((k : ℝ) + 1) ≤ K := by exact_mod_cast (Finset.mem_range.mp hk)
    have hak_lo : 1 / 8 ≤ a k := by
      simp only [ha]; have : (0:ℝ) ≤ k := k.cast_nonneg; nlinarith
    have hak1_hi : a (k + 1) ≤ 1 / 3 := by
      simp only [ha, hh]; push_cast
      have : ((k : ℝ) + 1) * (5 / 24 / K) ≤ 5 / 24 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hmono : a k ≤ a (k + 1) := by simp only [ha]; push_cast; nlinarith
    have hak0 : 0 < a k := by linarith
    have hD0 : 0 < 4 - 8 * a (k + 1) := by linarith
    have hin : ∀ q ∈ S.filter (fun q => φ q = k),
        q.Prime ∧ a k * L ≤ log q ∧ log q < a (k + 1) * L := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hp, h1, h2⟩ := hmemS q hq.1
      have hφk := hq.2
      have ht0 : 0 ≤ (log q / L - 1 / 8) / h := div_nonneg (by linarith) hh0.le
      refine ⟨hp, ?_, ?_⟩
      · have := Nat.floor_le ht0
        rw [show (⌊(log q / L - 1 / 8) / h⌋₊ : ℝ) = k by rw [← hφk]] at this
        rw [le_div_iff₀ hh0] at this
        have : a k ≤ log q / L := by simp only [ha]; linarith
        rwa [le_div_iff₀ hLpos] at this
      · have := Nat.lt_floor_add_one ((log q / L - 1 / 8) / h)
        rw [show (⌊(log q / L - 1 / 8) / h⌋₊ : ℝ) = k by rw [← hφk]] at this
        rw [div_lt_iff₀ hh0] at this
        have : log q / L < a (k + 1) := by simp only [ha]; push_cast; linarith
        rwa [div_lt_iff₀ hLpos] at this
    set y : ℝ := exp (a k * L) with hy
    set x : ℝ := exp (a (k + 1) * L) with hx
    have hyy0 : y0 ≤ y := by
      have := mul_le_mul_of_nonneg_right hak_lo hLpos.le
      rw [hy, hy0]; exact Real.exp_le_exp.mpr (by linarith)
    have hy2 : 2 ≤ y := le_trans hy02 hyy0
    have hyx : y ≤ x := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmono hLpos.le)
    have hT : ∀ q ∈ S.filter (fun q => φ q = k), q.Prime ∧ y ≤ (q : ℝ) ∧ (q : ℝ) < x := by
      intro q hq
      obtain ⟨hp, h1, h2⟩ := hin q hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
      refine ⟨hp, ?_, ?_⟩
      · rw [hy, ← Real.exp_log hq0]; exact Real.exp_le_exp.mpr h1
      · rw [hx, ← Real.exp_log hq0]; exact Real.exp_lt_exp.mpr h2
    have hrec := prime_sum_block_recip hy2 hyx _ hT
    have hlogs : log (log x) - log (log y) = log (a (k + 1)) - log (a k) := by
      rw [hx, hy, Real.log_exp, Real.log_exp, Real.log_mul (by linarith : (0:ℝ) < a (k + 1)).ne' hLpos.ne',
        Real.log_mul hak0.ne' hLpos.ne']; ring
    have hly : 4 / log y ≤ 32 / L := by
      have := mul_le_mul_of_nonneg_right hak_lo hLpos.le
      rw [hy, Real.log_exp, div_le_div_iff₀ (by positivity) hLpos]; nlinarith
    have hy1 : 1 / y ≤ 1 / y0 := one_div_le_one_div_of_le hy0pos hyy0
    rw [hlogs] at hrec
    set g : ℝ := 1 / (4 - 8 * a (k + 1)) with hg
    have hg0 : 0 ≤ g := by positivity
    have hg1 : g ≤ 1 := by
      rw [hg, div_le_one hD0]; linarith
    have hpt : ∀ q ∈ S.filter (fun q => φ q = k),
        1 / (((q : ℝ) - 1) * (4 - 8 * log q / L)) ≤ (1 + ε0) * g * (1 / (q : ℝ)) := by
      intro q hq
      obtain ⟨hp, h1, h2⟩ := hin q hq
      obtain ⟨_, hyq, _⟩ := hT q hq
      have hq2 : (2 : ℝ) ≤ q := le_trans hy2 hyq
      have hq1 : 0 < (q : ℝ) - 1 := by linarith
      have hDD : 4 - 8 * a (k + 1) ≤ 4 - 8 * log q / L := by
        have : log q / L < a (k + 1) := by rw [div_lt_iff₀ hLpos]; linarith
        have e3 : 8 * log q / L = 8 * (log q / L) := by ring
        rw [e3]; linarith
      calc 1 / (((q : ℝ) - 1) * (4 - 8 * log q / L))
          ≤ 1 / (((q : ℝ) - 1) * (4 - 8 * a (k + 1))) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hDD hq1.le)
        _ = g * (1 / ((q : ℝ) - 1)) := by rw [hg]; field_simp
        _ ≤ g * ((1 + ε0) * (1 / (q : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ hg0
            have hq0 : (0:ℝ) < q := by linarith
            rw [mul_one_div, div_le_div_iff₀ hq1 hq0]
            have : 1 ≤ ε0 * ((q : ℝ) - 1) := by
              rw [hε0, div_mul_eq_mul_div, le_div_iff₀ hy0pos]; linarith
            nlinarith
        _ = (1 + ε0) * g * (1 / (q : ℝ)) := by ring
    calc _ ≤ ∑ q ∈ S.filter (fun q => φ q = k), (1 + ε0) * g * (1 / (q : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (1 + ε0) * g * ∑ q ∈ S.filter (fun q => φ q = k), (1 : ℝ) / q := by
          rw [Finset.mul_sum]
      _ ≤ (1 + ε0) * g * (1 / y + (log (a (k + 1)) - log (a k)) + 4 / log y) :=
          mul_le_mul_of_nonneg_left hrec (by positivity)
      _ ≤ (1 + ε0) * (g * (log (a (k + 1)) - log (a k)) + E) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hE' : 1 / y + 4 / log y ≤ E := by rw [hE]; linarith
          have : g * (1 / y + 4 / log y) ≤ E := by
            have hnn : 0 ≤ 1 / y + 4 / log y := by
              have : 0 < log y := by rw [hy, Real.log_exp]; positivity
              positivity
            nlinarith
          nlinarith
  calc _ ≤ ∑ k ∈ range K,
        (1 + ε0) * (1 / (4 - 8 * a (k + 1)) * (log (a (k + 1)) - log (a k)) + E) :=
        Finset.sum_le_sum hfib
    _ = (1 + ε0) * (∑ k ∈ range K, 1 / (4 - 8 * a (k + 1)) * (log (a (k + 1)) - log (a k))
          + K * E) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ (1 + ε0) * (log 6 / 4 + e / 4 + e / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hR := prime_sum_riemann_upper K hK1
        simp only [ha, hh, Nat.cast_add, Nat.cast_one] at hR ⊢
        linarith
    _ ≤ log 6 / 4 + η := by
        have hl6 : log 6 < 2 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have := Real.exp_one_gt_d9
          have h2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
          rw [h2]; nlinarith
        have hl60 : 0 < log 6 := Real.log_pos (by norm_num)
        nlinarith



/-- The number of distinct prime divisors of `0 < n` is at most `2 log n`. -/
private lemma card_primeFactors_le_two_log (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ 2 * log (n : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, (2 : ℕ) ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  have h2 : 2 ^ n.primeFactors.card ≤ n := by
    rw [Finset.prod_const] at hprod
    exact hprod.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have hlog2 : (0.6 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : ((n.primeFactors.card : ℕ) : ℝ) * log 2 ≤ log (n : ℝ) := by
    have h4 : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast h2
    have h5 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card) h4
    rwa [Real.log_pow] at h5
  have h6 : (0 : ℝ) ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  nlinarith [h3, hlog2, h6]

/-- A set of primes dividing `0 < n` has at most `2 log n` elements. -/
private lemma card_primes_dvd_le_two_log (n : ℕ) (hn : 0 < n) (t : Finset ℕ)
    (ht : ∀ p ∈ t, p.Prime ∧ p ∣ n) : (t.card : ℝ) ≤ 2 * log (n : ℝ) := by
  have hsub : t ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(ht p hp).1, (ht p hp).2, hn.ne'⟩
  calc (t.card : ℝ) ≤ (n.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ 2 * log (n : ℝ) := card_primeFactors_le_two_log n hn

private lemma log_two_le_one : log 2 ≤ 1 := by
  rw [show (1 : ℝ) = log (exp 1) from (Real.log_exp 1).symm]
  exact Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])

/-- Arithmetic core of the narrow prime window count. -/
private lemma window_arith_narrow {a ℓ : ℝ} (ha : 20 ≤ a) (h : 10000 ≤ ℓ) :
    (1 / 4 : ℝ) * a / ℓ ≤ (2 * a - 1) / (ℓ + 5) - a / (ℓ - 1) - 2 * a / (ℓ - 1) ^ 2 := by
  have h1 : 0 < ℓ - 1 := by linarith
  have h2 : 0 < ℓ + 5 := by linarith
  have h3 : 0 < ℓ := by linarith
  have hLHS : (2 * a - 1) / (ℓ + 5) - a / (ℓ - 1) =
      a * (ℓ - 7) / ((ℓ + 5) * (ℓ - 1)) - 1 / (ℓ + 5) := by
    field_simp
    ring
  have hA1 : (3 / 5 : ℝ) * a / ℓ ≤ a * (ℓ - 7) / ((ℓ + 5) * (ℓ - 1)) := by
    rw [div_le_div_iff₀ h3 (by positivity)]
    have hpoly : (0 : ℝ) ≤ 0.4 * ℓ ^ 2 - 9.4 * ℓ + 3 := by nlinarith [h]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a) hpoly, ha, h]
  have hA2 : 1 / (ℓ + 5) ≤ (1 / 10 : ℝ) * a / ℓ := by
    rw [div_le_div_iff₀ h2 h3]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a) h3.le, h]
  have hB : 2 * a / (ℓ - 1) ^ 2 ≤ (1 / 4 : ℝ) * a / ℓ := by
    rw [div_le_div_iff₀ (by positivity) h3]
    have hkey : 8 * ℓ ≤ (ℓ - 1) ^ 2 := by nlinarith [h]
    have h8 := mul_le_mul_of_nonneg_left hkey (by linarith : (0:ℝ) ≤ a)
    nlinarith [h8]
  rw [hLHS]
  have hcomb : (3 / 5 : ℝ) * a / ℓ - (1 / 10) * a / ℓ - (1 / 4) * a / ℓ = (1 / 4 : ℝ) * a / ℓ := by
    ring
  linarith [hA1, hA2, hB, hcomb]

/-- The number of primes in `(a, b]` is at least `a / (2000 log b)` when `2a ≤ b ≤ 100 a`. -/
private lemma prime_window_narrow {a b : ℝ} (ha : 20 ≤ a) (hab : 2 * a ≤ b) (_hba : b ≤ 100 * a)
    (hla : 10000 ≤ log a) (hlab : log b ≤ log a + 5)
    (hpl : ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) ≤ (Nat.primeCounting ⌊b⌋₊ : ℝ))
    (hpu : (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤
      ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) +
        2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2)) :
    a / (2000 * log b) ≤ ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hset : Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hlt : ⌊a⌋₊ < p := by
        by_contra hc
        exact h3 (And.intro (by omega) h2)
      exact And.intro (And.intro hlt h1) h2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact And.intro (And.intro h2 h3) (by rintro ⟨h4, -⟩; omega)
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hcast : (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊b⌋₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ) := by
    rw [← hset]
    have hcc : (((Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊).card : ℕ) : ℝ) +
        ((Nat.primesLE ⌊a⌋₊).card : ℝ) = ((Nat.primesLE ⌊b⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcc
    linarith
  rw [hcast]
  have hc1a : ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := Nat.floor_le ha0.le
  have hc1lo : a - 1 ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one a; linarith
  have hc2lo : b - 1 ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one b; linarith
  have hc2hi : ((⌊b⌋₊ : ℕ) : ℝ) ≤ b := Nat.floor_le hb0.le
  have hfa : 1 ≤ ⌊a⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfb : 1 ≤ ⌊b⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hc1pos : (0 : ℝ) < ((⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast (show 0 < ⌊a⌋₊ by omega)
  have hc2pos : (0 : ℝ) < ((⌊b⌋₊ : ℕ) : ℝ) := by exact_mod_cast (show 0 < ⌊b⌋₊ by omega)
  have hlogc1pos : 0 < log ((⌊a⌋₊ : ℕ) : ℝ) := by
    apply log_pos
    have h5 : (1 : ℝ) ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfa
    linarith
  have hlogc2pos : 0 < log ((⌊b⌋₊ : ℕ) : ℝ) := by
    apply log_pos
    have h5 : (1 : ℝ) ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfb
    linarith
  have hlogc1lo : log a - 1 ≤ log ((⌊a⌋₊ : ℕ) : ℝ) := by
    have h1 : 0 < a / 2 := by linarith
    have h2 : a / 2 ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by linarith
    have h3 := Real.log_le_log h1 h2
    rw [Real.log_div (by linarith) (by norm_num)] at h3
    linarith [log_two_le_one]
  have hlogc1hi : log ((⌊a⌋₊ : ℕ) : ℝ) ≤ log a := Real.log_le_log hc1pos hc1a
  have hlogc2hi : log ((⌊b⌋₊ : ℕ) : ℝ) ≤ log a + 5 := by
    have h4 : log ((⌊b⌋₊ : ℕ) : ℝ) ≤ log b := Real.log_le_log hc2pos hc2hi
    linarith
  have hkey : (1 / 4 : ℝ) * a / log a ≤
      ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) -
        ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) -
        2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2) := by
    have e1 : (2 * a - 1) / (log a + 5) ≤ ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) := by
      have hnum : 2 * a - 1 ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by linarith
      calc (2 * a - 1) / (log a + 5) ≤ (2 * a - 1) / log ((⌊b⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hlogc2pos hlogc2hi
        _ ≤ ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum hlogc2pos.le
    have hp : 0 < log a - 1 := by linarith
    have e2 : ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ≤ a / (log a - 1) := by
      calc ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ≤ a / log ((⌊a⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hc1a hlogc1pos.le
        _ ≤ a / (log a - 1) := div_le_div_of_nonneg_left ha0.le hp hlogc1lo
    have e3 : 2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2) ≤
        2 * a / (log a - 1) ^ 2 := by
      have hsq : (log a - 1) ^ 2 ≤ log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlogc1lo 2
      have h2 : 2 * ((⌊a⌋₊ : ℕ) : ℝ) ≤ 2 * a := by linarith
      calc 2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2)
          = 2 * ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ 2 * a / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h2 (pow_pos hlogc1pos 2).le
        _ ≤ 2 * a / (log a - 1) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos hp 2) hsq
    have harith := window_arith_narrow ha hla
    linarith
  have hlogab : log a ≤ log b := Real.log_le_log ha0 (by linarith)
  have hlogbpos : 0 < log b := lt_of_lt_of_le (by linarith) hlogab
  have htarget : a / (2000 * log b) ≤ (1 / 4 : ℝ) * a / log a := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2000 * log b) (by linarith : (0 : ℝ) < log a)]
    nlinarith [hla, hlogab, ha0.le, log_pos (by norm_num : (1:ℝ) < 2)]
  linarith

/-- Arithmetic core of the deep prime window count. -/
private lemma window_arith_deep {a b ℓa ℓb : ℝ} (ha : 20 ≤ a) (hab : 100 * a ≤ b)
    (hla : 10000 ≤ ℓa) (hlab : ℓb ≤ 2 * ℓa) (hlb : 2 ≤ ℓb) :
    (1 / 4 : ℝ) * b / ℓb ≤ (b - 1) / (ℓb + 1) - a / (ℓa - 1) - 2 * a / (ℓa - 1) ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hlb0 : 0 < ℓb := by linarith
  have hla1 : 0 < ℓa - 1 := by linarith
  have hlp : 0 < ℓb + 1 := by linarith
  have e1 : (1 / 3 : ℝ) * b / ℓb ≤ (b - 1) / (ℓb + 1) := by
    rw [div_le_div_iff₀ hlb0 hlp]
    nlinarith [hab, ha, hlb, hlab, hb0]
  have e2 : a / (ℓa - 1) ≤ (1 / 40 : ℝ) * b / ℓb := by
    rw [div_le_div_iff₀ hla1 hlb0]
    nlinarith [hab, ha, hla, hlab, hlb]
  have e3 : 2 * a / (ℓa - 1) ^ 2 ≤ (1 / 40 : ℝ) * b / ℓb := by
    have h2a : 2 * a ≤ b / 50 := by linarith
    have hsq : 4 * ℓb ≤ (ℓa - 1) ^ 2 := by nlinarith [hla, hlab]
    rw [div_le_div_iff₀ (by positivity) hlb0]
    have h3 : 2 * a * ℓb ≤ (b / 50) * ℓb := by nlinarith [h2a, hlb0]
    have h4 : (b / 50) * ℓb ≤ (1 / 40) * b * (ℓa - 1) ^ 2 := by nlinarith [hsq, hb0]
    linarith [h3, h4]
  have hdiff : (1 / 3 : ℝ) * b / ℓb - (1 / 40) * b / ℓb - (1 / 40) * b / ℓb =
      (17 / 60 : ℝ) * b / ℓb := by ring
  have hge : (1 / 4 : ℝ) * b / ℓb ≤ (17 / 60 : ℝ) * b / ℓb := by
    rw [div_le_div_iff₀ hlb0 hlb0]; nlinarith [hb0]
  linarith [e1, e2, e3, hdiff, hge]

/-- The number of primes in `(a, b]` is at least `b / (2000 log b)` when `100 a ≤ b`. -/
private lemma prime_window_deep {a b : ℝ} (ha : 20 ≤ a) (hab : 100 * a ≤ b)
    (hla : 10000 ≤ log a) (hlab : log b ≤ 2 * log a)
    (hpl : ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) ≤ (Nat.primeCounting ⌊b⌋₊ : ℝ))
    (hpu : (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤
      ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) +
        2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2)) :
    b / (2000 * log b) ≤ ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hset : Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hlt : ⌊a⌋₊ < p := by
        by_contra hc
        exact h3 (And.intro (by omega) h2)
      exact And.intro (And.intro hlt h1) h2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact And.intro (And.intro h2 h3) (by rintro ⟨h4, -⟩; omega)
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hcast : (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊b⌋₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ) := by
    rw [← hset]
    have hcc : (((Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊).card : ℕ) : ℝ) +
        ((Nat.primesLE ⌊a⌋₊).card : ℝ) = ((Nat.primesLE ⌊b⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcc
    linarith
  rw [hcast]
  have hc1a : ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := Nat.floor_le ha0.le
  have hc1lo : a - 1 ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one a; linarith
  have hc2lo : b - 1 ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one b; linarith
  have hc2hi : ((⌊b⌋₊ : ℕ) : ℝ) ≤ b := Nat.floor_le hb0.le
  have hfa : 1 ≤ ⌊a⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfb : 1 ≤ ⌊b⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hc1pos : (0 : ℝ) < ((⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast (show 0 < ⌊a⌋₊ by omega)
  have hc2pos : (0 : ℝ) < ((⌊b⌋₊ : ℕ) : ℝ) := by exact_mod_cast (show 0 < ⌊b⌋₊ by omega)
  have hlogc1pos : 0 < log ((⌊a⌋₊ : ℕ) : ℝ) := by
    apply log_pos
    have h5 : (1 : ℝ) ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfa
    linarith
  have hlogc2pos : 0 < log ((⌊b⌋₊ : ℕ) : ℝ) := by
    apply log_pos
    have h5 : (1 : ℝ) ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfb
    linarith
  have hlogc1lo : log a - 1 ≤ log ((⌊a⌋₊ : ℕ) : ℝ) := by
    have h1 : 0 < a / 2 := by linarith
    have h2 : a / 2 ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by linarith
    have h3 := Real.log_le_log h1 h2
    rw [Real.log_div (by linarith) (by norm_num)] at h3
    linarith [log_two_le_one]
  have hlogc1hi : log ((⌊a⌋₊ : ℕ) : ℝ) ≤ log a := Real.log_le_log hc1pos hc1a
  have hlogc2hi : log ((⌊b⌋₊ : ℕ) : ℝ) ≤ log b + 1 := by
    have h4 : log ((⌊b⌋₊ : ℕ) : ℝ) ≤ log b := Real.log_le_log hc2pos hc2hi
    linarith [log_two_le_one]
  have hlogb2 : 2 ≤ log b := by
    have hb2000 : (2000 : ℝ) ≤ b := by linarith
    have hexp : exp 2 < b := by
      have h1 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h1]; nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9, hb2000]
    have h2 := Real.log_le_log (Real.exp_pos 2) hexp.le
    rwa [Real.log_exp] at h2
  have hkey : (1 / 4 : ℝ) * b / log b ≤
      ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) -
        ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) -
        2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2) := by
    have hp : 0 < log a - 1 := by linarith
    have hlb4 : 2 ≤ log b := hlogb2
    have e1 : (b - 1) / (log b + 1) ≤ ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) := by
      have hnum : b - 1 ≤ ((⌊b⌋₊ : ℕ) : ℝ) := by linarith
      calc (b - 1) / (log b + 1) ≤ (b - 1) / log ((⌊b⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hlogc2pos hlogc2hi
        _ ≤ ((⌊b⌋₊ : ℕ) : ℝ) / log ((⌊b⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum hlogc2pos.le
    have e2 : ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ≤ a / (log a - 1) := by
      calc ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ≤ a / log ((⌊a⌋₊ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hc1a hlogc1pos.le
        _ ≤ a / (log a - 1) := div_le_div_of_nonneg_left ha0.le hp hlogc1lo
    have e3 : 2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2) ≤
        2 * a / (log a - 1) ^ 2 := by
      have hsq : (log a - 1) ^ 2 ≤ log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlogc1lo 2
      have h2 : 2 * ((⌊a⌋₊ : ℕ) : ℝ) ≤ 2 * a := by linarith
      calc 2 * (((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2)
          = 2 * ((⌊a⌋₊ : ℕ) : ℝ) / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ 2 * a / log ((⌊a⌋₊ : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h2 (pow_pos hlogc1pos 2).le
        _ ≤ 2 * a / (log a - 1) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos hp 2) hsq
    have harith := window_arith_deep ha hab hla hlab hlb4
    linarith
  have hlbpos : 0 < log b := by linarith [hlogb2]
  have hfin : b / (2000 * log b) ≤ (1 / 4 : ℝ) * b / log b := by
    rw [div_le_div_iff₀ (by positivity) hlbpos]
    nlinarith [hb0, hlbpos]
  linarith


/-- Any set of primes is cut down by at most `2 log N` when the primes dividing `N ≠ 0` are
removed. -/
private lemma card_filter_not_dvd_ge (N : ℕ) (hN : 0 < N) (w : Finset ℕ)
    (hw : ∀ p ∈ w, p.Prime) :
    (w.card : ℝ) - 2 * log (N : ℝ) ≤ ((w.filter (fun p => ¬ p ∣ N)).card : ℝ) := by
  have hset : w \ w.filter (fun p => ¬ p ∣ N) = w.filter (fun p => p ∣ N) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact And.intro h1 (by by_contra h3; exact h2 (And.intro h1 h3))
    · rintro ⟨h1, h2⟩
      exact And.intro h1 (by rintro ⟨-, h3⟩; exact h3 h2)
  have hb : (((w \ w.filter (fun p => ¬ p ∣ N)).card : ℕ) : ℝ) ≤ 2 * log (N : ℝ) := by
    rw [hset]
    exact card_primes_dvd_le_two_log N hN _ (fun p hp => ⟨hw p (mem_filter.mp hp).1,
      (mem_filter.mp hp).2⟩)
  have hcard := Finset.card_sdiff_add_card_eq_card (filter_subset (fun p => ¬ p ∣ N) w)
  have hcc : (((w \ w.filter (fun p => ¬ p ∣ N)).card : ℕ) : ℝ) +
      ((w.filter (fun p => ¬ p ∣ N)).card : ℝ) = (w.card : ℝ) := by
    exact_mod_cast hcard
  linarith

set_option maxHeartbeats 1600000

/-- Uniqueness of the triple decomposition `p₁ p₂ p₃` with `p₁ < q₂, q₃` and `p₂ < q₃`. -/
private lemma triple_cancel {p1 p2 p3 q1 q2 q3 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (h12 : p1 < q2) (h13 : p1 < q3) (h23 : p2 < q3)
    (heq : p1 * p2 * p3 = q1 * q2 * q3) : p1 = q1 ∧ p2 = q2 ∧ p3 = q3 := by
  have e1 : p1 = q1 := by
    have hdvd : p1 ∣ q1 * q2 * q3 := by
      rw [← heq]
      simpa only [mul_assoc] using dvd_mul_right p1 (p2 * p3)
    rcases hp1.dvd_mul.mp hdvd with h | h
    · rcases hp1.dvd_mul.mp h with h' | h'
      · exact (Nat.prime_dvd_prime_iff_eq hp1 hq1).mp h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp1 hq2).mp h') (by omega)
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp1 hq3).mp h) (by omega)
  have heq' : p1 * (p2 * p3) = q1 * (q2 * q3) := by
    rw [← mul_assoc, ← mul_assoc]
    exact heq
  rw [← e1] at heq'
  have hpp : p2 * p3 = q2 * q3 := Nat.mul_left_cancel hp1.pos heq'
  have e2 : p2 = q2 := by
    have hdvd : p2 ∣ q2 * q3 := by
      rw [← hpp]
      simpa only [mul_assoc] using dvd_mul_right p2 p3
    rcases hp2.dvd_mul.mp hdvd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hp2 hq2).mp h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp2 hq3).mp h) (by omega)
  rw [← e2] at hpp
  have e3 : p3 = q3 := Nat.mul_left_cancel hp2.pos hpp
  exact ⟨e1, e2, e3⟩

/-- `#(TSet N N^{1/8} N^{1/3}) ≫ N / (log N)^3`: the triples with `p₁ ∈ (N^{1/8}, 2N^{1/8}]`,
`p₂ ∈ (N^{1/3}, 2N^{1/3}]`, `p₃ ∈ (2N^{1/3}, N/(8 N^{1/8} N^{1/3})]`, all avoiding the primes of
`N`, inject into `TSet N N^{1/8} N^{1/3}`. -/
private theorem card_TSet_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) / (10 ^ 13 * log (N : ℝ) ^ 3) ≤
        (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) := by
  classical
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      (n : ℝ) / log (n : ℝ) ≤ (Nat.primeCounting n : ℝ) ∧
      (Nat.primeCounting n : ℝ) ≤ (n : ℝ) / log (n : ℝ) + 2 * (n : ℝ) / log (n : ℝ) ^ 2 := by
    obtain ⟨Nl, hl⟩ := LeanLab.AlmostPrimeSums.S146PiBounds.pi_lower_nat
    obtain ⟨Nu, hu⟩ := LeanLab.AlmostPrimeSums.S146PiBounds.pi_upper_nat
    exact ⟨max Nl Nu, fun n hn =>
      ⟨hl n (le_trans (le_max_left _ _) hn), hu n (le_trans (le_max_right _ _) hn)⟩⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (32 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)).bound one_pos)
  refine ⟨max (max (N₁ ^ 8) ⌈x0⌉₊) ⌈exp (10 ^ 6)⌉₊, fun N hN => ?_⟩
  have hNa : N₁ ^ 8 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : ⌈x0⌉₊ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : ⌈exp (10 ^ 6)⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hNbig : (exp (10 ^ 6) : ℝ) ≤ (N : ℝ) := by
    have h1 : (exp (10 ^ 6) : ℝ) ≤ (⌈exp (10 ^ 6)⌉₊ : ℝ) := Nat.le_ceil _
    exact le_trans h1 (by exact_mod_cast hNc)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNbig
  have hN1r : (1 : ℝ) ≤ N := by
    have h1 : (1 : ℕ) ≤ N := by
      have h0 : 0 < N := by exact_mod_cast hNpos
      omega
    exact_mod_cast h1
  have hNx : x0 ≤ (N : ℝ) := Nat.ceil_le.mp hNb
  set L : ℝ := log (N : ℝ) with hLdef
  have hLbig : (10 ^ 6 : ℝ) ≤ L := by
    rw [hLdef]
    calc (10 ^ 6 : ℝ) = log (exp (10 ^ 6)) := (Real.log_exp (10 ^ 6)).symm
      _ ≤ log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNbig
  have hLpos : 0 < L := by linarith
  set Z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8) with hZdef
  set Y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hYdef
  set U : ℝ := (N : ℝ) / (8 * Z * Y) with hUdef
  have hZpos : 0 < Z := Real.rpow_pos_of_pos hNpos _
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hNpos _
  have hUpos : 0 < U := by rw [hUdef]; positivity
  have hlogZ : log Z = L / 8 := by rw [hZdef, hLdef, Real.log_rpow hNpos]; ring
  have hlogY : log Y = L / 3 := by rw [hYdef, hLdef, Real.log_rpow hNpos]; ring
  have hlogNnonneg : (0 : ℝ) ≤ log (N : ℝ) := by rw [← hLdef]; exact hLpos.le
  have hZfuel : L ^ (32 : ℝ) ≤ Z := by
    have h := hx0 (N : ℝ) hNx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogNnonneg 32),
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _), one_mul, ← hLdef, ← hZdef] at h
    exact h
  have hZbig : (10 ^ 6 : ℝ) ≤ Z := by
    have h2 : ((10 ^ 6 : ℝ)) ^ (32 : ℝ) ≤ L ^ (32 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hLbig (by norm_num)
    have h3 : (10 ^ 6 : ℝ) ≤ ((10 ^ 6 : ℝ)) ^ (32 : ℝ) := by
      rw [show ((10 : ℝ)) ^ 6 = 10 ^ (6 : ℕ) by norm_num,
        ← Real.rpow_natCast (10 : ℝ) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    linarith [hZfuel, h2, h3]
  have hYZ : Y = Z ^ ((8 : ℝ) / 3) := by
    rw [hYdef, hZdef, ← Real.rpow_mul hNpos.le]; norm_num
  have h2ZYs : 2 * Z < Y := by
    rw [hYZ]
    have hsplit : Z ^ ((8 : ℝ) / 3) = Z ^ (2 : ℕ) * Z ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hZpos]; norm_num
    rw [hsplit]
    have h23 : (2 : ℝ) < Z ^ ((2 : ℝ) / 3) := by
      have h1 : ((8 : ℝ)) ^ ((2 : ℝ) / 3) ≤ Z ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have h2 : ((8 : ℝ)) ^ ((2 : ℝ) / 3) = 4 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      linarith
    have hsq : Z ≤ Z ^ (2 : ℕ) := by nlinarith [hZbig]
    have h3 : 2 * Z < Z * Z ^ ((2 : ℝ) / 3) := by
      have := mul_lt_mul_of_pos_right h23 hZpos
      linarith
    have h4 : Z * Z ^ ((2 : ℝ) / 3) ≤ Z ^ (2 : ℕ) * Z ^ ((2 : ℝ) / 3) := by
      apply mul_le_mul_of_nonneg_right hsq (by positivity)
    linarith
  have h2ZY : 2 * Z ≤ Y := le_of_lt h2ZYs
  have hN524 : 1600 ≤ (N : ℝ) ^ ((5 : ℝ) / 24) := by
    have h1 : (exp (10 ^ 6) : ℝ) ^ ((5 : ℝ) / 24) ≤ (N : ℝ) ^ ((5 : ℝ) / 24) :=
      Real.rpow_le_rpow (Real.exp_pos _).le hNbig (by norm_num)
    have h2 : (1600 : ℝ) ≤ (exp (10 ^ 6) : ℝ) ^ ((5 : ℝ) / 24) := by
      have h3 : (exp (10 ^ 6) : ℝ) ^ ((5 : ℝ) / 24) = exp (10 ^ 6 * (5 / 24)) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      rw [h3]
      have h5 : (10 : ℝ) ^ 6 * (5 / 24) + 1 ≤ exp ((10 : ℝ) ^ 6 * (5 / 24)) :=
        Real.add_one_le_exp _
      have h6 : (1600 : ℝ) ≤ (10 : ℝ) ^ 6 * (5 / 24) + 1 := by norm_num
      linarith
    linarith
  have hZY2 : Z * Y ^ 2 = (N : ℝ) ^ ((19 : ℝ) / 24) := by
    have hY2 : Y ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    rw [hZdef, hY2, ← Real.rpow_add hNpos]
    norm_num
  have h1600 : 1600 * (Z * Y ^ 2) ≤ (N : ℝ) := by
    have h1 : (N : ℝ) ^ ((19 : ℝ) / 24) * (N : ℝ) ^ ((5 : ℝ) / 24) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, show ((19:ℝ)/24 + 5/24) = 1 by norm_num, Real.rpow_one]
    have h2 : 1600 * (N : ℝ) ^ ((19 : ℝ) / 24) ≤
        (N : ℝ) ^ ((5 : ℝ) / 24) * (N : ℝ) ^ ((19 : ℝ) / 24) := by
      apply mul_le_mul_of_nonneg_right hN524 (Real.rpow_nonneg hNpos.le _)
    rw [mul_comm ((N:ℝ) ^ ((5:ℝ)/24)), h1] at h2
    rw [hZY2]
    exact h2
  have hYU : 200 * Y ≤ U := by
    rw [hUdef, le_div_iff₀ (by positivity)]
    nlinarith [h1600, hZpos, hYpos]
  -- log bounds
  have hlog2Z : log (2 * Z) = log 2 + L / 8 := by
    rw [Real.log_mul (by norm_num) hZpos.ne', hlogZ]
  have hlog2Y : log (2 * Y) = log 2 + L / 3 := by
    rw [Real.log_mul (by norm_num) hYpos.ne', hlogY]
  have hlogU : log U ≤ 2 * log (2 * Y) := by
    have h8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    have hden : log (8 * Z * Y) = log 8 + log Z + log Y := by
      rw [Real.log_mul (by positivity : (8 : ℝ) * Z ≠ 0) hYpos.ne',
        Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hZpos.ne']
    have hU' : log U = L - log 8 - L / 8 - L / 3 := by
      rw [hUdef, Real.log_div hNpos.ne' (by positivity), hden, hlogZ, hlogY, hLdef, h8]
      ring
    rw [hU', hlog2Y]
    have hlog2pos : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
    linarith
  -- the prime counting facts
  have hpi_low : ∀ m : ℕ, N₁ ≤ m → (m : ℝ) / log (m : ℝ) ≤ (Nat.primeCounting m : ℝ) :=
    fun m hm => (hN₁ m hm).1
  have hpi_up : ∀ m : ℕ, N₁ ≤ m → (Nat.primeCounting m : ℝ) ≤
      (m : ℝ) / log (m : ℝ) + 2 * (m : ℝ) / log (m : ℝ) ^ 2 := fun m hm => (hN₁ m hm).2
  have hN1Z : N₁ ≤ ⌊Z⌋₊ := by
    apply Nat.le_floor
    have h1 : ((N₁ : ℝ)) ^ 8 ≤ (N : ℝ) := by exact_mod_cast hNa
    calc (N₁ : ℝ) = ((N₁ : ℝ) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = Z := rfl
  have hN1Z2 : N₁ ≤ ⌊2 * Z⌋₊ := le_trans hN1Z (Nat.floor_mono (by linarith))
  have hN1Y : N₁ ≤ ⌊Y⌋₊ := le_trans hN1Z (Nat.floor_mono (by linarith))
  have hN1Y2 : N₁ ≤ ⌊2 * Y⌋₊ := le_trans hN1Y (Nat.floor_mono (by linarith))
  -- the three window counts
  have hW1 : Z / (2000 * log (2 * Z)) ≤ ((Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter Nat.Prime).card := by
    apply prime_window_narrow (ha := by linarith) (hab := le_rfl)
      (_hba := by linarith) (hla := by rw [hlogZ]; linarith)
      (hlab := by rw [hlog2Z]; linarith [log_two_le_one, Real.log_pos (by norm_num : (1:ℝ) < 2)])
      (hpl := hpi_low _ hN1Z2) (hpu := by have h := hpi_up _ hN1Z; convert h using 2 <;> ring)
  have hW2 : Y / (2000 * log (2 * Y)) ≤ ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).card := by
    apply prime_window_narrow (ha := by linarith) (hab := le_rfl)
      (_hba := by linarith) (hla := by rw [hlogY]; linarith)
      (hlab := by rw [hlog2Y]; linarith [log_two_le_one, Real.log_pos (by norm_num : (1:ℝ) < 2)])
      (hpl := hpi_low _ hN1Y2) (hpu := by have h := hpi_up _ hN1Y; convert h using 2 <;> ring)
  have hW3 : U / (2000 * log U) ≤ ((Ioc ⌊2 * Y⌋₊ ⌊U⌋₊).filter Nat.Prime).card := by
    apply prime_window_deep (ha := by linarith) (hab := by linarith)
      (hla := by rw [hlog2Y]; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]) (hlab := hlogU)
      (hpl := hpi_low _ (le_trans hN1Y2 (Nat.floor_mono (by linarith : 2 * Y ≤ U))))
      (hpu := by have h := hpi_up _ hN1Y2; convert h using 2 <;> ring)
  -- remove the primes dividing `N`
  set A1 : Finset ℕ := (Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N) with hA1
  set A2 : Finset ℕ := (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N) with hA2
  set A3 : Finset ℕ := (Ioc ⌊2 * Y⌋₊ ⌊U⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N) with hA3
  have hA1' : A1 = ((Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ N) := by
    rw [hA1, Finset.filter_filter]
  have hA2' : A2 = ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ N) := by
    rw [hA2, Finset.filter_filter]
  have hA3' : A3 = ((Ioc ⌊2 * Y⌋₊ ⌊U⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ N) := by
    rw [hA3, Finset.filter_filter]
  have h2L : (2 : ℝ) * log (N : ℝ) = 2 * L := by rw [hLdef]
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hstep1 : Z / (2000 * log (2 * Z)) - 2 * L ≤
      (((Ioc ⌊Z⌋₊ ⌊2 * Z⌋₊).filter Nat.Prime).card : ℝ) - 2 * log (N : ℝ) := by
    rw [h2L]; exact sub_le_sub_right hW1 _
  have hclean1 : Z / (2000 * log (2 * Z)) - 2 * L ≤ (A1.card : ℝ) := by
    rw [hA1']
    exact le_trans hstep1 (card_filter_not_dvd_ge N hN0 _ (fun p hp => (mem_filter.mp hp).2))
  have hstep2 : Y / (2000 * log (2 * Y)) - 2 * L ≤
      (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).card : ℝ) - 2 * log (N : ℝ) := by
    rw [h2L]; exact sub_le_sub_right hW2 _
  have hclean2 : Y / (2000 * log (2 * Y)) - 2 * L ≤ (A2.card : ℝ) := by
    rw [hA2']
    exact le_trans hstep2 (card_filter_not_dvd_ge N hN0 _ (fun p hp => (mem_filter.mp hp).2))
  have hstep3 : U / (2000 * log U) - 2 * L ≤
      (((Ioc ⌊2 * Y⌋₊ ⌊U⌋₊).filter Nat.Prime).card : ℝ) - 2 * log (N : ℝ) := by
    rw [h2L]; exact sub_le_sub_right hW3 _
  have hclean3 : U / (2000 * log U) - 2 * L ≤ (A3.card : ℝ) := by
    rw [hA3']
    exact le_trans hstep3 (card_filter_not_dvd_ge N hN0 _ (fun p hp => (mem_filter.mp hp).2))

  -- `T` contains the products of the three windows
  have hmem : ∀ x ∈ (A1.product A2).product A3,
      x.1.1 * x.1.2 * x.2 ∈ TSet N Z Y := by
    rintro ⟨⟨p1, p2⟩, p3⟩ hx
    change p1 * p2 * p3 ∈ TSet N Z Y
    obtain ⟨hx1, hp3⟩ := Finset.mem_product.mp hx
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hx1
    obtain ⟨hi1, hP1, hD1⟩ := mem_filter.mp hp1
    obtain ⟨hi2, hP2, hD2⟩ := mem_filter.mp hp2
    obtain ⟨hi3, hP3, hD3⟩ := mem_filter.mp hp3
    obtain ⟨hl1, hu1⟩ := mem_Ioc.mp hi1
    obtain ⟨hl2, hu2⟩ := mem_Ioc.mp hi2
    obtain ⟨hl3, hu3⟩ := mem_Ioc.mp hi3
    have f1 : Z ≤ (p1 : ℝ) := by
      have h1 : (((⌊Z⌋₊ + 1 : ℕ)) : ℝ) ≤ (p1 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hl1
      push_cast at h1
      have h2 : Z < ((⌊Z⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one Z
      linarith
    have f2 : (p1 : ℝ) < Y := by
      have h1 : (p1 : ℝ) ≤ ((⌊2 * Z⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu1
      have h2 : ((⌊2 * Z⌋₊ : ℕ) : ℝ) ≤ 2 * Z := Nat.floor_le (by positivity)
      linarith [h2ZYs]
    have f3 : Y ≤ (p2 : ℝ) := by
      have h1 : (((⌊Y⌋₊ + 1 : ℕ)) : ℝ) ≤ (p2 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hl2
      push_cast at h1
      have h2 : Y < ((⌊Y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one Y
      linarith
    have f4 : p2 ≤ p3 := le_trans hu2 (le_of_lt hl3)
    have f5 : p1 * p2 * p3 < N := by
      have g1 : (p1 : ℝ) ≤ 2 * Z := by
        have h1 : (p1 : ℝ) ≤ ((⌊2 * Z⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu1
        have h2 : ((⌊2 * Z⌋₊ : ℕ) : ℝ) ≤ 2 * Z := Nat.floor_le (by positivity)
        linarith
      have g2 : (p2 : ℝ) ≤ 2 * Y := by
        have h1 : (p2 : ℝ) ≤ ((⌊2 * Y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu2
        have h2 : ((⌊2 * Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
        linarith
      have g3 : (p3 : ℝ) ≤ U := by
        have h1 : (p3 : ℝ) ≤ ((⌊U⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu3
        have h2 : ((⌊U⌋₊ : ℕ) : ℝ) ≤ U := Nat.floor_le (by positivity)
        linarith
      have hp1nn : (0 : ℝ) ≤ (p1 : ℝ) := by positivity
      have hp2nn : (0 : ℝ) ≤ (p2 : ℝ) := by positivity
      have hp3nn : (0 : ℝ) ≤ (p3 : ℝ) := by positivity
      have hZ2Y : (0 : ℝ) ≤ 2 * Z := by linarith
      have g4 : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ≤ (2 * Z) * (2 * Y) * U := by
        apply mul_le_mul (mul_le_mul g1 g2 hp2nn hZ2Y) g3 hp3nn (by positivity)
      have g5 : (2 * Z) * (2 * Y) * U = (N : ℝ) / 2 := by
        rw [hUdef]
        field_simp
        ring
      have g6 : ((p1 * p2 * p3 : ℕ) : ℝ) = (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
        push_cast
        ring
      have g7 : ((p1 * p2 * p3 : ℕ) : ℝ) < (N : ℝ) := by
        rw [g6]
        linarith
      exact_mod_cast g7
    have f6 : Nat.Coprime (p1 * p2 * p3) N := by
      have c1 : Nat.Coprime p1 N := (Nat.Prime.coprime_iff_not_dvd hP1).mpr hD1
      have c2 : Nat.Coprime p2 N := (Nat.Prime.coprime_iff_not_dvd hP2).mpr hD2
      have c3 : Nat.Coprime p3 N := (Nat.Prime.coprime_iff_not_dvd hP3).mpr hD3
      exact (c1.mul_left c2).mul_left c3
    exact mem_filter.mpr ⟨mem_range.mpr f5, f6, p1, p2, p3, hP1, hP2, hP3, f1, f2, f3, f4, rfl⟩
  have hinj : ∀ x ∈ (A1.product A2).product A3, ∀ y ∈ (A1.product A2).product A3,
      x.1.1 * x.1.2 * x.2 = y.1.1 * y.1.2 * y.2 → x = y := by
    intro x hx y hy heq
    obtain ⟨⟨p1, p2⟩, p3⟩ := x
    obtain ⟨⟨q1, q2⟩, q3⟩ := y
    simp only at heq
    obtain ⟨hx1, hp3⟩ := Finset.mem_product.mp hx
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hx1
    obtain ⟨hy1, hq3⟩ := Finset.mem_product.mp hy
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hy1
    obtain ⟨hi1, hP1, -⟩ := mem_filter.mp hp1
    obtain ⟨hi2, hP2, -⟩ := mem_filter.mp hp2
    obtain ⟨hi3, hP3, -⟩ := mem_filter.mp hp3
    obtain ⟨-, hu1⟩ := mem_Ioc.mp hi1
    obtain ⟨-, hu2⟩ := mem_Ioc.mp hi2
    obtain ⟨hl3, -⟩ := mem_Ioc.mp hi3
    obtain ⟨hi1', hQ1, -⟩ := mem_filter.mp hq1
    obtain ⟨hi2', hQ2, -⟩ := mem_filter.mp hq2
    obtain ⟨hi3', hQ3, -⟩ := mem_filter.mp hq3
    obtain ⟨-, hu1'⟩ := mem_Ioc.mp hi1'
    have hlt12 : (p1 : ℝ) < Y := by
      have h1 : (p1 : ℝ) ≤ ((⌊2 * Z⌋₊ : ℕ) : ℝ) := by exact_mod_cast hu1
      have h2 : ((⌊2 * Z⌋₊ : ℕ) : ℝ) ≤ 2 * Z := Nat.floor_le (by positivity)
      linarith [h2ZYs]
    have hl2' : ⌊Y⌋₊ < q2 := (mem_Ioc.mp hi2').1
    have hle2 : Y ≤ (q2 : ℝ) := by
      have h1 : (((⌊Y⌋₊ + 1 : ℕ)) : ℝ) ≤ (q2 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hl2'
      push_cast at h1
      have h2 : Y < ((⌊Y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one Y
      linarith
    have hle3 : Y ≤ (q3 : ℝ) := by
      have h3 : q2 ≤ q3 := le_trans (mem_Ioc.mp hi2').2 (le_of_lt (mem_Ioc.mp hi3').1)
      have h5 : (q2 : ℝ) ≤ (q3 : ℝ) := by exact_mod_cast h3
      linarith
    have hp1q2 : p1 < q2 := by
      have h : (p1 : ℝ) < (q2 : ℝ) := lt_of_lt_of_le hlt12 hle2
      exact_mod_cast h
    have hp1q3 : p1 < q3 := by
      have h : (p1 : ℝ) < (q3 : ℝ) := lt_of_lt_of_le hlt12 hle3
      exact_mod_cast h
    have hl3' : ⌊2 * Y⌋₊ < q3 := (mem_Ioc.mp hi3').1
    have hp2q3 : p2 < q3 := lt_of_le_of_lt hu2 hl3'
    obtain ⟨e1, e2, e3⟩ := triple_cancel hP1 hP2 hQ1 hQ2 hQ3 hp1q2 hp1q3 hp2q3 heq
    subst e1
    subst e2
    subst e3
    rfl
  have hsub : (((A1.product A2).product A3).image (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2))
      ⊆ TSet N Z Y := by
    rintro m hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    exact hmem x hx
  have hcardimg : ((((A1.product A2).product A3).image
      (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2)).card : ℝ) =
      (((A1.product A2).product A3).card : ℝ) := by
    rw [card_image_of_injOn hinj]
  have hTS : (((A1.product A2).product A3).card : ℝ) ≤
      (#(TSet N Z Y) : ℝ) := by
    rw [← hcardimg]
    exact_mod_cast Finset.card_le_card hsub
  have hScard : (((A1.product A2).product A3).card : ℝ) =
      (A1.card : ℝ) * (A2.card : ℝ) * (A3.card : ℝ) := by
    have h1 : ((A1.product A2).product A3).card = (A1.product A2).card * A3.card :=
      Finset.card_product _ _
    have h2 : (A1.product A2).card = A1.card * A2.card := Finset.card_product _ _
    rw [h1, h2]
    push_cast
    ring
  -- final arithmetic
  have hZx : 8000 * L ^ 2 ≤ Z := by
    have hL2 : (8000 : ℝ) ≤ L ^ 2 := by nlinarith [hLbig]
    have h2 : (8000 : ℝ) * L ^ 2 ≤ L ^ 4 := by
      have h3 := mul_le_mul_of_nonneg_right hL2 (by positivity : (0:ℝ) ≤ L ^ 2)
      nlinarith [h3]
    have h3 : L ^ 4 ≤ L ^ (32 : ℝ) := by
      rw [← Real.rpow_natCast (L) 4]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith [h2, h3, hZfuel]
  have h2L : 2 * L ≤ Z / (4000 * L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hZx]
  have hden1 : 0 < log (2 * Z) := by
    rw [hlog2Z]; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hden2 : 0 < log (2 * Y) := by
    rw [hlog2Y]; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hY1 : (1 : ℝ) ≤ Y := by
    rw [hYZ]
    exact Real.one_le_rpow (by linarith [hZbig] : (1 : ℝ) ≤ Z) (by norm_num)
  have hden3 : 0 < log U := by
    apply log_pos
    have h1 : (200 : ℝ) * Y ≥ 200 := by nlinarith [hY1]
    linarith [hYU]
  have hle1 : log (2 * Z) ≤ L := by rw [hlog2Z]; linarith [log_two_le_one]
  have hle2 : log (2 * Y) ≤ L := by rw [hlog2Y]; linarith [log_two_le_one]
  have hle3 : log U ≤ L := by
    have h8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    have hden : log (8 * Z * Y) = log 8 + log Z + log Y := by
      rw [Real.log_mul (by positivity : (8 : ℝ) * Z ≠ 0) hYpos.ne',
        Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hZpos.ne']
    have hU' : log U = L - log 8 - L / 8 - L / 3 := by
      rw [hUdef, Real.log_div hNpos.ne' (by positivity), hden, hlogZ, hlogY, hLdef, h8]
      ring
    rw [hU']; linarith
  have hA1lo : Z / (4000 * L) ≤ (A1.card : ℝ) := by
    have ha : Z / (4000 * L) + 2 * L ≤ Z / (2000 * L) := by
      have he : Z / (2000 * L) = Z / (4000 * L) + Z / (4000 * L) := by
        field_simp
        ring
      linarith [h2L, he]
    have hb : Z / (2000 * L) ≤ Z / (2000 * log (2 * Z)) := by
      apply div_le_div_of_nonneg_left hZpos.le (by positivity)
      linarith [hle1]
    linarith [hclean1, ha, hb]
  have hA2lo : Y / (4000 * L) ≤ (A2.card : ℝ) := by
    have ha : Y / (4000 * L) + 2 * L ≤ Y / (2000 * L) := by
      have he : Y / (2000 * L) = Y / (4000 * L) + Y / (4000 * L) := by
        field_simp
        ring
      have hYx : 8000 * L ^ 2 ≤ Y := by
        have h4 : Z ≤ Y := by linarith [h2ZY]
        linarith [hZx, h4]
      have h2L' : 2 * L ≤ Y / (4000 * L) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hYx]
      linarith [h2L', he]
    have hb : Y / (2000 * L) ≤ Y / (2000 * log (2 * Y)) := by
      apply div_le_div_of_nonneg_left hYpos.le (by positivity)
      linarith [hle2]
    linarith [hclean2, ha, hb]
  have hA3lo : U / (4000 * L) ≤ (A3.card : ℝ) := by
    have ha : U / (4000 * L) + 2 * L ≤ U / (2000 * L) := by
      have he : U / (2000 * L) = U / (4000 * L) + U / (4000 * L) := by
        field_simp
        ring
      have hUbig : 8000 * L ^ 2 ≤ U := by
        have h5 : 200 * Y ≤ U := hYU
        have hYb : 8000 * L ^ 2 ≤ Y := by
          have h4 : Z ≤ Y := by linarith [h2ZY]
          linarith [hZx, h4]
        linarith
      have h2L' : 2 * L ≤ U / (4000 * L) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hUbig]
      linarith [h2L', he]
    have hb : U / (2000 * L) ≤ U / (2000 * log U) := by
      apply div_le_div_of_nonneg_left hUpos.le (by positivity)
      linarith [hle3]
    linarith [hclean3, ha, hb]
  -- combine
  have hprod : Z / (4000 * L) * (Y / (4000 * L)) * (U / (4000 * L)) ≤
      (A1.card : ℝ) * (A2.card : ℝ) * (A3.card : ℝ) := by
    have h1 : (0 : ℝ) ≤ Z / (4000 * L) := by positivity
    have h2 : (0 : ℝ) ≤ Y / (4000 * L) := by positivity
    have h3 : (0 : ℝ) ≤ (A1.card : ℝ) := by positivity
    have h4 : (0 : ℝ) ≤ (A2.card : ℝ) := by positivity
    have h5 : Z / (4000 * L) * (Y / (4000 * L)) ≤ (A1.card : ℝ) * (A2.card : ℝ) :=
      mul_le_mul hA1lo hA2lo (by positivity) h3
    exact mul_le_mul h5 hA3lo (by positivity) (by positivity)
  have hZYU : Z * Y * U = (N : ℝ) / 8 := by
    rw [hUdef]
    field_simp
    try ring
  have hfinal : (N : ℝ) / (10 ^ 13 * L ^ 3) ≤
      Z / (4000 * L) * (Y / (4000 * L)) * (U / (4000 * L)) := by
    have he : Z / (4000 * L) * (Y / (4000 * L)) * (U / (4000 * L)) =
        Z * Y * U / (64 * 10 ^ 9 * L ^ 3) := by
      field_simp
      try ring
    rw [he, hZYU]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 ^ 13 * L ^ 3)]
    have he3 : ((N : ℝ) / 8 / (64 * 10 ^ 9 * L ^ 3)) * (10 ^ 13 * L ^ 3) =
        (N : ℝ) * (10 ^ 13 / (8 * 64 * 10 ^ 9)) := by
      field_simp
      try ring
    have h4 : (1 : ℝ) ≤ 10 ^ 13 / (8 * 64 * 10 ^ 9) := by norm_num
    nlinarith [he3, h4, hNpos]
  have hTL : (N : ℝ) / (10 ^ 13 * L ^ 3) ≤ (A1.card : ℝ) * (A2.card : ℝ) * (A3.card : ℝ) :=
    le_trans hfinal hprod
  rw [hLdef] at hTL ⊢
  rw [← hScard] at hTL
  exact le_trans hTL hTS


private theorem s3_two_lt_third {N P p : ℕ}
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

private theorem s3_linearDensity_third :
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
    exact ⟨Nat.prime_of_mem_primeFactors hp1, s3_two_lt_third hP hp1, hp2, hp3⟩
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

/-- The prime factors of the switched primorial are exactly its index set. -/
private theorem sB_primeFactors (N : ℕ) (P : ℕ) (hP : P = (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)) :
    P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
  subst hP
  
  exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)

/-- On `B`, coprimality with the sifting primorial `P(y) = ∏_{2 < p < N^{1/3}, p ∤ N} p` is
exactly the sifting condition `SiftedBy N N^{1/3}`: if `r ∣ N` and `r ∣ N − m` then `r ∣ m`,
against `(m, N) = 1`, and `r = 2` is excluded because `N` is even. BJS (109). -/
private theorem sB_coprime_iff_sifted (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)) (b : ℕ) :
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
    
    have h4 := Nat.coprime_prod_left_iff.mp h3 r hrT
    exact (Nat.Prime.coprime_iff_not_dvd hr).mp h4 hrb
  · intro h3
    rw [hP]
    
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨-, hr1, -, hr3, hr4⟩ := mem_filter.mp hr
    exact (Nat.Prime.coprime_iff_not_dvd hr1).mpr (h3 r hr1 hr3 hr4)

/-- The sieve problem for `B = {N − m : m ∈ T}` with support `B`, mass `X = |T|`, density
`g(d) = 1/φ(d)` on the divisors of the switched primorial and remainders
`r_d = #B_d − |T|/φ(d)`. BJS p. 59 equations 186 to 191 at `z = N^{1/8}`, `y = N^{1/3}`. -/
private theorem sB_instance (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)) :
    ∃ s : BoundingSieve, s.prodPrimes = P ∧
      s.totalMass = (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      s.siftedSum = (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ∧
      ∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
          - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) / (d.totient : ℝ) := by
  classical
  have hpf := sB_primeFactors N P hP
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
      exact sB_coprime_iff_sifted N hN hN1 P hP b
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
private lemma sB_error_factor {a b : ℝ} (hb : 0 < b) (ha : b / 3 ≤ a) :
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

/-- `F(s) ≤ F(3/2)(1 + η/4)` for the switched sieve parameter `s = log D / log N^{1/3}`. -/
private lemma sB_Fsieve_le (B η : ℝ) (hB : 0 < B) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (3 : ℝ) ≤ log (N : ℝ) →
      Decomp1527a.Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
        ≤ (4 * exp eulerMascheroniConstant / 3) * (1 + η / 4) := by
  set c : ℝ := η / (8 + 2 * η) with hcdef
  have hcpos : 0 < c := by rw [hcdef]; positivity
  have hlittle : (fun x : ℝ => log x) =o[atTop] (fun x : ℝ => x) := Real.isLittleO_log_id_atTop
  have hε : (0 : ℝ) < c / B := div_pos hcpos hB
  have hev : ∀ᶠ x : ℝ in atTop, |log x| ≤ (c / B) * |x| := hlittle.bound hε
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨max ⌈exp (max x0 1)⌉₊ 3, fun N hN hL3 => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    linarith
  set L : ℝ := log (N : ℝ) with hLdef
  have hLpos : 0 < L := by linarith
  have hLge : max x0 1 ≤ L := by
    rw [hLdef]
    have h1 : (exp (max x0 1) : ℝ) ≤ (⌈exp (max x0 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈exp (max x0 1)⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) hN)
    calc max x0 1 = log (exp (max x0 1)) := (Real.log_exp _).symm
      _ ≤ log (N : ℝ) := Real.log_le_log (Real.exp_pos _) (le_trans h1 h2)
  have hx0L : x0 ≤ L := le_trans (le_max_left _ _) hLge
  have hlogL : log L ≤ (c / B) * L := by
    have h := hx0 L hx0L
    have h1' : log L ≤ |log L| := le_abs_self _
    rw [abs_of_pos hLpos] at h
    linarith [h, h1']
  have hBle : B * log L ≤ c * L := by
    have h := mul_le_mul_of_nonneg_left hlogL hB.le
    have h2 : B * ((c / B) * L) = c * L := by field_simp
    linarith [h, h2]
  have hlogD : log (sieveLevel N B) = L / 2 - B * log L := by
    unfold sieveLevel
    rw [Real.log_div (Real.sqrt_pos.mpr hNpos).ne'
      (Real.rpow_pos_of_pos hLpos B).ne', Real.log_sqrt hNpos.le,
      Real.log_rpow hLpos, hLdef]
  have hlogy : log ((N : ℝ) ^ ((1 : ℝ) / 3)) = L / 3 := by
    rw [Real.log_rpow hNpos, hLdef]; ring
  have hkey : (3 : ℝ) / 2 - 3 * c = 3 / (2 + η / 2) := by
    rw [hcdef]
    field_simp
    try ring
  have hsform : log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)) =
      3 / 2 - 3 * B * log L / L := by
    rw [hlogD, hlogy]
    field_simp
    try ring
  have hs1 : 3 / (2 + η / 2) ≤
      log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [hsform, ← hkey]
    have h : 3 * B * log L / L ≤ 3 * c := by
      rw [div_le_iff₀ hLpos]
      nlinarith [hBle]
    linarith
  have hs3 : log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ 3 := by
    rw [hsform]
    have hlogLnn : 0 ≤ log L := log_nonneg (by linarith)
    have h1 : 0 ≤ 3 * B * log L / L := by positivity
    linarith
  have hspos : 0 < log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)) :=
    lt_of_lt_of_le (by positivity) hs1
  have hEpos : (0 : ℝ) < exp eulerMascheroniConstant := Real.exp_pos _
  rw [Decomp1527a.Fsieve, if_pos hs3]
  have h2 : (2 * exp eulerMascheroniConstant) /
      (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3))) ≤
      (2 * exp eulerMascheroniConstant) / (3 / (2 + η / 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hs1
  have h3 : (2 * exp eulerMascheroniConstant) / (3 / (2 + η / 2)) =
      (4 * exp eulerMascheroniConstant / 3) * (1 + η / 4) := by
    field_simp
    ring
  linarith [h2, h3]

set_option maxHeartbeats 1600000

/-- BJS p. 59 equation 191, the upper linear sieve applied to `B` at `y = N^{1/3}`,
level `D = sieveLevel N B`, mass `#T`, `g(d) = 1/φ(d)`, with a varying relative error
`O((log N)^{-1/3})`. Iwaniec 1980 Rosser sieve, or Halberstam and Richert Theorem 8.4
with an improved error; Theorem 11.1 alone has the weaker error
`(log log D)^{3/4} (log D)^{-1/4}`. Class HARD. -/
theorem sB_sieve_upper_aux (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
        ≤ (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
            sieveProduct N (1 / 3) *
            Decomp1527a.Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + C * ((#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
              sieveProduct N (1 / 3)) / log N ^ ((1 : ℝ) / 3)
          + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N B),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by
  obtain ⟨K, hK, hden⟩ := s3_linearDensity_third
  obtain ⟨C, hC, hjr⟩ := Decomp1527b.jr_upper K hK
  obtain ⟨Nlog, hlog⟩ := s7_BlogL_le B hB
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
  set P : ℕ := (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p) with hPdef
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
  obtain ⟨s, hsP, hsX, hsnu, hsS, hsrem⟩ := sB_instance N hEven (by omega : 1 ≤ N) P hPdef
  have hsp : s.prodPrimes.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
    rw [hsP]
    exact sB_primeFactors N P hPdef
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
      = ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N B),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by
    
    rw [← hDdef, hsP, ← hPdef]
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
    sB_error_factor hLpos hLd
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hV0 : 0 ≤ V := by rw [hVdef]; exact (sieveProduct_pos _ _).le
  rw [hsS, hsX, hVs, hremc] at hmain
  have hF : Decomp1527a.Fsieve (log D / log z) = Decomp1527a.Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3))) := by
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
      ≤ X * (V * (Decomp1527a.Fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N B),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| :=
        hmain
    _ = X * V * Decomp1527a.Fsieve (log D / log z) + X * V * (C * log D ^ (-(1 / 3 : ℝ)))
          + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N B),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by ring
    _ ≤ X * V * Decomp1527a.Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + 3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N B),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by
        rw [hF]
        linarith [hErr]
    _ = (X * V) * Decomp1527a.Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + 3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) + ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N B),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| := by ring
    _ = _ := by rw [hVdef, hXdef]


/-- LEAF: BJS pp. 59 to 60 remainder calculation: for some level exponent `B`, the
switched remainder is at most `C N / (log N)^5`. Follows from the proved conditional
`remainder_bset_full_mass_of_levelBVTriples` with `A = 5`, since divisors of `P(y)`
below `D` are coprime to `N` and lie in `[1, ⌊D⌋]`, together with
`N^{7/8} (1 + log D)^2 ≤ N / (log N)^5` for large `N`. Class MEDIUM. -/
theorem sB_remainder_le (h : LevelBVTriples) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N B),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| ≤ C * N / log N ^ 5 := by
  obtain ⟨K, hK, hA⟩ := remainder_bset_full_mass_of_levelBVTriples h
  obtain ⟨B0, C0, hBC⟩ := hA 5 (by norm_num)
  have hlo := (isLittleO_log_rpow_rpow_atTop (7 : ℝ)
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
  have h5 : L ^ (7 : ℕ) ≤ z := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hLpos.le _),
      abs_of_nonneg hzpos.le, one_mul] at hlo'
    have : L ^ (7 : ℝ) = L ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast L 7
    rw [← this]; exact hlo'
  have h3 : L ^ (5 : ℝ) = L ^ 5 := by exact_mod_cast Real.rpow_natCast L 5
  rw [h3] at hmain
  set D0 := ⌊√(N : ℝ) / L ^ B0⌋₊ with hD0
  have hcop : Nat.Coprime ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)) N := by

    apply Nat.Coprime.prod_left
    intro p hp
    have hp' := (mem_filter.mp hp).2
    exact (Nat.Prime.coprime_iff_not_dvd hp'.1).mpr hp'.2.2.2
  have hLB : L ^ B0 ≤ L ^ (max B0 1) := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hsub : ((∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p)).divisors.filter
      (fun d : ℕ => (d : ℝ) < sieveLevel N (max B0 1)) ⊆
      (Icc 1 D0).filter (fun d => Nat.Coprime d N) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd1, Nat.le_floor ?_⟩,
      Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1) hcop⟩
    have : sieveLevel N (max B0 1) ≤ √(N : ℝ) / L ^ B0 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (rpow_pos_of_pos hLpos _) hLB
    linarith
  have hR : ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N (max B0 1)),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| ≤
      C0 * N / L ^ 5 + K * ((N : ℝ) / z) * (1 + log (D0 : ℝ)) ^ 2 := by
    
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
  have hL3 : 0 < L ^ 5 := by positivity
  have hNz : (N : ℝ) / z * L ^ 2 ≤ N / L ^ 5 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos hL3]
    have : (N : ℝ) * L ^ 2 * L ^ 5 = N * L ^ 7 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h5 hNpos.le
  have hNz0 : 0 ≤ (N : ℝ) / z := by positivity
  have hE : K * ((N : ℝ) / z) * (1 + log (D0 : ℝ)) ^ 2 ≤ K * (1 + c1) ^ 2 * (N / L ^ 5) := by
    calc K * ((N : ℝ) / z) * (1 + log (D0 : ℝ)) ^ 2
        ≤ K * ((N : ℝ) / z) * ((1 + c1) ^ 2 * L ^ 2) := by gcongr
      _ = K * (1 + c1) ^ 2 * ((N : ℝ) / z * L ^ 2) := by ring
      _ ≤ K * (1 + c1) ^ 2 * (N / L ^ 5) := by gcongr
  have hC0 : C0 * N / L ^ 5 ≤ |C0| * N / L ^ 5 := by
    gcongr; exact le_abs_self C0
  calc ∑ d ∈ (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel N (max B0 1)),
      |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
        - (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
            (d.totient : ℝ)| ≤ |C0| * N / L ^ 5 + K * (1 + c1) ^ 2 * (N / L ^ 5) := by
        linarith
    _ = (|C0| + K * (1 + c1) ^ 2) * N / L ^ 5 := by ring

/-- `c ≤ L^{1/3}` from `c^3 ≤ L` and `0 ≤ c`. -/
private lemma sB_le_rpow_third {c L : ℝ} (hc : 0 ≤ c) (h : c ^ (3 : ℕ) ≤ L) :
    c ≤ L ^ ((1 : ℝ) / 3) := by
  calc c = (c ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc,
          show (((3 : ℕ) : ℝ) * (1 / 3)) = 1 by norm_num, Real.rpow_one]
    _ ≤ L ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- `C / L^{1/3} ≤ η/8` from `8C ≤ η L^{1/3}`. -/
private lemma sB_C_div_le {C η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (h8 : 8 * C ≤ η * L ^ ((1 : ℝ) / 3)) : C / L ^ ((1 : ℝ) / 3) ≤ η / 8 := by
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hL _)]
  linarith

/-- The real-arithmetic assembly of the switched upper sieve: from the sieve application and
the absorbed remainder, the main term at `F(3/2) + η/2`. -/
private lemma sB_arith {Y η F0 Fs X V R C₂ L : ℝ}
    (hη : 0 < η) (hX : 0 ≤ X) (hV : 0 ≤ V) (hL : 0 < L)
    (hstep : Y ≤ X * V * Fs + C₂ * (X * V) / L ^ ((1 : ℝ) / 3) + R)
    (hFs : Fs ≤ F0 + η / 8)
    (hC : C₂ / L ^ ((1 : ℝ) / 3) ≤ η / 8)
    (hR : R ≤ η / 4 * (X * V)) :
    Y ≤ (F0 + η / 2) * (X * V) := by
  have hXV : 0 ≤ X * V := mul_nonneg hX hV
  have hpos : 0 < L ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hL _
  have h1 : X * V * Fs ≤ X * V * (F0 + η / 8) := mul_le_mul_of_nonneg_left hFs hXV
  have h2 : C₂ * (X * V) / L ^ ((1 : ℝ) / 3) ≤ η / 8 * (X * V) := by
    rw [div_le_iff₀ hpos]
    have h := mul_le_mul_of_nonneg_right hC hpos.le
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h
    nlinarith [h, hXV]
  nlinarith [hstep, h1, h2, hR, hXV, hη]

/-- The remainder `C N / log^5 N` is absorbed by `η/4 · XV` given `XV ≫ N / log^4 N`. -/
private lemma sB_rem_absorb {C η N L X V c₀ : ℝ} (hη : 0 < η) (hN : 0 < N) (hL : 0 < L)
    (hc₀ : 0 < c₀) (h8 : 4 * C ≤ η * c₀ * L)
    (hXV : c₀ * (N / L ^ 4) ≤ X * V) :
    C * N / L ^ 5 ≤ η / 4 * (X * V) := by
  have hN4 : 0 < N / L ^ 4 := by positivity
  calc C * N / L ^ 5 = (C / L) * (N / L ^ 4) := by
        field_simp
    _ ≤ (η * c₀ / 4) * (N / L ^ 4) := by
        apply mul_le_mul_of_nonneg_right _ hN4.le
        rw [div_le_iff₀ hL]
        linarith
    _ = η / 4 * (c₀ * (N / L ^ 4)) := by ring
    _ ≤ η / 4 * (X * V) := mul_le_mul_of_nonneg_left hXV (by positivity)

/-- `V_{1/3}(N) ≥ 1/(1000 log N)` eventually, from the PROVED two-sided `twinV_bounds` and
`U_ge`. -/
private theorem sB_V_lower :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (1 / 1000 : ℝ) / log N ≤ sieveProduct N (1 / 3) := by
  obtain ⟨N₁, hV⟩ := twinV_bounds (1 / 3) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < log (N : ℝ) := log_pos hN1r
  have hU : (1 / 2000 : ℝ) ≤ (1 - 1 / 2) * U N := by
    have h2 : (1 / 1000 : ℝ) ≤ U N := U_ge N
    nlinarith
  have hstep : (1 / 2000 : ℝ) / ((1 / 3) * log N) ≤
      (1 - 1 / 2 : ℝ) * U N / ((1 / 3) * log N) :=
    div_le_div_of_nonneg_right hU (by positivity)
  have h1 : (1 - 1 / 2 : ℝ) * U N / ((1 / 3) * log N) ≤ sieveProduct N (1 / 3) := by
    rw [sieveProduct]
    exact (hV N hN1).1
  have heq : (1 / 1000 : ℝ) / log N ≤ (1 / 2000 : ℝ) / ((1 / 3) * log N) := by
    rw [div_le_div_iff₀ hlog (by positivity)]
    nlinarith [hlog]
  linarith [h1, hstep, heq]

/-- LEAF: BJS Theorem 51, the upper linear sieve applied to `B = {N - m : m ∈ T}`, before the
Mertens step and before `|T|` is evaluated; Chen's switching principle. Class HARD.
CONDITIONAL ON `LevelBVTriples`: for every `η > 0` and large even `N`,
`S(B, P(N^{1/3})) ≤ (F(3/2) + η) |T| V_{1/3}(N)`. Ingredients: `Decomp1527b.jr_upper` with
`X = |T|`, `g(d) = 1/φ(d)`, `D = N^{1/2}/(log N)^B`, `s = log D / log y → 3/2`, continuity of
`F`; `card_bset_dvd`, `siftedBy_iff_of_mem_bset`, `sum_TSet_coprime_loss_le`,
`remainder_bset_full_mass_of_levelBVTriples`. -/
theorem SB_sieve_upper (h : LevelBVTriples) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ (Decomp1527a.Fsieve (3 / 2) + η) *
        (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
        ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) := by
  intro η hη
  set η' : ℝ := 3 * η / (8 * exp eulerMascheroniConstant) with hη'def
  have hη'pos : 0 < η' := by rw [hη'def]; positivity
  set c₀ : ℝ := 1 / 10 ^ 16 with hc₀def
  have hc₀pos : 0 < c₀ := by rw [hc₀def]; positivity
  obtain ⟨B, C₁, hB, hC₁, N₁, hRem⟩ := sB_remainder_le h
  obtain ⟨C₂, hC₂, N₂, hAux⟩ := sB_sieve_upper_aux B hB
  obtain ⟨N₃, hFs⟩ := sB_Fsieve_le B η' hB hη'pos
  obtain ⟨N₄, hTlow⟩ := card_TSet_lower
  obtain ⟨N₅, hVlow⟩ := sB_V_lower
  set K : ℝ := max (max ((8 * C₂ / η) ^ (3 : ℕ)) ((4 * C₁) / (η * c₀))) 3 with hKdef
  refine ⟨max (max (max (max N₁ N₂) (max N₃ N₄)) N₅) ⌈exp K⌉₊, fun N hEven hN => ?_⟩
  have hNB : ⌈exp K⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hNA : max (max (max N₁ N₂) (max N₃ N₄)) N₅ ≤ N := le_trans (le_max_left _ _) hN
  have hN₅ : N₅ ≤ N := le_trans (le_max_right _ _) hNA
  have hNA' : max (max N₁ N₂) (max N₃ N₄) ≤ N := le_trans (le_max_left _ _) hNA
  have hN34 : max N₃ N₄ ≤ N := le_trans (le_max_right _ _) hNA'
  have hN₃ : N₃ ≤ N := le_trans (le_max_left _ _) hN34
  have hN₄ : N₄ ≤ N := le_trans (le_max_right _ _) hN34
  have hNab : max N₁ N₂ ≤ N := le_trans (le_max_left _ _) hNA'
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNab
  have hN₂ : N₂ ≤ N := le_trans (le_max_right _ _) hNab
  have hNKexp : exp K ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNB)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos K) hNKexp
  set L : ℝ := log (N : ℝ) with hLdef
  have hLK : K ≤ L := by
    rw [hLdef]
    exact (Real.le_log_iff_exp_le hNpos).mpr hNKexp
  have hL3 : 3 ≤ L := le_trans (le_max_right _ _) hLK
  have hLpos : 0 < L := by linarith
  have hKL : max ((8 * C₂ / η) ^ (3 : ℕ)) ((4 * C₁) / (η * c₀)) ≤ L :=
    le_trans (le_max_left _ _) hLK
  have hcube : (8 * C₂ / η) ^ (3 : ℕ) ≤ L := le_trans (le_max_left _ _) hKL
  have hlin : (4 * C₁) / (η * c₀) ≤ L := le_trans (le_max_right _ _) hKL
  have h8C₂ : 8 * C₂ ≤ η * L ^ ((1 : ℝ) / 3) := by
    have hc : (0 : ℝ) ≤ 8 * C₂ / η := by positivity
    have hstep := sB_le_rpow_third hc hcube
    have hmul := mul_le_mul_of_nonneg_left hstep hη.le
    have heq : η * (8 * C₂ / η) = 8 * C₂ := by field_simp
    rw [heq] at hmul
    exact hmul
  have h8C₁ : 4 * C₁ ≤ η * c₀ * L := by
    have hstep := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ η * c₀)
    have heq : η * c₀ * ((4 * C₁) / (η * c₀)) = 4 * C₁ := by field_simp
    rw [heq] at hstep
    exact hstep
  have hCbound : C₂ / L ^ ((1 : ℝ) / 3) ≤ η / 8 := sB_C_div_le hη hLpos h8C₂
  have hstep := hAux N hEven hN₂
  have hRemN := hRem N hN₁
  have hFsN := hFs N hN₃ (by rw [← hLdef]; exact hL3)
  set X : ℝ := (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) with hXdef
  set V : ℝ := sieveProduct N (1 / 3) with hVdef
  have hXlow : (N : ℝ) / (10 ^ 13 * log (N : ℝ) ^ 3) ≤ X := by
    rw [hXdef]; exact hTlow N hN₄
  have hVlow' : (1 / 1000 : ℝ) / log (N : ℝ) ≤ V := by
    rw [hVdef]; exact hVlow N hN₅
  have hXnn : (0 : ℝ) ≤ X := le_trans (by positivity) hXlow
  have hVnn : (0 : ℝ) ≤ V := le_trans (by positivity) hVlow'
  have hXVlow : c₀ * (N / L ^ 4) ≤ X * V := by
    have hprod : (N : ℝ) / (10 ^ 13 * log (N : ℝ) ^ 3) * ((1 / 1000 : ℝ) / log (N : ℝ)) ≤
        X * V := mul_le_mul hXlow hVlow' (by positivity) hXnn
    have heq : (N : ℝ) / (10 ^ 13 * log (N : ℝ) ^ 3) * ((1 / 1000 : ℝ) / log (N : ℝ))
        = c₀ * (N / L ^ 4) := by
      rw [hc₀def, hLdef]
      field_simp
      ring
    rw [heq] at hprod
    exact hprod
  have hRabs : C₁ * N / L ^ 5 ≤ η / 4 * (X * V) :=
    sB_rem_absorb hη hNpos hLpos hc₀pos h8C₁ hXVlow
  have hfactor : Decomp1527a.Fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
      ≤ Decomp1527a.Fsieve (3 / 2) + η / 8 := by
    have h2 : (4 * exp eulerMascheroniConstant / 3) * (1 + η' / 4)
        = 4 * exp eulerMascheroniConstant / 3 + η / 8 := by
      rw [hη'def]
      field_simp
      try ring
    have h3 : Decomp1527a.Fsieve (3 / 2) = 4 * exp eulerMascheroniConstant / 3 :=
      Fsieve_three_halves
    linarith [hFsN, h2, h3]
  have hmain : (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ (Decomp1527a.Fsieve (3 / 2) + η / 2) * (X * V) :=
    sB_arith hη hXnn hVnn hLpos hstep hfactor hCbound (le_trans hRemN hRabs)
  have hfin : (Decomp1527a.Fsieve (3 / 2) + η / 2) * (X * V)
      ≤ (Decomp1527a.Fsieve (3 / 2) + η) * (X * V) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hXnn hVnn)
    linarith
  have hgoal : (Decomp1527a.Fsieve (3 / 2) + η) * X *
      (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
          (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))
      = (Decomp1527a.Fsieve (3 / 2) + η) * (X * V) := by
    rw [hVdef, sieveProduct]
    ring
  rw [hgoal]
  exact le_trans hmain hfin

/-- LEAF: BJS Lemma 52, the size of Chen's switched sequence: `|T| ≤ (c̄ + η) N / log N`
eventually, where `c̄ = ∫_{1/8}^{1/3} log(2-3β)/(β(1-β)) dβ`, from the prime number theorem for
`π(N/(p₁p₂))` and Mertens' theorem, the inner integral being
`∫_{1/3}^{(1-α)/2} dβ/(β(1-α-β)) = log(2-3α)/(1-α)`. Class HARD. -/
theorem card_TSet_le :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
      ≤ ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + η) * (N / log N) := by
  exact Double243.triple_mass_upper

/-- Coefficient algebra for `sumSAq_upper_of_leaves`. -/
theorem coef_sumSAq {E δ L η : ℝ} (hE1 : 1 ≤ E) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 40)
    (hδη : δ ≤ η / 40) (hL0 : 0 < L) (hL1 : L ≤ 1 / 2) (hη : 0 < η) :
    8 * (2 * E + δ) * (1 + δ) * (L + δ) / 2 ≤ (4 * L + η) * (2 * E) := by
  have hA : (1 + δ) * (L + δ) ≤ L + 2 * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hL1 hδ0.le, mul_le_mul_of_nonneg_left hδ1 hδ0.le]
  have hB : (2 * E + δ) * ((1 + δ) * (L + δ)) ≤ (2 * E + δ) * (L + 2 * δ) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hC : (2 * E + δ) * (L + 2 * δ) ≤ 2 * E * L + 5 * E * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hL1 hδ0.le, mul_le_mul_of_nonneg_left hδ1 hδ0.le,
      mul_le_mul_of_nonneg_left hE1 hδ0.le]
  have hD : δ * E ≤ η / 40 * E := mul_le_mul_of_nonneg_right hδη (by linarith)
  have hEη : 0 ≤ η * E := by positivity
  have hX : 8 * (2 * E + δ) * (1 + δ) * (L + δ) / 2 = 4 * ((2 * E + δ) * ((1 + δ) * (L + δ))) := by
    ring
  rw [hX]
  nlinarith [hB, hC, hD, hEη]

/-- Coefficient algebra for `SB_upper_of_leaves`. -/
theorem coef_SB {E δ c η : ℝ} (hE1 : 1 ≤ E) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 40)
    (hδη : δ ≤ η / 40) (hcδ : 0 ≤ c + δ) (hc1 : c < 0.3631) (hη : 0 < η) :
    3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2 ≤ (c + η) * (2 * E) := by
  have hY : (4 * E / 3 + δ) * (1 + δ) ≤ 4 * E / 3 + 3 * E * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hE1 hδ0.le, mul_le_mul_of_nonneg_left hδ1 hδ0.le]
  have hZ := mul_le_mul_of_nonneg_right hY hcδ
  have hW2 : E * δ * (c + δ) ≤ E * δ * (2 / 5) :=
    mul_le_mul_of_nonneg_left (by norm_num at hc1; linarith) (by positivity)
  have hD : δ * E ≤ η / 40 * E := mul_le_mul_of_nonneg_right hδη (by linarith)
  have hEη : 0 ≤ η * E := by positivity
  have hX : 3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2 =
      3 / 2 * ((4 * E / 3 + δ) * (1 + δ) * (c + δ)) := by ring
  rw [hX]
  nlinarith [hZ, hW2, hD, hEη]

/-! ### Assemblies -/

/-- **Parent `Decomp1527c.SA_lower`, assembled from the leaf** `SA_sieve_lower` and the PROVED
`mertens_twin`, `fsieve_four`. Same statement as the parent, CONDITIONAL ON `LevelBV`. -/
theorem SA_lower_of_leaves (h : LevelBV) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (2 * log 3 - η) * Mchen N ≤ SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) := by
  intro η hη
  set δ : ℝ := min (1 / 40) (η / 40) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδη : δ ≤ η / 40 := min_le_right _ _
  obtain ⟨N₁, hS⟩ := SA_sieve_lower h δ hδ0
  obtain ⟨N₂, hV⟩ := twinV_bounds (1 / 8) (by norm_num) (by norm_num) δ hδ0
  refine ⟨max (max N₁ N₂) 2, fun N he hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < U N := lt_of_lt_of_le (by norm_num) (U_ge N)
  have hs := hS N he hN1
  have hv := (hV N hN2).1
  set V := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
  set E := exp eulerMascheroniConstant with hE
  have hE1 : 1 ≤ E := one_le_exp_gamma
  have hl3 : 1 < log (3 : ℝ) := by
    have := Real.log_two_gt_d9; have := Real.log_three_gt_d9; norm_num at *; linarith
  have hl3' : log (3 : ℝ) < 2 := by
    have := Real.log_three_lt_d9; norm_num at *; linarith
  have hf4 : Decomp1527a.fsieve 4 = E * log 3 / 2 := Decomp1527a.fsieve_four
  have hcoef : 0 ≤ (Decomp1527a.fsieve 4 - δ) * ((N : ℝ) / log N) := by
    apply mul_nonneg _ (div_nonneg hNpos.le hlog.le)
    rw [hf4]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hv hcoef
  set W : ℝ := U N * N / log N ^ 2 with hW
  have hWpos : 0 < W := by positivity
  have hrhs : (Decomp1527a.fsieve 4 - δ) * ((N : ℝ) / log N) *
      ((1 - δ) * U N / (1 / 8 * log N)) = 8 * (Decomp1527a.fsieve 4 - δ) * (1 - δ) * W := by
    rw [hW]; field_simp
  have hM : Mchen N = 2 * E * W := by
    unfold Mchen; rw [hW]; try ring
  have hc : (2 * log 3 - η) * (2 * E) ≤ 8 * (Decomp1527a.fsieve 4 - δ) * (1 - δ) := by
    rw [hf4]; nlinarith [mul_le_mul_of_nonneg_left hE1 hδ0.le, mul_le_mul_of_nonneg_left hδη (by linarith : (0:ℝ) ≤ E)]
  rw [hM]
  calc (2 * log 3 - η) * (2 * E * W) = ((2 * log 3 - η) * (2 * E)) * W := by ring
    _ ≤ (8 * (Decomp1527a.fsieve 4 - δ) * (1 - δ)) * W := mul_le_mul_of_nonneg_right hc hWpos.le
    _ = _ := hrhs.symm
    _ ≤ _ := h1
    _ ≤ _ := hs

/-- **Parent `Decomp1527c.sumSAq_upper`, assembled from the leaves** `sumSAq_sieve_upper`,
`prime_sum_sAq_le` and the PROVED `mertens_twin`. Same statement as the parent, CONDITIONAL ON
`LevelBV`. -/
theorem sumSAq_upper_of_leaves (h : LevelBV) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ (log 6 + η) * Mchen N := by
  intro η hη
  set δ : ℝ := min (1 / 40) (η / 40) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδη : δ ≤ η / 40 := min_le_right _ _
  obtain ⟨N₁, hS⟩ := sumSAq_sieve_upper h δ hδ0
  obtain ⟨N₂, hV⟩ := twinV_bounds (1 / 8) (by norm_num) (by norm_num) δ hδ0
  obtain ⟨N₃, hQ⟩ := prime_sum_sAq_le δ hδ0
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N he hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < U N := lt_of_lt_of_le (by norm_num) (U_ge N)
  have hs := hS N he hN1
  have hv := hV N hN2
  have hq := hQ N hN3
  set V := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
  set Q := ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
            (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
          1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N))
  set E := exp eulerMascheroniConstant with hE
  have hE1 : 1 ≤ E := one_le_exp_gamma
  set S := (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hVpos : 0 < V := lt_of_lt_of_le (by
    apply div_pos (mul_pos (by linarith) hu) (mul_pos (by norm_num) hlog)) hv.1
  have hcpos : 0 < (2 * E + δ) * ((N : ℝ) / log N) * V := by positivity
  have hQ0 : 0 ≤ Q := by
    by_contra hneg
    push Not at hneg
    have : (2 * E + δ) * ((N : ℝ) / log N) * V * Q < 0 := mul_neg_of_pos_of_neg hcpos hneg
    linarith
  have hl6 : log (6 : ℝ) < 2 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_two_lt_d9; have := Real.log_three_lt_d9; norm_num at *; linarith
  have hl6' : 0 < log (6 : ℝ) := log_pos (by norm_num)
  set L := log (6 : ℝ) / 4 with hL
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 / 2 := by rw [hL]; linarith
  have h1 : S ≤ (2 * E + δ) * ((N : ℝ) / log N) * V * (L + δ) :=
    hs.trans (mul_le_mul_of_nonneg_left hq hcpos.le)
  have hc2 : 0 ≤ (2 * E + δ) * ((N : ℝ) / log N) * (L + δ) := by positivity
  have h2 : (2 * E + δ) * ((N : ℝ) / log N) * V * (L + δ) ≤
      (2 * E + δ) * ((N : ℝ) / log N) * ((1 + δ) * U N / (1 / 8 * log N)) * (L + δ) := by
    have := mul_le_mul_of_nonneg_left hv.2 hc2
    nlinarith [this]
  set W : ℝ := U N * N / log N ^ 2 with hW
  have hWpos : 0 < W := by positivity
  have hrhs : (2 * E + δ) * ((N : ℝ) / log N) * ((1 + δ) * U N / (1 / 8 * log N)) * (L + δ)
      = 8 * (2 * E + δ) * (1 + δ) * (L + δ) * W := by
    rw [hW]; field_simp
  have hM : Mchen N = 2 * E * W := by
    unfold Mchen; rw [hW]; try ring
  have hc : 8 * (2 * E + δ) * (1 + δ) * (L + δ) / 2 ≤ (log 6 + η) * (2 * E) := by
    have h6 : log (6 : ℝ) = 4 * L := by rw [hL]; ring
    rw [h6]
    exact coef_sumSAq hE1 hδ0 hδ1 hδη hL0 hL1 hη
  rw [hM]
  calc S / 2 ≤ (8 * (2 * E + δ) * (1 + δ) * (L + δ) * W) / 2 := by
        rw [← hrhs]; linarith
    _ = (8 * (2 * E + δ) * (1 + δ) * (L + δ) / 2) * W := by ring
    _ ≤ ((log 6 + η) * (2 * E)) * W := mul_le_mul_of_nonneg_right hc hWpos.le
    _ = (log 6 + η) * (2 * E * W) := by ring

/-- **Parent `Decomp1527c.SB_upper`, assembled from the leaves** `SB_sieve_upper`,
`card_TSet_le` and the PROVED `mertens_twin`, `cbar_lt'`. Same statement as the parent,
CONDITIONAL ON `LevelBVTriples`. -/
theorem SB_upper_of_leaves (h : LevelBVTriples) :
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + η) * Mchen N := by
  intro η hη
  set δ : ℝ := min (1 / 40) (η / 40) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδη : δ ≤ η / 40 := min_le_right _ _
  obtain ⟨N₁, hS⟩ := SB_sieve_upper h δ hδ0
  obtain ⟨N₂, hV⟩ := twinV_bounds (1 / 3) (by norm_num) (by norm_num) δ hδ0
  obtain ⟨N₃, hT⟩ := card_TSet_le δ hδ0
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N he hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hu : 0 < U N := lt_of_lt_of_le (by norm_num) (U_ge N)
  have hs := hS N he hN1
  have hv := hV N hN2
  have ht := hT N hN3
  rw [Fsieve_three_halves] at hs
  set V := ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
            (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))
  set T := (#(TSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
  set c := ∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))
  set E := exp eulerMascheroniConstant with hE
  have hE1 : 1 ≤ E := one_le_exp_gamma
  have hc1 : c < 0.3631 := cbar_lt'
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hVpos : 0 < V := lt_of_lt_of_le (by
    apply div_pos (mul_pos (by linarith) hu) (mul_pos (by norm_num) hlog)) hv.1
  have hNl : 0 < (N : ℝ) / log N := div_pos hNpos hlog
  have hcδ : 0 ≤ c + δ := by
    by_contra hneg; push Not at hneg
    have : (c + δ) * ((N : ℝ) / log N) < 0 := mul_neg_of_neg_of_pos hneg hNl
    linarith
  have hF : 0 ≤ 4 * E / 3 + δ := by positivity
  have h1 : (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤
      (4 * E / 3 + δ) * ((c + δ) * ((N : ℝ) / log N)) * V :=
    hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hF) hVpos.le)
  have hc2 : 0 ≤ (4 * E / 3 + δ) * ((c + δ) * ((N : ℝ) / log N)) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hv.2 hc2
  set W : ℝ := U N * N / log N ^ 2 with hW
  have hWpos : 0 < W := by positivity
  have hrhs : (4 * E / 3 + δ) * ((c + δ) * ((N : ℝ) / log N)) * ((1 + δ) * U N / (1 / 3 * log N))
      = 3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) * W := by
    rw [hW]; field_simp
  have hM : Mchen N = 2 * E * W := by
    unfold Mchen; rw [hW]; try ring
  have hc : 3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2 ≤ (c + η) * (2 * E) :=
    coef_SB hE1 hδ0 hδ1 hδη hcδ hc1 hη
  rw [hM]
  calc (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
        ≤ (3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) * W) / 2 := by
        rw [← hrhs]; linarith
    _ = (3 * (4 * E / 3 + δ) * (c + δ) * (1 + δ) / 2) * W := by ring
    _ ≤ ((c + η) * (2 * E)) * W := mul_le_mul_of_nonneg_right hc hWpos.le
    _ = (c + η) * (2 * E * W) := by ring


/-- The middle prime sum converges to the scaled kernel integral.
Derived from BJS p. 54 equation 173 and the two proved Abel bounds. -/
theorem prime_sum_sAq_tendsto :
    Tendsto (fun N : ℕ =>
      ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
          (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
        1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N))) atTop (𝓝 (log 6 / 4)) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzlim : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hlow : ∀ᶠ N : ℕ in atTop,
      log 6 / 4 - 72 / log N ≤
      ∑ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧
          (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)),
        1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hzlim.eventually_ge_atTop 2] with N hN hz2
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    let z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8)
    let y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
    have hzlog : log z = log N / 8 := by dsimp [z]; rw [log_rpow hNp]; ring
    have hylog : log y = log N / 3 := by dsimp [y]; rw [log_rpow hNp]; ring
    have hzy : z ≤ y := rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
    have hset : (range N).filter (fun q : ℕ => q.Prime ∧
        (N : ℝ) ^ ((1 : ℝ) / 8) ≤ q ∧ (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3)) =
        LeanLab.ChenExplicit.D1552.primesIco z y := by
      ext q
      simp only [mem_filter, mem_range, LeanLab.ChenExplicit.D1552.primesIco, Nat.lt_ceil]
      have hyN : y ≤ (N : ℝ) := rpow_le_self_of_one_le
        (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      constructor
      · rintro ⟨hqN, hprime, hlow, hhigh⟩
        exact ⟨hhigh, hprime, hlow⟩
      · rintro ⟨hhigh, hprime, hlow⟩
        exact ⟨by exact_mod_cast hhigh.trans_le hyN, hprime, hlow, hhigh⟩
    have hk := Lower243.logarithmic_kernel_lower z y (log N / 2) hz2 hzy
      (by rw [hylog]; linarith)
    have hi : ((log (log y) - log (log N / 2 - log y)) -
        (log (log z) - log (log N / 2 - log z))) = log 6 := by
      rw [hzlog, hylog,
        show log (N : ℝ) / 2 - log N / 3 = log N / 6 by ring,
        show log (N : ℝ) / 2 - log N / 8 = (3 / 8) * log N by ring,
        log_div hl.ne' (by norm_num), log_div hl.ne' (by norm_num),
        log_div hl.ne' (by norm_num), log_mul (by norm_num : (3 / 8 : ℝ) ≠ 0) hl.ne',
        log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (8 : ℝ) ≠ 0)]
      ring
    rw [hi, hzlog, hylog] at hk
    have hpoint : (log (N : ℝ) / 8) *
        (∑ q ∈ LeanLab.ChenExplicit.D1552.primesIco z y,
          1 / ((q : ℝ) * (log N / 2 - log q))) ≤
        ∑ q ∈ LeanLab.ChenExplicit.D1552.primesIco z y,
          1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      obtain ⟨hqmem, hprime, _⟩ := mem_filter.mp hq
      have hqy : (q : ℝ) < y := Nat.lt_ceil.mp (mem_range.mp hqmem)
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hprime.pos
      have hq1 : 0 < (q : ℝ) - 1 := by
        have hh : (1 : ℝ) < q := by exact_mod_cast hprime.one_lt
        linarith
      have hden : 0 < log (N : ℝ) / 2 - log q := by
        have hh := log_lt_log hq0 hqy
        rw [hylog] at hh
        linarith
      have hscale : 4 - 8 * log q / log (N : ℝ) =
          8 / log N * (log N / 2 - log q) := by field_simp [hl.ne']; ring
      have heq : 1 / (((q : ℝ) - 1) * (4 - 8 * log q / log N)) =
          log N / 8 * (1 / (((q : ℝ) - 1) * (log N / 2 - log q))) := by
        rw [hscale]
        field_simp [hl.ne', hq1.ne', hden.ne']
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact one_div_le_one_div_of_le (mul_pos hq1 hden)
        (mul_le_mul_of_nonneg_right (by linarith : (q : ℝ) - 1 ≤ q) hden.le)
    rw [hset]
    calc
      log 6 / 4 - 72 / log (N : ℝ) = log N / 8 *
        (log 6 / (log N / 2) - 12 / (log N / 8 * (log N / 2 - log N / 3))) := by
          field_simp [hl.ne']
          <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ _ := hpoint
  have hlowlim : Tendsto (fun N : ℕ => log 6 / 4 - 72 / log N) atTop (𝓝 (log 6 / 4)) := by
    simpa using (tendsto_const_nhds.sub (hlog.const_div_atTop (72 : ℝ)))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := prime_sum_sAq_le (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hlow.and (hlowlim.eventually (lt_mem_nhds (by linarith : log (6 : ℝ) / 4 - ε < log 6 / 4))))
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have hu := hN₁ N ((le_max_left _ _).trans hN)
  obtain ⟨hlo, hclose⟩ := hN₂ N ((le_max_right _ _).trans hN)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LeanLab.AlmostPrimeSums.Decomp1527cFeed1122Sieve
