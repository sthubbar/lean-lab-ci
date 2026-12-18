/-
Fable reset burst 2026-11-29, session S17, step coremodel1129-p3.
Split of the LEAF prime_fourier_core_model1129p2 of SPLIT_unit_core_lower1129, the prime
number theorem model of the damped prime series on the core, P0093 page 160 display 5.5
and page 161 equations 6.1 to 6.3 at the unit modulus.

Audit verdict on the sign: with w = 1/N + 2 pi i z the series of primeFourier111 is the sum
over primes of exp(-p w), and the model N / log N over 1 + 2 pi i N z is 1 over w log N.
The sign of the leaf is right.

The leaf is reduced to two steps. First the summation by parts identity: the damped prime
series is 1 - r times the power series of the prime counting function at r = exp(-w).
Second the real damped prime number theorem bound: the sum of |pi(n) - n / log N| exp(-n/N)
is o of N squared over log N. The assembly prime_fourier_core_model_of_parts1129p3 is
proved here with both steps as explicit hypotheses: the arc algebra and the bounds on
1 - exp(-w) and on 1 over exp(w) - 1 minus 1 over w.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SecondMoment111
import LeanLab.LZPowersOfTwo.Burst8PNT

namespace LeanLab.Linnik1951

open Filter Topology

/-- The prime counting function is at most the identity. -/
theorem primeCounting_le_self1129p3 (n : ℕ) : Nat.primeCounting n ≤ n := by
  unfold Nat.primeCounting Nat.primeCounting'
  induction n with
  | zero => simp [Nat.count_succ, Nat.not_prime_zero]
  | succ k ih =>
    rw [Nat.count_succ]
    split_ifs <;> omega

/-- The prime counting function as a sum of indicators over the range up to n. -/
theorem primeCounting_eq_sum1129p3 (n : ℕ) :
    ((Nat.primeCounting n : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (n + 1), (if k.Prime then (1 : ℂ) else 0) := by
  rw [Finset.sum_boole]
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- LEAF: summation by parts for the damped prime series, P0093 page 160 display 5.5 read
with partial summation. With r = exp(-w), w = 1/N + 2 pi i z, the series over primes of
r to the p is 1 - r times the series over n of pi(n) r to the n. Class MEDIUM. -/
theorem prime_fourier_abel1129p3 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    primeFourier111 N z =
      (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
        ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) *
          Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨w, hw⟩ : ∃ w : ℂ,
      w = ((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hw]
  have hwre : w.re = 1 / (N : ℝ) := by rw [hw]; simp
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = Complex.exp (-w) := ⟨_, rfl⟩
  rw [← hr]
  have hrn : ‖r‖ = Real.exp (-(1 / (N : ℝ))) := by
    rw [hr, Complex.norm_exp, Complex.neg_re, hwre]
  have hr1 : ‖r‖ < 1 := by
    have : 0 < 1 / (N : ℝ) := by positivity
    rw [hrn]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
  have hr_ne : 1 - r ≠ 0 := by
    intro h
    have h1 : r = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hr1
    exact lt_irrefl _ hr1
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, a = fun n : ℕ => if n.Prime then r ^ n else 0 := ⟨_, rfl⟩
  -- the prime series as a series over all natural numbers
  have hterm : ∀ p : Nat.Primes,
      (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I) = r ^ (p : ℕ) := by
    intro p
    rw [hr, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add, hw]
    congr 1
    push_cast
    ring
  have hS : primeFourier111 N z = ∑' n : ℕ, a n := by
    unfold primeFourier111
    rw [tsum_congr hterm]
    refine (tsum_subtype {n : ℕ | n.Prime} (fun n => r ^ n)).trans (tsum_congr fun n => ?_)
    rw [ha]
    by_cases hn : n.Prime <;> simp [Set.indicator, hn]
  -- summability
  have hgn : Summable (fun n : ℕ => ‖r ^ n‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg r) hr1
  have han : Summable (fun n : ℕ => ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgn
    rw [ha]
    by_cases hn : n.Prime <;> simp [hn]
  -- the Cauchy product
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm han hgn
  have hcoef : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), a k * r ^ (n - k) =
      ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n := by
    intro n
    rw [primeCounting_eq_sum1129p3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ha]
    by_cases hp : k.Prime
    · simp only [hp, ite_true, one_mul]
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    · simp [hp]
  rw [tsum_congr hcoef, tsum_geometric_of_norm_lt_one hr1] at hprod
  rw [hS, ← hprod]
  field_simp

/-- The prime number theorem, pi(x) log x / x tends to one. From the lab theorem
theta_div_tendsto_one_p2 and Mathlib's primeCounting_sub_theta_div_log_isBigO, the argument
of primeCounting_log_div_tendsto_real in ChenDoubleSieve Feed1122_S148_PiCompare. -/
theorem primeCounting_log_div_tendsto1129p3 :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  have hO := Chebyshev.primeCounting_sub_theta_div_log_isBigO
  have h1 : (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) *
      (Real.log x / x)) =O[atTop] (fun x : ℝ => x / Real.log x ^ 2 * (Real.log x / x)) :=
    hO.mul (Asymptotics.isBigO_refl _ _)
  have h2 : (fun x : ℝ => x / Real.log x ^ 2 * (Real.log x / x)) =ᶠ[atTop]
      fun x => (Real.log x)⁻¹ := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hl := Real.log_pos hx
    have hx0 : x ≠ 0 := by positivity
    field_simp
  have h4 : Tendsto (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) -
      Chebyshev.theta x / Real.log x) * (Real.log x / x)) atTop (𝓝 0) :=
    (h1.trans_eventuallyEq h2).trans_tendsto Real.tendsto_log_atTop.inv_tendsto_atTop
  have h5 := h4.add LeanLab.LZPowersOfTwo.Burst8P2.theta_div_tendsto_one_p2
  rw [zero_add] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl := Real.log_pos hx
  have hx0 : (0 : ℝ) < x := by linarith
  field_simp
  ring

/-- Partial sums of the series of n exp(-1/M)^n are at most 4 M squared, for M at least
one. From the closed form r over (1 - r) squared and 1 - exp(-t) at least t over 2. -/
theorem damped_weight_sum_le1129p3 (M : ℝ) (hM : 1 ≤ M) (m : ℕ) :
    ∑ n ∈ Finset.range m, (n : ℝ) * Real.exp (-(1 / M)) ^ n ≤ 4 * M ^ 2 := by
  have hMpos : 0 < M := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / M := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hMpos]; exact hM
  rw [← ht]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.exp (-t) := ⟨_, rfl⟩
  rw [← hρ]
  have hρpos : 0 < ρ := by rw [hρ]; exact Real.exp_pos _
  have hmul : ρ * Real.exp t = 1 := by
    rw [hρ, ← Real.exp_add]; simp
  have hexp := Real.add_one_le_exp t
  have h1 : ρ * (1 + t) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hexp hρpos.le
    linarith
  have h2 : 1 ≤ (1 - t / 2) * (1 + t) := by nlinarith
  have hρle : ρ ≤ 1 - t / 2 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h (by linarith : (0 : ℝ) < 1 + t)
    linarith
  have hρ1 : ρ < 1 := by linarith
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρpos.le]
  have hsum := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hle := sum_le_hasSum (Finset.range m)
    (fun n _ => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hρpos.le n)) hsum
  refine hle.trans ?_
  have hM2 : 4 * M ^ 2 = 4 / t ^ 2 := by rw [ht]; field_simp
  rw [hM2, div_le_div_iff₀ (by nlinarith) (by positivity)]
  have h3 : t ^ 2 / 4 ≤ (1 - ρ) ^ 2 := by nlinarith
  have h4 : ρ * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  linarith

/-- The pointwise comparison behind the damped bound. Hypotheses: the prime number theorem
with relative error eta from X0 on, log L at most eta L, and N over L at least X0. Then for
every n the modulus of pi(n) minus n over L, with L the logarithm of N, is at most
4 eta n / L plus n squared over N L squared plus N over L on the range n at most N over L. -/
theorem damped_pointwise1129p3 (η X0 N L : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hX0 : 2 ≤ X0)
    (hpnt : ∀ x : ℝ, X0 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x - 1| < η)
    (hNpos : 0 < N) (hL : L = Real.log N) (hL1 : 1 ≤ L) (hlogL : Real.log L ≤ η * L)
    (hNL : X0 ≤ N / L) (n : ℕ) :
    |(Nat.primeCounting n : ℝ) - (n : ℝ) / L| ≤
      4 * η * ((n : ℝ) / L) + (n : ℝ) ^ 2 / (N * L ^ 2) +
        (if (n : ℝ) ≤ N / L then N / L else 0) := by
  have hLpos : 0 < L := by linarith
  have hP0 : (0 : ℝ) ≤ (Nat.primeCounting n : ℝ) := Nat.cast_nonneg _
  have hPn : (Nat.primeCounting n : ℝ) ≤ n := by
    exact_mod_cast primeCounting_le_self1129p3 n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnL0 : 0 ≤ (n : ℝ) / L := by positivity
  have hsq0 : 0 ≤ (n : ℝ) ^ 2 / (N * L ^ 2) := by positivity
  by_cases hn : (n : ℝ) ≤ N / L
  · rw [if_pos hn]
    have hnL : (n : ℝ) / L ≤ n := div_le_self hn0 hL1
    have h4 : 0 ≤ 4 * η * ((n : ℝ) / L) := by positivity
    rw [abs_le]
    constructor <;> linarith
  · rw [if_neg hn, add_zero]
    push_neg at hn
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (n : ℝ) := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Nat.primeCounting n : ℝ) := ⟨_, rfl⟩
    have hux : X0 ≤ u := by rw [hu]; linarith
    have hupos : 0 < u := by linarith
    have hp := hpnt u hux
    rw [hu, Nat.floor_natCast, ← hu, ← hP] at hp
    rw [← hu, ← hP]
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log u := ⟨_, rfl⟩
    rw [← hl] at hp
    have hlpos : 0 < l := by rw [hl]; exact Real.log_pos (by linarith)
    rw [abs_lt] at hp
    have hPu : P * l < (1 + η) * u := by
      have := hp.2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hupos] at this
      linarith
    have hPl : (1 - η) * u < P * l := by
      have := hp.1
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hupos] at this
      linarith
    -- log u is at least (1 - eta) L
    have hNLpos : 0 < N / L := by positivity
    have hl1 : L - Real.log L < l := by
      have hlt : N / L < u := by rw [hu]; exact hn
      have h1 := Real.log_lt_log hNLpos hlt
      rw [Real.log_div hNpos.ne' hLpos.ne', ← hL, ← hl] at h1
      exact h1
    have ha1 : (1 - η) * L ≤ l := by linarith
    -- log u is at most L plus u over N
    have hl2 : l ≤ L + u / N := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hupos hNpos)
      rw [Real.log_div hupos.ne' hNpos.ne', ← hL, ← hl] at h1
      linarith
    have huL0 : 0 ≤ u / L := by positivity
    have hsq0' : 0 ≤ u ^ 2 / (N * L ^ 2) := by positivity
    rw [abs_le]
    constructor
    · -- lower bound: u / L - P is small
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = L + u / N := ⟨_, rfl⟩
      have hVL : L ≤ V := by rw [hV]; have : 0 ≤ u / N := by positivity
                             linarith
      have hVpos : 0 < V := by linarith
      have hc : V - L = u / N := by rw [hV]; ring
      have hP1 : (1 - η) * u / l ≤ P := by
        rw [div_le_iff₀ hlpos]; exact hPl.le
      have hP2 : (1 - η) * u / V ≤ (1 - η) * u / l :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) hupos.le) hlpos (hl2.trans_eq hV.symm)
      have e1 : u / L - (1 - η) * u / V = u * ((V - L) + η * L) / (L * V) := by
        field_simp
        ring
      have e2 : u * ((V - L) + η * L) / (L * V) ≤ u * ((V - L) + η * L) / (L * L) := by
        refine div_le_div_of_nonneg_left ?_ (by positivity) ?_
        · have : 0 ≤ V - L := by linarith
          positivity
        · exact mul_le_mul_of_nonneg_left hVL hLpos.le
      have e3 : u * ((V - L) + η * L) / (L * L) = η * (u / L) + u ^ 2 / (N * L ^ 2) := by
        rw [hc]
        field_simp
        ring
      have h3 : 0 ≤ η * (u / L) := by positivity
      linarith
    · -- upper bound: P - u / L is small
      have hP1 : P ≤ (1 + η) * u / l := by
        rw [le_div_iff₀ hlpos]; exact hPu.le
      have a2 : (1 + 4 * η) * ((1 - η) * L) ≤ (1 + 4 * η) * l :=
        mul_le_mul_of_nonneg_left ha1 (by linarith)
      have a3 : 0 ≤ L * (η * (1 - 2 * η)) :=
        mul_nonneg hLpos.le (mul_nonneg hη.le (by linarith))
      have k1 : (1 + η) * L ≤ (1 + 4 * η) * l := by nlinarith
      have hP2 : (1 + η) * u / l ≤ (1 + 4 * η) * u / L := by
        rw [div_le_div_iff₀ hlpos hLpos]
        have := mul_le_mul_of_nonneg_left k1 hupos.le
        nlinarith
      have e4 : (1 + 4 * η) * u / L = u / L + 4 * η * (u / L) := by ring
      linarith

/-- LEAF: the damped prime number theorem bound, the real input of P0093 page 161
equations 6.1 to 6.3 on the core with the prime number theorem in place of GRH. The sum
over n of the modulus of pi(n) minus n over log N, weighted by exp of minus n over N, is
o of N squared over log N. Cited to the prime number theorem as proved in the lab,
theta_div_tendsto_one_p2 of LZPowersOfTwo Burst8PNT. Class HARD. -/
theorem damped_pnt_sum1129p3 :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∑' n : ℕ, |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log N| *
          Real.exp (-(1 / (N : ℝ))) ^ n ≤
        ε * ((N : ℝ) ^ 2 / Real.log N) := by
  intro ε hε
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (ε / 32) (1 / 2) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact lt_min (by positivity) (by norm_num)
  have hη2 : η ≤ 1 / 2 := by rw [hηdef]; exact min_le_right _ _
  have hηε : η ≤ ε / 32 := by rw [hηdef]; exact min_le_left _ _
  obtain ⟨X, hX⟩ := (Metric.tendsto_atTop.mp primeCounting_log_div_tendsto1129p3) η hη
  obtain ⟨X0, hX0def⟩ : ∃ X0 : ℝ, X0 = max X 2 := ⟨_, rfl⟩
  have hX02 : 2 ≤ X0 := by rw [hX0def]; exact le_max_right _ _
  have hX0pos : 0 < X0 := by linarith
  have hpnt : ∀ x : ℝ, X0 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x - 1| < η := by
    intro x hx
    have := hX x (le_trans (by rw [hX0def]; exact le_max_left _ _) hx)
    rwa [Real.dist_eq] at this
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound hη)
  obtain ⟨X2, hX2⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1 / X0))
  refine ⟨⌈max (max X2 3) (Real.exp (max (max X1 1) (68 / ε)))⌉₊, fun N hN => ?_⟩
  have hNbig : max (max X2 3) (Real.exp (max (max X1 1) (68 / ε))) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN.le)
  have hNX2 : X2 ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hNbig
  have hN3 : (3 : ℝ) ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNbig
  have hNexp : Real.exp (max (max X1 1) (68 / ε)) ≤ (N : ℝ) := (le_max_right _ _).trans hNbig
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log N := ⟨_, rfl⟩
  rw [← hL]
  have hLbig : max (max X1 1) (68 / ε) ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hNpos]; exact hNexp
  have hLX1 : X1 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hLbig
  have hL1 : 1 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hLbig
  have hLε : 68 / ε ≤ L := (le_max_right _ _).trans hLbig
  have hLpos : 0 < L := by linarith
  have hlogL : Real.log L ≤ η * L := by
    have h := hX1 L hLX1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hLpos] at h
    exact (le_abs_self _).trans h
  have hNL : X0 ≤ (N : ℝ) / L := by
    have h := hX2 N hNX2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hNpos, ← hL, abs_of_pos hLpos] at h
    rw [le_div_iff₀ hLpos]
    have h2 := mul_le_mul_of_nonneg_left h hX0pos.le
    have h3 : X0 * (1 / X0 * (N : ℝ)) = N := by field_simp
    linarith
  have hpt := damped_pointwise1129p3 η X0 N L hη hη2 hX02 hpnt hNpos hL hL1 hlogL hNL
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (N : ℝ) / L := ⟨_, rfl⟩
  rw [← hK] at hpt hNL
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.exp (-(1 / (N : ℝ))) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.exp (-(1 / (2 * (N : ℝ)))) := ⟨_, rfl⟩
  rw [← hρ]
  have hρpos : 0 < ρ := by rw [hρ]; exact Real.exp_pos _
  have hσpos : 0 < σ := by rw [hσ]; exact Real.exp_pos _
  have hρσ : ρ = σ * σ := by
    rw [hρ, hσ, ← Real.exp_add]; congr 1; field_simp; ring
  have hρ1 : ρ ≤ 1 := by
    have : 0 < 1 / (N : ℝ) := by positivity
    rw [hρ]
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq Real.exp_zero
  -- n sigma^n is at most 2 N
  have hσn : ∀ n : ℕ, (n : ℝ) * σ ^ n ≤ 2 * N := by
    intro n
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) / (2 * N) := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hpow : σ ^ n = Real.exp (-x) := by
      rw [hσ, ← Real.exp_nat_mul, hx]; congr 1; field_simp
    have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have hle := Real.add_one_le_exp x
    have hpos : 0 < Real.exp (-x) := Real.exp_pos _
    have h1 : x * Real.exp (-x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hle hpos.le
      nlinarith
    have hnx : (n : ℝ) = x * (2 * N) := by rw [hx]; field_simp
    rw [hpow, hnx]
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * N)
    nlinarith
  refine Real.tsum_le_of_sum_range_le
    (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hρpos.le n)) (fun m => ?_)
  obtain ⟨ind, hind⟩ : ∃ ind : ℕ → ℝ, ind = fun n : ℕ => if (n : ℝ) ≤ K then K else 0 :=
    ⟨_, rfl⟩
  have hind0 : ∀ n, 0 ≤ ind n := by
    intro n; rw [hind]; show 0 ≤ (if (n : ℝ) ≤ K then K else 0)
    split_ifs <;> linarith
  have hterm : ∀ n ∈ Finset.range m,
      |(Nat.primeCounting n : ℝ) - (n : ℝ) / L| * ρ ^ n ≤
        4 * η / L * ((n : ℝ) * ρ ^ n) + 1 / (N * L ^ 2) * (2 * N * ((n : ℝ) * σ ^ n)) +
          ind n := by
    intro n _
    have hp : |(Nat.primeCounting n : ℝ) - (n : ℝ) / L| ≤
        4 * η * ((n : ℝ) / L) + (n : ℝ) ^ 2 / (N * L ^ 2) + ind n := by
      rw [hind]; exact hpt n
    have hρn0 : 0 ≤ ρ ^ n := pow_nonneg hρpos.le n
    have hρn1 : ρ ^ n ≤ 1 := pow_le_one₀ hρpos.le hρ1
    have hσn0 : 0 ≤ σ ^ n := pow_nonneg hσpos.le n
    have hsq : (n : ℝ) ^ 2 * ρ ^ n ≤ 2 * N * ((n : ℝ) * σ ^ n) := by
      rw [hρσ, mul_pow]
      have h1 := mul_le_mul_of_nonneg_right (hσn n)
        (mul_nonneg (Nat.cast_nonneg n) hσn0 : (0 : ℝ) ≤ (n : ℝ) * σ ^ n)
      nlinarith
    have hite : ind n * ρ ^ n ≤ ind n := mul_le_of_le_one_right (hind0 n) hρn1
    have hc : (0 : ℝ) ≤ 1 / (N * L ^ 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hsq hc
    calc |(Nat.primeCounting n : ℝ) - (n : ℝ) / L| * ρ ^ n
        ≤ (4 * η * ((n : ℝ) / L) + (n : ℝ) ^ 2 / (N * L ^ 2) + ind n) * ρ ^ n :=
          mul_le_mul_of_nonneg_right hp hρn0
      _ = 4 * η / L * ((n : ℝ) * ρ ^ n) + 1 / (N * L ^ 2) * ((n : ℝ) ^ 2 * ρ ^ n) +
            ind n * ρ ^ n := by ring
      _ ≤ _ := by linarith
  have hS1 : ∑ n ∈ Finset.range m, (n : ℝ) * ρ ^ n ≤ 4 * (N : ℝ) ^ 2 := by
    rw [hρ]; exact damped_weight_sum_le1129p3 N (by linarith) m
  have hS2 : ∑ n ∈ Finset.range m, (n : ℝ) * σ ^ n ≤ 4 * (2 * (N : ℝ)) ^ 2 := by
    rw [hσ]; exact damped_weight_sum_le1129p3 (2 * N) (by linarith) m
  have hS3 : ∑ n ∈ Finset.range m, ind n ≤ 2 * K ^ 2 := by
    rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (Finset.range m).filter (fun n : ℕ => (n : ℝ) ≤ K) ⊆
        Finset.range (⌊K⌋₊ + 1) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_floor hn.2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hcard' : (((Finset.range m).filter (fun n : ℕ => (n : ℝ) ≤ K)).card : ℝ) ≤
        (⌊K⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    have hfl : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le hK0
    have h1 := mul_le_mul_of_nonneg_right (hcard'.trans (by linarith : (⌊K⌋₊ : ℝ) + 1 ≤ 2 * K)) hK0
    nlinarith
  have hc1 : 0 ≤ 4 * η / L := by positivity
  have hc2 : (0 : ℝ) ≤ 1 / (N * L ^ 2) := by positivity
  have hfin_eq : 4 * η / L * (4 * (N : ℝ) ^ 2) +
      1 / (N * L ^ 2) * (2 * N * (4 * (2 * (N : ℝ)) ^ 2)) + 2 * ((N : ℝ) / L) ^ 2 =
      (16 * η + 34 / L) * ((N : ℝ) ^ 2 / L) := by
    field_simp
    ring
  have h34 : 34 / L ≤ ε / 2 := by
    rw [div_le_iff₀ hLpos]
    rw [div_le_iff₀ hε] at hLε
    linarith
  have hA2 : 0 ≤ (N : ℝ) ^ 2 / L := by positivity
  calc ∑ n ∈ Finset.range m, |(Nat.primeCounting n : ℝ) - (n : ℝ) / L| * ρ ^ n
      ≤ ∑ n ∈ Finset.range m, (4 * η / L * ((n : ℝ) * ρ ^ n) +
          1 / (N * L ^ 2) * (2 * N * ((n : ℝ) * σ ^ n)) + ind n) := Finset.sum_le_sum hterm
    _ = 4 * η / L * (∑ n ∈ Finset.range m, (n : ℝ) * ρ ^ n) +
          1 / (N * L ^ 2) * (2 * N * ∑ n ∈ Finset.range m, (n : ℝ) * σ ^ n) +
          ∑ n ∈ Finset.range m, ind n := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ ≤ 4 * η / L * (4 * (N : ℝ) ^ 2) +
          1 / (N * L ^ 2) * (2 * N * (4 * (2 * (N : ℝ)) ^ 2)) + 2 * K ^ 2 := by
        have i1 := mul_le_mul_of_nonneg_left hS1 hc1
        have i2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ 2 * N)) hc2
        linarith
    _ = (16 * η + 34 / L) * ((N : ℝ) ^ 2 / L) := by rw [hK, hfin_eq]
    _ ≤ ε * ((N : ℝ) ^ 2 / L) := by
        refine mul_le_mul_of_nonneg_right ?_ hA2
        linarith

/-- PROVED assembly, both steps as explicit hypotheses. From the summation by parts
identity and the damped prime number theorem bound, the prime series on the core is the
model N over log N times 1 over 1 plus 2 pi i N z up to o of N over log N. -/
theorem prime_fourier_core_model_of_parts1129p3
    (hA : ∀ (N : ℕ) (_ : 1 ≤ N) (z : ℝ), primeFourier111 N z =
      (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
        ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) *
          Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∑' n : ℕ, |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log N| *
          Real.exp (-(1 / (N : ℝ))) ^ n ≤
        ε * ((N : ℝ) ^ 2 / Real.log N)) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) →
      ‖primeFourier111 N z -
          (((N : ℝ) / Real.log N : ℝ) : ℂ) /
            (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)‖ ≤
        ε * ((N : ℝ) / Real.log N) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hB (ε / 32) (by positivity)
  refine ⟨max N1 (max 16 ⌈4 / ε⌉₊), fun N hN z hz => ?_⟩
  have hNN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN16' : 16 < N :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hN16 : (16 : ℝ) < N := by exact_mod_cast hN16'
  have hNε : 4 / ε ≤ (N : ℝ) := by
    have h1 : ⌈4 / ε⌉₊ < N :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.le)
  have hNpos : (0 : ℝ) < N := by linarith
  have hNone : 1 ≤ N := by omega
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hT := hN1 N hNN1
  have hS := hA N hNone z
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log N := ⟨_, rfl⟩
  rw [← hL] at hT ⊢
  have hLpos : 0 < L := by rw [hL]; exact Real.log_pos (by linarith)
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  obtain ⟨w, hw⟩ : ∃ w : ℂ,
      w = ((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hw] at hS
  have hπ3 := Real.pi_gt_three
  have hπ315 := Real.pi_lt_d2
  have hwre : w.re = 1 / (N : ℝ) := by rw [hw]; simp
  have hNw : (N : ℂ) * w = 1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I := by
    rw [hw]; push_cast
    rw [mul_add, mul_one_div_cancel hN0]; ring
  have hw_ne : w ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hwre] at this
    simp at this
    omega
  have hwn : ‖w‖ ≤ 8 / N := by
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)), Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h1 : 2 * Real.pi * |z| ≤ 2 * Real.pi * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have h2 : 2 * Real.pi * (1 / (N : ℝ)) ≤ 7 * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : 8 / (N : ℝ) = 1 / (N : ℝ) + 7 * (1 / (N : ℝ)) := by ring
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw12 : ‖w‖ ≤ 1 / 2 := by
    refine hwn.trans ?_
    rw [div_le_iff₀ hNpos]; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = Complex.exp (-w) := ⟨_, rfl⟩
  rw [← hr] at hS
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = Complex.exp w := ⟨_, rfl⟩
  have hre : r * e = 1 := by
    rw [hr, he, ← Complex.exp_add]; simp
  have hrn : ‖r‖ = Real.exp (-(1 / (N : ℝ))) := by
    rw [hr, Complex.norm_exp, Complex.neg_re, hwre]
  have hr1 : ‖r‖ < 1 := by
    have : 0 < 1 / (N : ℝ) := by positivity
    rw [hrn]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
  have hr_ne : 1 - r ≠ 0 := by
    intro h
    have h1 : r = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hr1
    exact lt_irrefl _ hr1
  -- bounds on 1 - r and on e - 1
  have h1r : ‖1 - r‖ ≤ 2 * ‖w‖ := by
    rw [norm_sub_rev, hr]
    have := Complex.norm_exp_sub_one_le (x := -w) (by rw [norm_neg]; linarith)
    rwa [norm_neg] at this
  have he2 : ‖e - 1 - w‖ ≤ ‖w‖ ^ 2 := by
    rw [he]; exact Complex.norm_exp_sub_one_sub_id_le (by linarith)
  have he1 : ‖w‖ / 2 ≤ ‖e - 1‖ := by
    have h1 := norm_sub_le (e - 1) (e - 1 - w)
    rw [sub_sub_cancel] at h1
    nlinarith
  have he_ne : e - 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at he1
    linarith
  have hrr : r / (1 - r) = 1 / (e - 1) := by
    rw [div_eq_div_iff hr_ne he_ne]
    linear_combination hre
  have hQ : ‖r / (1 - r) - 1 / w‖ ≤ 2 := by
    rw [hrr, div_sub_div _ _ he_ne hw_ne, norm_div, norm_mul,
      div_le_iff₀ (mul_pos (lt_of_lt_of_le (by positivity) he1) hwpos)]
    have h1 : ‖1 * w - (e - 1) * 1‖ = ‖e - 1 - w‖ := by
      rw [← norm_neg]; congr 1; ring
    rw [h1]
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) hwpos.le]
  -- the two power series
  have hs2n : Summable (fun n : ℕ => ‖(n : ℂ) * r ^ n‖) := by
    simpa using summable_norm_pow_mul_geometric_of_norm_lt_one 1 hr1
  have hs2 : Summable (fun n : ℕ => (n : ℂ) * r ^ n) := hs2n.of_norm
  have hs1n : Summable (fun n : ℕ => ‖((Nat.primeCounting n : ℝ) : ℂ) * r ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs2n
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast primeCounting_le_self1129p3 n
  have hs1 : Summable (fun n : ℕ => ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) := hs1n.of_norm
  have hsum2 : ∑' n : ℕ, (n : ℂ) * r ^ n = r / (1 - r) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one hr1
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, d = fun n : ℕ =>
      ((((Nat.primeCounting n : ℝ) - (n : ℝ) / L : ℝ)) : ℂ) * r ^ n := ⟨_, rfl⟩
  have hdn : ∀ n, d n = ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n -
      (1 / (L : ℂ)) * ((n : ℂ) * r ^ n) := by
    intro n; rw [hd]; push_cast; ring
  have hdsum : ∑' n, d n = (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) -
      (1 / (L : ℂ)) * (r / (1 - r) ^ 2) := by
    rw [tsum_congr hdn, Summable.tsum_sub hs1 (hs2.mul_left _), tsum_mul_left, hsum2]
  have hdnorm : ∀ n, ‖d n‖ = |(Nat.primeCounting n : ℝ) - (n : ℝ) / L| *
      Real.exp (-(1 / (N : ℝ))) ^ n := by
    intro n
    rw [hd]
    show ‖((((Nat.primeCounting n : ℝ) - (n : ℝ) / L : ℝ)) : ℂ) * r ^ n‖ = _
    rw [norm_mul, norm_pow, hrn, Complex.norm_real, Real.norm_eq_abs]
  have hdsn : Summable (fun n => ‖d n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hs1n.add (hs2n.mul_left ‖(1 / (L : ℂ))‖))
    rw [hdn n]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (1 / (L : ℂ))]
  have hD : ‖∑' n, d n‖ ≤ ε / 32 * ((N : ℝ) ^ 2 / L) := by
    refine (norm_tsum_le_tsum_norm hdsn).trans ?_
    rw [tsum_congr hdnorm]
    exact hT
  -- the model and the identity
  have hM : (((N : ℝ) / L : ℝ) : ℂ) / (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I) =
      (1 / w) / (L : ℂ) := by
    rw [← hNw]; push_cast; field_simp
  have hid : primeFourier111 N z -
      (((N : ℝ) / L : ℝ) : ℂ) / (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I) =
      (1 - r) * (∑' n, d n) + (r / (1 - r) - 1 / w) / (L : ℂ) := by
    rw [hM, hS, hdsum]
    field_simp
    ring
  rw [hid]
  have hLn : ‖(L : ℂ)‖ = L := by
    rw [Complex.norm_real, Real.norm_of_nonneg hLpos.le]
  have hB1 : ‖(1 - r) * ∑' n, d n‖ ≤ (2 * (8 / N)) * (ε / 32 * ((N : ℝ) ^ 2 / L)) := by
    rw [norm_mul]
    exact mul_le_mul (h1r.trans (by linarith)) hD (norm_nonneg _) (by positivity)
  have hB2 : ‖(r / (1 - r) - 1 / w) / (L : ℂ)‖ ≤ 2 / L := by
    rw [norm_div, hLn]
    exact div_le_div_of_nonneg_right hQ hLpos.le
  have hB3 : (2 * (8 / (N : ℝ))) * (ε / 32 * ((N : ℝ) ^ 2 / L)) = ε / 2 * ((N : ℝ) / L) := by
    field_simp
    ring
  have hB4 : 2 / L ≤ ε / 2 * ((N : ℝ) / L) := by
    rw [show ε / 2 * ((N : ℝ) / L) = (ε / 2 * N) / L by ring]
    refine div_le_div_of_nonneg_right ?_ hLpos.le
    rw [div_le_iff₀ hε] at hNε
    linarith
  calc ‖(1 - r) * (∑' n, d n) + (r / (1 - r) - 1 / w) / (L : ℂ)‖
      ≤ ‖(1 - r) * ∑' n, d n‖ + ‖(r / (1 - r) - 1 / w) / (L : ℂ)‖ := norm_add_le _ _
    _ ≤ ε / 2 * ((N : ℝ) / L) + ε / 2 * ((N : ℝ) / L) := by linarith
    _ = ε * ((N : ℝ) / L) := by ring

/-- LEAF: the prime number theorem model of the damped prime series on the core. Uniformly
for z of modulus at most one over N the series over primes of exp of minus p over N times
e of minus p z is N over log N times 1 over 1 plus 2 pi i N z, up to o of N over log N. This
is partial summation of the prime number theorem pi of x asymptotic to x over log x against
exp of minus x times w with w equal to one over N plus 2 pi i z, P0093 page 160 display 5.5
and page 161 equations 6.1 to 6.3 at the unit modulus, with the prime number theorem in
place of GRH. No GRH is needed. Class HARD. -/
theorem prime_fourier_core_model1129p2 :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) →
      ‖primeFourier111 N z -
          (((N : ℝ) / Real.log N : ℝ) : ℂ) /
            (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)‖ ≤
        ε * ((N : ℝ) / Real.log N) := by
  exact prime_fourier_core_model_of_parts1129p3 prime_fourier_abel1129p3 damped_pnt_sum1129p3

/-- Twin of the leaf prime_fourier_core_model1129p2 with its exact statement, read by
type_of%. It depends on the two LEAFs of this file and on nothing else open. -/
theorem prime_fourier_core_model_twin1129p3 : type_of% @prime_fourier_core_model1129p2 :=
  prime_fourier_core_model_of_parts1129p3 prime_fourier_abel1129p3 damped_pnt_sum1129p3

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.primeCounting_le_self1129p3
#print axioms LeanLab.Linnik1951.prime_fourier_core_model_of_parts1129p3
#print axioms LeanLab.Linnik1951.prime_fourier_abel1129p3
#print axioms LeanLab.Linnik1951.damped_pnt_sum1129p3
#print axioms LeanLab.Linnik1951.prime_fourier_core_model_twin1129p3
