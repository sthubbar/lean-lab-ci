/-
Split of the MEDIUM LEAF `leaf_wuHux_zero_sum`, Split118WuHuxleyZeros.lean: Ingham's partial
summation in sigma, the step of Huxley 1972, Invent. Math. 15, page 164, that turns the zero
density estimate and the zero free region into the short interval prime number theorem.
ROUTE BURST burst-20261211, session S3, KEEP GOING on target Cai2002, part p2 of
claude/Cai2002-S3-b1211.

Write N(sigma) for the number of zeros up to height T with beta >= sigma, with multiplicity. The
sum of X^(beta - 1) over the zeros is cut at beta = 1/2:

* PROVED `wuHuxS_low_le`: the zeros with beta < 1/2 give at most X^(-1/2) N(T).
* PROVED `wuHuxS_layer`: the zeros with beta >= 1/2 give exactly
  X^(-1/2) N(1/2) + log X times the integral of X^(sigma - 1) N(sigma) over [1/2, 1], from
  X^(beta - 1) = X^(-1/2) + the integral of log X X^(sigma - 1) over [1/2, beta].
* PROVED `wuHuxS_cutoff`: by `leaf_wuHux_zero_free`, N(sigma) = 0 for sigma > 1 - delta(T),
  delta(T) = c / (log^(2/3) (T + 3) (log log (T + 3))^(1/3)).
* PROVED `wuHuxS_integral`: with the density bound
  N(sigma) <= K T^(12 (1 - sigma)/5) log^B T and that cutoff, for T <= X^(5/12 - eta) the integral
  is at most K log^B T X^(-12 eta delta / 5), since X^(sigma - 1) T^(12 (1 - sigma)/5) is at most
  X^(-12 eta (1 - sigma)/5).
* LEAF `leaf_wuHuxS_asymptotic`, class MEDIUM: the three resulting terms are at most 1 / log^C X
  for X large, uniformly in 2 <= T <= X^(5/12 - eta); the essential one is
  log X log^B T X^(-12 eta delta(T)/5) <= exp(-c' (log X)^(1/3) (log log X)^(-1/3)) log^(B+1) X.
* PROVED `wuHux_zero_sum_of_split`: the exact statement of `leaf_wuHux_zero_sum` from these and
  the cited LEAFs `leaf_wuHux_zero_count`, `leaf_wuHux_density`, `leaf_wuHux_zero_free`.

The proofs of `wuHuxS_layer_general` and `wuHuxS_integral` were written by workflow subagents and
checked by the Lean kernel here.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuHuxleyZeros

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Huxley 1972 page 164: the zeros with beta < 1/2 contribute at most X^(-1/2) N(T), since
X^(beta - 1) <= X^(-1/2) there for X >= 1. -/
theorem wuHuxS_low_le (X T : ℝ) (hX : 1 ≤ X) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => ¬ (1 / 2 ≤ ρ.re)),
        (analyticOrderNatAt riemannZeta ρ : ℝ) * X ^ (ρ.re - 1) ≤
      X ^ (-(1 / 2 : ℝ)) *
        ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  rw [Finset.mul_sum]
  calc _ ≤ ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => ¬ (1 / 2 ≤ ρ.re)),
        X ^ (-(1 / 2 : ℝ)) * (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        apply sum_le_sum
        intro ρ hρ
        have hlt : ρ.re < 1 / 2 := lt_of_not_ge (mem_filter.mp hρ).2
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (Nat.cast_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _))

/-- The integrand X^(sigma - 1) times the indicator of sigma <= b is interval integrable. -/
lemma wuHuxS_indicator_intervalIntegrable (X b : ℝ) (hX : 0 < X) (a c : ℝ) :
    IntervalIntegrable (fun σ : ℝ => X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0))
      MeasureTheory.volume a c := by
  have hcont : Continuous (fun σ : ℝ => X ^ (σ - 1)) :=
    Continuous.rpow continuous_const (continuous_id.sub continuous_const)
      (fun _ => Or.inl hX.ne')
  have heq : (fun σ : ℝ => X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0)) =
      Set.indicator (Set.Iic b) (fun σ : ℝ => X ^ (σ - 1)) := by
    funext σ
    by_cases h : σ ≤ b
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  rw [heq, intervalIntegrable_iff]
  exact ((intervalIntegrable_iff).1 (hcont.intervalIntegrable a c)).indicator measurableSet_Iic

/-- One zero: for 1/2 <= b <= 1, X^(b - 1) = X^(-1/2) + log X times the integral of
X^(sigma - 1) over [1/2, b], written over [1/2, 1] with the indicator of sigma <= b. -/
lemma wuHuxS_term (X : ℝ) (hX : 0 < X) (b : ℝ) (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 1) :
    X ^ (b - 1) = X ^ (-(1 / 2 : ℝ)) +
      Real.log X * ∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0) := by
  have heq : (fun σ : ℝ => X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0)) =
      Set.indicator (Set.Iic b) (fun σ : ℝ => X ^ (σ - 1)) := by
    funext σ
    by_cases h : σ ≤ b
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  have hI : (∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0)) =
      ∫ σ in (1 / 2 : ℝ)..b, X ^ (σ - 1) := by
    rw [heq, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le hb1,
      MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hset : Set.Ioc (1 / 2 : ℝ) 1 ∩ Set.Iic b = Set.Ioc (1 / 2) b := by
      ext σ
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hb2⟩, h3⟩
    rw [hset]
  have hderiv : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) b,
      HasDerivAt (fun σ : ℝ => X ^ (σ - 1)) (X ^ (σ - 1) * Real.log X) σ := by
    intro σ _
    have h1 := (Real.hasStrictDerivAt_const_rpow hX (σ - 1)).hasDerivAt
    have h2 : HasDerivAt (fun σ : ℝ => σ - 1) 1 σ := (hasDerivAt_id σ).sub_const 1
    have := h1.comp σ h2
    rw [mul_one] at this
    exact this
  have hcont : Continuous (fun σ : ℝ => X ^ (σ - 1) * Real.log X) :=
    (Continuous.rpow continuous_const (continuous_id.sub continuous_const)
      (fun _ => Or.inl hX.ne')).mul continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at hFTC
  rw [hI, mul_comm (Real.log X), hFTC]
  have : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  rw [this]
  ring

/-- The layer cake identity for any finite family of points with real part at most 1 and real
weights. -/
theorem wuHuxS_layer_general (s : Finset ℂ) (m : ℂ → ℝ) (X : ℝ) (hX : 0 < X)
    (hs : ∀ ρ ∈ s, ρ.re ≤ 1) :
    ∑ ρ ∈ s.filter (fun ρ => 1 / 2 ≤ ρ.re), m ρ * X ^ (ρ.re - 1) =
      X ^ (-(1 / 2 : ℝ)) * ∑ ρ ∈ s.filter (fun ρ => 1 / 2 ≤ ρ.re), m ρ +
        Real.log X * ∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) *
          ∑ ρ ∈ s.filter (fun ρ => σ ≤ ρ.re), m ρ := by
  set t := s.filter (fun ρ => 1 / 2 ≤ ρ.re) with ht
  have hcongr : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 1,
      X ^ (σ - 1) * ∑ ρ ∈ s.filter (fun ρ => σ ≤ ρ.re), m ρ =
        ∑ ρ ∈ t, m ρ * (X ^ (σ - 1) * (if σ ≤ ρ.re then (1:ℝ) else 0)) := by
    intro σ hσ
    rw [Set.uIcc_of_le (by norm_num)] at hσ
    rw [Finset.mul_sum, ht, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    by_cases h : σ ≤ ρ.re
    · have h' : 1 / 2 ≤ ρ.re := hσ.1.trans h
      rw [if_pos h, if_pos h', if_pos h]; ring
    · rw [if_neg h, if_neg h]
      split_ifs <;> simp
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_finsetSum (fun ρ _ =>
      (wuHuxS_indicator_intervalIntegrable X ρ.re hX _ _).const_mul (m ρ))]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ρ hρ => ?_)
  rw [ht, Finset.mem_filter] at hρ
  rw [wuHuxS_term X hX ρ.re hρ.2 (hs ρ hρ.1)]
  ring

/-- Ingham's partial summation, the layer cake form used by Huxley 1972 page 164: for each zero
with beta >= 1/2, X^(beta - 1) = X^(-1/2) + log X times the integral of X^(sigma - 1) over
[1/2, beta]; summing with multiplicity and exchanging the finite sum with the integral, the
indicator of sigma <= beta summed over the zeros is N(sigma) for sigma in [1/2, 1]. PROVED; a
workflow subagent wrote the proof of `wuHuxS_layer_general`, checked by the Lean kernel here. -/
theorem wuHuxS_layer (X T : ℝ) (hX : 0 < X) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ) * X ^ (ρ.re - 1) =
      X ^ (-(1 / 2 : ℝ)) *
          ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
            (analyticOrderNatAt riemannZeta ρ : ℝ) +
        Real.log X * ∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) *
          ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
            (analyticOrderNatAt riemannZeta ρ : ℝ) :=
  wuHuxS_layer_general _ (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) X hX
    (fun ρ hρ => ((Set.Finite.mem_toFinset _).1 hρ).2.2.1.le)

/-- Huxley 1972 page 164, the zero free region in the form used: by `leaf_wuHux_zero_free` every
zero up to height T has beta <= 1 - delta(T), delta(T) = c / (log^(2/3) (T + 3) (log log (T + 3))^(1/3)),
since the denominator increases with |gamma| <= T; so N(sigma) = 0 for sigma > 1 - delta(T). -/
theorem wuHuxS_cutoff (c : ℝ) (hc : 0 < c)
    (hZF : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)))
    (T σ : ℝ)
    (hσ : 1 - c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) < σ) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
      (analyticOrderNatAt riemannZeta ρ : ℝ) = 0 := by
  apply Finset.sum_eq_zero
  intro ρ hρ
  exfalso
  obtain ⟨hρF, hσρ⟩ := mem_filter.mp hρ
  obtain ⟨hz, h0, h1, hT⟩ := (Set.Finite.mem_toFinset _).1 hρF
  have hb := hZF ρ hz h0 h1
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hg3 : (3 : ℝ) ≤ |ρ.im| + 3 := by linarith [abs_nonneg ρ.im]
  have hgT : |ρ.im| + 3 ≤ T + 3 := by linarith
  have hl1 : 1 < Real.log (|ρ.im| + 3) :=
    lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) hg3)
  have hl2 : Real.log (|ρ.im| + 3) ≤ Real.log (T + 3) := Real.log_le_log (by linarith) hgT
  have hll1 : 0 < Real.log (Real.log (|ρ.im| + 3)) := Real.log_pos hl1
  have hll2 : Real.log (Real.log (|ρ.im| + 3)) ≤ Real.log (Real.log (T + 3)) :=
    Real.log_le_log (by linarith) hl2
  have hd1 : 0 < Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3) := by positivity
  have hd2 : Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3) ≤
      Real.log (T + 3) ^ ((2 : ℝ) / 3) * Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3) :=
    mul_le_mul (Real.rpow_le_rpow (by linarith) hl2 (by norm_num))
      (Real.rpow_le_rpow hll1.le hll2 (by norm_num)) (Real.rpow_nonneg hll1.le _)
      (Real.rpow_nonneg (by linarith) _)
  have hq : c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) ≤
      c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) :=
    div_le_div_of_nonneg_left hc.le hd1 hd2
  linarith

/-- Huxley 1972 page 164, the integral of X^(sigma - 1) N(sigma) over [1/2, 1]: with the
density bound N(sigma) <= K T^(12 (1 - sigma)/5) log^B T on [1/2, 1] and N(sigma) = 0 above
1 - delta, for X > 1 and T <= X^(5/12 - eta), the integrand is at most
K log^B T X^(-12 eta (1 - sigma)/5) <= K log^B T X^(-12 eta delta/5) on [1/2, 1 - delta] and zero
above, and the interval has length 1/2. PROVED; a workflow subagent wrote the proof, checked by the Lean kernel here. -/
theorem wuHuxS_integral (N : ℝ → ℝ) (X T η K B δ : ℝ) (hX : 1 < X) (hT : 2 ≤ T)
    (hTX : T ≤ X ^ (5 / 12 - η)) (hη : 0 < η) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hN : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → N σ ≤ K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B)
    (hzero : ∀ σ : ℝ, 1 - δ < σ → N σ = 0) :
    ∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) * N σ ≤
      K * Real.log T ^ B * X ^ (-(12 / 5 * η * δ)) := by
  set M := K * Real.log T ^ B * X ^ (-(12 / 5 * η * δ)) with hMdef
  have hX0 : 0 < X := by linarith
  have hlogpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hLB : 0 ≤ Real.log T ^ B := Real.rpow_nonneg hlogpos.le _
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hK hLB) (Real.rpow_nonneg hX0.le _)
  have hpt : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, X ^ (σ - 1) * N σ ≤ M := by
    intro σ ⟨h1, h2⟩
    by_cases hs : 1 - δ < σ
    · rw [hzero σ hs, mul_zero]; exact hM
    · push Not at hs
      have hxs : 0 ≤ X ^ (σ - 1) := Real.rpow_nonneg hX0.le _
      have e1 : X ^ (σ - 1) * N σ ≤ X ^ (σ - 1) * (K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B) :=
        mul_le_mul_of_nonneg_left (hN σ h1 h2) hxs
      have hexp : 0 ≤ 12 / 5 * (1 - σ) := by nlinarith
      have e2 : T ^ (12 / 5 * (1 - σ)) ≤ X ^ ((5 / 12 - η) * (12 / 5 * (1 - σ))) := by
        rw [Real.rpow_mul hX0.le]
        exact Real.rpow_le_rpow (by linarith) hTX hexp
      have e3 : X ^ (σ - 1) * X ^ ((5 / 12 - η) * (12 / 5 * (1 - σ))) ≤ X ^ (-(12 / 5 * η * δ)) := by
        rw [← Real.rpow_add hX0]
        apply Real.rpow_le_rpow_of_exponent_le hX.le
        nlinarith
      calc X ^ (σ - 1) * N σ ≤ X ^ (σ - 1) * (K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B) := e1
        _ = (K * Real.log T ^ B) * (X ^ (σ - 1) * T ^ (12 / 5 * (1 - σ))) := by ring
        _ ≤ (K * Real.log T ^ B) * (X ^ (σ - 1) * X ^ ((5 / 12 - η) * (12 / 5 * (1 - σ)))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hLB)
          exact mul_le_mul_of_nonneg_left e2 hxs
        _ ≤ (K * Real.log T ^ B) * X ^ (-(12 / 5 * η * δ)) :=
          mul_le_mul_of_nonneg_left e3 (mul_nonneg hK hLB)
  by_cases hint : IntervalIntegrable (fun σ => X ^ (σ - 1) * N σ) MeasureTheory.volume (1 / 2) 1
  · have := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1) hint
      (intervalIntegrable_const : IntervalIntegrable (fun _ => M) MeasureTheory.volume (1/2) 1) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · rw [intervalIntegral.integral_undef hint]; exact hM

/-- log^a x is eventually at most a positive multiple of x^s, for s > 0. -/
private lemma wuHuxS_log_pow_le_rpow_eventually (a s cst : ℝ) (hs : 0 < s) (hcst : 0 < cst) :
    ∀ᶠ x : ℝ in atTop, cst * Real.log x ^ a ≤ x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop a hs).bound (show 0 < 1 / cst by positivity)
  filter_upwards [h, eventually_ge_atTop (3 : ℝ)] with x hx hx3
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hp : (0 : ℝ) ≤ Real.log x ^ a := Real.rpow_nonneg hlog.le a
  have hq : (0 : ℝ) ≤ x ^ s := Real.rpow_nonneg hx0.le s
  rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg hq] at hx
  calc cst * Real.log x ^ a ≤ cst * (1 / cst * x ^ s) := mul_le_mul_of_nonneg_left hx hcst.le
    _ = x ^ s := by field_simp

/-- log x is eventually at most a positive multiple of x^s, for s > 0. -/
private lemma wuHuxS_log_le_const_mul_rpow (s : ℝ) (hs : 0 < s) (cst : ℝ) (hcst : 0 < cst) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ cst * x ^ s := by
  have h := wuHuxS_log_pow_le_rpow_eventually 1 s (1 / cst) hs (by positivity)
  filter_upwards [h] with x hx
  rw [Real.rpow_one] at hx
  have h2 := mul_le_mul_of_nonneg_left hx hcst.le
  field_simp at h2
  exact h2

/-- A constant times a power of u is eventually below exp (theta u^(5/18)). -/
private lemma wuHuxS_exp_ge_const_mul_rpow (θ : ℝ) (hθ : 0 < θ) (M : ℝ) (Kc : ℝ) (hKc : 0 < Kc) :
    ∀ᶠ u : ℝ in atTop, Kc * u ^ M ≤ Real.exp (θ * u ^ ((5 : ℝ) / 18)) := by
  set M' : ℝ := max M 1 with hM'
  have hM'1 : (1 : ℝ) ≤ M' := le_max_right _ _
  have hM'pos : 0 < M' := lt_of_lt_of_le one_pos hM'1
  have hlogu : ∀ᶠ u : ℝ in atTop, Real.log u ≤ (θ / (2 * M')) * u ^ ((5 : ℝ) / 18) :=
    wuHuxS_log_le_const_mul_rpow _ (by norm_num) _ (by positivity)
  have hconst : ∀ᶠ u : ℝ in atTop, Real.log Kc ≤ (θ / 2) * u ^ ((5 : ℝ) / 18) := by
    have hT := (tendsto_rpow_atTop (show (0 : ℝ) < (5 : ℝ) / 18 by norm_num)).eventually_ge_atTop
      (max 0 (2 * Real.log Kc / θ))
    filter_upwards [hT] with u hu
    have hle : 2 * Real.log Kc / θ ≤ u ^ ((5 : ℝ) / 18) := le_trans (le_max_right _ _) hu
    have hcalc : Real.log Kc = (θ / 2) * (2 * Real.log Kc / θ) := by field_simp
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  filter_upwards [hlogu, hconst, eventually_ge_atTop (1 : ℝ)] with u hu1 hu2 hu3
  have hu0 : (0 : ℝ) < u := lt_of_lt_of_le one_pos hu3
  have hMle : u ^ M ≤ u ^ M' := Real.rpow_le_rpow_of_exponent_le hu3 (le_max_left _ _)
  have hstep : Kc * u ^ M ≤ Real.exp (Real.log Kc) * u ^ M' := by
    rw [Real.exp_log hKc]
    exact mul_le_mul le_rfl hMle (Real.rpow_nonneg hu0.le _) hKc.le
  refine hstep.trans ?_
  have hexp : u ^ M' = Real.exp (M' * Real.log u) := by
    rw [Real.rpow_def_of_pos hu0, mul_comm]
  rw [hexp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : M' * Real.log u ≤ (θ / 2) * u ^ ((5 : ℝ) / 18) := by
    calc M' * Real.log u ≤ M' * ((θ / (2 * M')) * u ^ ((5 : ℝ) / 18)) :=
          mul_le_mul_of_nonneg_left hu1 hM'pos.le
      _ = (θ / 2) * u ^ ((5 : ℝ) / 18) := by field_simp
  linarith

/-- The same with u = log X, along the logarithm at infinity. -/
private lemma wuHuxS_exp_ge_const_mul_logX_pow (θ : ℝ) (hθ : 0 < θ) (M : ℝ) (Kc : ℝ)
    (hKc : 0 < Kc) :
    ∀ᶠ X : ℝ in atTop,
      Kc * Real.log X ^ M ≤ Real.exp (θ * Real.log X ^ ((5 : ℝ) / 18)) :=
  Real.tendsto_log_atTop.eventually (wuHuxS_exp_ge_const_mul_rpow θ hθ M Kc hKc)

/-- The width of the Vinogradov Korobov zero free region at height T, in the form
delta = c / (log^(2/3) (T+3) loglog^(1/3) (T+3)), is at least
(6/5) eta c log X^(-2/3) loglog X^(-1/3) for 2 <= T <= X and X large. -/
private lemma wuHuxS_delta_bound (η c T X : ℝ) (hη : 0 < η) (hc : 0 < c)
    (hX3 : 3 ≤ X) (hL3 : 3 ≤ Real.log X) (hT2 : 2 ≤ T) (hTX : T ≤ X) :
    (6 / 5 * η * c) * Real.log X ^ (-(2 / 3 : ℝ)) *
        Real.log (Real.log X) ^ (-(1 / 3 : ℝ)) ≤
      12 / 5 * η * (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3))) := by
  have hLpos : 0 < Real.log X := by linarith
  have hllXpos : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  have hT3 : (0 : ℝ) < T + 3 := by linarith
  have h5 : (5 : ℝ) ≤ T + 3 := by linarith
  have hlog5 : (1 : ℝ) < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlogT3 : 1 < Real.log (T + 3) := lt_of_lt_of_le hlog5 (Real.log_le_log (by norm_num) h5)
  have hlogT3pos : 0 < Real.log (T + 3) := by linarith
  have hllpos : 0 < Real.log (Real.log (T + 3)) := Real.log_pos hlogT3
  have hlog2X : Real.log (T + 3) ≤ 2 * Real.log X := by
    have h1 : Real.log (T + 3) ≤ Real.log (2 * X) := Real.log_le_log hT3 (by linarith)
    have h2 : Real.log (2 * X) = Real.log 2 + Real.log X :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hll2 : Real.log (Real.log (T + 3)) ≤ 2 * Real.log (Real.log X) := by
    have h1 : Real.log (Real.log (T + 3)) ≤ Real.log (2 * Real.log X) :=
      Real.log_le_log hlogT3pos hlog2X
    have h2 : Real.log (2 * Real.log X) = Real.log 2 + Real.log (Real.log X) :=
      Real.log_mul (by norm_num) (by linarith)
    have hll1 : 1 ≤ Real.log (Real.log X) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h3 : Real.log 2 ≤ Real.log (Real.log X) := by
      have h4 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    linarith
  have hA : Real.log (T + 3) ^ ((2 : ℝ) / 3) ≤ (2 * Real.log X) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hlogT3pos.le hlog2X (by norm_num)
  have hB : Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3) ≤
      (2 * Real.log (Real.log X)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hllpos.le hll2 (by norm_num)
  have hApos : 0 < Real.log (T + 3) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hlogT3pos _
  have hBpos : 0 < Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hllpos _
  have hprod : Real.log (T + 3) ^ ((2 : ℝ) / 3) * Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)
      ≤ (2 * Real.log X) ^ ((2 : ℝ) / 3) * (2 * Real.log (Real.log X)) ^ ((1 : ℝ) / 3) :=
    mul_le_mul hA hB hBpos.le (Real.rpow_nonneg (by linarith) _)
  have hsimp2 : (2 * Real.log X) ^ ((2 : ℝ) / 3) *
      (2 * Real.log (Real.log X)) ^ ((1 : ℝ) / 3) =
      2 * (Real.log X ^ ((2 : ℝ) / 3) * Real.log (Real.log X) ^ ((1 : ℝ) / 3)) := by
    rw [Real.mul_rpow (by norm_num) hLpos.le, Real.mul_rpow (by norm_num) hllXpos.le]
    have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    calc (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log X ^ ((2 : ℝ) / 3) *
          ((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.log (Real.log X) ^ ((1 : ℝ) / 3))
        = ((2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)) *
          (Real.log X ^ ((2 : ℝ) / 3) * Real.log (Real.log X) ^ ((1 : ℝ) / 3)) := by ring
      _ = 2 * (Real.log X ^ ((2 : ℝ) / 3) * Real.log (Real.log X) ^ ((1 : ℝ) / 3)) := by rw [h2]
  have hδ : c / (2 * (Real.log X ^ ((2 : ℝ) / 3) * Real.log (Real.log X) ^ ((1 : ℝ) / 3)))
      ≤ c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
          Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) := by
    have hden : 0 < Real.log (T + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3) := by positivity
    apply div_le_div_of_nonneg_left hc.le hden
    calc Real.log (T + 3) ^ ((2 : ℝ) / 3) * Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)
        ≤ (2 * Real.log X) ^ ((2 : ℝ) / 3) * (2 * Real.log (Real.log X)) ^ ((1 : ℝ) / 3) := hprod
      _ = 2 * (Real.log X ^ ((2 : ℝ) / 3) * Real.log (Real.log X) ^ ((1 : ℝ) / 3)) := hsimp2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hδ (by positivity))
  rw [Real.rpow_neg hLpos.le, Real.rpow_neg hllXpos.le]
  field_simp
  ring

/-- The log T to the power B inside the third term, bounded by a constant times a power of log X,
uniformly in B real and 2 <= T <= X. -/
private lemma wuHuxS_logT_pow_le (B : ℝ) (T X : ℝ) (hT2 : 2 ≤ T) (hL1 : 1 ≤ Real.log X)
    (hTleX : T ≤ X) :
    Real.log T ^ B ≤ max 1 (Real.log 2 ^ B) * Real.log X ^ max B 0 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hX1 : (1 : ℝ) < X := by
    rcases le_total X 1 with h | h
    · have h2 : Real.log X ≤ 0 := Real.log_nonpos (by linarith) h
      linarith
    · linarith
  have hlogT0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogTle : Real.log T ≤ Real.log X := Real.log_le_log hT0 hTleX
  have hL0 : 0 < Real.log X := by linarith
  have hKl1 : (1 : ℝ) ≤ max 1 (Real.log 2 ^ B) := le_max_left _ _
  rcases le_total 0 B with hB0 | hB0
  · have h1 : Real.log T ^ B ≤ Real.log X ^ B := Real.rpow_le_rpow hlogT0.le hlogTle hB0
    have h2 : Real.log X ^ B ≤ Real.log X ^ max B 0 :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have h3 : (1 : ℝ) * Real.log X ^ max B 0 ≤ max 1 (Real.log 2 ^ B) * Real.log X ^ max B 0 :=
      mul_le_mul_of_nonneg_right hKl1 (Real.rpow_nonneg hL0.le _)
    rw [one_mul] at h3
    exact h1.trans (h2.trans h3)
  · have hlog2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log T ^ B ≤ Real.log 2 ^ B := Real.rpow_le_rpow_of_nonpos h2pos hlog2 hB0
    have hD0 : max B 0 = 0 := max_eq_right hB0
    have h3 : max 1 (Real.log 2 ^ B) * Real.log X ^ max B 0 = max 1 (Real.log 2 ^ B) := by
      rw [hD0, Real.rpow_zero, mul_one]
    rw [h3]
    exact h1.trans (le_max_right _ _)

/-- LEAF: the asymptotic step of Huxley 1972 page 164: for X large, uniformly in
2 <= T <= X^(5/12 - eta), with delta(T) = c / (log^(2/3) (T + 3) (log log (T + 3))^(1/3)),
X^(-1/2) K0 T log T + X^(-1/2) K2 T^(6/5) log^B T + log X K2 log^B T X^(-12 eta delta(T)/5) is at
most 1 / log^C X. The first two terms are O(X^(-1/12) log X) and O(X^(-6 eta/5) log^|B| X); in
the third, T + 3 <= 2 X gives 12 eta delta(T) log X / 5 >= c' (log X)^(1/3) (log log X)^(-1/3),
which beats any power of log X. Class MEDIUM. -/
theorem leaf_wuHuxS_asymptotic :
    ∀ η C K0 K2 B c : ℝ, 0 < η → 0 < C → 0 < K0 → 0 < K2 → 0 < c →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) +
          X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) +
          Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η *
            (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
              Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)))))) ≤
          1 / Real.log X ^ C := by
  intro η C K0 K2 B c hη hC hK0 hK2 hc
  set D : ℝ := max B 0 with hD
  set Kl : ℝ := max 1 (Real.log 2 ^ B) with hKl
  have hKl1 : (1 : ℝ) ≤ Kl := le_max_left _ _
  have hKl0 : 0 < Kl := lt_of_lt_of_le one_pos hKl1
  have hθpos : 0 < 6 / 5 * η * c := by positivity
  have hA : ∀ᶠ X : ℝ in atTop, 3 * K0 * Real.log X ^ (1 + C) ≤ X ^ ((1 : ℝ) / 12) :=
    wuHuxS_log_pow_le_rpow_eventually (1 + C) (1 / 12) (3 * K0) (by norm_num) (by positivity)
  have hB : ∀ᶠ X : ℝ in atTop, 3 * K2 * Kl * Real.log X ^ (D + C) ≤ X ^ (6 / 5 * η) :=
    wuHuxS_log_pow_le_rpow_eventually (D + C) (6 / 5 * η) (3 * K2 * Kl) (by positivity) (by positivity)
  have hCx : ∀ᶠ X : ℝ in atTop,
      (3 * K2 * Kl) * Real.log X ^ (D + 1 + C) ≤
        Real.exp ((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18)) :=
    wuHuxS_exp_ge_const_mul_logX_pow _ hθpos _ _ (by positivity)
  have hX3 : ∀ᶠ X : ℝ in atTop, (3 : ℝ) ≤ X := eventually_ge_atTop 3
  have hL2 : ∀ᶠ X : ℝ in atTop, (3 : ℝ) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 3)
  have hLogLe : ∀ᶠ X : ℝ in atTop, Real.log (Real.log X) ≤ Real.log X ^ ((1 : ℝ) / 6) := by
    have h := Real.tendsto_log_atTop.eventually
      (wuHuxS_log_le_const_mul_rpow (1 / 6) (by norm_num) 1 (by norm_num))
    filter_upwards [h] with X hX
    rwa [one_mul] at hX
  have hkey : ∀ᶠ X : ℝ in atTop, ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) +
          X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) +
          Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η *
            (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
              Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)))))) ≤
          1 / Real.log X ^ C := by
    filter_upwards [hA, hB, hCx, hX3, hL2, hLogLe] with X hA hB hCx hX3 hL2 hLogLe
    intro T hT2 hTX
    have hX0 : (0 : ℝ) < X := by linarith
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
    have hL1 : (1 : ℝ) ≤ Real.log X := by linarith
    have hll0 : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
    have hT0 : (0 : ℝ) < T := by linarith
    have hlogT0 : 0 < Real.log T := Real.log_pos (by linarith)
    have hTle1 : T ≤ X ^ ((5 : ℝ) / 12) :=
      le_trans hTX (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hTleX : T ≤ X := by
      have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (5 : ℝ) / 12 ≤ 1 by norm_num)
      rw [Real.rpow_one] at h
      exact le_trans hTle1 h
    have hlogTle : Real.log T ≤ Real.log X := Real.log_le_log hT0 hTleX
    have hX51 : (0 : ℝ) ≤ X ^ ((5 : ℝ) / 12) := Real.rpow_nonneg hX0.le _
    have hLmC : 0 < Real.log X ^ (-C) := Real.rpow_pos_of_pos hL0 _
    have hcombine : Real.log X ^ C * Real.log X ^ (-C) = 1 := by
      rw [← Real.rpow_add hL0, show C + (-C) = 0 by ring, Real.rpow_zero]
    have ht1 : X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) ≤ (1 / 3) * Real.log X ^ (-C) := by
      have hmono : K0 * T * Real.log T ≤ K0 * X ^ ((5 : ℝ) / 12) * Real.log X := by
        have h1 : T * Real.log T ≤ X ^ ((5 : ℝ) / 12) * Real.log X :=
          mul_le_mul hTle1 hlogTle hlogT0.le hX51
        calc K0 * T * Real.log T = K0 * (T * Real.log T) := by ring
          _ ≤ K0 * (X ^ ((5 : ℝ) / 12) * Real.log X) := mul_le_mul_of_nonneg_left h1 hK0.le
          _ = K0 * X ^ ((5 : ℝ) / 12) * Real.log X := by ring
      have hstep := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hX0.le (-(1 / 2 : ℝ)))
      refine hstep.trans ?_
      have hp : X ^ (-(1 / 2 : ℝ)) * X ^ ((5 : ℝ) / 12) = X ^ (-(1 / 12 : ℝ)) := by
        rw [← Real.rpow_add hX0]
        norm_num
      have hcomb : X ^ (-(1 / 2 : ℝ)) * (K0 * X ^ ((5 : ℝ) / 12) * Real.log X) =
          K0 * Real.log X * X ^ (-(1 / 12 : ℝ)) := by
        calc X ^ (-(1 / 2 : ℝ)) * (K0 * X ^ ((5 : ℝ) / 12) * Real.log X)
            = K0 * Real.log X * (X ^ (-(1 / 2 : ℝ)) * X ^ ((5 : ℝ) / 12)) := by ring
          _ = K0 * Real.log X * X ^ (-(1 / 12 : ℝ)) := by rw [hp]
      rw [hcomb]
      have hA' : 3 * K0 * Real.log X ^ (1 + C) * X ^ (-(1 / 12 : ℝ)) ≤ 1 := by
        have hx : 0 < X ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hX0 _
        have hxinv : X ^ (-(1 / 12 : ℝ)) = (X ^ ((1 : ℝ) / 12))⁻¹ := by
          rw [← Real.rpow_neg hX0.le]
        rw [hxinv, ← div_eq_mul_inv]
        exact (div_le_one hx).mpr hA
      have hsimp : Real.log X ^ (1 + C) * Real.log X ^ (-C) = Real.log X := by
        rw [Real.rpow_add hL0, Real.rpow_one]
        calc Real.log X * Real.log X ^ C * Real.log X ^ (-C)
            = Real.log X * (Real.log X ^ C * Real.log X ^ (-C)) := by ring
          _ = Real.log X * 1 := by rw [hcombine]
          _ = Real.log X := by ring
      have hm := mul_le_mul_of_nonneg_right hA' hLmC.le
      have hcalc : (3 * K0 * Real.log X ^ (1 + C) * X ^ (-(1 / 12 : ℝ))) * Real.log X ^ (-C) =
          3 * (K0 * Real.log X * X ^ (-(1 / 12 : ℝ))) := by
        calc (3 * K0 * Real.log X ^ (1 + C) * X ^ (-(1 / 12 : ℝ))) * Real.log X ^ (-C)
            = 3 * K0 * X ^ (-(1 / 12 : ℝ)) * (Real.log X ^ (1 + C) * Real.log X ^ (-C)) := by ring
          _ = 3 * K0 * X ^ (-(1 / 12 : ℝ)) * Real.log X := by rw [hsimp]
          _ = 3 * (K0 * Real.log X * X ^ (-(1 / 12 : ℝ))) := by ring
      rw [hcalc, one_mul] at hm
      linarith [hm]
    have ht2 : X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) ≤
        (1 / 3) * Real.log X ^ (-C) := by
      have h65 : 12 / 5 * (1 - 1 / 2 : ℝ) = 6 / 5 := by norm_num
      have hTpow : T ^ ((6 : ℝ) / 5) ≤ X ^ (1 / 2 - 6 / 5 * η) := by
        have h1 : T ^ ((6 : ℝ) / 5) ≤ (X ^ (5 / 12 - η)) ^ ((6 : ℝ) / 5) :=
          Real.rpow_le_rpow hT0.le hTX (by norm_num)
        rw [← Real.rpow_mul hX0.le, show (5 / 12 - η) * (6 / 5) = 1 / 2 - 6 / 5 * η by ring] at h1
        exact h1
      have hlogB : Real.log T ^ B ≤ Kl * Real.log X ^ D := by
        rcases le_total 0 B with hB0 | hB0
        · have h1 : Real.log T ^ B ≤ Real.log X ^ B := Real.rpow_le_rpow hlogT0.le hlogTle hB0
          have h2 : Real.log X ^ B ≤ Real.log X ^ D :=
            Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
          have h3 : (1 : ℝ) * Real.log X ^ D ≤ Kl * Real.log X ^ D :=
            mul_le_mul_of_nonneg_right hKl1 (Real.rpow_nonneg hL0.le _)
          rw [one_mul] at h3
          exact h1.trans (h2.trans h3)
        · have hlog2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
          have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1 : Real.log T ^ B ≤ Real.log 2 ^ B := Real.rpow_le_rpow_of_nonpos h2pos hlog2 hB0
          have hD0 : D = 0 := by rw [hD]; exact max_eq_right hB0
          have h2 : Real.log 2 ^ B ≤ Kl := le_max_right _ _
          have h3 : Kl * Real.log X ^ D = Kl := by rw [hD0, Real.rpow_zero, mul_one]
          rw [h3]
          exact h1.trans h2
      rw [h65]
      have hstep : X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ ((6 : ℝ) / 5) * Real.log T ^ B) ≤
          K2 * Kl * Real.log X ^ D * X ^ (-(6 / 5 * η)) := by
        have hprod : K2 * T ^ ((6 : ℝ) / 5) * Real.log T ^ B ≤
            K2 * X ^ (1 / 2 - 6 / 5 * η) * (Kl * Real.log X ^ D) := by
          have h1 : K2 * T ^ ((6 : ℝ) / 5) ≤ K2 * X ^ (1 / 2 - 6 / 5 * η) :=
            mul_le_mul_of_nonneg_left hTpow hK2.le
          have h2 : Real.log T ^ B ≤ Kl * Real.log X ^ D := hlogB
          calc K2 * T ^ ((6 : ℝ) / 5) * Real.log T ^ B
              ≤ (K2 * X ^ (1 / 2 - 6 / 5 * η)) * (Kl * Real.log X ^ D) :=
                mul_le_mul h1 h2 (Real.rpow_nonneg hlogT0.le _) (by positivity)
            _ = K2 * X ^ (1 / 2 - 6 / 5 * η) * (Kl * Real.log X ^ D) := by ring
        have hstep2 := mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hX0.le (-(1 / 2 : ℝ)))
        refine hstep2.trans_eq ?_
        have hp : X ^ (-(1 / 2 : ℝ)) * X ^ (1 / 2 - 6 / 5 * η) = X ^ (-(6 / 5 * η)) := by
          rw [← Real.rpow_add hX0]
          ring_nf
        calc X ^ (-(1 / 2 : ℝ)) * (K2 * X ^ (1 / 2 - 6 / 5 * η) * (Kl * Real.log X ^ D))
            = K2 * Kl * Real.log X ^ D * (X ^ (-(1 / 2 : ℝ)) * X ^ (1 / 2 - 6 / 5 * η)) := by ring
          _ = K2 * Kl * Real.log X ^ D * X ^ (-(6 / 5 * η)) := by rw [hp]
      refine hstep.trans ?_
      have hB' : 3 * K2 * Kl * Real.log X ^ (D + C) * X ^ (-(6 / 5 * η)) ≤ 1 := by
        have hx : 0 < X ^ (6 / 5 * η) := Real.rpow_pos_of_pos hX0 _
        have hxinv : X ^ (-(6 / 5 * η)) = (X ^ (6 / 5 * η))⁻¹ := by
          rw [← Real.rpow_neg hX0.le]
        rw [hxinv, ← div_eq_mul_inv]
        exact (div_le_one hx).mpr hB
      have hsimp : Real.log X ^ (D + C) * Real.log X ^ (-C) = Real.log X ^ D := by
        rw [Real.rpow_add hL0]
        calc Real.log X ^ D * Real.log X ^ C * Real.log X ^ (-C)
            = Real.log X ^ D * (Real.log X ^ C * Real.log X ^ (-C)) := by ring
          _ = Real.log X ^ D * 1 := by rw [hcombine]
          _ = Real.log X ^ D := by ring
      have hm := mul_le_mul_of_nonneg_right hB' hLmC.le
      have hcalc : (3 * K2 * Kl * Real.log X ^ (D + C) * X ^ (-(6 / 5 * η))) * Real.log X ^ (-C) =
          3 * (K2 * Kl * Real.log X ^ D * X ^ (-(6 / 5 * η))) := by
        calc (3 * K2 * Kl * Real.log X ^ (D + C) * X ^ (-(6 / 5 * η))) * Real.log X ^ (-C)
            = 3 * K2 * Kl * X ^ (-(6 / 5 * η)) * (Real.log X ^ (D + C) * Real.log X ^ (-C)) := by ring
          _ = 3 * K2 * Kl * X ^ (-(6 / 5 * η)) * Real.log X ^ D := by rw [hsimp]
          _ = 3 * (K2 * Kl * Real.log X ^ D * X ^ (-(6 / 5 * η))) := by ring
      rw [hcalc, one_mul] at hm
      linarith [hm]
    have ht3 : Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η *
        (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
          Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)))))) ≤ (1 / 3) * Real.log X ^ (-C) := by
      have hθ3 : (0 : ℝ) ≤ 6 / 5 * η * c := by positivity
      have hlogB : Real.log T ^ B ≤ Kl * Real.log X ^ D := wuHuxS_logT_pow_le B T X hT2 hL1 hTleX
      have hXpow : X ^ (-(12 / 5 * η * (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
          Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3))))) ≤
          Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) := by
        have hδ : (6 / 5 * η * c) * Real.log X ^ (-(2 / 3 : ℝ)) *
            Real.log (Real.log X) ^ (-(1 / 3 : ℝ)) ≤ 12 / 5 * η *
              (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
                Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3))) :=
          wuHuxS_delta_bound η c T X hη hc hX3 hL2 hT2 hTleX
        have hstep1 : X ^ (-(12 / 5 * η * (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
            Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3))))) ≤
            X ^ (-((6 / 5 * η * c) * Real.log X ^ (-(2 / 3 : ℝ)) *
              Real.log (Real.log X) ^ (-(1 / 3 : ℝ)))) := by
          apply Real.rpow_le_rpow_of_exponent_le hX1
          linarith
        have hp : Real.log X ^ (-(2 / 3 : ℝ)) * Real.log X = Real.log X ^ ((1 : ℝ) / 3) := by
          have h3 : Real.log X ^ ((1 : ℝ) / 3) = Real.log X ^ (-(2 / 3 : ℝ) + 1) := by
            rw [show -(2 / 3 : ℝ) + 1 = 1 / 3 by norm_num]
          rw [h3, Real.rpow_add hL0, Real.rpow_one]
        have hll13 : Real.log (Real.log X) ^ ((1 : ℝ) / 3) ≤ Real.log X ^ ((1 : ℝ) / 18) := by
          have h := Real.rpow_le_rpow hll0.le hLogLe (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rwa [← Real.rpow_mul hL0.le, show (1 / 6 : ℝ) * (1 / 3) = 1 / 18 by norm_num] at h
        have hge : Real.log X ^ ((5 : ℝ) / 18) ≤
            Real.log X ^ ((1 : ℝ) / 3) * Real.log (Real.log X) ^ (-(1 / 3 : ℝ)) := by
          rw [Real.rpow_neg hll0.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hll0 _)]
          calc Real.log X ^ ((5 : ℝ) / 18) * Real.log (Real.log X) ^ ((1 : ℝ) / 3)
              ≤ Real.log X ^ ((5 : ℝ) / 18) * Real.log X ^ ((1 : ℝ) / 18) :=
                mul_le_mul_of_nonneg_left hll13 (Real.rpow_nonneg hL0.le _)
            _ = Real.log X ^ ((1 : ℝ) / 3) := by
                rw [← Real.rpow_add hL0]
                norm_num
        have harg : (6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18) ≤
            ((6 / 5 * η * c) * Real.log X ^ (-(2 / 3 : ℝ)) *
              Real.log (Real.log X) ^ (-(1 / 3 : ℝ))) * Real.log X := by
          have h1 := mul_le_mul_of_nonneg_left hge hθ3
          have h2 : (6 / 5 * η * c) * (Real.log X ^ ((1 : ℝ) / 3) *
              Real.log (Real.log X) ^ (-(1 / 3 : ℝ))) =
              ((6 / 5 * η * c) * Real.log X ^ (-(2 / 3 : ℝ)) *
                Real.log (Real.log X) ^ (-(1 / 3 : ℝ))) * Real.log X := by
            calc (6 / 5 * η * c) * (Real.log X ^ ((1 : ℝ) / 3) *
                  Real.log (Real.log X) ^ (-(1 / 3 : ℝ)))
                = (6 / 5 * η * c) * (Real.log X ^ (-(2 / 3 : ℝ)) * Real.log X) *
                    Real.log (Real.log X) ^ (-(1 / 3 : ℝ)) := by
                  rw [hp]
                  ring
              _ = ((6 / 5 * η * c) * Real.log X ^ (-(2 / 3 : ℝ)) *
                    Real.log (Real.log X) ^ (-(1 / 3 : ℝ))) * Real.log X := by ring
          rw [← h2]
          exact h1
        have heq : X ^ (-((6 / 5 * η * c) * Real.log X ^ (-(2 / 3 : ℝ)) *
            Real.log (Real.log X) ^ (-(1 / 3 : ℝ)))) =
            Real.exp (-(((6 / 5 * η * c) * Real.log X ^ (-(2 / 3 : ℝ)) *
              Real.log (Real.log X) ^ (-(1 / 3 : ℝ))) * Real.log X)) := by
          rw [Real.rpow_def_of_pos hX0]
          congr 1
          ring
        refine hstep1.trans (heq.le.trans ?_)
        apply Real.exp_le_exp.mpr
        linarith [harg]
      have hfirst : Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η *
          (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
            Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3))))))
          ≤ K2 * Kl * Real.log X ^ (D + 1) *
            Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) := by
        have h1 : K2 * Real.log T ^ B ≤ K2 * (Kl * Real.log X ^ D) :=
          mul_le_mul_of_nonneg_left hlogB hK2.le
        have hb0 : (0 : ℝ) ≤ X ^ (-(12 / 5 * η * (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
            Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3))))) := Real.rpow_nonneg hX0.le _
        have ha' : (0 : ℝ) ≤ K2 * (Kl * Real.log X ^ D) :=
          mul_nonneg hK2.le (mul_nonneg hKl0.le (Real.rpow_nonneg hL0.le _))
        have hbr : K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
            Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3))))) ≤
            K2 * (Kl * Real.log X ^ D) * Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) := by
          calc K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
              Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)))))
              ≤ (K2 * (Kl * Real.log X ^ D)) *
                Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) :=
                mul_le_mul h1 hXpow hb0 ha'
            _ = K2 * (Kl * Real.log X ^ D) *
                Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) := by ring
        have hLL : Real.log X * (K2 * (Kl * Real.log X ^ D) *
            Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18)))) =
            K2 * Kl * Real.log X ^ (D + 1) *
              Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) := by
          have hp : Real.log X * Real.log X ^ D = Real.log X ^ (D + 1) := by
            have h3 : Real.log X ^ (D + 1) = Real.log X ^ (1 + D) := by
              rw [show D + 1 = 1 + D by ring]
            rw [h3, Real.rpow_add hL0, Real.rpow_one]
          rw [← hp]
          ring
        calc Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
              Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3))))))
            ≤ Real.log X * (K2 * (Kl * Real.log X ^ D) *
                Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18)))) :=
              mul_le_mul_of_nonneg_left hbr hL0.le
          _ = K2 * Kl * Real.log X ^ (D + 1) *
              Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) := hLL
      refine hfirst.trans ?_
      have hden : 0 < Real.exp ((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18)) := Real.exp_pos _
      have hdiv : 3 * K2 * Kl * Real.log X ^ (D + 1 + C) /
          Real.exp ((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18)) ≤ 1 :=
        (div_le_one hden).mpr hCx
      have hm := mul_le_mul_of_nonneg_right hdiv hLmC.le
      have hsplit : Real.log X ^ (D + 1 + C) * Real.log X ^ (-C) = Real.log X ^ (D + 1) := by
        rw [Real.rpow_add hL0]
        calc Real.log X ^ (D + 1) * Real.log X ^ C * Real.log X ^ (-C)
            = Real.log X ^ (D + 1) * (Real.log X ^ C * Real.log X ^ (-C)) := by ring
          _ = Real.log X ^ (D + 1) * 1 := by rw [hcombine]
          _ = Real.log X ^ (D + 1) := by ring
      have hcalc : (3 * K2 * Kl * Real.log X ^ (D + 1 + C) /
            Real.exp ((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) * Real.log X ^ (-C) =
          3 * (K2 * Kl * Real.log X ^ (D + 1) *
            Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18)))) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
        calc (3 * K2 * Kl * Real.log X ^ (D + 1 + C) *
              Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18)))) * Real.log X ^ (-C)
            = 3 * K2 * Kl * Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) *
                (Real.log X ^ (D + 1 + C) * Real.log X ^ (-C)) := by ring
          _ = 3 * K2 * Kl * Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18))) *
                Real.log X ^ (D + 1) := by rw [hsplit]
          _ = 3 * (K2 * Kl * Real.log X ^ (D + 1) *
                Real.exp (-((6 / 5 * η * c) * Real.log X ^ ((5 : ℝ) / 18)))) := by ring
      rw [hcalc, one_mul] at hm
      linarith [hm]
    have hsum : (1 / 3) * Real.log X ^ (-C) + (1 / 3) * Real.log X ^ (-C) +
        (1 / 3) * Real.log X ^ (-C) = Real.log X ^ (-C) := by ring
    have hfin : 1 / Real.log X ^ C = Real.log X ^ (-C) := by
      rw [Real.rpow_neg hL0.le, one_div]
    rw [hfin]
    linarith [ht1, ht2, ht3, hsum]
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 hkey
  exact ⟨max X0 3, fun X hX => hX0 X (le_trans (le_max_left _ _) hX)⟩


/-- The exact statement of `leaf_wuHux_zero_sum`, Huxley 1972 page 164, with K = 1: the zeros
with beta < 1/2 by `wuHuxS_low_le` and `leaf_wuHux_zero_count`, those with beta >= 1/2 by
`wuHuxS_layer`, `leaf_wuHux_density` at sigma = 1/2 and `wuHuxS_integral` with the
cutoff `wuHuxS_cutoff` from `leaf_wuHux_zero_free`, and the three terms by
`leaf_wuHuxS_asymptotic`. CONDITIONAL ON those LEAFs. -/
theorem wuHux_zero_sum_of_split : type_of% leaf_wuHux_zero_sum := by
  intro η C hη hC
  obtain ⟨K0, hK0, ZC⟩ := leaf_wuHux_zero_count
  obtain ⟨K2, B, hK2, DEN⟩ := leaf_wuHux_density
  obtain ⟨c, hc, ZF⟩ := leaf_wuHux_zero_free
  obtain ⟨X0, E⟩ := leaf_wuHuxS_asymptotic η C K0 K2 B c hη hC hK0 hK2 hc
  refine ⟨1, one_pos, max X0 2, fun X hX T hT hTX => ?_⟩
  have hX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hX2 : (2 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hX1 : (1 : ℝ) < X := by linarith
  have hlx : 0 < Real.log X := Real.log_pos hX1
  have h3 : (1 : ℝ) < Real.log (T + 3) := by
    have : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    exact lt_of_lt_of_le this (Real.log_le_log (by norm_num) (by linarith))
  have hll : 0 < Real.log (Real.log (T + 3)) := Real.log_pos h3
  have hδ : 0 < c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) := by positivity
  have hXh : 0 ≤ X ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hlow := (wuHuxS_low_le X T hX1.le).trans (mul_le_mul_of_nonneg_left (ZC T hT) hXh)
  have hhalf := mul_le_mul_of_nonneg_left (DEN T (1 / 2) hT le_rfl (by norm_num)) hXh
  have hint := wuHuxS_integral
    (fun σ => ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) X T η K2 B _ hX1 hT hTX hη hK2.le hδ
    (fun σ h1 h2 => DEN T σ hT h1 h2) (fun σ hσ => wuHuxS_cutoff c hc ZF T σ hσ)
  beta_reduce at hint
  have hint' := mul_le_mul_of_nonneg_left hint hlx.le
  have hE := E X hX0 T hT hTX
  rw [← Finset.sum_filter_add_sum_filter_not (wuHux_zeros_finite T).toFinset
    (fun ρ => 1 / 2 ≤ ρ.re), wuHuxS_layer X T (by linarith)]
  linarith

#print axioms wuHuxS_low_le
#print axioms wuHuxS_cutoff
#print axioms wuHuxS_layer
#print axioms wuHuxS_integral
#print axioms wuHux_zero_sum_of_split
#print axioms leaf_wuHuxS_asymptotic

end LeanLab.Cai2002
