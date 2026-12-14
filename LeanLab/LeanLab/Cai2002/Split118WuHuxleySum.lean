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
  sorry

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

end LeanLab.Cai2002
