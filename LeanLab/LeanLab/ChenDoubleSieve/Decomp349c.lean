import LeanLab.ChenDoubleSieve.Decomp349cRiemann4BoundaryAux_z5k8p
import LeanLab.ChenDoubleSieve.Decomp349b
import LeanLab.ChenDoubleSieve.Decomp367d

/-!
Supply split for the refined upper bounds in Wu 2004.
Source: https://arxiv.org/pdf/0705.1652, page 41 equation 10.12.
The first prime cutoff and the Buchstab argument are retained in finite sums.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- The improved switched weight below the one tenth first prime cutoff. -/
def refinedWeight (N p : ℕ) : ℝ :=
  if (p : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) then
    (36 / 5 : ℝ) / (1 - log p / log N) else 8

/-- The crossing prime pair domain for Upsilon nine. -/
def refinedPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  Wu08Sum.P2 N (fun p q => (N : ℝ) ^ kappa1 ≤ p ∧
    (p : ℝ) < (N : ℝ) ^ sigma1 ∧ (N : ℝ) ^ sigma1 ≤ q ∧
    (q : ℝ) < sqrt ((N : ℝ) / p))

/-- The two actual ordered four prime domains from Upsilon thirteen and fourteen. -/
def refinedQuads (N : ℕ) (i : Fin 12) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Wu08Sum.P4 N (fun p q r s => (N : ℝ) ^ kappa1 ≤ p ∧ p < q ∧ q < r ∧
    (if i = 10 then r < s ∧ (s : ℝ) < (N : ℝ) ^ kappa2 else
      (r : ℝ) < (N : ℝ) ^ kappa2 ∧ (N : ℝ) ^ kappa2 ≤ s ∧
        (s : ℝ) < (N : ℝ) ^ (1 / 2 - 2 * kappa1) / r))

/-- The four forced prime product, embedded in the reals. -/
def quadProduct (q : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  (q.1 : ℝ) * q.2.1 * q.2.2.1 * q.2.2.2

/-- The finite refined main sum, before prime partial summation.
The pair coordinate uses the remaining prime logarithm.
The quadruple coordinates use the second prime logarithm and Buchstab factor. -/
def refinedSum (ω : ℝ → ℝ) (N : ℕ) (i : Fin 12) : ℝ :=
  if i = 8 then
    ∑ q ∈ refinedPairs N, refinedWeight N q.1 /
      (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
  else
    ∑ q ∈ refinedQuads N i, refinedWeight N q.1 *
      ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
        (quadProduct q * log q.2.1)

/-- The finite refined main term for equation 10.12. -/
def refinedMain (ω : ℝ → ℝ) (N : ℕ) (i : Fin 12) : ℝ :=
  CN N * N / log N * refinedSum ω N i

/-- Wu 2004 page 39 equation 10.5 and page 41 equation 10.12, prime partial
summation in two variables, from `PrimeRiemannCore.prc_region_riemann_of_sandwich`. -/
private theorem pt_prime_region_riemann_z5k8p {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (S : ℕ → Finset (ℕ × ℕ))
    (hclosed : ∀ᶠ N : ℕ in atTop, ∀ q ∈ S N, q.1.Prime ∧ q.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2 : ℝ) / log N ∈ Icc (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)))
    (hopen : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ × ℕ, q.1.Prime → q.2.Prime → q.1 < N → q.2 < N →
      q.1.Coprime N → q.2.Coprime N →
      log (q.1 : ℝ) / log N ∈ Ioo a b →
      log (q.2 : ℝ) / log N ∈ Ioo (lo (log (q.1 : ℝ) / log N)) (hi (log (q.1 : ℝ) / log N)) →
      q ∈ S N) :
    Tendsto (fun N : ℕ => ∑ q ∈ S N,
      g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) / ((q.1 : ℝ) * q.2)) atTop
      (𝓝 (∫ t in a..b, ∫ u in lo t..hi t, g (t, u) / (t * u))) := by
  refine PrimeRiemannCore.prc_region_riemann_of_sandwich ha hab hb1 hlo hhi hlo0 hlohi
    hhi1 hg S ?_ ?_
  · filter_upwards [hclosed, eventually_ge_atTop 2] with N hN h2 q hq
    obtain ⟨p1, p2, ht, hu⟩ := hN q hq
    exact PrimeRiemannCore.prc_mem_closed hb1 hhi1 h2 p1 p2 ht hu
  · filter_upwards [hopen] with N hN q hq
    simp only [PrimeRiemannCore.prcOpen, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hq
    obtain ⟨⟨h1, h2⟩, p1, p2, c1, c2, ht, hu⟩ := hq
    exact hN q p1 p2 h1 h2 c1 c2 ht hu

/-- Partial fractions: the integral of 1 over u times c minus u from s to c/2 is
log of c minus s over s, divided by c. -/
private theorem pt_inner_integral_z5k8p {c s : ℝ} (hs : 0 < s) (hsc : s ≤ c / 2) :
    ∫ u in s..c / 2, 1 / ((c - u) * u) = log ((c - s) / s) / c := by
  have hc : 0 < c := by linarith
  have key : ∀ u ∈ uIcc s (c / 2), 1 / ((c - u) * u) = (1 / c) * (u⁻¹ + (c - u)⁻¹) := by
    intro u hu
    rw [uIcc_of_le hsc] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hcu : 0 < c - u := by linarith [hu.2]
    field_simp
    ring
  have hi1 : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume s (c / 2) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ continuousOn_id
    intro u hu
    rw [uIcc_of_le hsc] at hu
    exact (by linarith [hu.1] : (0:ℝ) < u).ne'
  have hi2 : IntervalIntegrable (fun u : ℝ => (c - u)⁻¹) MeasureTheory.volume s (c / 2) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro u hu
    rw [uIcc_of_le hsc] at hu
    exact (by linarith [hu.2] : (0:ℝ) < c - u).ne'
  have h1 : ∫ u in s..c / 2, u⁻¹ = log ((c / 2) / s) := integral_inv_of_pos hs (by linarith)
  have h2 : ∫ u in s..c / 2, (c - u)⁻¹ = log ((c - s) / (c - c / 2)) := by
    have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) c (a := s) (b := c / 2)
    rw [this]
    exact integral_inv_of_pos (by linarith) (by linarith)
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi1 hi2, h1, h2,
    ← log_mul (by positivity) (by have : 0 < c - s := by linarith
                                  have : 0 < c - c / 2 := by linarith
                                  positivity)]
  rw [one_div_mul_eq_div]
  have hcc : c - c / 2 ≠ 0 := by
    have : 0 < c - c / 2 := by linarith
    exact this.ne'
  congr 2
  field_simp
  ring

/-- The inner integral of Wu page 41 in the coordinates of the F9 integrand:
for t below 1 minus 2 sigma1, the u integral from sigma1 to 1 minus t over 2 of
1 over 1 minus t minus u, times t u, is log of 1/sigma1 minus 1 minus t/sigma1
divided by t times 1 minus t. -/
private theorem pt_inner_F9_z5k8p {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 - 2 * sigma1) (K : ℝ) :
    ∫ u in sigma1..(1 - t) / 2, K / (1 - t - u) / (t * u) =
      K * log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)) := by
  have hs : (0 : ℝ) < sigma1 := by norm_num [sigma1]
  have hsc : sigma1 ≤ (1 - t) / 2 := by linarith
  have h := pt_inner_integral_z5k8p (c := 1 - t) hs hsc
  have hfun : (fun u : ℝ => K / (1 - t - u) / (t * u)) =
      fun u => (K / t) * (1 / ((1 - t - u) * u)) := by
    funext u
    simp only [div_eq_mul_inv, mul_inv, one_mul]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, h]
  have h1t : (1 : ℝ) - t ≠ 0 := by
    have : (0 : ℝ) < 1 - t := by linarith
    exact this.ne'
  rw [show (1 - t - sigma1) / sigma1 = 1 / sigma1 - 1 - t / sigma1 by field_simp; ring]
  field_simp

/-! ## Coordinate translations, N at least 2 -/

private theorem pt_rpow_le_iff_z5k8p {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (N : ℝ) ^ σ ≤ p ↔ σ ≤ log (p : ℝ) / log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ hL, rpow_def_of_pos hN0, ← le_log_iff_exp_le hp0, mul_comm]

private theorem pt_lt_rpow_iff_z5k8p {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) < (N : ℝ) ^ σ ↔ log (p : ℝ) / log N < σ := by
  rw [← not_le, pt_rpow_le_iff_z5k8p hN hp σ, not_le]

private theorem pt_le_rpow_iff_z5k8p {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) ≤ (N : ℝ) ^ σ ↔ log (p : ℝ) / log N ≤ σ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hL, rpow_def_of_pos hN0, ← log_le_iff_le_exp hp0, mul_comm]

private theorem pt_lt_sqrt_iff_z5k8p {N p q : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (hq : 0 < q) :
    (q : ℝ) < sqrt ((N : ℝ) / p) ↔
      log (q : ℝ) / log N < (1 - log (p : ℝ) / log N) / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [lt_sqrt hq0.le, lt_div_iff₀ hp0, ← log_lt_log_iff (by positivity) hN0,
    log_mul (by positivity) hp0.ne', log_pow]
  rw [show (1 - log (p : ℝ) / log N) / 2 = (log N - log p) / (2 * log N) by
    field_simp]
  rw [lt_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
  push_cast
  constructor <;> intro h <;> nlinarith

/-- Membership in `refinedPairs` in the coordinates t and u. -/
private theorem pt_mem_refinedPairs_z5k8p {N : ℕ} (hN : 2 ≤ N) (q : ℕ × ℕ) :
    q ∈ refinedPairs N ↔ q.1 < N ∧ q.2 < N ∧ q.1.Prime ∧ q.2.Prime ∧
      q.1.Coprime N ∧ q.2.Coprime N ∧
      kappa1 ≤ log (q.1 : ℝ) / log N ∧ log (q.1 : ℝ) / log N < sigma1 ∧
      sigma1 ≤ log (q.2 : ℝ) / log N ∧
      log (q.2 : ℝ) / log N < (1 - log (q.1 : ℝ) / log N) / 2 := by
  unfold refinedPairs Wu08Sum.P2
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, hq, hc1, hc2, a1, a2, a3, a4⟩
    have hp0 := hp.pos
    have hq0 := hq.pos
    exact ⟨h1, h2, hp, hq, hc1, hc2, (pt_rpow_le_iff_z5k8p hN hp0 _).1 a1,
      (pt_lt_rpow_iff_z5k8p hN hp0 _).1 a2, (pt_rpow_le_iff_z5k8p hN hq0 _).1 a3,
      (pt_lt_sqrt_iff_z5k8p hN hp0 hq0).1 a4⟩
  · rintro ⟨h1, h2, hp, hq, hc1, hc2, a1, a2, a3, a4⟩
    have hp0 := hp.pos
    have hq0 := hq.pos
    exact ⟨⟨h1, h2⟩, hp, hq, hc1, hc2, (pt_rpow_le_iff_z5k8p hN hp0 _).2 a1,
      (pt_lt_rpow_iff_z5k8p hN hp0 _).2 a2, (pt_rpow_le_iff_z5k8p hN hq0 _).2 a3,
      (pt_lt_sqrt_iff_z5k8p hN hp0 hq0).2 a4⟩

/-- The summand identity: log N over p q log of N over p q is 1 over p q times
1 minus t minus u. -/
private theorem pt_summand_z5k8p {N : ℕ} (hN : 2 ≤ N) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (w : ℝ) :
    log N * (w / (((p : ℝ) * q) * log ((N : ℝ) / ((p : ℝ) * q)))) =
      w / (1 - log (p : ℝ) / log N - log (q : ℝ) / log N) / ((p : ℝ) * q) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [log_div hN0.ne' (by positivity), log_mul hp0.ne' hq0.ne']
  rw [show 1 - log (p : ℝ) / log N - log (q : ℝ) / log N =
    (log N - log p - log q) / log N by field_simp]
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Statement identical to `pair_low_tendsto`, Wu 2004 page 41 equation 10.12, F9
first integral, proved from the coprime two variable prime Riemann sum `pt_prime_region_riemann_z5k8p` below. -/
private theorem pair_low_tendsto_proved_z5k8p :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
      atTop (𝓝 (36 / 5 * ∫ t in kappa1..(1 / 10 : ℝ),
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t) ^ 2))) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hab : kappa1 ≤ (1 / 10 : ℝ) := by norm_num [kappa1]
  have hs0 : (0 : ℝ) < sigma1 := by norm_num [sigma1]
  have hs1 : (1 / 10 : ℝ) < sigma1 := by norm_num [sigma1]
  have hst : (1 / 10 : ℝ) ≤ 1 - 2 * sigma1 := by norm_num [sigma1]
  let g : ℝ × ℝ → ℝ := fun x => 36 / 5 / (1 - x.1) / (1 - x.1 - x.2)
  have hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc kappa1 (1 / 10) ∧
      x.2 ∈ Icc ((fun _ => sigma1) x.1) ((fun t : ℝ => (1 - t) / 2) x.1)} := by
    apply ContinuousOn.div
    · apply ContinuousOn.div continuousOn_const
      · exact (continuousOn_const.sub continuous_fst.continuousOn)
      · intro x hx
        have := hx.1.2
        linarith
    · exact (continuousOn_const.sub continuous_fst.continuousOn).sub continuous_snd.continuousOn
    · intro x hx
      have h1 := hx.1.2
      have h2 := hx.2.2
      try simp only at h1 h2
      linarith
  have hR := pt_prime_region_riemann_z5k8p (a := kappa1) (b := 1 / 10) (lo := fun _ => sigma1)
    (hi := fun t => (1 - t) / 2) (g := g) hk hab (by norm_num) continuousOn_const
    ((continuousOn_const.sub continuousOn_id).div_const 2)
    (fun _ _ => hs0) (fun t ht => by linarith [ht.2])
    (fun t ht => by linarith [ht.1]) hg
    (fun N => (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, pt_mem_refinedPairs_z5k8p hN] at hq
      obtain ⟨⟨_, _, hp, hq', _, _, a1, _, a3, a4⟩, h10⟩ := hq
      exact ⟨hp, hq', ⟨a1, (pt_le_rpow_iff_z5k8p hN hp.pos _).1 h10⟩, ⟨a3, a4.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp hq h1 h2 hc1 hc2 ht hu
      rw [Finset.mem_filter, pt_mem_refinedPairs_z5k8p hN]
      exact ⟨⟨h1, h2, hp, hq, hc1, hc2, ht.1.le, by linarith [ht.2], hu.1.le, hu.2⟩,
        (pt_le_rpow_iff_z5k8p hN hp.pos _).2 ht.2.le⟩)
  have hI : (∫ t in kappa1..(1 / 10 : ℝ), ∫ u in (fun _ => sigma1) t..(fun t : ℝ => (1 - t) / 2) t,
      g (t, u) / (t * u)) = 36 / 5 * ∫ t in kappa1..(1 / 10 : ℝ),
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : (1 : ℝ) - t ≠ 0 := by
      have : (0 : ℝ) < 1 - t := by linarith [ht.2]
      exact this.ne'
    simp only [g]
    rw [pt_inner_F9_z5k8p ht0 (by linarith [ht.2])]
    field_simp
  rw [hI] at hR
  refine hR.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq2 := hq
  rw [Finset.mem_filter, pt_mem_refinedPairs_z5k8p hN] at hq2
  obtain ⟨⟨_, _, hp, hq', _⟩, h10⟩ := hq2
  unfold refinedWeight
  rw [if_pos h10, pt_summand_z5k8p hN _ _ hp.pos hq'.pos]

/-- Statement identical to `pair_high_tendsto`, Wu 2004 page 41 equation 10.12, F9
second integral, proved from the coprime two variable prime Riemann sum `pt_prime_region_riemann_z5k8p` below. -/
private theorem pair_high_tendsto_proved_z5k8p :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
      atTop (𝓝 (8 * ∫ t in (1 / 10 : ℝ)..sigma1,
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)))) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have hs0 : (0 : ℝ) < sigma1 := by norm_num [sigma1]
  have hs1 : (1 / 10 : ℝ) ≤ sigma1 := by norm_num [sigma1]
  have hst : sigma1 ≤ 1 - 2 * sigma1 := by norm_num [sigma1]
  let g : ℝ × ℝ → ℝ := fun x => 8 / (1 - x.1 - x.2)
  have hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc (1 / 10) sigma1 ∧
      x.2 ∈ Icc ((fun _ => sigma1) x.1) ((fun t : ℝ => (1 - t) / 2) x.1)} := by
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_const.sub continuous_fst.continuousOn).sub continuous_snd.continuousOn
    · intro x hx
      have h1 := hx.1.2
      have h2 := hx.2.2
      try simp only at h1 h2
      linarith
  have hR := pt_prime_region_riemann_z5k8p (a := 1 / 10) (b := sigma1) (lo := fun _ => sigma1)
    (hi := fun t => (1 - t) / 2) (g := g) (by norm_num) hs1 (by norm_num [sigma1])
    continuousOn_const ((continuousOn_const.sub continuousOn_id).div_const 2)
    (fun _ _ => hs0) (fun t ht => by linarith [ht.2])
    (fun t ht => by linarith [ht.1]) hg
    (fun N => (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, pt_mem_refinedPairs_z5k8p hN] at hq
      obtain ⟨⟨_, _, hp, hq', _, _, _, a2, a3, a4⟩, h10⟩ := hq
      rw [pt_le_rpow_iff_z5k8p hN hp.pos, not_le] at h10
      exact ⟨hp, hq', ⟨h10.le, a2.le⟩, ⟨a3, a4.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp hq h1 h2 hc1 hc2 ht hu
      rw [Finset.mem_filter, pt_mem_refinedPairs_z5k8p hN, pt_le_rpow_iff_z5k8p hN hp.pos, not_le]
      exact ⟨⟨h1, h2, hp, hq, hc1, hc2, by linarith [ht.1], ht.2, hu.1.le, hu.2⟩, ht.1⟩)
  have hI : (∫ t in (1 / 10 : ℝ)..sigma1, ∫ u in (fun _ => sigma1) t..(fun t : ℝ => (1 - t) / 2) t,
      g (t, u) / (t * u)) = 8 * ∫ t in (1 / 10 : ℝ)..sigma1,
        log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs1] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [g]
    rw [pt_inner_F9_z5k8p ht0 (by linarith [ht.2])]
    ring
  rw [hI] at hR
  refine hR.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq2 := hq
  rw [Finset.mem_filter, pt_mem_refinedPairs_z5k8p hN] at hq2
  obtain ⟨⟨_, _, hp, hq', _⟩, h10⟩ := hq2
  unfold refinedWeight
  rw [if_neg h10, pt_summand_z5k8p hN _ _ hp.pos hq'.pos]

theorem qt_rpow_le_iff_z5k8p {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (N : ℝ) ^ σ ≤ p ↔ σ ≤ log (p : ℝ) / log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ hL, rpow_def_of_pos hN0, ← le_log_iff_exp_le hp0, mul_comm]

theorem qt_lt_rpow_iff_z5k8p {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) < (N : ℝ) ^ σ ↔ log (p : ℝ) / log N < σ := by
  rw [← not_le, qt_rpow_le_iff_z5k8p hN hp σ, not_le]

theorem qt_le_rpow_iff_z5k8p {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) ≤ (N : ℝ) ^ σ ↔ log (p : ℝ) / log N ≤ σ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hL, rpow_def_of_pos hN0, ← log_le_iff_le_exp hp0, mul_comm]

theorem qt_lt_iff_z5k8p {N p q : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (hq : 0 < q) :
    p < q ↔ log (p : ℝ) / log N < log (q : ℝ) / log N := by
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff_of_pos_right hL, log_lt_log_iff hp0 hq0, Nat.cast_lt]

theorem qt_lt_rpow_div_iff_z5k8p {N r s : ℕ} (hN : 2 ≤ N) (hr : 0 < r) (hs : 0 < s) (σ : ℝ) :
    (s : ℝ) < (N : ℝ) ^ σ / r ↔ log (s : ℝ) / log N < σ - log (r : ℝ) / log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [lt_div_iff₀ hr0, ← log_lt_log_iff (by positivity) (by positivity),
    log_mul hs0.ne' hr0.ne', log_rpow hN0, lt_sub_iff_add_lt, ← add_div,
    div_lt_iff₀ hL]

/-- Membership in the F13 domain `refinedQuads N 10` in the coordinates t_i. -/
theorem qt_mem10_z5k8p {N : ℕ} (hN : 2 ≤ N) (q : ℕ × ℕ × ℕ × ℕ) :
    q ∈ refinedQuads N 10 ↔ (q.1 < N ∧ q.2.1 < N ∧ q.2.2.1 < N ∧ q.2.2.2 < N) ∧
      (q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime) ∧
      (q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N) ∧
      kappa1 ≤ log (q.1 : ℝ) / log N ∧
      log (q.1 : ℝ) / log N < log (q.2.1 : ℝ) / log N ∧
      log (q.2.1 : ℝ) / log N < log (q.2.2.1 : ℝ) / log N ∧
      log (q.2.2.1 : ℝ) / log N < log (q.2.2.2 : ℝ) / log N ∧
      log (q.2.2.2 : ℝ) / log N < kappa2 := by
  unfold refinedQuads Wu08Sum.P4
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, ite_true]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, p1, p2, p3, p4, c1, c2, c3, c4, a1, a2, a3, a4, a5⟩
    exact ⟨⟨h1, h2, h3, h4⟩, ⟨p1, p2, p3, p4⟩, ⟨c1, c2, c3, c4⟩,
      (qt_rpow_le_iff_z5k8p hN p1.pos _).1 a1, (qt_lt_iff_z5k8p hN p1.pos p2.pos).1 a2,
      (qt_lt_iff_z5k8p hN p2.pos p3.pos).1 a3, (qt_lt_iff_z5k8p hN p3.pos p4.pos).1 a4,
      (qt_lt_rpow_iff_z5k8p hN p4.pos _).1 a5⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨p1, p2, p3, p4⟩, ⟨c1, c2, c3, c4⟩, a1, a2, a3, a4, a5⟩
    exact ⟨⟨h1, h2, h3, h4⟩, p1, p2, p3, p4, c1, c2, c3, c4,
      (qt_rpow_le_iff_z5k8p hN p1.pos _).2 a1, (qt_lt_iff_z5k8p hN p1.pos p2.pos).2 a2,
      (qt_lt_iff_z5k8p hN p2.pos p3.pos).2 a3, (qt_lt_iff_z5k8p hN p3.pos p4.pos).2 a4,
      (qt_lt_rpow_iff_z5k8p hN p4.pos _).2 a5⟩

/-- Membership in the F14 domain `refinedQuads N 11` in the coordinates t_i. -/
theorem qt_mem11_z5k8p {N : ℕ} (hN : 2 ≤ N) (q : ℕ × ℕ × ℕ × ℕ) :
    q ∈ refinedQuads N 11 ↔ (q.1 < N ∧ q.2.1 < N ∧ q.2.2.1 < N ∧ q.2.2.2 < N) ∧
      (q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime) ∧
      (q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N) ∧
      kappa1 ≤ log (q.1 : ℝ) / log N ∧
      log (q.1 : ℝ) / log N < log (q.2.1 : ℝ) / log N ∧
      log (q.2.1 : ℝ) / log N < log (q.2.2.1 : ℝ) / log N ∧
      log (q.2.2.1 : ℝ) / log N < kappa2 ∧
      kappa2 ≤ log (q.2.2.2 : ℝ) / log N ∧
      log (q.2.2.2 : ℝ) / log N < 1 / 2 - 2 * kappa1 - log (q.2.2.1 : ℝ) / log N := by
  unfold refinedQuads Wu08Sum.P4
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    show (11 : Fin 12) ≠ 10 by decide, if_false]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, p1, p2, p3, p4, c1, c2, c3, c4, a1, a2, a3, a4, a5, a6⟩
    exact ⟨⟨h1, h2, h3, h4⟩, ⟨p1, p2, p3, p4⟩, ⟨c1, c2, c3, c4⟩,
      (qt_rpow_le_iff_z5k8p hN p1.pos _).1 a1, (qt_lt_iff_z5k8p hN p1.pos p2.pos).1 a2,
      (qt_lt_iff_z5k8p hN p2.pos p3.pos).1 a3, (qt_lt_rpow_iff_z5k8p hN p3.pos _).1 a4,
      (qt_rpow_le_iff_z5k8p hN p4.pos _).1 a5, (qt_lt_rpow_div_iff_z5k8p hN p3.pos p4.pos _).1 a6⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨p1, p2, p3, p4⟩, ⟨c1, c2, c3, c4⟩, a1, a2, a3, a4, a5, a6⟩
    exact ⟨⟨h1, h2, h3, h4⟩, p1, p2, p3, p4, c1, c2, c3, c4,
      (qt_rpow_le_iff_z5k8p hN p1.pos _).2 a1, (qt_lt_iff_z5k8p hN p1.pos p2.pos).2 a2,
      (qt_lt_iff_z5k8p hN p2.pos p3.pos).2 a3, (qt_lt_rpow_iff_z5k8p hN p3.pos _).2 a4,
      (qt_rpow_le_iff_z5k8p hN p4.pos _).2 a5, (qt_lt_rpow_div_iff_z5k8p hN p3.pos p4.pos _).2 a6⟩

/-- The summand identity: with t_i equal log p_i over log N, log N times
w times omega of log of N over the product, over log p2, divided by the product
times log p2, equals w over t2 times omega of 1 minus the t_i over t2, divided by
the product. -/
theorem qt_summand_z5k8p {N : ℕ} (hN : 2 ≤ N) (q : ℕ × ℕ × ℕ × ℕ) (h1 : 0 < q.1)
    (h2 : 1 < q.2.1) (h3 : 0 < q.2.2.1) (h4 : 0 < q.2.2.2) (w : ℝ) (ω : ℝ → ℝ) :
    log N * (w * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
      (quadProduct q * log q.2.1)) =
    w / (log (q.2.1 : ℝ) / log N) *
      ω ((1 - log (q.1 : ℝ) / log N - log (q.2.1 : ℝ) / log N -
        log (q.2.2.1 : ℝ) / log N - log (q.2.2.2 : ℝ) / log N) /
        (log (q.2.1 : ℝ) / log N)) / quadProduct q := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have p1 : (0 : ℝ) < q.1 := by exact_mod_cast h1
  have p2 : (0 : ℝ) < q.2.1 := by exact_mod_cast (by omega : 0 < q.2.1)
  have p3 : (0 : ℝ) < q.2.2.1 := by exact_mod_cast h3
  have p4 : (0 : ℝ) < q.2.2.2 := by exact_mod_cast h4
  have hl2 : 0 < log (q.2.1 : ℝ) := log_pos (by exact_mod_cast h2)
  have harg : log ((N : ℝ) / quadProduct q) / log q.2.1 =
      (1 - log (q.1 : ℝ) / log N - log (q.2.1 : ℝ) / log N -
        log (q.2.2.1 : ℝ) / log N - log (q.2.2.2 : ℝ) / log N) /
        (log (q.2.1 : ℝ) / log N) := by
    unfold quadProduct
    rw [log_div hN0.ne' (by positivity), log_mul (by positivity) p4.ne',
      log_mul (by positivity) p3.ne', log_mul p1.ne' p2.ne']
    field_simp
    ring
  rw [harg]
  field_simp

/-! ## Algebra of the iterated integrals -/

/-- The LEAF's iterated integral with the weight c of t1 over t2 times the Buchstab
factor is c times t1 over the weight, times Wu's `fourfold` integrand form. -/
theorem qt_integral_eq_z5k8p (ω : ℝ → ℝ) (c : ℝ → ℝ) (a b : ℝ) (l2 h2 l3 h3 l4 h4 : ℝ → ℝ) :
    (∫ t1 in a..b, (∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, c t1 / t2 * ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) /
          t2) / t1) =
    ∫ t1 in a..b, c t1 * ((∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) /
          t2 ^ 2) / t1) := by
  refine intervalIntegral.integral_congr (fun t1 _ => ?_)
  try simp only
  have e2 : (∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, c t1 / t2 * ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) /
          t2) = c t1 * ∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) / t2 ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t2 _ => ?_)
    try simp only
    have e3 : (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, c t1 / t2 * ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3) =
        c t1 / t2 * ∫ t3 in l3 t2..h3 t2,
          (∫ t4 in l4 t3..h4 t3, ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) / t3 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t3 _ => ?_)
      try simp only
      have e4 : (∫ t4 in l4 t3..h4 t3, c t1 / t2 * ω ((1 - t1 - t2 - t3 - t4) / t2) / t4) =
          c t1 / t2 * ∫ t4 in l4 t3..h4 t3, ω ((1 - t1 - t2 - t3 - t4) / t2) / t4 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun t4 _ => ?_)
        try simp only
        ring
      rw [e4]
      ring
    rw [e3]
    ring
  rw [e2]
  ring

/-! ## Continuity of the weights, Wu Lemma 2.10 range -/

theorem qt_cont13_z5k8p (ω : ℝ → ℝ) (hω : IsBuchstab ω) (c : ℝ → ℝ) (a b : ℝ) (hc : ContinuousOn c (Icc a b))
    (ha : 0 < a) (hb : b ≤ kappa2) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => c x.1 / x.2.1 *
        ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1))
      {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (id x.1) ((fun _ => kappa2) x.1) ∧
      x.2.2.1 ∈ Icc (id x.2.1) ((fun _ => kappa2) x.2.1) ∧
      x.2.2.2 ∈ Icc (id x.2.2.1) ((fun _ => kappa2) x.2.2.1)} := by
  have hpos : ∀ x ∈ {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (id x.1) ((fun _ => kappa2) x.1) ∧
      x.2.2.1 ∈ Icc (id x.2.1) ((fun _ => kappa2) x.2.1) ∧
      x.2.2.2 ∈ Icc (id x.2.2.1) ((fun _ => kappa2) x.2.2.1)}, 0 < x.2.1 := by
    intro x hx
    obtain ⟨⟨a1, _⟩, ⟨a2, _⟩, _⟩ := hx
    simp only [id] at a2
    linarith
  apply ContinuousOn.mul
  · exact ContinuousOn.div (hc.comp (by fun_prop) (fun x hx => hx.1)) (by fun_prop)
      (fun x hx => (hpos x hx).ne')
  · refine hω.1.comp (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun x hx => (hpos x hx).ne')) ?_
    intro x hx
    have h0 := hpos x hx
    obtain ⟨⟨_, b1⟩, ⟨_, b2⟩, ⟨_, b3⟩, ⟨_, b4⟩⟩ := hx
    have := fourfold13_argument x.1 x.2.1 x.2.2.1 x.2.2.2 h0 (by linarith) b2 b3 b4
    rw [Set.mem_Ici]
    linarith

theorem qt_cont14_z5k8p (ω : ℝ → ℝ) (hω : IsBuchstab ω) (c : ℝ → ℝ) (a b : ℝ) (hc : ContinuousOn c (Icc a b))
    (ha : 0 < a) (hb : b ≤ kappa2) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => c x.1 / x.2.1 *
        ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1))
      {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (id x.1) ((fun _ => kappa2) x.1) ∧
      x.2.2.1 ∈ Icc (id x.2.1) ((fun _ => kappa2) x.2.1) ∧
      x.2.2.2 ∈ Icc ((fun _ => kappa2) x.2.2.1) ((fun t => 1 / 2 - 2 * kappa1 - t) x.2.2.1)} := by
  have hpos : ∀ x ∈ {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (id x.1) ((fun _ => kappa2) x.1) ∧
      x.2.2.1 ∈ Icc (id x.2.1) ((fun _ => kappa2) x.2.1) ∧
      x.2.2.2 ∈ Icc ((fun _ => kappa2) x.2.2.1) ((fun t => 1 / 2 - 2 * kappa1 - t) x.2.2.1)},
      0 < x.2.1 := by
    intro x hx
    obtain ⟨⟨a1, _⟩, ⟨a2, _⟩, _⟩ := hx
    simp only [id] at a2
    linarith
  apply ContinuousOn.mul
  · exact ContinuousOn.div (hc.comp (by fun_prop) (fun x hx => hx.1)) (by fun_prop)
      (fun x hx => (hpos x hx).ne')
  · refine hω.1.comp (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun x hx => (hpos x hx).ne')) ?_
    intro x hx
    have h0 := hpos x hx
    obtain ⟨⟨_, b1⟩, ⟨_, b2⟩, _, ⟨_, b4⟩⟩ := hx
    have := fourfold14_argument x.1 x.2.1 x.2.2.1 x.2.2.2 h0 (by linarith) b2 b4
    rw [Set.mem_Ici]
    linarith


/-- Wu 2004 page 39 equation 10.5 and page 41 equation 10.12, four variable prime
partial summation, proved from the closed Riemann sum and the boundary estimate. -/
private theorem qt_prime_region_riemann4_of_leaves_z5k8p {a b : ℝ} {l2 h2 l3 h3 l4 h4 : ℝ → ℝ}
    {g : ℝ × ℝ × ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hl2 : Continuous l2) (hh2 : Continuous h2) (hl3 : Continuous l3)
    (hh3 : Continuous h3) (hl4 : Continuous l4) (hh4 : Continuous h4)
    (hr2 : ∀ t1 ∈ Icc a b, 0 < l2 t1 ∧ l2 t1 ≤ h2 t1 ∧ h2 t1 ≤ 1)
    (hr3 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), 0 < l3 t2 ∧ l3 t2 ≤ h3 t2 ∧ h3 t2 ≤ 1)
    (hr4 : ∀ t1 ∈ Icc a b, ∀ t2 ∈ Icc (l2 t1) (h2 t1), ∀ t3 ∈ Icc (l3 t2) (h3 t2),
      0 < l4 t3 ∧ l4 t3 ≤ h4 t3 ∧ h4 t3 ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Icc a b ∧
      x.2.1 ∈ Icc (l2 x.1) (h2 x.1) ∧ x.2.2.1 ∈ Icc (l3 x.2.1) (h3 x.2.1) ∧
      x.2.2.2 ∈ Icc (l4 x.2.2.1) (h4 x.2.2.1)})
    (S : ℕ → Finset (ℕ × ℕ × ℕ × ℕ))
    (hclosed : ∀ᶠ N : ℕ in atTop, ∀ q ∈ S N, q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧
      q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈ Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))
    (hopen : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ × ℕ × ℕ × ℕ, q.1.Prime → q.2.1.Prime →
      q.2.2.1.Prime → q.2.2.2.Prime → q.1 < N → q.2.1 < N → q.2.2.1 < N → q.2.2.2 < N →
      q.1.Coprime N → q.2.1.Coprime N → q.2.2.1.Coprime N → q.2.2.2.Coprime N →
      log (q.1 : ℝ) / log N ∈ Ioo a b →
      log (q.2.1 : ℝ) / log N ∈ Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) →
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) →
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)) →
      q ∈ S N) :
    Tendsto (fun N : ℕ => ∑ q ∈ S N,
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) atTop
      (𝓝 (∫ t1 in a..b, (∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, g (t1, t2, t3, t4) / t4) / t3) / t2) / t1)) := by
  classical
  set C : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun N =>
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      log (q.1 : ℝ) / log N ∈ Icc a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Icc (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Icc (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Icc (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))
    with hCdef
  set O : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun N =>
    (Finset.range N ×ˢ Finset.range N ×ˢ
      Finset.range N ×ˢ Finset.range N).filter (fun q : ℕ × ℕ × ℕ × ℕ =>
      q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
      q.1.Coprime N ∧ q.2.1.Coprime N ∧ q.2.2.1.Coprime N ∧ q.2.2.2.Coprime N ∧
      log (q.1 : ℝ) / log N ∈ Ioo a b ∧
      log (q.2.1 : ℝ) / log N ∈
        Ioo (l2 (log (q.1 : ℝ) / log N)) (h2 (log (q.1 : ℝ) / log N)) ∧
      log (q.2.2.1 : ℝ) / log N ∈
        Ioo (l3 (log (q.2.1 : ℝ) / log N)) (h3 (log (q.2.1 : ℝ) / log N)) ∧
      log (q.2.2.2 : ℝ) / log N ∈
        Ioo (l4 (log (q.2.2.1 : ℝ) / log N)) (h4 (log (q.2.2.1 : ℝ) / log N)))
    with hOdef
  have hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => PrimeRiemannCore.prcMertens a' b' N) atTop
        (𝓝 (log b' - log a')) :=
    fun _ _ h1 h2 h3 => PrimeRiemannCore.prc_mertens_interval h1 h2 h3
  have hC : Tendsto (fun N : ℕ => ∑ q ∈ C N,
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) atTop
      (𝓝 (∫ t1 in a..b, (∫ t2 in l2 t1..h2 t1, (∫ t3 in l3 t2..h3 t2,
        (∫ t4 in l4 t3..h4 t3, g (t1, t2, t3, t4) / t4) / t3) / t2) / t1)) := by
    have h := qc_closed_riemann4_z5k8p (a := a) (b := b) (l2 := l2) (h2 := h2)
      (l3 := l3) (h3 := h3) (l4 := l4) (h4 := h4) (g := g) ha hab hb1
      hl2 hh2 hl3 hh3 hl4 hh4 hr2 hr3 hr4 hg hM
    simpa only [hCdef, quadProduct] using h
  have hB : Tendsto (fun N : ℕ => ∑ q ∈ C N \ O N,
      |g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N,
          log (q.2.2.1 : ℝ) / log N, log (q.2.2.2 : ℝ) / log N) / quadProduct q|)
      atTop (𝓝 0) := by
    have h := qc_boundary4_z5k8p (a := a) (b := b) (l2 := l2) (h2 := h2)
      (l3 := l3) (h3 := h3) (l4 := l4) (h4 := h4) (g := g) ha hab hb1
      hl2 hh2 hl3 hh3 hl4 hh4 hr2 hr3 hr4 hg hM
    simpa only [hCdef, hOdef, quadProduct] using h
  refine PrimeRiemannCore.prc_sandwich C O S
    (fun N q => g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_ hC hB
  · filter_upwards [hclosed, eventually_ge_atTop 2] with N hN hN2 q hq
    obtain ⟨p1, p2, p3, p4, t1, t2, t3, t4⟩ := hN q hq
    have e2 := (hr2 _ t1).2.2
    have e3 := (hr3 _ t1 _ t2).2.2
    have e4 := (hr4 _ t1 _ t2 _ t3).2.2
    simp only [hCdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨PrimeRiemannCore.prc_lt_succ_of_le_one hN2 p1.pos (t1.2.trans hb1),
      PrimeRiemannCore.prc_lt_succ_of_le_one hN2 p2.pos (t2.2.trans e2),
      PrimeRiemannCore.prc_lt_succ_of_le_one hN2 p3.pos (t3.2.trans e3),
      PrimeRiemannCore.prc_lt_succ_of_le_one hN2 p4.pos (t4.2.trans e4)⟩,
      p1, p2, p3, p4, t1, t2, t3, t4⟩
  · filter_upwards [hopen] with N hN q hq
    simp only [hOdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨⟨n1, n2, n3, n4⟩, p1, p2, p3, p4, c1, c2, c3, c4, t1, t2, t3, t4⟩ := hq
    exact hN q p1 p2 p3 p4 n1 n2 n3 n4 c1 c2 c3 c4 t1 t2 t3 t4

/-- Statement identical to `quad13_low_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves_z5k8p`. -/
private theorem q13_low_z5k8p (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (36 / 5 * fourfold ω (fun _ => kappa2) kappa1 (1 / 10) id
        (fun t => t * (1 - t)))) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have h10k : (1 / 10 : ℝ) < kappa2 := by norm_num [kappa2]
  have hk21 : kappa2 < 1 / 2 - 2 * kappa1 - kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : kappa2 ≤ 1 := by norm_num [kappa2]
  have hk3 : 2 * kappa1 ≤ 1 / 2 := by norm_num [kappa1]
  let c : ℝ → ℝ := fun t => 36 / 5 / (1 - t)
  have hc : ContinuousOn c (Icc kappa1 (1 / 10)) := by
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht => (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne')
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => c x.1 / x.2.1 *
    ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1)
  have hg := qt_cont13_z5k8p ω hω c kappa1 (1 / 10) hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves_z5k8p (a := kappa1) (b := (1 / 10)) (l2 := id)
    (h2 := fun _ => kappa2) (l3 := id) (h3 := fun _ => kappa2) (l4 := id)
    (h4 := fun _ => kappa2) (g := g) (by linarith) (by linarith) (by linarith)
    continuous_id continuous_const continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun t ht => ⟨by simp only [id]; linarith [ht.1], by simp only [id]; linarith [ht.2], hk2⟩)
    (fun t ht u hu => ⟨by simp only [id] at hu ⊢; linarith [ht.1, hu.1],
      by simp only [id]; linarith [hu.2], hk2⟩)
    (fun t ht u hu v hv => by
      simp only [id] at ht hu hv ⊢
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨?_, ?_, ?_⟩ <;> linarith)
    hg
    (fun N => (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, qt_mem10_z5k8p hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5⟩, h10⟩ := hq
      exact ⟨p1, p2, p3, p4, ⟨a1, (qt_le_rpow_iff_z5k8p hN p1.pos _).1 h10⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, by linarith⟩, ⟨a4.le, a5.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem10_z5k8p hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, ht1.1.le, ht2.1,
        ht3.1, ht4.1, ht4.2⟩, (qt_le_rpow_iff_z5k8p hN hp1.pos _).2 ht1.2.le⟩)
  have hlim := qt_integral_eq_z5k8p ω c kappa1 (1 / 10) id (fun _ => kappa2) id (fun _ => kappa2)
    (id) (fun _ => kappa2)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem10_z5k8p hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_pos h10, qt_summand_z5k8p hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- Statement identical to `quad13_high_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves_z5k8p`. -/
private theorem q13_high_z5k8p (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (8 * fourfold ω (fun _ => kappa2) (1 / 10) kappa2 id
        id)) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have h10k : (1 / 10 : ℝ) < kappa2 := by norm_num [kappa2]
  have hk21 : kappa2 < 1 / 2 - 2 * kappa1 - kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : kappa2 ≤ 1 := by norm_num [kappa2]
  have hk3 : 2 * kappa1 ≤ 1 / 2 := by norm_num [kappa1]
  let c : ℝ → ℝ := fun _ => 8
  have hc : ContinuousOn c (Icc (1 / 10) kappa2) := by exact continuousOn_const
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => c x.1 / x.2.1 *
    ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1)
  have hg := qt_cont13_z5k8p ω hω c (1 / 10) kappa2 hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves_z5k8p (a := (1 / 10)) (b := kappa2) (l2 := id)
    (h2 := fun _ => kappa2) (l3 := id) (h3 := fun _ => kappa2) (l4 := id)
    (h4 := fun _ => kappa2) (g := g) (by linarith) (by linarith) (by linarith)
    continuous_id continuous_const continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun t ht => ⟨by simp only [id]; linarith [ht.1], by simp only [id]; linarith [ht.2], hk2⟩)
    (fun t ht u hu => ⟨by simp only [id] at hu ⊢; linarith [ht.1, hu.1],
      by simp only [id]; linarith [hu.2], hk2⟩)
    (fun t ht u hu v hv => by
      simp only [id] at ht hu hv ⊢
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨?_, ?_, ?_⟩ <;> linarith)
    hg
    (fun N => (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, qt_mem10_z5k8p hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5⟩, h10⟩ := hq
      rw [qt_le_rpow_iff_z5k8p hN p1.pos, not_le] at h10
      exact ⟨p1, p2, p3, p4, ⟨h10.le, by linarith⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, by linarith⟩, ⟨a4.le, a5.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem10_z5k8p hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, (by linarith [ht1.1]), ht2.1,
        ht3.1, ht4.1, ht4.2⟩, by rw [qt_le_rpow_iff_z5k8p hN hp1.pos, not_le]; exact ht1.1⟩)
  have hlim := qt_integral_eq_z5k8p ω c (1 / 10) kappa2 id (fun _ => kappa2) id (fun _ => kappa2)
    (id) (fun _ => kappa2)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem10_z5k8p hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_neg h10, qt_summand_z5k8p hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- Statement identical to `quad14_low_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves_z5k8p`. -/
private theorem q14_low_z5k8p (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 11).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (36 / 5 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) kappa1 (1 / 10) (fun _ => kappa2)
        (fun t => t * (1 - t)))) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have h10k : (1 / 10 : ℝ) < kappa2 := by norm_num [kappa2]
  have hk21 : kappa2 < 1 / 2 - 2 * kappa1 - kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : kappa2 ≤ 1 := by norm_num [kappa2]
  have hk3 : 2 * kappa1 ≤ 1 / 2 := by norm_num [kappa1]
  let c : ℝ → ℝ := fun t => 36 / 5 / (1 - t)
  have hc : ContinuousOn c (Icc kappa1 (1 / 10)) := by
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht => (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne')
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => c x.1 / x.2.1 *
    ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1)
  have hg := qt_cont14_z5k8p ω hω c kappa1 (1 / 10) hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves_z5k8p (a := kappa1) (b := (1 / 10)) (l2 := id)
    (h2 := fun _ => kappa2) (l3 := id) (h3 := fun _ => kappa2) (l4 := fun _ => kappa2)
    (h4 := fun t => 1 / 2 - 2 * kappa1 - t) (g := g) (by linarith) (by linarith) (by linarith)
    continuous_id continuous_const continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun t ht => ⟨by simp only [id]; linarith [ht.1], by simp only [id]; linarith [ht.2], hk2⟩)
    (fun t ht u hu => ⟨by simp only [id] at hu ⊢; linarith [ht.1, hu.1],
      by simp only [id]; linarith [hu.2], hk2⟩)
    (fun t ht u hu v hv => by
      simp only [id] at ht hu hv ⊢
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨?_, ?_, ?_⟩ <;> linarith)
    hg
    (fun N => (refinedQuads N 11).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, qt_mem11_z5k8p hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5, a6⟩, h10⟩ := hq
      exact ⟨p1, p2, p3, p4, ⟨a1, (qt_le_rpow_iff_z5k8p hN p1.pos _).1 h10⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, a4.le⟩, ⟨a5, a6.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem11_z5k8p hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, ht1.1.le, ht2.1,
        ht3.1, ht3.2, ht4.1.le, ht4.2⟩, (qt_le_rpow_iff_z5k8p hN hp1.pos _).2 ht1.2.le⟩)
  have hlim := qt_integral_eq_z5k8p ω c kappa1 (1 / 10) id (fun _ => kappa2) id (fun _ => kappa2)
    (fun _ => kappa2) (fun t => 1 / 2 - 2 * kappa1 - t)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 11).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem11_z5k8p hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_pos h10, qt_summand_z5k8p hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- Statement identical to `quad14_high_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves_z5k8p`. -/
private theorem q14_high_z5k8p (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N *
      ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
          (quadProduct q * log q.2.1))
      atTop (𝓝 (8 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) (1 / 10) kappa2 (fun _ => kappa2)
        id)) := by
  have hk : (0 : ℝ) < kappa1 := by norm_num [kappa1]
  have hk10 : kappa1 < (1 / 10 : ℝ) := by norm_num [kappa1]
  have h10k : (1 / 10 : ℝ) < kappa2 := by norm_num [kappa2]
  have hk21 : kappa2 < 1 / 2 - 2 * kappa1 - kappa2 := by norm_num [kappa1, kappa2]
  have hk2 : kappa2 ≤ 1 := by norm_num [kappa2]
  have hk3 : 2 * kappa1 ≤ 1 / 2 := by norm_num [kappa1]
  let c : ℝ → ℝ := fun _ => 8
  have hc : ContinuousOn c (Icc (1 / 10) kappa2) := by exact continuousOn_const
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun x => c x.1 / x.2.1 *
    ω ((1 - x.1 - x.2.1 - x.2.2.1 - x.2.2.2) / x.2.1)
  have hg := qt_cont14_z5k8p ω hω c (1 / 10) kappa2 hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves_z5k8p (a := (1 / 10)) (b := kappa2) (l2 := id)
    (h2 := fun _ => kappa2) (l3 := id) (h3 := fun _ => kappa2) (l4 := fun _ => kappa2)
    (h4 := fun t => 1 / 2 - 2 * kappa1 - t) (g := g) (by linarith) (by linarith) (by linarith)
    continuous_id continuous_const continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun t ht => ⟨by simp only [id]; linarith [ht.1], by simp only [id]; linarith [ht.2], hk2⟩)
    (fun t ht u hu => ⟨by simp only [id] at hu ⊢; linarith [ht.1, hu.1],
      by simp only [id]; linarith [hu.2], hk2⟩)
    (fun t ht u hu v hv => by
      simp only [id] at ht hu hv ⊢
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨?_, ?_, ?_⟩ <;> linarith)
    hg
    (fun N => (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, qt_mem11_z5k8p hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5, a6⟩, h10⟩ := hq
      rw [qt_le_rpow_iff_z5k8p hN p1.pos, not_le] at h10
      exact ⟨p1, p2, p3, p4, ⟨h10.le, by linarith⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, a4.le⟩, ⟨a5, a6.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem11_z5k8p hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, (by linarith [ht1.1]), ht2.1,
        ht3.1, ht3.2, ht4.1.le, ht4.2⟩, by rw [qt_le_rpow_iff_z5k8p hN hp1.pos, not_le]; exact ht1.1⟩)
  have hlim := qt_integral_eq_z5k8p ω c (1 / 10) kappa2 id (fun _ => kappa2) id (fun _ => kappa2)
    (fun _ => kappa2) (fun t => 1 / 2 - 2 * kappa1 - t)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem11_z5k8p hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_neg h10, qt_summand_z5k8p hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- The one tenth split mechanism of Wu 2004 page 41 equation 10.12. -/
private theorem split_tendsto_z5k8p {α : Type*} (s : ℕ → Finset α) (p : ℕ → α → Prop)
    [∀ N, DecidablePred (p N)] (g : ℕ → α → ℝ) (A B : ℝ)
    (hlo : Tendsto (fun N : ℕ => log N * ∑ x ∈ (s N).filter (p N), g N x)
      atTop (𝓝 A))
    (hhi : Tendsto (fun N : ℕ => log N * ∑ x ∈ (s N).filter (fun x => ¬ p N x), g N x)
      atTop (𝓝 B)) :
    Tendsto (fun N : ℕ => log N * ∑ x ∈ s N, g N x) evenAtTop (𝓝 (A + B)) := by
  refine ((hlo.add hhi).mono_left inf_le_left).congr'
    (Eventually.of_forall fun N => ?_)
  rw [← mul_add, sum_filter_add_sum_filter_not]

/-- LEAF. Wu 2004 page 41 equation 10.12, Lemmas 2.6 and 2.10.
The refined sieve estimate retains a finite prime sum, not an integral.
Uniform prime and rough number count errors belong to this estimate. -/
theorem refined_finite_upper (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∀ i : Fin 12, i ∈ ({8, 10, 11} : Finset (Fin 12)) →
          sieveTerms N i ≤ refinedMain ω N i + η * Θ N := by
  sorry

/-- LEAF. Wu 2004 page 41 equation 10.12, prime partial summation.
The one tenth split produces the two printed integral pieces.
There is no actual sieve count in this limit. -/
theorem refined_sum_tendsto (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ i : Fin 12, i ∈ ({8, 10, 11} : Finset (Fin 12)) →
      Tendsto (fun N : ℕ => log N * refinedSum ω N i) evenAtTop
        (𝓝 (integralTerms F f ω i)) := by
  have h8 := split_tendsto_z5k8p refinedPairs
    (fun N q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (fun N q => refinedWeight N q.1 /
      (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
    (36 / 5 * ∫ t in kappa1..(1 / 10 : ℝ),
      log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t) ^ 2))
    (8 * ∫ t in (1 / 10 : ℝ)..sigma1,
      log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)))
    pair_low_tendsto_proved_z5k8p pair_high_tendsto_proved_z5k8p
  have h10 := split_tendsto_z5k8p (fun N => refinedQuads N 10)
    (fun N q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (fun N q => refinedWeight N q.1 *
      ω (log ((N : ℝ) / quadProduct q) / log q.2.1) / (quadProduct q * log q.2.1))
    (36 / 5 * fourfold ω (fun _ => kappa2) kappa1 (1 / 10) id (fun t => t * (1 - t)))
    (8 * fourfold ω (fun _ => kappa2) (1 / 10) kappa2 id id)
    (q13_low_z5k8p ω hω) (q13_high_z5k8p ω hω)
  have h11 := split_tendsto_z5k8p (fun N => refinedQuads N 11)
    (fun N q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (fun N q => refinedWeight N q.1 *
      ω (log ((N : ℝ) / quadProduct q) / log q.2.1) / (quadProduct q * log q.2.1))
    (36 / 5 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) kappa1 (1 / 10)
      (fun _ => kappa2) (fun t => t * (1 - t)))
    (8 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) (1 / 10) kappa2
      (fun _ => kappa2) id)
    (q14_low_z5k8p ω hω) (q14_high_z5k8p ω hω)
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · unfold refinedSum
    simp only [if_pos rfl]
    exact h8
  · unfold refinedSum
    simp only [show (10 : Fin 12) ≠ 8 by decide, ↓reduceIte]
    exact h10
  · unfold refinedSum
    simp only [show (11 : Fin 12) ≠ 8 by decide, ↓reduceIte]
    exact h11

/-- Exact normalization of the finite refined main term. -/
theorem refinedMain_ratio (ω : ℝ → ℝ) {N : ℕ} (hN : 2 ≤ N) (i : Fin 12) :
    refinedMain ω N i / Θ N = log N * refinedSum ω N i := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold refinedMain Θ
  field_simp [(CN_pos N).ne', hn.ne', hl.ne']
  <;> ring

/-- The refined first prime weight expressed in logarithmic coordinates. -/
def refinedCoordinateWeight (t : ℝ) : ℝ :=
  if t ≤ (1 / 10 : ℝ) then (36 / 5 : ℝ) / (1 - t) else 8

/-- The finite cutoff is exactly the printed one tenth coordinate cutoff. -/
theorem refinedWeight_coordinates {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) :
    refinedWeight N p = refinedCoordinateWeight (log p / log N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hc : (p : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ↔
      log (p : ℝ) / log N ≤ (1 / 10 : ℝ) := by
    rw [← log_le_log_iff hpr (rpow_pos_of_pos hn _), log_rpow hn,
      div_le_iff₀ hl]
  simp only [refinedWeight, refinedCoordinateWeight, hc]

/-- The refinement lies between 36/5 and the ordinary switched weight eight. -/
theorem refinedWeight_bounds {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) :
    (36 / 5 : ℝ) ≤ refinedWeight N p ∧ refinedWeight N p ≤ 8 := by
  rw [refinedWeight_coordinates hN (by omega)]
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have ht : 0 ≤ log (p : ℝ) / log N := div_nonneg (log_natCast_nonneg p) hl.le
  unfold refinedCoordinateWeight
  split_ifs with h
  · have hd : 0 < 1 - log (p : ℝ) / log N := by linarith
    constructor
    · apply (le_div_iff₀ hd).2
      nlinarith
    · apply (div_le_iff₀ hd).2
      linarith
  · constructor <;> norm_num

/-- The two branches agree at the one tenth boundary. -/
theorem refinedCoordinateWeight_boundary : refinedCoordinateWeight (1 / 10) = 8 := by
  norm_num [refinedCoordinateWeight]

/-- The fourfold finite Buchstab argument is exactly the printed argument
when all primes are expressed as log p over log N. -/
theorem quad_buchstab_coordinates {N : ℕ} {q : ℕ × ℕ × ℕ × ℕ}
    (hN : 2 ≤ N) (h1 : 0 < q.1) (h2 : 1 < q.2.1)
    (h3 : 0 < q.2.2.1) (h4 : 0 < q.2.2.2) :
    log ((N : ℝ) / quadProduct q) / log q.2.1 =
      (1 - log (q.1 : ℝ) / log N - log (q.2.1 : ℝ) / log N -
        log (q.2.2.1 : ℝ) / log N - log (q.2.2.2 : ℝ) / log N) /
          (log (q.2.1 : ℝ) / log N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : (0 : ℝ) < q.1 := by exact_mod_cast h1
  have hq : (0 : ℝ) < q.2.1 := by exact_mod_cast (show 0 < q.2.1 by omega)
  have hr : (0 : ℝ) < q.2.2.1 := by exact_mod_cast h3
  have hs : (0 : ℝ) < q.2.2.2 := by exact_mod_cast h4
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hqlog : 0 < log (q.2.1 : ℝ) := log_pos (by exact_mod_cast h2)
  rw [log_div hn.ne' (by unfold quadProduct; positivity)]
  unfold quadProduct
  rw [log_mul (by positivity : (q.1 : ℝ) * q.2.1 * q.2.2.1 ≠ 0) hs.ne',
    log_mul (by positivity : (q.1 : ℝ) * q.2.1 ≠ 0) hr.ne',
    log_mul hp.ne' hq.ne']
  field_simp [hl.ne', hqlog.ne']
  <;> ring

/-- Every finite four prime Buchstab argument is in the sharp tail range.
This connects the actual tuple domains to the existing integral argument bounds. -/
theorem refined_buchstab_argument {N : ℕ} (hN : 2 ≤ N) {i : Fin 12}
    (hi : i ∈ ({10, 11} : Finset (Fin 12))) {v : ℕ × ℕ × ℕ × ℕ}
    (hv : v ∈ refinedQuads N i) :
    (3.5 : ℝ) ≤ log ((N : ℝ) / quadProduct v) / log v.2.1 := by
  have hmem := hv
  simp only [refinedQuads, Wu08Sum.P4, Finset.mem_filter] at hmem
  rcases hmem.2 with
    ⟨hp, hq, hr, hs, hpc, hqc, hrc, hsc, hlo, hpq, hqr, hrest⟩
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hqt : 0 < log (v.2.1 : ℝ) / log N :=
    div_pos (log_pos (by exact_mod_cast hq.one_lt)) hl
  rw [quad_buchstab_coordinates hN hp.pos hq.one_lt hr.pos hs.pos]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · simp only [↓reduceIte] at hrest
    have hslt := (Task367.lt_power_cutoff_iff hN hs.pos kappa2).mp hrest.2
    have hrlt : (v.2.2.1 : ℝ) < (N : ℝ) ^ kappa2 :=
      (show (v.2.2.1 : ℝ) < v.2.2.2 by exact_mod_cast hrest.1).trans hrest.2
    have hqlt : (v.2.1 : ℝ) < (N : ℝ) ^ kappa2 :=
      (show (v.2.1 : ℝ) < v.2.2.1 by exact_mod_cast hqr).trans hrlt
    have hplt : (v.1 : ℝ) < (N : ℝ) ^ kappa2 :=
      (show (v.1 : ℝ) < v.2.1 by exact_mod_cast hpq).trans hqlt
    exact fourfold13_argument _ _ _ _ hqt
      ((Task367.lt_power_cutoff_iff hN hp.pos kappa2).mp hplt).le
      ((Task367.lt_power_cutoff_iff hN hq.pos kappa2).mp hqlt).le
      ((Task367.lt_power_cutoff_iff hN hr.pos kappa2).mp hrlt).le hslt.le
  · simp only [show (11 : Fin 12) ≠ 10 by decide, ↓reduceIte] at hrest
    have hrlt := hrest.1
    have hqlt : (v.2.1 : ℝ) < (N : ℝ) ^ kappa2 :=
      (show (v.2.1 : ℝ) < v.2.2.1 by exact_mod_cast hqr).trans hrlt
    have hplt : (v.1 : ℝ) < (N : ℝ) ^ kappa2 :=
      (show (v.1 : ℝ) < v.2.1 by exact_mod_cast hpq).trans hqlt
    have hcross := (Task367.crossing_cutoff_iff hN hr.pos hs.pos).mp hrest.2.2
    apply fourfold14_argument _ _ _ _ hqt
      ((Task367.lt_power_cutoff_iff hN hp.pos kappa2).mp hplt).le
      ((Task367.lt_power_cutoff_iff hN hq.pos kappa2).mp hqlt).le
    norm_num [kappa1] at *
    linarith

/-- The exact sealed refined_upper conclusion from two smaller leaves.
OPEN through refined_finite_upper and refined_sum_tendsto. -/
theorem refined_upper_supplied (F f ω : ℝ → ℝ) (h : IsLinearSieve F f)
    (hω : IsBuchstab ω) : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ,
    ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({8, 10, 11} : Finset (Fin 12)) →
        sieveTerms N i ≤ (integralTerms F f ω i + ε) * Θ N := by
  apply finite_upper_threshold
  intro i hi
  apply upper_of_main _ _ (fun _ N => refinedMain ω N i)
  · intro η hη
    obtain ⟨M, hM⟩ := refined_finite_upper ω hω η hη
    exact ⟨1, by norm_num, M, fun N hEven hN => hM N hEven hN i hi⟩
  · intro B hB
    apply (refined_sum_tendsto F f ω hω i hi).congr'
    filter_upwards [(eventually_ge_atTop (2 : ℕ)).filter_mono inf_le_left] with N hN
    exact (refinedMain_ratio ω hN i).symm

end LeanLab.ChenDoubleSieve.Task349
