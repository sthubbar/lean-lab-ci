import LeanLab.ChenDoubleSieve.Decomp349c
import LeanLab.ChenDoubleSieve.Decomp349PrimeRiemann2
import LeanLab.ChenDoubleSieve.Decomp349cQuadRiemannSplit

/-!
Repair of the branch `free-nv-mistral/task4580`.

The branch edited the existing file `LeanLab/LeanLab/ChenDoubleSieve/Decomp349c.lean`
and replaced the `sorry` of `Task349.refined_sum_tendsto` (Wu 2004 page 41
equation 10.12, prime partial summation) with a split into six `sorry`s whose
limits were still metavariables, and the `if` of `refinedSum` was never
discharged, so the file does not elaborate. Main's statement is restored there
and the open step is re-cut here, one leaf per index of equation 10.12, with the
general split lemma the branch did prove kept alongside. Nothing is closed.

AI wrote the Lean code. Binary Goldbach is open.
-/

noncomputable section
open Real Finset Filter Set
open scoped Classical Topology

namespace LeanLab.ChenDoubleSieve.Task4580

open Task275 Task348 Task349
open Wu04Functional (IsBuchstab)

/-- The one tenth split mechanism of Wu 2004 page 41 equation 10.12: a finite
sum splits into the part its predicate selects and the complementary part, and
the two piece limits add. Proved by the branch and kept here. -/
theorem split_tendsto {α : Type*} (s : ℕ → Finset α) (p : ℕ → α → Prop)
    [∀ N, DecidablePred (p N)] (g : ℕ → α → ℝ) (A B : ℝ)
    (hlo : Tendsto (fun N : ℕ => log N * ∑ x ∈ (s N).filter (p N), g N x)
      atTop (𝓝 A))
    (hhi : Tendsto (fun N : ℕ => log N * ∑ x ∈ (s N).filter (fun x => ¬ p N x), g N x)
      atTop (𝓝 B)) :
    Tendsto (fun N : ℕ => log N * ∑ x ∈ s N, g N x) evenAtTop (𝓝 (A + B)) := by
  refine ((hlo.add hhi).mono_left inf_le_left).congr'
    (Eventually.of_forall fun N => ?_)
  rw [← mul_add, sum_filter_add_sum_filter_not]

/-! ## The two variable coprime prime Riemann sum, Wu 2004 page 39 equation 10.5

The in-tree copy of this statement, `Decomp349cPairTendsto.pt_prime_region_riemann`,
is a `sorry`. Its statement is reproduced verbatim below and proved from
`PrimeRiemannCore.prc_region_riemann_of_sandwich`, whose open region `prcOpen`
already carries the coprimality conditions of the sets `S N`, so the coprime
version of the sandwich is available directly. -/

/-- Wu 2004 page 39 equation 10.5 and page 41 equation 10.12, prime partial
summation in two variables, from `PrimeRiemannCore.prc_region_riemann_of_sandwich`. -/
private theorem pt_prime_region_riemann {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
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
private theorem pt_inner_integral {c s : ℝ} (hs : 0 < s) (hsc : s ≤ c / 2) :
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
private theorem pt_inner_F9 {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 - 2 * sigma1) (K : ℝ) :
    ∫ u in sigma1..(1 - t) / 2, K / (1 - t - u) / (t * u) =
      K * log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)) := by
  have hs : (0 : ℝ) < sigma1 := by norm_num [sigma1]
  have hsc : sigma1 ≤ (1 - t) / 2 := by linarith
  have h := pt_inner_integral (c := 1 - t) hs hsc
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

private theorem pt_rpow_le_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (N : ℝ) ^ σ ≤ p ↔ σ ≤ log (p : ℝ) / log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ hL, rpow_def_of_pos hN0, ← le_log_iff_exp_le hp0, mul_comm]

private theorem pt_lt_rpow_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) < (N : ℝ) ^ σ ↔ log (p : ℝ) / log N < σ := by
  rw [← not_le, pt_rpow_le_iff hN hp σ, not_le]

private theorem pt_le_rpow_iff {N p : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (σ : ℝ) :
    (p : ℝ) ≤ (N : ℝ) ^ σ ↔ log (p : ℝ) / log N ≤ σ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hL, rpow_def_of_pos hN0, ← log_le_iff_le_exp hp0, mul_comm]

private theorem pt_lt_sqrt_iff {N p q : ℕ} (hN : 2 ≤ N) (hp : 0 < p) (hq : 0 < q) :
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
private theorem pt_mem_refinedPairs {N : ℕ} (hN : 2 ≤ N) (q : ℕ × ℕ) :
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
    exact ⟨h1, h2, hp, hq, hc1, hc2, (pt_rpow_le_iff hN hp0 _).1 a1,
      (pt_lt_rpow_iff hN hp0 _).1 a2, (pt_rpow_le_iff hN hq0 _).1 a3,
      (pt_lt_sqrt_iff hN hp0 hq0).1 a4⟩
  · rintro ⟨h1, h2, hp, hq, hc1, hc2, a1, a2, a3, a4⟩
    have hp0 := hp.pos
    have hq0 := hq.pos
    exact ⟨⟨h1, h2⟩, hp, hq, hc1, hc2, (pt_rpow_le_iff hN hp0 _).2 a1,
      (pt_lt_rpow_iff hN hp0 _).2 a2, (pt_rpow_le_iff hN hq0 _).2 a3,
      (pt_lt_sqrt_iff hN hp0 hq0).2 a4⟩

/-- The summand identity: log N over p q log of N over p q is 1 over p q times
1 minus t minus u. -/
private theorem pt_summand {N : ℕ} (hN : 2 ≤ N) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (w : ℝ) :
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
first integral, proved from the coprime two variable prime Riemann sum `pt_prime_region_riemann` below. -/
private theorem pair_low_tendsto_proved :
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
  have hR := pt_prime_region_riemann (a := kappa1) (b := 1 / 10) (lo := fun _ => sigma1)
    (hi := fun t => (1 - t) / 2) (g := g) hk hab (by norm_num) continuousOn_const
    ((continuousOn_const.sub continuousOn_id).div_const 2)
    (fun _ _ => hs0) (fun t ht => by linarith [ht.2])
    (fun t ht => by linarith [ht.1]) hg
    (fun N => (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, pt_mem_refinedPairs hN] at hq
      obtain ⟨⟨_, _, hp, hq', _, _, a1, _, a3, a4⟩, h10⟩ := hq
      exact ⟨hp, hq', ⟨a1, (pt_le_rpow_iff hN hp.pos _).1 h10⟩, ⟨a3, a4.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp hq h1 h2 hc1 hc2 ht hu
      rw [Finset.mem_filter, pt_mem_refinedPairs hN]
      exact ⟨⟨h1, h2, hp, hq, hc1, hc2, ht.1.le, by linarith [ht.2], hu.1.le, hu.2⟩,
        (pt_le_rpow_iff hN hp.pos _).2 ht.2.le⟩)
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
    rw [pt_inner_F9 ht0 (by linarith [ht.2])]
    field_simp
  rw [hI] at hR
  refine hR.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq2 := hq
  rw [Finset.mem_filter, pt_mem_refinedPairs hN] at hq2
  obtain ⟨⟨_, _, hp, hq', _⟩, h10⟩ := hq2
  unfold refinedWeight
  rw [if_pos h10, pt_summand hN _ _ hp.pos hq'.pos]

/-- Statement identical to `pair_high_tendsto`, Wu 2004 page 41 equation 10.12, F9
second integral, proved from the coprime two variable prime Riemann sum `pt_prime_region_riemann` below. -/
private theorem pair_high_tendsto_proved :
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
  have hR := pt_prime_region_riemann (a := 1 / 10) (b := sigma1) (lo := fun _ => sigma1)
    (hi := fun t => (1 - t) / 2) (g := g) (by norm_num) hs1 (by norm_num [sigma1])
    continuousOn_const ((continuousOn_const.sub continuousOn_id).div_const 2)
    (fun _ _ => hs0) (fun t ht => by linarith [ht.2])
    (fun t ht => by linarith [ht.1]) hg
    (fun N => (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)))
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hq
      rw [Finset.mem_filter, pt_mem_refinedPairs hN] at hq
      obtain ⟨⟨_, _, hp, hq', _, _, _, a2, a3, a4⟩, h10⟩ := hq
      rw [pt_le_rpow_iff hN hp.pos, not_le] at h10
      exact ⟨hp, hq', ⟨h10.le, a2.le⟩, ⟨a3, a4.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp hq h1 h2 hc1 hc2 ht hu
      rw [Finset.mem_filter, pt_mem_refinedPairs hN, pt_le_rpow_iff hN hp.pos, not_le]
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
    rw [pt_inner_F9 ht0 (by linarith [ht.2])]
    ring
  rw [hI] at hR
  refine hR.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq2 := hq
  rw [Finset.mem_filter, pt_mem_refinedPairs hN] at hq2
  obtain ⟨⟨_, _, hp, hq', _⟩, h10⟩ := hq2
  unfold refinedWeight
  rw [if_neg h10, pt_summand hN _ _ hp.pos hq'.pos]
/-- LEAF: Wu 2004 page 41 equation 10.12, prime partial summation, index eight.
The one tenth split of the refined weight produces the two printed integral
pieces of `integralTerms F f ω 8`. There is no actual sieve count in this limit. -/
theorem leaf_refined_sum_tendsto_eight (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N * refinedSum ω N 8) evenAtTop
      (𝓝 (integralTerms F f ω 8)) := by
  have h := split_tendsto refinedPairs
    (fun N q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (fun N q => refinedWeight N q.1 /
      (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
    (36 / 5 * ∫ t in kappa1..(1 / 10 : ℝ),
      log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t) ^ 2))
    (8 * ∫ t in (1 / 10 : ℝ)..sigma1,
      log (1 / sigma1 - 1 - t / sigma1) / (t * (1 - t)))
    pair_low_tendsto_proved pair_high_tendsto_proved
  unfold refinedSum
  simp only [if_pos rfl]
  exact h

/-! ## The four variable coprime prime Riemann sum, Wu 2004 page 41 equation 10.12

The in-tree copy of this statement, `Decomp349cQuadTendsto.qt_prime_region_riemann4`,
is a `sorry`. Its statement is proved without `sorry` as
`Decomp349cQuadRiemannSplit.qt_prime_region_riemann4_of_leaves`, from the proved
`qc_closed_riemann4` and `qc_boundary4`; the two fourfold targets below are the
in-tree proofs with that lemma substituted for the leaf. -/

section QuadHelpers

open Task349.SplitSum

/-- Statement identical to `quad13_low_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves`. -/
private theorem q13_low (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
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
  have hg := qt_cont13 ω hω c kappa1 (1 / 10) hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves (a := kappa1) (b := (1 / 10)) (l2 := id)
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
      rw [Finset.mem_filter, qt_mem10 hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5⟩, h10⟩ := hq
      exact ⟨p1, p2, p3, p4, ⟨a1, (qt_le_rpow_iff hN p1.pos _).1 h10⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, by linarith⟩, ⟨a4.le, a5.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem10 hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, ht1.1.le, ht2.1,
        ht3.1, ht4.1, ht4.2⟩, (qt_le_rpow_iff hN hp1.pos _).2 ht1.2.le⟩)
  have hlim := qt_integral_eq ω c kappa1 (1 / 10) id (fun _ => kappa2) id (fun _ => kappa2)
    (id) (fun _ => kappa2)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 10).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem10 hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_pos h10, qt_summand hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- Statement identical to `quad13_high_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves`. -/
private theorem q13_high (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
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
  have hg := qt_cont13 ω hω c (1 / 10) kappa2 hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves (a := (1 / 10)) (b := kappa2) (l2 := id)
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
      rw [Finset.mem_filter, qt_mem10 hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5⟩, h10⟩ := hq
      rw [qt_le_rpow_iff hN p1.pos, not_le] at h10
      exact ⟨p1, p2, p3, p4, ⟨h10.le, by linarith⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, by linarith⟩, ⟨a4.le, a5.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem10 hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, (by linarith [ht1.1]), ht2.1,
        ht3.1, ht4.1, ht4.2⟩, by rw [qt_le_rpow_iff hN hp1.pos, not_le]; exact ht1.1⟩)
  have hlim := qt_integral_eq ω c (1 / 10) kappa2 id (fun _ => kappa2) id (fun _ => kappa2)
    (id) (fun _ => kappa2)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem10 hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_neg h10, qt_summand hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- Statement identical to `quad14_low_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves`. -/
private theorem q14_low (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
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
  have hg := qt_cont14 ω hω c kappa1 (1 / 10) hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves (a := kappa1) (b := (1 / 10)) (l2 := id)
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
      rw [Finset.mem_filter, qt_mem11 hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5, a6⟩, h10⟩ := hq
      exact ⟨p1, p2, p3, p4, ⟨a1, (qt_le_rpow_iff hN p1.pos _).1 h10⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, a4.le⟩, ⟨a5, a6.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem11 hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, ht1.1.le, ht2.1,
        ht3.1, ht3.2, ht4.1.le, ht4.2⟩, (qt_le_rpow_iff hN hp1.pos _).2 ht1.2.le⟩)
  have hlim := qt_integral_eq ω c kappa1 (1 / 10) id (fun _ => kappa2) id (fun _ => kappa2)
    (fun _ => kappa2) (fun t => 1 / 2 - 2 * kappa1 - t)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 11).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem11 hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_pos h10, qt_summand hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

/-- Statement identical to `quad14_high_tendsto`, Wu 2004 page 41 equation 10.12, proved from the
LEAF `qt_prime_region_riemann4_of_leaves`. -/
private theorem q14_high (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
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
  have hg := qt_cont14 ω hω c (1 / 10) kappa2 hc (by linarith) (by linarith)
  have hR := qt_prime_region_riemann4_of_leaves (a := (1 / 10)) (b := kappa2) (l2 := id)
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
      rw [Finset.mem_filter, qt_mem11 hN] at hq
      obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _, a1, a2, a3, a4, a5, a6⟩, h10⟩ := hq
      rw [qt_le_rpow_iff hN p1.pos, not_le] at h10
      exact ⟨p1, p2, p3, p4, ⟨h10.le, by linarith⟩, ⟨a2.le, by linarith⟩, ⟨a3.le, a4.le⟩, ⟨a5, a6.le⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 2] with N hN q hp1 hp2 hp3 hp4 h1 h2 h3 h4 c1 c2 c3 c4
        ht1 ht2 ht3 ht4
      simp only [id] at ht2 ht3 ht4
      rw [Finset.mem_filter, qt_mem11 hN]
      exact ⟨⟨⟨h1, h2, h3, h4⟩, ⟨hp1, hp2, hp3, hp4⟩, ⟨c1, c2, c3, c4⟩, (by linarith [ht1.1]), ht2.1,
        ht3.1, ht3.2, ht4.1.le, ht4.2⟩, by rw [qt_le_rpow_iff hN hp1.pos, not_le]; exact ht1.1⟩)
  have hlim := qt_integral_eq ω c (1 / 10) kappa2 id (fun _ => kappa2) id (fun _ => kappa2)
    (fun _ => kappa2) (fun t => 1 / 2 - 2 * kappa1 - t)
  refine Tendsto.congr' (f₁ := fun N => ∑ q ∈ (refinedQuads N 11).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      g (log (q.1 : ℝ) / log N, log (q.2.1 : ℝ) / log N, log (q.2.2.1 : ℝ) / log N,
        log (q.2.2.2 : ℝ) / log N) / quadProduct q) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq2 := hq
    rw [Finset.mem_filter, qt_mem11 hN] at hq2
    obtain ⟨⟨_, ⟨p1, p2, p3, p4⟩, _⟩, h10⟩ := hq2
    unfold refinedWeight
    rw [if_neg h10, qt_summand hN q p1.pos p2.one_lt p3.pos p4.pos]
  · convert hR using 2
    refine (hlim.trans ?_).symm
    unfold fourfold
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t1 _ => ?_)
    simp only [id, c, div_eq_mul_inv, mul_inv] <;> ring

end QuadHelpers

/-- LEAF: Wu 2004 page 41 equation 10.12, prime partial summation, index ten.
The one tenth split of the refined weight produces the two printed integral
pieces of `integralTerms F f ω 10`. There is no actual sieve count in this limit. -/
theorem leaf_refined_sum_tendsto_ten (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N * refinedSum ω N 10) evenAtTop
      (𝓝 (integralTerms F f ω 10)) := by
  have h := split_tendsto (fun N => refinedQuads N 10)
    (fun N q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (fun N q => refinedWeight N q.1 *
      ω (log ((N : ℝ) / quadProduct q) / log q.2.1) / (quadProduct q * log q.2.1))
    (36 / 5 * fourfold ω (fun _ => kappa2) kappa1 (1 / 10) id (fun t => t * (1 - t)))
    (8 * fourfold ω (fun _ => kappa2) (1 / 10) kappa2 id id)
    (q13_low ω hω) (q13_high ω hω)
  unfold refinedSum
  simp only [show (10 : Fin 12) ≠ 8 by decide, ↓reduceIte]
  exact h

/-- LEAF: Wu 2004 page 41 equation 10.12, prime partial summation, index eleven.
The one tenth split of the refined weight produces the two printed integral
pieces of `integralTerms F f ω 11`. There is no actual sieve count in this limit. -/
theorem leaf_refined_sum_tendsto_eleven (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N * refinedSum ω N 11) evenAtTop
      (𝓝 (integralTerms F f ω 11)) := by
  have h := split_tendsto (fun N => refinedQuads N 11)
    (fun N q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (fun N q => refinedWeight N q.1 *
      ω (log ((N : ℝ) / quadProduct q) / log q.2.1) / (quadProduct q * log q.2.1))
    (36 / 5 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) kappa1 (1 / 10)
      (fun _ => kappa2) (fun t => t * (1 - t)))
    (8 * fourfold ω (fun t => 1 / 2 - 2 * kappa1 - t) (1 / 10) kappa2
      (fun _ => kappa2) id)
    (q14_low ω hω) (q14_high ω hω)
  unfold refinedSum
  simp only [show (11 : Fin 12) ≠ 8 by decide, ↓reduceIte]
  exact h

/-- The statement of `Task349.refined_sum_tendsto`, assembled from the three per
index leaves above and carrying their `sorryAx`. -/
theorem refined_sum_tendsto_of_leaves (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ i : Fin 12, i ∈ ({8, 10, 11} : Finset (Fin 12)) →
      Tendsto (fun N : ℕ => log N * refinedSum ω N i) evenAtTop
        (𝓝 (integralTerms F f ω i)) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact leaf_refined_sum_tendsto_eight F f ω hω
  · exact leaf_refined_sum_tendsto_ten F f ω hω
  · exact leaf_refined_sum_tendsto_eleven F f ω hω

end LeanLab.ChenDoubleSieve.Task4580
