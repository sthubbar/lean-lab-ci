/-
Cai 2002 (P0044), page 603 to 604, display 4.13: the prime number theorem step of the double prime
sum over e = p1 p2 in E. Only the elementary Mertens second theorem is needed, not the PNT:
the explicit block form `mertens2_block` of AlmostPrimes/Decomp1528b gives, for a fixed block
[N^a, N^b), the sum of 1/p up to log (b/a) plus o(1), and a continuous weight then gives the
upper Riemann sum bound. Burst-20261209, session S2, unit S2-01.
AI wrote the Lean code, Claude. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.AlmostPrimes.Decomp1528b

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 603 to 604, display 4.13, Mertens second theorem on a block: for fixed
0 < a < b ≤ 1 the sum of 1/p over primes N^a ≤ p < N^b is at most log (b/a) + ε for large N.
From `LeanLab.AlmostPrimes.Decomp1528b.mertens2_block`; one boundary prime is allowed for.
Class MEDIUM. -/
theorem twoH_primeBlock_le (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b),
        (1 : ℝ) / p ≤ Real.log (b / a) + ε := by
  open Filter Topology in
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => a * Real.log N) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  have hg : Tendsto (fun N : ℕ => 2 / (N : ℝ) ^ a + 4 / (a * Real.log N)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop h1 |>.add
      ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop h2)
    simpa using this
  have ev := (hg.eventually (gt_mem_nhds hε)).and
    ((h1.eventually_ge_atTop 2).and (eventually_ge_atTop 2))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨hgN, hy, hN2⟩ := hN0 N hN
  have hN1 : (1 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hab' : (N : ℝ) ^ a ≤ (N : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hN1.le hab.le
  have hbN : (N : ℝ) ^ b ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1.le hb
  have hmert := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy hab'
  have hlog1 : Real.log (Real.log ((N : ℝ) ^ b)) - Real.log (Real.log ((N : ℝ) ^ a))
      = Real.log (b / a) := by
    rw [Real.log_rpow hNpos, Real.log_rpow hNpos,
      Real.log_mul (by linarith : (0:ℝ) < b).ne' hlogN.ne', Real.log_mul ha.ne' hlogN.ne',
      Real.log_div (by linarith : (0:ℝ) < b).ne' ha.ne']
    ring
  have hlog2 : Real.log ((N : ℝ) ^ a) = a * Real.log N := Real.log_rpow hNpos a
  rw [hlog1, hlog2] at hmert
  have hfl1 : 1 ≤ ⌊(N : ℝ) ^ a⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hfl2 : (N : ℝ) ^ a < ⌊(N : ℝ) ^ a⌋₊ + 1 := Nat.lt_floor_add_one _
  have hfl3 : (1 : ℝ) / ⌊(N : ℝ) ^ a⌋₊ ≤ 2 / (N : ℝ) ^ a := by
    have hf1 : (1 : ℝ) ≤ ⌊(N : ℝ) ^ a⌋₊ := by exact_mod_cast hfl1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hsub : (Finset.range (N + 1)).filter
        (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)
      ⊆ insert ⌊(N : ℝ) ^ a⌋₊
        ((Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hpp, hp1, hp2⟩ := hp
    rw [Finset.mem_insert]
    by_cases hlt : ⌊(N : ℝ) ^ a⌋₊ < p
    · right
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hlt, Nat.le_floor hp2.le⟩, hpp⟩
    · left
      have : p ≤ ⌊(N : ℝ) ^ a⌋₊ := not_lt.mp hlt
      have h3 : ⌊(N : ℝ) ^ a⌋₊ ≤ p := Nat.floor_le_of_le hp1
      omega
  have hnn : ∀ p ∈ insert ⌊(N : ℝ) ^ a⌋₊
        ((Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime), (0 : ℝ) ≤ 1 / p :=
    fun p _ => by positivity
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
  have hins : ∑ p ∈ insert ⌊(N : ℝ) ^ a⌋₊
        ((Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime), (1 : ℝ) / p
      ≤ 1 / (⌊(N : ℝ) ^ a⌋₊ : ℝ) +
        ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    by_cases hm : ⌊(N : ℝ) ^ a⌋₊ ∈
        (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime
    · simp [Finset.mem_filter] at hm
    · rw [Finset.sum_insert hm]
  have habs := (abs_le.mp hmert).2
  linarith

/-- Helper for `twoH_primeRiemann_le`: `N ^ t ≤ p` in logarithmic form. -/
theorem twoH_pow_le_iff {N t p : ℝ} (hN : 1 < N) (hp : 0 < p) :
    N ^ t ≤ p ↔ t ≤ Real.log p / Real.log N := by
  have hl : 0 < Real.log N := Real.log_pos hN
  rw [le_div_iff₀ hl, ← Real.log_rpow (by linarith : (0 : ℝ) < N),
    Real.log_le_log_iff (Real.rpow_pos_of_pos (by linarith) _) hp]

/-- Helper for `twoH_primeRiemann_le`: `p < N ^ t` in logarithmic form. -/
theorem twoH_lt_pow_iff {N t p : ℝ} (hN : 1 < N) (hp : 0 < p) :
    p < N ^ t ↔ Real.log p / Real.log N < t := by
  have hl : 0 < Real.log N := Real.log_pos hN
  rw [div_lt_iff₀ hl, ← Real.log_rpow (by linarith : (0 : ℝ) < N),
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (by linarith) _)]

/-- LEAF: Cai 2002 page 603 to 604, display 4.13, the prime sum of a continuous weight in the
variable log p / log N, upper Riemann bound from `twoH_primeBlock_le` by partition into small
blocks and uniform continuity of f. Class MEDIUM. -/
theorem twoH_primeRiemann_le (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hf0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b),
        f (Real.log p / Real.log N) / p ≤ (∫ t in a..b, f t / t) + ε := by
  have hb0 : 0 < b := by linarith
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_rfl, hab.le⟩)
  have hfM : ∀ t ∈ Set.Icc a b, f t ≤ M := fun t ht => by
    have := hM t ht
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hLpos : 0 < Real.log (b / a) := Real.log_pos (by rw [one_lt_div ha]; exact hab)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (b / a) := ⟨_, rfl⟩
  rw [← hL] at hLpos
  obtain ⟨ε', hε'def⟩ : ∃ ε', ε' = ε / (4 * (L + 1)) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'def]; positivity
  have hε'e : ε = ε' * (4 * (L + 1)) := by rw [hε'def]; field_simp
  -- uniform continuity
  have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc ε' hε'
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hmpos : (0 : ℝ) < m := lt_of_le_of_lt (by have : 0 < (b - a) / δ := div_pos (by linarith) hδ
                                                 exact this.le) hm
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hmpos; simp at hmpos
  obtain ⟨h, hhdef⟩ : ∃ h, h = (b - a) / m := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hhdef]; exact div_pos (by linarith) hmpos
  have hhδ : h < δ := by
    rw [hhdef, div_lt_iff₀ hmpos]
    rw [div_lt_iff₀ hδ] at hm
    linarith
  have hmh : (m : ℝ) * h = b - a := by rw [hhdef]; field_simp
  obtain ⟨t, htdef⟩ : ∃ t : ℕ → ℝ, t = fun i : ℕ => a + i * h := ⟨_, rfl⟩
  have ht0 : t 0 = a := by rw [htdef]; simp
  have htm : t m = b := by rw [htdef]; simp only; linarith
  have htsucc : ∀ i, t (i + 1) = t i + h := by intro i; rw [htdef]; simp only; push_cast; ring
  have htlt : ∀ i, t i < t (i + 1) := fun i => by rw [htsucc]; linarith
  have hta : ∀ i, a ≤ t i := fun i => by rw [htdef]; simp only; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have htb : ∀ i ≤ m, t i ≤ b := fun i hi => by
    rw [htdef]; simp only
    have : (i : ℝ) ≤ m := by exact_mod_cast hi
    nlinarith
  have htpos : ∀ i, 0 < t i := fun i => lt_of_lt_of_le ha (hta i)
  have htI : ∀ i ≤ m, t i ∈ Set.Icc a b := fun i hi => ⟨hta i, htb i hi⟩
  obtain ⟨η, hηdef⟩ : ∃ η, η = ε / (2 * m * (M + ε' + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hηK : (m : ℝ) * η * (M + ε' + 1) = ε / 2 := by rw [hηdef]; field_simp
  have hmη : 0 ≤ (m : ℝ) * η := by positivity
  -- block bounds
  have hblk : ∀ i ∈ Finset.range m, ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
      ∑ p ∈ (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ (t i) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (t (i + 1))),
        (1 : ℝ) / p ≤ Real.log (t (i + 1) / t i) + η := by
    intro i hi
    have hi' : i + 1 ≤ m := Finset.mem_range.mp hi
    exact twoH_primeBlock_le (t i) (t (i + 1)) (htpos i) (htlt i)
      ((htb _ hi').trans hb) η hη
  choose! N1 hN1 using hblk
  refine ⟨max 2 ((Finset.range m).sup N1), fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNs : ∀ i ∈ Finset.range m, N1 i ≤ N := fun i hi =>
    ((Finset.le_sup hi).trans (le_max_right _ _)).trans hN
  have hN1' : (1 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1'
  -- index of a prime
  obtain ⟨idx, hidx⟩ : ∃ idx : ℕ → ℕ, idx = fun p : ℕ => ⌊(Real.log p / Real.log N - a) / h⌋₊ :=
    ⟨_, rfl⟩
  set S := (Finset.range (N + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b) with hS
  have hSmem : ∀ p ∈ S, 0 < (p : ℝ) ∧ a ≤ Real.log p / Real.log N ∧ Real.log p / Real.log N < b := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    obtain ⟨_, hpp, h1, h2⟩ := hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    exact ⟨hp0, (twoH_pow_le_iff hN1' hp0).mp h1, (twoH_lt_pow_iff hN1' hp0).mp h2⟩
  have hmaps : ∀ p ∈ S, idx p ∈ Finset.range m := by
    intro p hp
    obtain ⟨hp0, h1, h2⟩ := hSmem p hp
    rw [hidx]; simp only
    rw [Finset.mem_range, Nat.floor_lt (div_nonneg (by linarith) hh0.le), div_lt_iff₀ hh0, hmh]
    linarith
  have hfib : ∀ p ∈ S, ∀ i, idx p = i →
      t i ≤ Real.log p / Real.log N ∧ Real.log p / Real.log N < t (i + 1) := by
    intro p hp i hi
    obtain ⟨hp0, h1, h2⟩ := hSmem p hp
    have hu0 : 0 ≤ (Real.log p / Real.log N - a) / h := div_nonneg (by linarith) hh0.le
    have e1 := Nat.floor_le hu0
    have e2 := Nat.lt_floor_add_one ((Real.log p / Real.log N - a) / h)
    rw [hidx] at hi; simp only at hi
    rw [hi] at e1 e2
    rw [le_div_iff₀ hh0] at e1
    rw [div_lt_iff₀ hh0] at e2
    rw [htdef]; simp only
    push_cast
    constructor <;> linarith
  have hsplit := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range m) (g := idx) hmaps
    (fun p => f (Real.log p / Real.log N) / p)
  rw [← hsplit]
  -- bound per index
  have hint : ∀ i ∈ Finset.range m, IntervalIntegrable (fun x : ℝ => f x / x) MeasureTheory.volume
      (t i) (t (i + 1)) := by
    intro i hi
    have hi' : i + 1 ≤ m := Finset.mem_range.mp hi
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (htlt i).le]
    have hsub : Set.Icc (t i) (t (i + 1)) ⊆ Set.Icc a b := fun x hx => ⟨(hta i).trans hx.1,
      hx.2.trans (htb _ hi')⟩
    exact (hf.mono hsub).div continuousOn_id (fun x hx => (lt_of_lt_of_le (htpos i) hx.1).ne')
  have hper : ∀ i ∈ Finset.range m,
      ∑ p ∈ S.filter (fun p => idx p = i), f (Real.log p / Real.log N) / p ≤
        (∫ x in (t i)..(t (i + 1)), f x / x) + 2 * ε' * Real.log (t (i + 1) / t i)
          + η * (M + ε') := by
    intro i hi
    have hi' : i + 1 ≤ m := Finset.mem_range.mp hi
    have hti := htI i (by omega)
    have hLi : 0 ≤ Real.log (t (i + 1) / t i) :=
      Real.log_nonneg (by rw [le_div_iff₀ (htpos i)]; linarith [htlt i])
    -- pointwise comparison with f (t i)
    have hpt : ∀ x, t i ≤ x → x ≤ t (i + 1) → |f x - f (t i)| < ε' := by
      intro x hx1 hx2
      have hxI : x ∈ Set.Icc a b := ⟨(hta i).trans hx1, hx2.trans (htb _ hi')⟩
      have := hδ' x hxI (t i) hti (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [htsucc i])
      rwa [Real.dist_eq] at this
    -- block sum
    have hS1 : ∑ p ∈ S.filter (fun p => idx p = i), f (Real.log p / Real.log N) / p ≤
        (f (t i) + ε') * ∑ p ∈ S.filter (fun p => idx p = i), (1 : ℝ) / p := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨hp0, _, _⟩ := hSmem p hp1
      obtain ⟨c1, c2⟩ := hfib p hp1 i hp2
      have := hpt _ c1 (by linarith [htlt i])
      rw [abs_lt] at this
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith [this.2]) hp0.le
    have hS2 : ∑ p ∈ S.filter (fun p => idx p = i), (1 : ℝ) / p ≤
        Real.log (t (i + 1) / t i) + η := by
      refine le_trans ?_ (hN1 i hi N (hNs i hi))
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hp1, hp2⟩ := hp
        obtain ⟨hp0, _, _⟩ := hSmem p hp1
        obtain ⟨c1, c2⟩ := hfib p hp1 i hp2
        have hp1' := hp1
        rw [hS, Finset.mem_filter] at hp1'
        rw [Finset.mem_filter]
        exact ⟨hp1'.1, hp1'.2.1, (twoH_pow_le_iff hN1' hp0).mpr c1,
          (twoH_lt_pow_iff hN1' hp0).mpr c2⟩
      · intro p _ _; positivity
    -- integral lower bound
    have hI : (f (t i) - ε') * Real.log (t (i + 1) / t i) ≤ ∫ x in (t i)..(t (i + 1)), f x / x := by
      have hlow : (∫ x in (t i)..(t (i + 1)), (f (t i) - ε') * x⁻¹) ≤
          ∫ x in (t i)..(t (i + 1)), f x / x := by
        apply intervalIntegral.integral_mono_on (htlt i).le
        · apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (htlt i).le]
          exact continuousOn_const.mul (continuousOn_inv₀.mono
            (fun x hx => (lt_of_lt_of_le (htpos i) hx.1).ne'))
        · exact hint i hi
        · intro x hx
          have hx0 : 0 < x := lt_of_lt_of_le (htpos i) hx.1
          have := hpt x hx.1 hx.2
          rw [abs_lt] at this
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (by linarith [this.1]) hx0.le
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (htpos i) (htpos _)] at hlow
      exact hlow
    have hfi0 : 0 ≤ f (t i) := hf0 _ hti
    have hfiM : f (t i) ≤ M := hfM _ hti
    calc ∑ p ∈ S.filter (fun p => idx p = i), f (Real.log p / Real.log N) / p
        ≤ (f (t i) + ε') * (Real.log (t (i + 1) / t i) + η) :=
          hS1.trans (mul_le_mul_of_nonneg_left hS2 (by linarith))
      _ = f (t i) * Real.log (t (i + 1) / t i) + ε' * Real.log (t (i + 1) / t i)
            + η * f (t i) + η * ε' := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hfiM hη.le]
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := m)
    (μ := MeasureTheory.volume) (f := fun x : ℝ => f x / x) (fun i hi => hint i (Finset.mem_range.mpr hi))
  rw [ht0, htm] at hadj
  have htel : ∑ i ∈ Finset.range m, Real.log (t (i + 1) / t i) = L := by
    have : ∀ i ∈ Finset.range m, Real.log (t (i + 1) / t i) = Real.log (t (i + 1)) - Real.log (t i) :=
      fun i _ => Real.log_div (htpos _).ne' (htpos i).ne'
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun i => Real.log (t i)), htm, ht0, hL,
      Real.log_div hb0.ne' ha.ne']
  rw [hadj, htel] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  nlinarith [hsum, hηK, hmη, hε'e, hε', hLpos]

#print axioms twoH_pow_le_iff
#print axioms twoH_lt_pow_iff
#print axioms twoH_primeBlock_le
#print axioms twoH_primeRiemann_le

end LeanLab.Cai2002
