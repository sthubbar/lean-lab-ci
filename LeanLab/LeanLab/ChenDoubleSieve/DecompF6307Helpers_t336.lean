import LeanLab.ChenDoubleSieve.NormalizerPositive
import LeanLab.ChenDoubleSieve.FunctionalStatements
import LeanLab.PNTPort.BVMax.PrimesUncond
import LeanLab.AlmostPrimeSums.Decomp1527b
import LeanLab.BS2022GRH.PortedMertens

/-!
# Helpers for `DecompF6307.leaf_lower_cand_F6307`

Proves `leaf_lower_cand_F6307` unconditionally from the lab's Jurkat-Richert linear sieve
(`LeanLab.AlmostPrimeSums.Decomp1527b`), Bombieri-Vinogradov (`LeanLab.PNTPort.BVMax.PrimesUncond`),
and Mertens' theorems (`LeanLab.BS2022GRH.PortedMertens`), covering every `δ > 0`, `k ≥ 1`,
`s ∈ [1, 10]`, and `ε > 0`.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

set_option maxHeartbeats 1200000
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.DecompF6307
open Wu04Functional
open LeanLab.PNTPort.BVMax (bvPi pi_sub_liD piAP piN liD liN)

/-! ### Part 1. Logarithmic integral, `oddFactor`, and `A(N)` bounds -/

private theorem antitone_invlog_t336 (N : ℕ) (hN : 2 ≤ N) :
    AntitoneOn (fun t : ℝ => (Real.log t)⁻¹) (Icc (2 : ℝ) (N : ℝ)) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) < x := by linarith [hx.1]
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  exact inv_anti₀ hlogx (Real.log_le_log (by linarith) hxy)

private theorem liD_eq_t336 (N : ℕ) (hN : 1 ≤ N) :
    liD (N : ℝ) = ∑ n ∈ Finset.Icc 2 N, (Real.log n)⁻¹ := by
  unfold liD liN
  rw [Nat.floor_natCast]
  have h : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp)]
  simp [Real.log_one, one_div]

theorem li_le_liD_t336 (N : ℕ) (hN : 2 ≤ N) : Wu04.li N ≤ liD (N : ℝ) := by
  have hanti := antitone_invlog_t336 N hN
  have h1 : Wu04.li N ≤ ∑ x ∈ Finset.Ico 2 N, (Real.log x)⁻¹ := by
    simpa [Wu04.li] using
      AntitoneOn.integral_le_sum_Ico (f := fun t : ℝ => (Real.log t)⁻¹) hN hanti
  have h2 : ∑ x ∈ Finset.Ico 2 N, (Real.log x)⁻¹ ≤ ∑ x ∈ Finset.Icc 2 N, (Real.log x)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (fun _ _ _ => by positivity)
  rw [liD_eq_t336 N (by omega)]
  linarith

theorem li_ge_sub_div_log_t336 (N : ℕ) (hN : 2 ≤ N) :
    ((N : ℝ) - 2) / Real.log N ≤ Wu04.li N := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hint : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume 2 (N : ℝ) :=
    (antitone_invlog_t336 N hN).intervalIntegrable_of_Icc hN2
  have hmono : (∫ _ in (2 : ℝ)..(N : ℝ), (Real.log (N : ℝ))⁻¹) ≤
      ∫ t in (2 : ℝ)..(N : ℝ), (Real.log t)⁻¹ := by
    refine intervalIntegral.integral_mono_on hN2 intervalIntegrable_const hint fun t ht => ?_
    exact inv_anti₀ (Real.log_pos (by linarith [ht.1])) (Real.log_le_log (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hmono
  exact hmono

theorem li_le_four_div_log_t336 :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Wu04.li N ≤ 4 * (N : ℝ) / Real.log N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlim : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x ^ (1 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    refine h2.congr' (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.rpow_one, Real.sqrt_eq_rpow]
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 2 * Real.log 2 by positivity)))
  refine ⟨max 16 ⌈X⌉₊, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hNX : X ≤ (N : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hsq2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast (by omega : 4 ≤ N))
  have hsqN : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hN0.le] at h1
  have hanti := antitone_invlog_t336 N (by omega)
  have hint1 : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume 2 (Real.sqrt N) :=
    (hanti.mono (Icc_subset_Icc le_rfl hsqN)).intervalIntegrable_of_Icc hsq2
  have hint2 : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume (Real.sqrt N) (N : ℝ) :=
    (hanti.mono (Icc_subset_Icc hsq2 le_rfl)).intervalIntegrable_of_Icc hsqN
  have hsplit : Wu04.li N = (∫ t in (2 : ℝ)..(Real.sqrt N), (Real.log t)⁻¹) +
      (∫ t in (Real.sqrt N)..(N : ℝ), (Real.log t)⁻¹) := by
    unfold Wu04.li
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have h1 : (∫ t in (2 : ℝ)..(Real.sqrt N), (Real.log t)⁻¹) ≤ Real.sqrt N / Real.log 2 := by
    have hle : (∫ t in (2 : ℝ)..(Real.sqrt N), (Real.log t)⁻¹) ≤
        ∫ _ in (2 : ℝ)..(Real.sqrt N), (Real.log 2)⁻¹ :=
      intervalIntegral.integral_mono_on hsq2 hint1 intervalIntegrable_const fun t ht =>
        inv_anti₀ hlog2 (Real.log_le_log (by norm_num) ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hle
    have : (Real.sqrt N - 2) / Real.log 2 ≤ Real.sqrt N / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2.le
    linarith
  have hlogsq : Real.log (Real.sqrt (N : ℝ)) = Real.log (N : ℝ) / 2 := by
    rw [Real.log_sqrt hN0.le]
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have h2 : (∫ t in (Real.sqrt N)..(N : ℝ), (Real.log t)⁻¹) ≤ 2 * (N : ℝ) / Real.log N := by
    have hle : (∫ t in (Real.sqrt N)..(N : ℝ), (Real.log t)⁻¹) ≤
        ∫ _ in (Real.sqrt N)..(N : ℝ), (Real.log (Real.sqrt N))⁻¹ :=
      intervalIntegral.integral_mono_on hsqN hint2 intervalIntegrable_const fun t ht =>
        inv_anti₀ (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, hlogsq] at hle
    have hrew : ((N : ℝ) - Real.sqrt N) * (Real.log N / 2)⁻¹ =
        2 * ((N : ℝ) - Real.sqrt N) / Real.log N := by field_simp
    rw [hrew] at hle
    have hle2 : 2 * ((N : ℝ) - Real.sqrt N) / Real.log N ≤ 2 * (N : ℝ) / Real.log N :=
      div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (N : ℝ)]) hlogN.le
    linarith
  have h3 : Real.sqrt N / Real.log 2 ≤ 2 * (N : ℝ) / Real.log N := by
    have hlt := hX (N : ℝ) hNX
    have hsqpos : 0 < Real.sqrt (N : ℝ) := by linarith
    have hmul : Real.log (N : ℝ) < 2 * Real.log 2 * Real.sqrt (N : ℝ) := by
      rwa [div_lt_iff₀ hsqpos] at hlt
    rw [div_le_div_iff₀ hlog2 hlogN]
    have hsq2' : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN0.le
    nlinarith [hsq2', hmul]
  rw [hsplit]
  have : 2 * (N : ℝ) / Real.log N + 2 * (N : ℝ) / Real.log N = 4 * (N : ℝ) / Real.log N := by ring
  linarith

private theorem card_primeFactors_le_two_log_t336 (N : ℕ) (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
  have h2pow : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hlog : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
    have h1 : Real.log ((2 ^ N.primeFactors.card : ℕ) : ℝ) ≤ Real.log N :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  nlinarith

private theorem harmonic_le_one_add_log_t336 (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [Real.log_one]
    · have hm1 : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log (m + 2 : ℕ) - Real.log (m + 1 : ℕ) := by
        have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
        have heq : 1 - (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((m + 2 : ℕ) : ℝ) := by
          rw [inv_div]
          push_cast
          field_simp
          ring
        linarith
      linarith

theorem oddFactor_le_sqrt_log_t336 :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → oddFactor N ≤ Real.exp 6 * (Real.log N) ^ (1 / 2 : ℝ) := by
  refine ⟨100, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hlog4 : (4 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 4 ≤ (100 : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith [sq_nonneg (Real.exp 1), Real.exp_pos 1]
    have h2 : Real.exp 4 ≤ (N : ℝ) := h1.trans (by exact_mod_cast hN)
    have := Real.log_le_log (Real.exp_pos 4) h2
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log (N : ℝ) := by linarith
  set S := N.primeFactors.filter (2 < ·) with hSdef
  have hprod_exp : oddFactor N ≤ Real.exp (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)) := by
    unfold oddFactor
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have heq : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 / ((p : ℝ) - 2) + 1 := by
        field_simp; ring
      rw [heq]
      exact Real.add_one_le_exp _
  set S₁ := S.filter (fun p => (p : ℝ) ≤ Real.log N)
  set S₂ := S.filter (fun p => ¬ (p : ℝ) ≤ Real.log N)
  have hsum_split : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2) =
      (∑ p ∈ S₁, (1 : ℝ) / ((p : ℝ) - 2)) + ∑ p ∈ S₂, (1 : ℝ) / ((p : ℝ) - 2) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => (p : ℝ) ≤ Real.log N) _).symm
  have hS₂ : ∑ p ∈ S₂, (1 : ℝ) / ((p : ℝ) - 2) ≤ 4 := by
    have hterm : ∀ p ∈ S₂, (1 : ℝ) / ((p : ℝ) - 2) ≤ 2 / Real.log N := by
      intro p hp
      have hgt : Real.log N < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
      rw [div_le_div_iff₀ (by linarith) hlogpos]
      linarith
    have hcard : (S₂.card : ℝ) ≤ 2 * Real.log N := by
      have hsub : S₂ ⊆ N.primeFactors :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (card_primeFactors_le_two_log_t336 N hN2)
    calc ∑ p ∈ S₂, (1 : ℝ) / ((p : ℝ) - 2)
        ≤ ∑ _p ∈ S₂, (2 / Real.log N) := Finset.sum_le_sum hterm
      _ = (S₂.card : ℝ) * (2 / Real.log N) := by simp
      _ ≤ (2 * Real.log N) * (2 / Real.log N) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 := by field_simp; ring
  have hS₁ : ∑ p ∈ S₁, (1 : ℝ) / ((p : ℝ) - 2) ≤ 2 + (1 / 2 : ℝ) * Real.log (Real.log N) := by
    set M := ⌊Real.log N⌋₊ with hMdef
    have hM1 : 1 ≤ M := Nat.le_floor (by linarith)
    have hMle : (M : ℝ) ≤ Real.log N := Nat.floor_le hlogpos.le
    have hsub : S₁ ⊆ insert 3 ((Finset.Icc 1 M).image (fun j => 2 * j + 3)) := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hple : (p : ℝ) ≤ Real.log N := (Finset.mem_filter.mp hp).2
      have hpprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
      have hp2 : 2 < p := (Finset.mem_filter.mp hpS).2
      have hodd : p % 2 = 1 := by
        rcases hpprime.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      by_cases h3 : p = 3
      · exact Finset.mem_insert.mpr (Or.inl h3)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        rw [Finset.mem_image]
        refine ⟨(p - 3) / 2, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
        have hpm : p ≤ M := Nat.le_floor hple
        omega
    have h1 : ∑ p ∈ S₁, (1 : ℝ) / ((p : ℝ) - 2) ≤
        ∑ p ∈ insert 3 ((Finset.Icc 1 M).image (fun j => 2 * j + 3)), (1 : ℝ) / ((p : ℝ) - 2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · norm_num
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
        have : (3 : ℝ) ≤ ((2 * j + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * j + 3)
        exact div_nonneg zero_le_one (by linarith)
    have h3not : 3 ∉ (Finset.Icc 1 M).image (fun j => 2 * j + 3) := by
      simp only [Finset.mem_image, Finset.mem_Icc]
      rintro ⟨j, ⟨hj1, _⟩, hEq⟩
      omega
    rw [Finset.sum_insert h3not, Finset.sum_image (fun a _ b _ h => by omega)] at h1
    have htail : ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (((2 * j + 3 : ℕ) : ℝ) - 2) ≤
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      push_cast
      rw [show (1 / 2 : ℝ) * (1 / (j : ℝ)) = 1 / (2 * (j : ℝ)) by ring]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hharm := harmonic_le_one_add_log_t336 M hM1
    have hlogM : Real.log (M : ℝ) ≤ Real.log (Real.log N) :=
      Real.log_le_log (by exact_mod_cast hM1) hMle
    norm_num at h1
    linarith
  have hexp_eq : Real.exp (6 + (1 / 2 : ℝ) * Real.log (Real.log N)) =
      Real.exp 6 * (Real.log N) ^ (1 / 2 : ℝ) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hlogpos, mul_comm]
  calc oddFactor N
      ≤ Real.exp (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)) := hprod_exp
    _ ≤ Real.exp (6 + (1 / 2 : ℝ) * Real.log (Real.log N)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 6 * (Real.log N) ^ (1 / 2 : ℝ) := hexp_eq

theorem card_A_eq_primeCounting_t336 (N : ℕ) :
    ((Wu04.A N).card : ℝ) = (Nat.primeCounting N : ℝ) := by
  unfold Wu04.A
  rw [Finset.card_image_of_injOn]
  · rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  · intro p hp q hq hEq
    have hpN : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    have hqN : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    omega

theorem piAP_one_eq_primeCounting_t336 (N : ℕ) :
    piAP (N : ℝ) 1 1 = (Nat.primeCounting N : ℝ) := by
  unfold piAP piN
  rw [Nat.floor_natCast, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.mod_one, true_and]
  constructor
  · rintro ⟨⟨_, hpN⟩, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨hpN, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

theorem primeCounting_ge_half_div_log_t336 :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / (2 * Real.log N) ≤ (Nat.primeCounting N : ℝ) := by
  obtain ⟨B, hB, K, hK⟩ := pi_sub_liD 2 (by norm_num)
  have hlim1 : Tendsto (fun x : ℝ => Real.log x ^ B / Real.sqrt x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop B (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    refine h.congr' (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.sqrt_eq_rpow]
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (hlim1.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hlim2 : Tendsto (fun x : ℝ => (|K| + 1) / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  obtain ⟨X2, hX2⟩ := eventually_atTop.mp (hlim2.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  refine ⟨max (max 16 ⌈X1⌉₊) ⌈X2⌉₊, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNX1 : X1 ≤ (N : ℝ) := le_trans (Nat.le_ceil X1)
    (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hNX2 : X2 ≤ (N : ℝ) := le_trans (Nat.le_ceil X2)
    (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hQ : 1 ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ B := by
    have hlt := hX1 (N : ℝ) hNX1
    have hsq : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have h1 : Real.log (N : ℝ) ^ B < Real.sqrt (N : ℝ) := (div_lt_one hsq).mp hlt
    exact (one_le_div (Real.rpow_pos_of_pos hlogN B)).mpr h1.le
  have hpi := hK (N : ℝ) hN2 hQ (N : ℝ) (by linarith) le_rfl
  rw [piAP_one_eq_primeCounting_t336 N] at hpi
  have hli1 : ((N : ℝ) - 2) / Real.log N ≤ liD (N : ℝ) :=
    (li_ge_sub_div_log_t336 N (by omega)).trans (li_le_liD_t336 N (by omega))
  have h34 : (3 / 4 : ℝ) * (N : ℝ) / Real.log N ≤ ((N : ℝ) - 2) / Real.log N := by
    apply div_le_div_of_nonneg_right _ hlogN.le
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hKerr : K * (N : ℝ) / Real.log (N : ℝ) ^ (2 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) / Real.log N := by
    have hlt := hX2 (N : ℝ) hNX2
    have hKabs : K ≤ |K| + 1 := by linarith [le_abs_self K]
    have h1 : K / Real.log N ≤ 1 / 4 := by
      have := div_le_div_of_nonneg_right hKabs hlogN.le
      linarith
    rw [show (Real.log (N : ℝ)) ^ (2 : ℝ) = Real.log (N : ℝ) * Real.log (N : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
    have hrew : K * (N : ℝ) / (Real.log N * Real.log N) =
        (K / Real.log N) * ((N : ℝ) / Real.log N) := by ring
    rw [hrew]
    have hrew2 : (1 / 4 : ℝ) * (N : ℝ) / Real.log N = (1 / 4 : ℝ) * ((N : ℝ) / Real.log N) := by ring
    rw [hrew2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hlow := (abs_le.mp hpi).1
  have hrew3 : (N : ℝ) / (2 * Real.log N) = (1 / 2 : ℝ) * (N : ℝ) / Real.log N := by ring
  rw [hrew3]
  linarith

/-! ### Part 2. Cases A (`1 / 2 ≤ δ`) and B (`0 < δ < 1 / 2`, `s ≤ 2`) -/

theorem ukData_i_eq_zero_of_half_le_t336 {δ Δ : ℝ} (hδ : 1 / 2 ≤ δ) {k N i : ℕ}
    (hN : 2 ≤ N) {V : Fin i → ℝ} (hU : Wu04.UkData δ k N i V Δ) : i = 0 := by
  by_contra hi
  have hi0 : 0 < i := Nat.pos_of_ne_zero hi
  let j : Fin i := ⟨0, hi0⟩
  have hW : 1 < Wu04.W δ k N := by
    unfold Wu04.W
    exact Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) (pow_pos (by linarith) _)
  have hVj : 1 < V j := hW.trans_le (hU.lower j)
  have hlev := hU.level j
  have hempty : Finset.univ.filter (· < j) = ∅ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hlt
    exact Nat.not_lt_zero l.val hlt
  rw [hempty, Finset.prod_empty, one_mul] at hlev
  have hQ : Wu04.Q δ N ≤ 1 := by
    unfold Wu04.Q
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
  have hsq : 1 < V j ^ 2 := by nlinarith
  linarith

theorem lowerCandidate_of_half_eq_t336 {f : ℝ → ℝ} (k : ℕ) (s ε : ℝ) :
    Wu04.LowerCandidate f (1 / 2) k 2 s (-ε) := by
  intro N _ h2 _ i V Δ hU
  have hi : i = 0 := ukData_i_eq_zero_of_half_le_t336 le_rfl h2 hU
  subst hi
  have hPhi : 0 ≤ Wu04.Phi (1 / 2) N 0 V Δ s :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hTheta : Wu04.Theta (1 / 2) N 0 V Δ = 0 := by
    unfold Wu04.Theta Wu04.Q
    have hlog : ∀ t : Fin 0 → ℕ, Real.log ((N : ℝ) ^ ((1 / 2 : ℝ) - 1 / 2) / (Wu04.modulus t : ℝ)) = 0 := by
      intro t
      have hm : Wu04.modulus t = 1 := by unfold Wu04.modulus; simp
      rw [hm]
      norm_num [Real.log_one]
    simp [hlog]
  rw [hTheta, mul_zero]
  exact hPhi

theorem lowerCandidate_of_half_lt_t336 {f : ℝ → ℝ} {δ : ℝ} (hδ : 1 / 2 < δ)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  obtain ⟨N1, hN1⟩ := li_le_four_div_log_t336
  obtain ⟨N2, hN2⟩ := oddFactor_le_sqrt_log_t336
  obtain ⟨N3, hN3⟩ := primeCounting_ge_half_div_log_t336
  set C0 : ℝ := max 0 (ε - Wu04.normalized f s) * 16 * Real.exp 6 * LeanLab.ChenExplicit.twinC / (δ - 1 / 2)
  have hlim : Tendsto (fun x : ℝ => C0 / (Real.log x) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp Real.tendsto_log_atTop
    exact tendsto_const_nhds.div_atTop h1
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨max (max (max N1 N2) (max N3 3)) ⌈X⌉₊, fun N hN h2 _ i V Δ hU => ?_⟩
  have hi : i = 0 := ukData_i_eq_zero_of_half_le_t336 hδ.le h2 hU
  subst hi
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN3' : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
  have hN3_ge : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
  have hNX : X ≤ (N : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hTset : Wu41.Tset N 0 V Δ = {Fin.elim0} := by
    ext t
    simp only [Wu41.Tset, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _; funext j; exact Fin.elim0 j
    · rintro rfl j; exact Fin.elim0 j
  have hm : Wu04.modulus (Fin.elim0 : Fin 0 → ℕ) = 1 := by unfold Wu04.modulus; simp
  have hQlt : Wu04.Q δ N < 1 := by
    unfold Wu04.Q
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < N by omega)) (by linarith)
  have hPhi_eq : Wu04.Phi δ N 0 V Δ s = (Nat.primeCounting N : ℝ) := by
    unfold Wu04.Phi
    rw [hTset, Finset.sum_singleton, hm, Nat.cast_one, div_one, one_mul]
    have hz : Wu04.Q δ N ^ (1 / s) ≤ 2 := by
      have hQ0 : 0 ≤ Wu04.Q δ N := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have h1 : Wu04.Q δ N ^ (1 / s) < 1 :=
        Real.rpow_lt_one hQ0 hQlt (div_pos one_pos (by linarith [hs.1]))
      linarith
    have hS : Wu41.S (Wu04.A N) 1 N (Wu04.Q δ N ^ (1 / s)) = (Wu04.A N).card := by
      unfold Wu41.S
      congr 1
      ext a
      simp only [Finset.mem_filter, one_dvd, true_and, and_iff_left_iff_imp]
      intro _ q hq hqz _
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      linarith
    rw [hS, card_A_eq_primeCounting_t336]
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hTheta_eq : Wu04.Theta δ N 0 V Δ =
      -(4 * Wu04.li N * CN N / ((δ - 1 / 2) * Real.log N)) := by
    unfold Wu04.Theta Wu04.Q
    rw [hTset, Finset.sum_singleton, hm, Nat.totient_one, Nat.cast_one, div_one, one_mul, one_mul,
      Real.log_rpow (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N)]
    have hd : (δ - 1 / 2) ≠ 0 := by linarith
    field_simp [hd, hlogN.ne']
    ring
  rw [hPhi_eq, hTheta_eq]
  have hli_pos : 0 < Wu04.li N := Wu04.li_positive (by exact_mod_cast (show 2 < N by omega))
  have hCN_pos : 0 < CN N := CN_pos N
  have hfrac_pos : 0 < 4 * Wu04.li N * CN N / ((δ - 1 / 2) * Real.log N) :=
    div_pos (mul_pos (mul_pos (by norm_num) hli_pos) hCN_pos) (mul_pos (by linarith) hlogN)
  by_cases hsign : 0 ≤ Wu04.normalized f s + -ε
  · have hle : (Wu04.normalized f s + -ε) * -(4 * Wu04.li N * CN N / ((δ - 1 / 2) * Real.log N)) ≤ 0 := by
      nlinarith
    exact hle.trans (Nat.cast_nonneg _)
  · have hpos : 0 < ε - Wu04.normalized f s := by linarith
    have hmax : max 0 (ε - Wu04.normalized f s) = ε - Wu04.normalized f s := max_eq_right hpos.le
    have hli_le := hN1 N hN1'
    have hodd_le := hN2 N hN2'
    have hpi_ge := hN3 N hN3'
    have hCN_le : CN N ≤ Real.exp 6 * (Real.log N) ^ (1 / 2 : ℝ) * LeanLab.ChenExplicit.twinC := by
      unfold CN
      exact mul_le_mul_of_nonneg_right hodd_le LeanLab.ChenExplicit.twinC_pos.le
    have hprod_le : (ε - Wu04.normalized f s) * (4 * Wu04.li N * CN N / ((δ - 1 / 2) * Real.log N)) ≤
        C0 / (Real.log N) ^ (1 / 2 : ℝ) * ((N : ℝ) / Real.log N) := by
      have hnum : 4 * Wu04.li N * CN N ≤
          4 * (4 * (N : ℝ) / Real.log N) * (Real.exp 6 * (Real.log N) ^ (1 / 2 : ℝ) * LeanLab.ChenExplicit.twinC) := by
        have h1 : 4 * Wu04.li N ≤ 4 * (4 * (N : ℝ) / Real.log N) := by linarith
        exact mul_le_mul h1 hCN_le hCN_pos.le (by positivity)
      have hdiv : 4 * Wu04.li N * CN N / ((δ - 1 / 2) * Real.log N) ≤
          (16 * Real.exp 6 * LeanLab.ChenExplicit.twinC / (δ - 1 / 2)) / (Real.log N) ^ (1 / 2 : ℝ) *
            ((N : ℝ) / Real.log N) := by
        have hsq : (Real.log N) ^ (1 / 2 : ℝ) * (Real.log N) ^ (1 / 2 : ℝ) = Real.log N := by
          rw [← Real.rpow_add hlogN]; norm_num
        have h1 := div_le_div_of_nonneg_right hnum (mul_pos (by linarith) hlogN).le
        have hrhs : 4 * (4 * (N : ℝ) / Real.log N) *
              (Real.exp 6 * (Real.log N) ^ (1 / 2 : ℝ) * LeanLab.ChenExplicit.twinC) /
              ((δ - 1 / 2) * Real.log N) =
            (16 * Real.exp 6 * LeanLab.ChenExplicit.twinC / (δ - 1 / 2)) / (Real.log N) ^ (1 / 2 : ℝ) *
              ((N : ℝ) / Real.log N) := by
          have hlhalf : (Real.log N) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogN _).ne'
          have hd : (δ - 1 / 2) ≠ 0 := by linarith
          field_simp [hlhalf, hlogN.ne', hd]
          rw [mul_assoc _ ((Real.log N) ^ (1 / 2 : ℝ)) ((Real.log N) ^ (1 / 2 : ℝ)), hsq]
          ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left hdiv hpos.le
      have hC0eq : (ε - Wu04.normalized f s) *
            ((16 * Real.exp 6 * LeanLab.ChenExplicit.twinC / (δ - 1 / 2)) / (Real.log N) ^ (1 / 2 : ℝ) *
              ((N : ℝ) / Real.log N)) =
          C0 / (Real.log N) ^ (1 / 2 : ℝ) * ((N : ℝ) / Real.log N) := by
        simp only [C0, hmax]; ring
      linarith
    have hlt := hX (N : ℝ) hNX
    have hfinal : C0 / (Real.log N) ^ (1 / 2 : ℝ) * ((N : ℝ) / Real.log N) ≤
        (N : ℝ) / (2 * Real.log N) := by
      have h1 := mul_le_mul_of_nonneg_right hlt.le (by positivity : (0 : ℝ) ≤ (N : ℝ) / Real.log N)
      have heq : (1 / 2 : ℝ) * ((N : ℝ) / Real.log N) = (N : ℝ) / (2 * Real.log N) := by ring
      linarith
    have hneg_eq : (Wu04.normalized f s + -ε) * -(4 * Wu04.li N * CN N / ((δ - 1 / 2) * Real.log N)) =
        (ε - Wu04.normalized f s) * (4 * Wu04.li N * CN N / ((δ - 1 / 2) * Real.log N)) := by ring
    linarith

theorem residual_level_ge_rpow_t336 {δ Δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2)
    {k N i : ℕ} (hN : 2 ≤ N) {V : Fin i → ℝ} (hU : Wu04.UkData δ k N i V Δ)
    {t : Fin i → ℕ} (ht : t ∈ Wu41.Tset N i V Δ) :
    (N : ℝ) ^ (min (1 / 2 - δ) (δ ^ (k + 1))) ≤ Wu04.Q δ N / (Wu04.modulus t : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  cases i with
  | zero =>
    have hm : Wu04.modulus t = 1 := by unfold Wu04.modulus; simp
    rw [hm, Nat.cast_one, div_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _)
  | succ n =>
    have hW := Wu04.residual_level_ge_W (by omega) hU ht
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hN1 (min_le_right _ _)) hW

theorem Theta_nonneg_t336 {δ Δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2)
    {k N i : ℕ} (hN : 3 ≤ N) {V : Fin i → ℝ} (hU : Wu04.UkData δ k N i V Δ) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  unfold Wu04.Theta
  have hli : 0 ≤ Wu04.li N := (Wu04.li_positive (by exact_mod_cast (show 2 < N by omega))).le
  refine mul_nonneg (mul_nonneg (by norm_num) hli) (Finset.sum_nonneg fun t ht => ?_)
  have hd : 0 < Wu04.modulus t := Finset.prod_pos fun j _ => (Wu41.T_prime ht j).pos
  have hphi : (0 : ℝ) < (Wu04.modulus t).totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hα : 0 < min (1 / 2 - δ) (δ ^ (k + 1)) := lt_min (by linarith) (pow_pos hδ _)
  have hgt : 1 < Wu04.Q δ N / (Wu04.modulus t : ℝ) :=
    lt_of_lt_of_le (Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) hα)
      (residual_level_ge_rpow_t336 hδ hδhalf (by omega) hU ht)
  exact div_nonneg (CN_pos _).le (mul_pos hphi (Real.log_pos hgt)).le

theorem lowerCandidate_of_s_le_two_t336 {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) (k : ℕ)
    {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    Wu04.LowerCandidate f δ k 3 s (-ε) := by
  intro N hN3 _ _ i V Δ hU
  have hf0 : f s = 0 := (hF.2.2.1 s (by linarith) hs2).2
  have hnorm : Wu04.normalized f s = 0 := by unfold Wu04.normalized; rw [hf0]; simp
  have hTheta : 0 ≤ Wu04.Theta δ N i V Δ := Theta_nonneg_t336 hδ hδhalf hN3 hU
  have hPhi : 0 ≤ Wu04.Phi δ N i V Δ s := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [hnorm, zero_add]
  nlinarith

/-! ### Part 3. Linear sieve, `LinearDensity`, and Mertens product lower bound -/

private theorem eq_of_hasDerivAt_eq_on_Ioo_t336 {g h g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hgcont : ContinuousOn g (Set.Icc a b)) (hhcont : ContinuousOn h (Set.Icc a b))
    (hg : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t)
    (hh : ∀ t ∈ Set.Ioo a b, HasDerivAt h (g' t) t)
    (ha : g a = h a) : g b = h b := by
  let d : ℝ → ℝ := g - h
  have hdcont : ContinuousOn d (Set.Icc a b) := hgcont.sub hhcont
  have hdiff : DifferentiableOn ℝ d (interior (Set.Icc a b)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact ((hg t ht).sub (hh t ht)).differentiableAt.differentiableWithinAt
  have hd0 : ∀ t ∈ interior (Set.Icc a b), deriv d t = 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have hd := ((hg t ht).sub (hh t ht)).deriv
    dsimp [d]
    rw [hd]
    ring
  have hle : d a ≤ d b :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hdcont hdiff
      (fun t ht => by rw [hd0 t ht]) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hge : d b ≤ d a :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hdcont hdiff
      (fun t ht => by rw [hd0 t ht]) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hda : d a = 0 := by simp [d, ha]
  have hzero : d b = 0 := le_antisymm (by simpa [hda] using hge) (by simpa [hda] using hle)
  exact sub_eq_zero.mp hzero

theorem linearSieve_eq_jr1965_t336 {F f : ℝ → ℝ} (h : IsLinearSieve F f) :
    ∀ u : ℝ, 0 < u →
      f u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u ∧
        F u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F u := by
  have hstep : ∀ n : ℕ, ∀ u : ℝ, 0 < u → u ≤ (n : ℝ) + 2 →
      f u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u ∧
        F u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F u := by
    intro n
    induction n with
    | zero =>
      intro u hu hu2
      have hu2' : u ≤ 2 := by simpa using hu2
      obtain ⟨hF, hf⟩ := h.2.2.1 u hu hu2'
      exact ⟨by rw [hf, LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f_initial hu2'],
        by rw [hF, LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F_initial hu2']⟩
    | succ n ih =>
      intro u hu hu_le
      by_cases hle : u ≤ (n : ℝ) + 2
      · exact ih u hu hle
      have hgt : (n : ℝ) + 2 < u := lt_of_not_ge hle
      have hu_le' : u ≤ (n : ℝ) + 3 := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hu_le
        linarith
      have ha_pos : 0 < (n : ℝ) + 2 := by positivity
      have hfa := (ih ((n : ℝ) + 2) ha_pos le_rfl).1
      have hFa := (ih ((n : ℝ) + 2) ha_pos le_rfl).2
      have hf_eq : f u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u := by
        have hmul := eq_of_hasDerivAt_eq_on_Ioo_t336 (g := fun t : ℝ => t * f t)
          (h := fun t : ℝ => t * LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f t)
          (g' := fun t : ℝ => LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F (t - 1))
          hgt.le
          (continuousOn_id.mul (h.2.1.mono fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos ht.1)))
          (continuousOn_id.mul (LeanLab.AlmostPrimeSums.RosserDelay759.continuousOn_jr1965f.mono
            fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos ht.1)))
          (fun t ht => by
            have hd := (h.2.2.2 t (by linarith [ht.1])).2
            have hEq := (ih (t - 1) (by linarith [ht.1]) (by linarith [ht.1, ht.2, hu_le'])).2
            rwa [hEq] at hd)
          (fun t ht => LeanLab.AlmostPrimeSums.RosserDelay759.hasDerivAt_mul_jr1965f (by linarith [ht.1]))
          (by simp [hfa])
        exact mul_left_cancel₀ (ne_of_gt hu) hmul
      have hF_eq : F u = LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F u := by
        have hmul := eq_of_hasDerivAt_eq_on_Ioo_t336 (g := fun t : ℝ => t * F t)
          (h := fun t : ℝ => t * LeanLab.AlmostPrimeSums.RosserDelay759.jr1965F t)
          (g' := fun t : ℝ => LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f (t - 1))
          hgt.le
          (continuousOn_id.mul (h.1.mono fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos ht.1)))
          (continuousOn_id.mul (LeanLab.AlmostPrimeSums.RosserDelay759.continuousOn_jr1965F.mono
            fun t ht => Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos ht.1)))
          (fun t ht => by
            have hd := (h.2.2.2 t (by linarith [ht.1])).1
            have hEq := (ih (t - 1) (by linarith [ht.1]) (by linarith [ht.1, ht.2, hu_le'])).1
            rwa [hEq] at hd)
          (fun t ht => LeanLab.AlmostPrimeSums.RosserDelay759.hasDerivAt_mul_jr1965F (by linarith [ht.1]))
          (by simp [hFa])
        exact mul_left_cancel₀ (ne_of_gt hu) hmul
      exact ⟨hf_eq, hF_eq⟩
  intro u hu
  obtain ⟨n, hn⟩ := exists_nat_gt u
  exact hstep n u hu (by linarith)

private theorem lowerLogWeight759_le_three_t336 {u : ℝ} (hu : 1 ≤ u) :
    LeanLab.AlmostPrimeSums.Decomp1527b.lowerLogWeight759 u ≤ 3 := by
  unfold LeanLab.AlmostPrimeSums.Decomp1527b.lowerLogWeight759
  split_ifs with h
  · have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · have hu0 : 0 < u := by linarith
    have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [div_le_iff₀ hu0]
    nlinarith [Real.exp_pos (-u)]

theorem jr_mainSum_lower_global_t336 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 2 ≤ D →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) →
      LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K →
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f (log D / log z) -
          C * log D ^ (-(1 / 3 : ℝ))) ≤
          s.mainSum (LeanLab.AlmostPrimeSums.Decomp1527b.rosserWeight D false) := by
  obtain ⟨C, hC, hbound⟩ :=
    LeanLab.AlmostPrimeSums.Decomp1527b.allStopping535_global_comparison759 K hK
  refine ⟨3 * C, by positivity, ?_⟩
  intro s z D hz hzD hP hden
  let u := log D / log z
  let V := ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)
  have hz0 : 0 < z := by linarith
  have hD : 1 < D := by nlinarith
  have hlz : 0 < log z := log_pos (by linarith)
  have hLow : 2 ≤ u := by
    apply (le_div_iff₀ hlz).mpr
    have h := log_le_log (pow_pos hz0 2) hzD
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hV : 0 ≤ V := Finset.prod_nonneg fun p hp =>
    (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))).le
  have hfilter := Finset.filter_eq_self.mpr hP
  have hstop := LeanLab.AlmostPrimeSums.RosserRecursion759.subsetMain535_eq_stopping s D z false
  simp only [hfilter, LeanLab.AlmostPrimeSums.RosserRecursion759.subsetMain535_eq_mainSum,
    LeanLab.AlmostPrimeSums.RosserRecursion759.prefixVolume535,
    Bool.false_eq_true, ite_false] at hstop
  rw [hstop]
  have h := hbound s false D z hz hD (by simp) (fun _ => hLow) hden
  simp only [LeanLab.AlmostPrimeSums.RosserRecursion759.prefixVolume535, hfilter,
    LeanLab.AlmostPrimeSums.Decomp1527b.jrResidual759,
    LeanLab.AlmostPrimeSums.Decomp1527b.jrWeight759,
    Bool.false_eq_true, ite_false] at h
  change LeanLab.AlmostPrimeSums.RosserRecursion759.allStopping535 s false D z ≤ V *
    (1 - LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u +
      C * log D ^ (-(1 / 3 : ℝ)) *
        LeanLab.AlmostPrimeSums.Decomp1527b.lowerLogWeight759 u) at h
  have he : C * log D ^ (-(1 / 3 : ℝ)) *
        LeanLab.AlmostPrimeSums.Decomp1527b.lowerLogWeight759 u ≤
      C * log D ^ (-(1 / 3 : ℝ)) * 3 :=
    mul_le_mul_of_nonneg_left (lowerLogWeight759_le_three_t336 (by linarith : (1 : ℝ) ≤ u))
      (mul_nonneg hC.le (Real.rpow_nonneg (log_pos hD).le _))
  have hh := mul_le_mul_of_nonneg_left he hV
  change V * (LeanLab.AlmostPrimeSums.RosserDelay759.jr1965f u -
      (3 * C) * log D ^ (-(1 / 3 : ℝ))) ≤
    V + -LeanLab.AlmostPrimeSums.RosserRecursion759.allStopping535 s false D z
  linarith only [h, hh]

/-! #### LinearDensity for odd primes with `g(p) = 1 / (p - 1)` -/

private theorem mertensConst_nn_t336 :
    0 ≤ Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ := by
  have h1 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : (0 : ℝ) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ :=
    tsum_nonneg LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.summand_nonneg
  linarith

private theorem primeBlock_le_t336 {X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCre : 0 ≤ C := by rw [hC]; exact mertensConst_nn_t336
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by linarith [show (2 : ℝ) ≤ (Y : ℝ) by exact_mod_cast (le_trans hX hXY)])
  have hE : ∀ z : ℕ, 2 ≤ z →
      |LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (z : ℝ)| ≤ C / Real.log (z : ℝ) := fun z hz => by
    rw [hC]; exact LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p.abs_le (by exact_mod_cast hz)
  have hSY : (∑ p ∈ (Finset.Ioc 0 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p; rw [Nat.floor_natCast]; ring
  have hSX : (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (X : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p; rw [Nat.floor_natCast]; ring
  have hun : (Finset.Ioc 0 Y).filter Nat.Prime
      = (Finset.Ioc 0 X).filter Nat.Prime ∪ (Finset.Ioc X Y).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le X) hXY]
  have hdisj : Disjoint ((Finset.Ioc 0 X).filter Nat.Prime) ((Finset.Ioc X Y).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb; omega
  have hsplit : (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ)) +
        (LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
          LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)) := by
    rw [hun, Finset.sum_union hdisj] at hSY; linarith [hSY, hSX]
  have hEY := (abs_le.mp (hE Y (le_trans hX hXY))).2
  have hEX := (abs_le.mp (hE X hX)).1
  have hCY : C / Real.log (Y : ℝ) ≤ C / Real.log (X : ℝ) :=
    div_le_div_of_nonneg_left hCre hlogX (Real.log_le_log (by linarith) (by exact_mod_cast hXY))
  rw [hsplit, Real.log_div hlogY.ne' hlogX.ne', hC]
  linarith [hEY, hEX, hCY]

private theorem local_factor_split_t336 {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2))) := by
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h4 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h3, h4, inv_div, inv_div]; field_simp; ring

private theorem extra_factor_tail_t336 :
    ∀ (S : Finset ℕ) (w : ℝ), 2 ≤ w →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ)) →
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 + 6 / log w := by
  intro S w hw hS
  set a : ℕ := max 3 ⌈w⌉₊
  have ha3 : 3 ≤ a := le_max_left _ _
  have hwa : w ≤ (a : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_max_right _ _)
  set b : ℕ := S.sup id + 1
  have hsub : S ⊆ Finset.image (fun i => a + i) (range b) := by
    intro p hp
    obtain ⟨_, h2p, hwp⟩ := hS p hp
    have hap : a ≤ p := max_le (by omega) (Nat.ceil_le.mpr hwp)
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
  have hnn : ∀ p ∈ S, 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := fun p hp => by
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    exact div_nonneg zero_le_one (by nlinarith)
  set T := ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hnn
  have hTle : T ≤ g a := by
    have e1 : T ≤ ∑ n ∈ Finset.image (fun i => a + i) (range b), 1 / ((n : ℝ) * ((n : ℝ) - 2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      have h3 : (3 : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + i)
      exact div_nonneg zero_le_one (by nlinarith)
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at e1
    have e2 : ∑ i ∈ range b, 1 / (((a + i : ℕ) : ℝ) * (((a + i : ℕ) : ℝ) - 2)) ≤
        ∑ i ∈ range b, (g (a + i) - g (a + (i + 1))) :=
      Finset.sum_le_sum fun i _ => by simpa [add_assoc] using hterm (a + i) (by omega)
    rw [Finset.sum_range_sub' (fun i => g (a + i))] at e2
    have hgpos : 0 ≤ g (a + b) := by
      simp only [hg]
      have : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + b)
      exact div_nonneg zero_le_one (by linarith)
    simp only [add_zero] at e2; linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hga1 : g a ≤ 1 := by simp only [hg]; rw [div_le_one (by linarith)]; linarith
  have hga3 : g a ≤ 3 / w := by
    simp only [hg]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hlog : 0 < log w := log_pos (by linarith)
  have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have h3w : 3 / w ≤ 3 / log w := div_le_div_of_nonneg_left (by norm_num) hlog hlogw
  have hprod : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ exp T := by
    rw [hT, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp => by linarith [hnn p hp])
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have hexp : exp T ≤ 1 + 2 * T := by
    have h := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg hT0]; linarith)
    rw [abs_of_nonneg hT0] at h; linarith [le_abs_self (exp T - 1)]
  linarith

private theorem exp_le_one_add_two_mul_t336 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_le (abs_le.mpr ⟨by linarith, h1⟩)
  rw [abs_of_nonneg h0] at h; linarith [le_abs_self (exp x - 1)]

private theorem neg_log_one_sub_le_t336 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have h1' : -log (1 - x) = log (1 / (1 - x)) := by
    rw [log_div one_ne_zero hpos.ne', log_one, zero_sub]
  have h2 : log (1 / (1 - x)) ≤ x / (1 - x) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - x) by positivity)
    have h3 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
    linarith
  have h4 : x / (1 - x) ≤ x + 2 * x ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith
  linarith [h1', h2]

private theorem log_ratio_le_t336 {X Y L L' : ℝ} (hX2 : 2 ≤ X) (hY3 : 3 ≤ Y)
    (hlogX1 : Real.log 2 ≤ Real.log X) (hlogX2 : L - 2 / L ≤ Real.log X)
    (hlogY : Real.log Y ≤ L' + Real.log 2) (hL : Real.log 2 ≤ L) (hLL' : L < L') :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (L' / L) + 8 / L := by
  have hL0 : 0 < L := lt_of_lt_of_le (log_pos (by norm_num)) hL
  have hL'0 : 0 < L' := by linarith
  have hlogX : 0 < Real.log X := lt_of_lt_of_le (log_pos (by norm_num)) hlogX1
  have hlogY : 0 < Real.log Y :=
    lt_of_lt_of_le (log_pos (by norm_num : (1 : ℝ) < 3)) (Real.log_le_log (by norm_num) hY3)
  have hlog2lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hmain : Real.log Y / Real.log X ≤ (L' / L) * (1 + 8 / L) := by
    rw [div_le_iff₀ hlogX]
    have hcoeff : 0 ≤ (L' / L) * (1 + 8 / L) := by positivity
    rcases le_total L 2 with hcase | hcase
    · have hR := mul_le_mul_of_nonneg_left hlogX1 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * Real.log 2 := by
        rw [show (L' / L) * (1 + 8 / L) * Real.log 2 = L' * (L + 8) * Real.log 2 / L ^ 2 by field_simp,
          le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
        have e1 : L ^ 2 * L' ≤ 2 * L * L' := mul_le_mul_of_nonneg_right (by nlinarith) hL'0.le
        have e2 : L ^ 2 * Real.log 2 ≤ L * L' * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
        have hLle : L ≤ 4 * Real.log 2 := by linarith
        nlinarith
      exact hgoal.trans hR
    · have hR := mul_le_mul_of_nonneg_left hlogX2 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * (L - 2 / L) := by
        rw [show (L' / L) * (1 + 8 / L) * (L - 2 / L) =
          L' * (1 + 8 / L - 2 / L ^ 2 - 16 / L ^ 3) by field_simp; ring]
        have e1 : 2 / L ≤ 1 := (div_le_one hL0).mpr hcase
        have e2 : 16 / L ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]; nlinarith
        have h3 : Real.log 2 ≤ 8 - 2 / L - 16 / L ^ 2 := by linarith
        have hEq : L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) = 8 - 2 / L - 16 / L ^ 2 := by field_simp
        have hfactor : 0 ≤ 8 / L - 2 / L ^ 2 - 16 / L ^ 3 := by nlinarith
        have h4 : Real.log 2 ≤ L' * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by
          have := mul_le_mul_of_nonneg_right hLL'.le hfactor; linarith
        nlinarith
      exact hgoal.trans hR
  have h1 := Real.log_le_log (by positivity) hmain
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hL'0.ne' hL0.ne'] at h1
  rw [Real.log_div hL'0.ne' hL0.ne']
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 8 / L by positivity)
  linarith

private theorem one_add_sum_le_prod_t336 {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : 1 + ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 + g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h2 : 1 ≤ ∏ i ∈ s, (1 + g i) :=
      Finset.one_le_prod fun i hi => by linarith [hg i (Finset.mem_insert_of_mem hi)]
    have h3 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem mertens_block_inv_t336 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCnn : 0 ≤ C := mertensConst_nn_t336
  set K4 : ℝ := 32 + 4 * C with hK4
  have hK4nn : 0 ≤ K4 := by linarith
  set C6 : ℝ := Real.exp (K4 / Real.log 2) with hC6
  have hC6pos : 0 < C6 := Real.exp_pos _
  refine ⟨(C6 + 2) * K4, mul_nonneg (by linarith) hK4nn, fun S w w' hw hww' hS => ?_⟩
  have hw0 : 0 < w := by linarith
  have hL : 0 < log w := log_pos (by linarith)
  have hL' : 0 < log w' := log_pos (by linarith)
  have hceilw : ⌈w⌉₊ ≤ ⌈w'⌉₊ := Nat.ceil_le_ceil hww'.le
  have hY3 : 3 ≤ ⌈w'⌉₊ := by
    have h1 : (2 : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil w')
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast h1 : 2 < ⌈w'⌉₊)
  have hX2 : 2 ≤ max 2 (⌈w⌉₊ - 1) := le_max_left _ _
  have hXY : max 2 (⌈w⌉₊ - 1) ≤ ⌈w'⌉₊ := max_le (by omega) ((Nat.sub_le _ _).trans hceilw)
  have hsub : S ⊆ (Finset.Ioc (max 2 (⌈w⌉₊ - 1)) ⌈w'⌉₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hp3, hwp, hpw'⟩ := hS p hp
    have hqp : ⌈w⌉₊ ≤ p := Nat.ceil_le.mpr hwp
    have hpY : p ≤ ⌈w'⌉₊ := by
      have h1 : (p : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le hpw' (Nat.le_ceil w')
      exact_mod_cast h1.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hpY⟩, hpp⟩
    rcases le_total ⌈w⌉₊ 3 with h | h
    · rw [max_eq_left (by omega)]; omega
    · rw [max_eq_right (by omega)]; omega
  have hsum : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (⌈w'⌉₊ : ℝ) / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) +
        C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) + C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    simpa only [← hC] using primeBlock_le_t336 hX2 hXY
  have hXw : (w - 1 : ℝ) ≤ ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) := by
    have h1 : (w : ℝ) ≤ (⌈w⌉₊ : ℝ) := Nat.le_ceil w
    rcases le_total ⌈w⌉₊ 3 with h | h
    · have hw3 : w ≤ (3 : ℝ) := Nat.ceil_le.mp h
      rw [max_eq_left (by omega)]; norm_num; linarith
    · rw [max_eq_right (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hYle : (⌈w'⌉₊ : ℝ) ≤ w' + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hlogX_lo1 : Real.log 2 ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  set X' : ℝ := Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) with hX'def
  have hlogX_lo2 : log w - 2 / log w ≤ X' := by
    rw [hX'def]
    have h1 : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hXw
    have h4 : Real.log (w - 1) = log w + Real.log (1 - 1 / w) := by
      have heq : (w - 1 : ℝ) = w * (1 - 1 / w) := by field_simp [hw0.ne']
      have hne2 : (1 : ℝ) - 1 / w ≠ 0 := by
        rw [show (1 : ℝ) - 1 / w = (w - 1) / w by field_simp [hw0.ne']]
        exact div_ne_zero (by linarith) hw0.ne'
      rw [heq, Real.log_mul hw0.ne' hne2]
    have h2 : -2 / w ≤ Real.log (1 - 1 / w) := by
      have hx : 1 / w ≤ 1 / 2 := by rw [div_le_iff₀ hw0]; linarith
      have h := neg_log_one_sub_le_t336 (x := 1 / w) (by positivity) hx
      rw [show 2 * (1 / w) ^ 2 = 2 / w ^ 2 by ring] at h
      have h3 : 2 / w ^ 2 ≤ 1 / w := (div_le_div_iff₀ (by positivity) hw0).mpr (by nlinarith)
      linarith
    have h5 : 2 / w ≤ 2 / log w :=
      div_le_div_of_nonneg_left (by norm_num) hL (le_trans (log_le_sub_one_of_pos hw0) (by linarith))
    linarith
  have hlogY : Real.log (⌈w'⌉₊ : ℝ) ≤ log w' + Real.log 2 := by
    calc Real.log (⌈w'⌉₊ : ℝ) ≤ Real.log (w' + 1) := Real.log_le_log (by positivity) hYle
      _ ≤ Real.log (2 * w') := Real.log_le_log (by linarith) (by linarith)
      _ = log w' + Real.log 2 := by rw [Real.log_mul (by norm_num) (by linarith), add_comm]
  have hratio := log_ratio_le_t336 (X := ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) (Y := (⌈w'⌉₊ : ℝ))
    (L := log w) (L' := log w') (by exact_mod_cast hX2) (by exact_mod_cast hY3)
    hlogX_lo1 hlogX_lo2 hlogY (log_le_log (by norm_num) hw) (log_lt_log (by linarith) hww')
  have hlogX_half : log w / 2 ≤ X' := by
    rw [hX'def]
    have hA : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hXw
    have hB : log w - Real.log 2 ≤ Real.log (w - 1) := by
      have h0 : Real.log (w / 2) ≤ Real.log (w - 1) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div hw0.ne' (by norm_num)] at h0; linarith
    rcases le_total (log w) (2 * Real.log 2) with h | h <;> linarith
  have hC1 : C / X' ≤ 2 * C / log w := by
    have h := div_le_div_of_nonneg_left hCnn (by positivity : (0 : ℝ) < log w / 2) hlogX_half
    rwa [show C / (log w / 2) = 2 * C / log w by ring] at h
  have hsum2 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ Real.log (log w' / log w) + (8 + 4 * C) / log w := by
    have : (8 + 4 * C) / log w = 8 / log w + 2 * C / log w + 2 * C / log w := by ring
    linarith
  have hT : (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 6 / log w := by
    have hprod := extra_factor_tail_t336 S w hw
      (fun p hp => ⟨(hS p hp).1, by have := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
    have hbern := one_add_sum_le_prod_t336 S (fun p => 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      (fun p hp => by have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1; exact div_nonneg zero_le_one (by nlinarith))
    linarith
  have hsumsq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 12 / log w := by
    calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2)
        ≤ ∑ p ∈ S, 2 / ((p : ℝ) * ((p : ℝ) - 2)) := Finset.sum_le_sum fun p hp => by
          have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
          rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
      _ = 2 * (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 12 / log w := by linarith
  have hlogprod : Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ≤ Real.log (log w' / log w) + K4 / log w := by
    rw [Real.log_prod fun p hp => inv_ne_zero (by
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith)]
    have hterm : ∀ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := fun p hp => by
      rw [Real.log_inv]
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      have h := neg_log_one_sub_le_t336 (x := 1 / (p : ℝ)) (by positivity)
        (by rw [div_le_iff₀ (by linarith)]; linarith)
      rwa [show 2 * (1 / (p : ℝ)) ^ 2 = 2 / (p : ℝ) ^ 2 by ring] at h
    calc ∑ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹)
        ≤ ∑ p ∈ S, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ S, 1 / (p : ℝ)) + 2 * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Real.log (log w' / log w) + K4 / log w := by
          rw [hK4, show (32 + 4 * C) / log w = (8 + 4 * C) / log w + 2 * (12 / log w) by ring]; linarith
  have hprodpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := Finset.prod_pos fun p hp => by
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    rw [inv_pos, sub_pos, div_lt_one (by linarith)]; linarith
  have hprod_le : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (log w' / log w) * Real.exp (K4 / log w) := by
    rw [← Real.exp_log hprodpos, ← Real.exp_log (div_pos hL' hL), ← Real.exp_add]
    exact Real.exp_le_exp.mpr hlogprod
  refine hprod_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total K4 (log w) with hcase | hcase
  · have hexp := exp_le_one_add_two_mul_t336 (div_nonneg hK4nn hL.le) ((div_le_one hL).mpr hcase)
    have hK : 2 * (K4 / log w) ≤ ((C6 + 2) * K4) / log w := by
      rw [show 2 * (K4 / log w) = (2 * K4) / log w by ring, div_le_div_iff₀ hL hL]
      nlinarith [mul_nonneg hK4nn hL.le]
    linarith
  · have hC6' : Real.exp (K4 / log w) ≤ C6 := by
      rw [hC6]; exact Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_left hK4nn (log_pos (by norm_num)) (log_le_log (by norm_num) hw))
    have hK : C6 ≤ ((C6 + 2) * K4) / log w := by
      rw [le_div_iff₀ hL]; nlinarith [mul_nonneg hC6pos.le (sub_nonneg.mpr hcase)]
    linarith

theorem linearDensity_prod_t336 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := mertens_block_inv_t336
  refine ⟨K1 + 6 + K1 * 6 / log 2, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hL : 0 < log w := log_pos (by linarith)
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => local_factor_split_t336 (by exact_mod_cast (hS p hp).2.1)
  have hA := hM S w w' hw hww' hS
  have hB := extra_factor_tail_t336 S w hw
    (fun p hp => ⟨(hS p hp).1, by have := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) :=
    Finset.prod_nonneg fun p hp => by
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := div_nonneg zero_le_one (by nlinarith)
      linarith
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + 6 / log w) :=
        mul_le_mul hA hB hBnn (by positivity)
    _ ≤ log w' / log w * (1 + (K1 + 6 + K1 * 6 / log 2) / log w) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hq : K1 * 6 / log w / log w ≤ K1 * 6 / log 2 / log w :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (log_pos (by norm_num))
              (log_le_log (by norm_num) hw)) hL.le
        have e1 : (1 + K1 / log w) * (1 + 6 / log w) =
            1 + (K1 + 6) / log w + K1 * 6 / log w / log w := by field_simp; ring
        have e2 : 1 + (K1 + 6 + K1 * 6 / log 2) / log w =
            1 + (K1 + 6) / log w + K1 * 6 / log 2 / log w := by field_simp; ring
        linarith

/-! #### Mertens' third theorem and Euler product lower bound -/

private theorem log_one_sub_add_abs_le_t336 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have ht1 : 0 < 1 - t := by linarith
  have hle : Real.log (1 - t) + t ≤ 0 := by
    have h := Real.one_sub_inv_le_log_of_pos (inv_pos.mpr ht1)
    rw [Real.log_inv, inv_inv] at h; linarith
  have hge : -(2 * t ^ 2) ≤ Real.log (1 - t) + t := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht1)
    rw [Real.log_inv] at h
    have h2 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
    have h5 : t * t / (1 - t) ≤ 2 * t ^ 2 := by rw [div_le_iff₀ ht1]; nlinarith
    have h6 : t - t / (1 - t) = -(t * t / (1 - t)) := by field_simp [ht1.ne']; ring
    linarith
  exact abs_le.mpr ⟨hge, hle⟩

private theorem tendsto_prod_strict_mul_log_t336 :
    Tendsto (fun z : ℝ => (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log z)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hsumm : Summable (fun n : ℕ => if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => 2 / (n : ℝ) ^ 2)
      (by simpa only [mul_one_div] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2) ?_
    intro n
    by_cases hn : n.Prime
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
      rw [if_pos hn, Real.norm_eq_abs]
      have ht := log_one_sub_add_abs_le_t336 (1 / (n : ℝ)) (by positivity)
        (by rw [div_le_iff₀ (by linarith)]; linarith)
      calc |Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)| ≤ 2 * (1 / (n : ℝ)) ^ 2 := ht
        _ = 2 / (n : ℝ) ^ 2 := by ring
    · rw [if_neg hn, norm_zero]; positivity
  set T : ℝ := ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) with hT
  have hS : Tendsto (fun N : ℕ => ∑ p ∈ N.primesLE, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
      atTop (𝓝 T) := by
    rw [hT, LeanLab.BS2022GRH.PortedMertens.Mertens.tsum_primes_eq_tsum_ite]
    refine ((hsumm.hasSum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr'
      (Filter.Eventually.of_forall fun N => ?_)
    simp only [Function.comp_apply, ← Finset.sum_filter]
    congr 1; rw [Nat.primesLE_eq_filter_Icc_one]; ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.one_lt.le, by omega⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨by omega, h2⟩⟩
  have hu : Tendsto (fun N : ℕ => (∑ p ∈ N.primesLE, 1 / (p : ℝ)) - Real.log (Real.log N))
      atTop (𝓝 (Real.eulerMascheroniConstant + T)) := by
    simpa only [Function.comp_def, Nat.floor_natCast, hT] using
      LeanLab.BS2022GRH.PortedMertens.solution.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have harg : Tendsto (fun N : ℕ => (∑ p ∈ N.primesLE, Real.log (1 - 1 / (p : ℝ))) + Real.log (Real.log N))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    have hdiff := hS.sub hu
    rw [show T - (Real.eulerMascheroniConstant + T) = -Real.eulerMascheroniConstant by ring] at hdiff
    refine hdiff.congr' (Filter.Eventually.of_forall fun N => ?_)
    rw [Finset.sum_add_distrib]; ring
  have hprod_le : Tendsto (fun N : ℕ => (∏ p ∈ N.primesLE, (1 - 1 / (p : ℝ))) * Real.log N)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    refine ((Real.continuous_exp.tendsto _).comp harg).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hprod : (∏ p ∈ N.primesLE, (1 - 1 / (p : ℝ))) =
        Real.exp (∑ p ∈ N.primesLE, Real.log (1 - 1 / (p : ℝ))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun p hp => (Real.exp_log ?_).symm
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    simp only [Function.comp_apply]; rw [hprod, Real.exp_add, Real.exp_log hlogpos]
  have hbd : Tendsto (fun N : ℕ => if N.Prime then 1 - 1 / (N : ℝ) else 1) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    by_cases hN : N.Prime
    · rw [if_pos hN, show 1 - 1 / (N : ℝ) - 1 = -(1 / (N : ℝ)) by ring, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    · rw [if_neg hN, sub_self, norm_zero]; positivity
  have hrange : Tendsto (fun N : ℕ => (∏ p ∈ (range N).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log N)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    have hdiv := hprod_le.div hbd one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hne : (if N.Prime then 1 - 1 / (N : ℝ) else 1) ≠ 0 := by
      by_cases h : N.Prime
      · rw [if_pos h]; have h2 : (2 : ℝ) ≤ N := by exact_mod_cast h.two_le
        have : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2; linarith
      · rw [if_neg h]; norm_num
    have hsplit : (∏ p ∈ N.primesLE, (1 - 1 / (p : ℝ))) =
        (∏ p ∈ (range N).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
          (if N.Prime then 1 - 1 / (N : ℝ) else 1) := by
      by_cases h : N.Prime
      · rw [if_pos h]
        have heq : N.primesLE = insert N ((range N).filter Nat.Prime) := by
          ext p; simp only [Nat.mem_primesLE, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
          exact ⟨fun ⟨hle, hp⟩ => by by_cases hpN : p = N; exact Or.inl hpN; exact Or.inr ⟨by omega, hp⟩,
            fun h' => by rcases h' with rfl | ⟨hlt, hp⟩; exact ⟨le_rfl, h⟩; exact ⟨by omega, hp⟩⟩
        rw [heq, Finset.prod_insert (by simp)]; ring
      · rw [if_neg h, mul_one]
        congr 1; ext p; simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hle, hp⟩ => ⟨by have : p ≠ N := fun he => h (he ▸ hp); omega, hp⟩,
          fun ⟨hlt, hp⟩ => ⟨by omega, hp⟩⟩
    dsimp only [Pi.div_apply]; rw [hsplit, div_eq_iff hne]; ring
  have hlog_ratio : Tendsto (fun z : ℝ => Real.log z / Real.log ⌈z⌉₊) atTop (𝓝 1) := by
    have hd : Tendsto (fun z : ℝ => Real.log ⌈z⌉₊ - Real.log z) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_id) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        linarith [Real.log_le_log (by linarith) (Nat.le_ceil z)]
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        have h1 : Real.log (⌈z⌉₊ : ℝ) ≤ Real.log (z + 1) :=
          Real.log_le_log (by linarith [Nat.le_ceil z]) (Nat.ceil_lt_add_one (by linarith)).le
        have h2 : Real.log (z + 1) - Real.log z = Real.log ((z + 1) / z) :=
          (Real.log_div (by linarith) (by linarith)).symm
        have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (z + 1) / z by positivity)
        have h4 : (z + 1) / z - 1 = 1 / z := by field_simp; ring
        linarith
    have hinv : Tendsto (fun z : ℝ => (Real.log ⌈z⌉₊)⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop)).inv_tendsto_atTop
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hd.mul hinv)
    rw [zero_mul, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
    have hlc : Real.log (⌈z⌉₊ : ℝ) ≠ 0 := (Real.log_pos (by linarith [Nat.le_ceil z])).ne'
    field_simp
  have hmain := (hrange.comp tendsto_nat_ceil_atTop).mul hlog_ratio
  rw [mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hlc : Real.log (⌈z⌉₊ : ℝ) ≠ 0 := (Real.log_pos (by linarith [Nat.le_ceil z])).ne'
  simp only [Function.comp_apply]; field_simp

private theorem tendsto_base_prod_mul_log_t336 :
    Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * Real.log z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC)) := by
  have hT : Tendsto (fun z : ℝ => ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ) - 1) ^ 2)) atTop (𝓝 LeanLab.ChenExplicit.twinC) := by
    let s : Set ℕ := {p | p.Prime ∧ 2 < p}
    let f : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2
    have hh : HasProd (s.mulIndicator f) LeanLab.ChenExplicit.twinC :=
      hasProd_subtype_iff_mulIndicator.mp LeanLab.ChenExplicit.twinC_multipliable.hasProd
    simpa only [s, f, Set.mulIndicator, prod_filter, Function.comp_def, Set.mem_ofPred_eq] using
      hh.tendsto_prod_nat.comp (tendsto_nat_ceil_atTop (α := ℝ))
  refine ((tendsto_prod_strict_mul_log_t336.const_mul 2).mul hT).congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with z hz
  let P := (range ⌈z⌉₊).filter Nat.Prime
  let O := (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  have htwo : 2 ∈ P := mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hz), Nat.prime_two⟩
  have herase : P.erase 2 = O := by
    ext p; simp only [P, O, mem_erase, mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hne, h1, h2⟩ => ⟨h1, h2, by have := h2.two_le; omega⟩,
      fun ⟨h1, h2, h3⟩ => ⟨by omega, h1, h2⟩⟩
  have hsplit : (∏ p ∈ O, (1 - 1 / (p : ℝ))) = 2 * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    have hh := prod_erase_mul (s := P) (f := fun p : ℕ => 1 - 1 / (p : ℝ)) htwo
    rw [herase] at hh; norm_num at hh; linarith
  have hfact : (∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1))) =
      2 * (∏ p ∈ P, (1 - 1 / (p : ℝ))) * ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [← hsplit, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2
    field_simp; ring
  rw [hfact]; ring

theorem mertens_V_lower_t336 {η α : ℝ} (hη : 0 < η) (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ d : ℕ, 1 ≤ d → d ≤ N →
      ∀ z : ℝ, (N : ℝ) ^ α ≤ z → z ≤ (N : ℝ) →
        (2 * Real.exp (-Real.eulerMascheroniConstant) - η) * CN (d * N) / Real.log z ≤
          ∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1)) := by
  set c0 : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant)
  have hc0 : 0 < c0 := by positivity
  set η1 : ℝ := min (η / 2) (c0 / 2)
  have hη1 : 0 < η1 := lt_min (by positivity) (by positivity)
  obtain ⟨Z1, hZ1⟩ := eventually_atTop.mp
    (tendsto_base_prod_mul_log_t336.eventually
      (Ioi_mem_nhds (show (c0 - η1) * LeanLab.ChenExplicit.twinC <
        c0 * LeanLab.ChenExplicit.twinC by
        nlinarith [LeanLab.ChenExplicit.twinC_pos])))
  set m0 : ℕ := ⌊2 / α⌋₊ + 1
  have hlim_tail : Tendsto (fun z : ℝ => (1 + 2 / z) ^ m0) atTop (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ => 1 + 2 / z) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using h1.pow m0
  have hratio_gt : 1 < (c0 - η1) / (c0 - η) ∨ c0 ≤ η := by
    by_cases h : c0 ≤ η
    · exact Or.inr h
    · push_neg at h
      left
      rw [one_lt_div (by linarith)]
      linarith [min_le_left (η / 2) (c0 / 2)]
  have hZ2_ex : ∃ Z2 : ℝ, ∀ z : ℝ, Z2 ≤ z →
      (c0 - η) * (1 + 2 / z) ^ m0 ≤ c0 - η1 := by
    rcases hratio_gt with hgt | hle
    · obtain ⟨Z2, hZ2⟩ := eventually_atTop.mp (hlim_tail.eventually (Iio_mem_nhds hgt))
      refine ⟨Z2, fun z hz => ?_⟩
      have h1 := (hZ2 z hz).le
      have hcη : 0 < c0 - η := by
        by_contra hc; push_neg at hc
        have := div_nonpos_of_nonneg_of_nonpos (by linarith [min_le_right (η / 2) (c0 / 2)]) hc
        linarith
      exact (le_div_iff₀ hcη).mp (by rwa [mul_comm] at h1 ▸ h1) |> fun h => by
        have := (lt_div_iff₀ hcη).mp (hZ2 z hz); linarith
    · refine ⟨1, fun z hz => ?_⟩
      have h1 : 0 ≤ (1 + 2 / z) ^ m0 := by positivity
      have h2 : 0 ≤ c0 - η1 := by linarith [min_le_right (η / 2) (c0 / 2)]
      nlinarith
  obtain ⟨Z2, hZ2⟩ := hZ2_ex
  set Zmax : ℝ := max (max Z1 Z2) 4
  have hlim_pow : Tendsto (fun N : ℕ => (N : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim_pow.eventually (eventually_ge_atTop Zmax))
  refine ⟨max N₀ 2, fun N hN hEven d hd1 hdN z hzlo hzhi => ?_⟩
  have hN0' : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hzmax : Zmax ≤ z := le_trans (hN₀ N hN0') hzlo
  have hz4 : 4 ≤ z := le_trans (le_max_right _ _) hzmax
  have hzZ1 : Z1 ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hzmax
  have hzZ2 : Z2 ≤ z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hzmax
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  set O := (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  set Dlt := (d * N).primeFactors.filter (fun p => 2 < p ∧ (p : ℝ) < z)
  set Dge := (d * N).primeFactors.filter (fun p => 2 < p ∧ ¬ (p : ℝ) < z)
  have hdisj : Disjoint (Wu41.PS (d * N) 0 z) Dlt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hcop := (Wu41.mem_PS.mp hp1).2.2.2
    have hdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp2).1
    exact (Nat.Prime.coprime_iff_not_dvd (Wu41.mem_PS.mp hp1).1).mp hcop hdvd
  have hunion : Wu41.PS (d * N) 0 z ∪ Dlt = O := by
    ext p
    simp only [Finset.mem_union, Wu41.mem_PS, Finset.mem_filter, Nat.mem_primeFactors,
      Finset.mem_range, O, Dlt]
    constructor
    · rintro (⟨hpp, _, hpz, hcop⟩ | ⟨⟨hpp, _, _⟩, h2p, hpz⟩)
      · have hp2 : 2 < p := by
          rcases hpp.eq_two_or_odd with rfl | _
          · exfalso
            have h2dN : 2 ∣ d * N := dvd_mul_of_dvd_right (even_iff_two_dvd.mp hEven) d
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop h2dN
          · have := hpp.two_le; omega
        exact ⟨Nat.lt_ceil.mpr hpz, hpp, hp2⟩
      · exact ⟨Nat.lt_ceil.mpr hpz, hpp, h2p⟩
    · rintro ⟨hpz, hpp, h2p⟩
      have hpzr : (p : ℝ) < z := Nat.lt_ceil.mp hpz
      by_cases hdvd : p ∣ d * N
      · exact Or.inr ⟨⟨hpp, hdvd, by positivity⟩, h2p, hpzr⟩
      · exact Or.inl ⟨hpp, Nat.cast_nonneg p, hpzr, (Nat.Prime.coprime_iff_not_dvd hpp).mpr hdvd⟩
  have hprodO : ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1)) =
      (∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1))) *
      ∏ p ∈ Dlt, (1 - 1 / ((p : ℝ) - 1)) := by
    rw [← hunion, Finset.prod_union hdisj]
  have hDlt_pos : 0 < ∏ p ∈ Dlt, (1 - 1 / ((p : ℝ) - 1)) := Finset.prod_pos fun p hp => by
    have h2p : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  have hDlt_inv : (∏ p ∈ Dlt, (1 - 1 / ((p : ℝ) - 1)))⁻¹ =
      ∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    have h1 : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by field_simp; ring
    rw [h1, inv_div]
  have hPS_eq : ∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1)) =
      (∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1))) * ∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [← hDlt_inv, hprodO, mul_inv_cancel_right₀ hDlt_pos.ne']
  have hodd_split : oddFactor (d * N) =
      (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      ∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    unfold oddFactor
    have h1 : (d * N).primeFactors.filter (2 < ·) = Dlt ∪ Dge := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Dlt, Dge]
      tauto
    have hdj : Disjoint Dlt Dge := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [h1, Finset.prod_union hdj]
  have hDge_card : Dge.card ≤ m0 := by
    have hpow : z ^ Dge.card ≤ ((d * N : ℕ) : ℝ) := by
      calc z ^ Dge.card
          = ∏ _p ∈ Dge, z := by simp
        _ ≤ ∏ p ∈ Dge, (p : ℝ) := Finset.prod_le_prod (fun _ _ => by linarith) fun p hp =>
            not_lt.mp (Finset.mem_filter.mp hp).2.2
        _ = ((∏ p ∈ Dge, p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((d * N : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (by positivity)
              ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
                (Nat.prod_primeFactors_dvd (d * N)))
    have hNpow : ((N : ℝ) ^ α) ^ Dge.card ≤ (N : ℝ) ^ (2 : ℕ) := by
      calc ((N : ℝ) ^ α) ^ Dge.card
          ≤ z ^ Dge.card := pow_le_pow_left₀ (by positivity) hzlo _
        _ ≤ ((d * N : ℕ) : ℝ) := hpow
        _ ≤ (N : ℝ) ^ (2 : ℕ) := by
            push_cast; rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdN) (Nat.cast_nonneg N)
    rw [← Real.rpow_natCast ((N : ℝ) ^ α), ← Real.rpow_mul (Nat.cast_nonneg N),
      ← Real.rpow_natCast (N : ℝ)] at hNpow
    have hle := (Real.rpow_le_rpow_left_iff (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < N)).mp hNpow
    have hdiv : (Dge.card : ℝ) ≤ 2 / α := (le_div_iff₀ hα).mpr (by linarith)
    have : Dge.card ≤ ⌊2 / α⌋₊ := Nat.le_floor hdiv
    omega
  have hDge_le : ∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (1 + 2 / z) ^ m0 := by
    have h1 : ∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (1 + 2 / z) ^ Dge.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun p hp => by
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
        exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
      have hzp : z ≤ (p : ℝ) := not_lt.mp (Finset.mem_filter.mp hp).2.2
      rw [show ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) by
        field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring]
      have : 1 / ((p : ℝ) - 2) ≤ 2 / z := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    exact h1.trans (pow_le_pow_right₀ (by linarith [show (0 : ℝ) < 2 / z by positivity]) hDge_card)
  have hO_ge : (c0 - η1) * LeanLab.ChenExplicit.twinC / Real.log z ≤
      ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1)) := by
    have hlt := hZ1 z hzZ1
    exact (div_le_iff₀ hlogz).mpr hlt.le
  have hDlt_ge : oddFactor (d * N) / (1 + 2 / z) ^ m0 ≤
      ∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have hpos : 0 < (1 + 2 / z) ^ m0 := by positivity
    rw [div_le_iff₀ hpos, hodd_split]
    exact mul_le_mul_of_nonneg_left hDge_le (Finset.prod_nonneg fun p hp => by
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
      exact div_nonneg (by linarith) (by linarith))
  rw [hPS_eq]
  have hprod_ge := mul_le_mul hO_ge hDlt_ge (by positivity)
    (Finset.prod_nonneg fun p hp => by
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
      have : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith)
  have hstep : (c0 - η) * CN (d * N) / Real.log z ≤
      (c0 - η1) * LeanLab.ChenExplicit.twinC / Real.log z * (oddFactor (d * N) / (1 + 2 / z) ^ m0) := by
    unfold CN
    have hpos : 0 < (1 + 2 / z) ^ m0 := by positivity
    have h1 := hZ2 z hzZ2
    have h2 : (c0 - η) ≤ (c0 - η1) / (1 + 2 / z) ^ m0 := (le_div_iff₀ hpos).mpr h1
    have h3 : 0 ≤ oddFactor (d * N) * LeanLab.ChenExplicit.twinC / Real.log z := by
      have := CN_pos (d * N); unfold CN at this; exact div_nonneg this.le hlogz.le
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have heq1 : (c0 - η) * (oddFactor (d * N) * LeanLab.ChenExplicit.twinC / Real.log z) =
        (c0 - η) * (oddFactor (d * N) * LeanLab.ChenExplicit.twinC) / Real.log z := by ring
    have heq2 : (c0 - η1) / (1 + 2 / z) ^ m0 *
          (oddFactor (d * N) * LeanLab.ChenExplicit.twinC / Real.log z) =
        (c0 - η1) * LeanLab.ChenExplicit.twinC / Real.log z *
          (oddFactor (d * N) / (1 + 2 / z) ^ m0) := by ring
    linarith
  exact hstep.trans hprod_ge

/-! ### Part 4. Per-tuple sieve bound, BV remainder, `Theta` lower bound, and Case C -/

private theorem card_A_filter_dvd_eq_piAP_t336 {N m : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    (hm : 1 ≤ m) (hcop : m.Coprime N) :
    (((Wu04.A N).filter (fun a => m ∣ a)).card : ℝ) = piAP (N : ℝ) m N := by
  unfold Wu04.A piAP piN
  rw [Nat.floor_natCast]
  congr 1
  have hNnotPrime : ¬ N.Prime := by
    intro hp
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · obtain ⟨r, hr⟩ := hEven; omega
  have heq : (((range (N + 1)).filter Nat.Prime).image (fun p => N - p)).filter (fun a => m ∣ a) =
      ((Icc 1 N).filter (fun n => n % m = N % m ∧ n.Prime)).image (fun p => N - p) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨p, ⟨hpN, hpp⟩, rfl⟩, hmdvd⟩
      refine ⟨p, ⟨⟨hpp.one_lt.le, by omega⟩, ?_, hpp⟩, rfl⟩
      have h1 : (N - p) % m = 0 := Nat.mod_eq_zero_of_dvd hmdvd
      have hle : p ≤ N := by omega
      have hsub : p + (N - p) = N := Nat.add_sub_of_le hle
      have h2 := congrArg (· % m) hsub
      rw [Nat.add_mod, h1, add_zero, Nat.mod_mod] at h2
      exact h2
    · rintro ⟨p, ⟨⟨_, hpN⟩, hmod, hpp⟩, rfl⟩
      refine ⟨⟨p, ⟨by omega, hpp⟩, rfl⟩, ?_⟩
      exact Nat.dvd_of_mod_eq_zero (by
        have hsub : p + (N - p) = N := Nat.add_sub_of_le hpN
        have h1 : (p + (N - p)) % m = N % m := congrArg (· % m) hsub
        rw [Nat.add_mod, hmod] at h1
        have hlt : (N - p) % m < m := Nat.mod_lt _ (by omega)
        have hlt2 : N % m < m := Nat.mod_lt _ (by omega)
        by_contra hne
        have hpos : 0 < (N - p) % m := Nat.pos_of_ne_zero hne
        by_cases hsum : N % m + (N - p) % m < m
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsubm : (N % m + (N - p) % m) % m = N % m + (N - p) % m - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsubm] at h1; omega)
  rw [heq, Finset.card_image_of_injOn]
  intro p hp q hq hEq
  have hpN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hqN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  omega

private theorem per_tuple_sieve_t336 {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) {k : ℕ} {s : ℝ} (hs2 : 2 < s) (hs10 : s ≤ 10)
    {ε : ℝ} (hε : 0 < ε) (hnorm_gt : ε / 2 < Wu04.normalized f s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ i V Δ, Wu04.UkData δ k N i V Δ →
      ∀ t ∈ Wu41.Tset N i V Δ,
        (Wu04.normalized f s - ε / 2) *
          (4 * Wu04.li N * CN (Wu04.modulus t * N) /
            ((Wu04.modulus t).totient * Real.log (Wu04.Q δ N / Wu04.modulus t)))
        - ∑ q ∈ (∏ p ∈ Wu41.PS (Wu04.modulus t * N) 0
              ((Wu04.Q δ N / Wu04.modulus t) ^ (1 / s)), p).divisors.filter
              (fun q : ℕ => (q : ℝ) < Wu04.Q δ N / Wu04.modulus t),
            |piAP (N : ℝ) (Wu04.modulus t * q) N -
              liD (N : ℝ) / ((Wu04.modulus t * q).totient : ℝ)|
        ≤ (Wu41.S (Wu04.A N) (Wu04.modulus t) (Wu04.modulus t * N)
            ((Wu04.Q δ N / Wu04.modulus t) ^ (1 / s)) : ℝ) := by
  obtain ⟨K, hK, hLD⟩ := linearDensity_prod_t336
  obtain ⟨C, hC, hJR⟩ := jr_mainSum_lower_global_t336 K hK
  set α : ℝ := min (1 / 2 - δ) (δ ^ (k + 1))
  have hα : 0 < α := lt_min (by linarith) (pow_pos hδ _)
  have hfs_nn : 0 ≤ f s := by
    unfold Wu04.normalized at hnorm_gt
    have hepos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
    have h1 : 0 < s * f s := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant)).mp hnorm_gt
      nlinarith
    exact (pos_of_mul_pos_right h1 (by linarith)).le
  set ηV : ℝ := ε / (2 * s * (f s + 1))
  have hηV : 0 < ηV := by positivity
  obtain ⟨N1, hN1⟩ := mertens_V_lower_t336 (α := α / 10) hηV (by positivity)
  set δJR : ℝ := ε / (4 * s * Real.exp (-Real.eulerMascheroniConstant))
  have hδJR : 0 < δJR := by positivity
  have hlim_z : Tendsto (fun N : ℕ => (N : ℝ) ^ (α / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < α / 10)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hlim_z.eventually (eventually_ge_atTop (2 : ℝ)))
  have hlim_logD : Tendsto (fun N : ℕ => α * Real.log (N : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hα
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp
    (hlim_logD.eventually (eventually_ge_atTop ((C / δJR) ^ 3 + 1)))
  refine ⟨max (max (max N1 N2) N3) 4, fun N hN hEven i V Δ hU t ht => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN3' : N3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  set d := Wu04.modulus t
  set D := Wu04.Q δ N / (d : ℝ)
  set z := D ^ (1 / s)
  have hd_pos : 0 < d := Finset.prod_pos fun j _ => (Wu41.T_prime ht j).pos
  have hd_cop : d.Coprime N := Nat.Coprime.prod_left fun j _ => (Wu41.mem_Pset.mp (Fintype.mem_piFinset.mp ht j)).2.2.2
  have hD_ge : (N : ℝ) ^ α ≤ D := residual_level_ge_rpow_t336 hδ hδhalf (by omega) hU ht
  have hD_le : D ≤ (N : ℝ) := by
    have hQle : Wu04.Q δ N ≤ (N : ℝ) := by
      unfold Wu04.Q
      calc (N : ℝ) ^ (1 / 2 - δ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact le_trans (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by exact_mod_cast hd_pos)) hQle
  have hd_le_N : d ≤ N := by
    have h1 : (1 : ℝ) ≤ D := le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hα.le) hD_ge
    have hd_le_Q : (d : ℝ) ≤ Wu04.Q δ N := (one_le_div (by exact_mod_cast hd_pos)).mp h1
    have hQle : Wu04.Q δ N ≤ (N : ℝ) := by
      unfold Wu04.Q
      calc (N : ℝ) ^ (1 / 2 - δ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast hd_le_Q.trans hQle
  have hz_ge_pow : (N : ℝ) ^ (α / 10) ≤ z := by
    calc (N : ℝ) ^ (α / 10)
        ≤ (N : ℝ) ^ (α / s) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
            (div_le_div_of_nonneg_left hα.le (by linarith) hs10)
      _ = ((N : ℝ) ^ α) ^ (1 / s) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg N)]; ring_nf
      _ ≤ D ^ (1 / s) := Real.rpow_le_rpow (by positivity) hD_ge (by positivity)
  have hz2 : 2 ≤ z := le_trans (hN2 N hN2') hz_ge_pow
  have hz_le_N : z ≤ (N : ℝ) := by
    have h1 : D ^ (1 / s) ≤ D ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [show (1 : ℝ) ≤ D from
        le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hα.le) hD_ge])
        (by rw [div_le_one (by linarith)]; linarith)
    rw [Real.rpow_one] at h1; exact h1.trans hD_le
  have hzD : z ^ 2 ≤ D := by
    have hD0 : 0 ≤ D := by positivity
    rw [show z ^ 2 = D ^ (2 / s) by
      rw [← Real.rpow_natCast z, show z = D ^ (1 / s) from rfl, ← Real.rpow_mul hD0]; ring_nf]
    calc D ^ (2 / s) ≤ D ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [show (1 : ℝ) ≤ D from
            le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hα.le) hD_ge])
            (by rw [div_le_one (by linarith)]; linarith)
      _ = D := Real.rpow_one D
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by nlinarith)
  have hlogz_eq : Real.log z = Real.log D / s := by
    rw [show z = D ^ (1 / s) from rfl, Real.log_rpow (by nlinarith)]; ring
  have hratio_s : Real.log D / Real.log z = s := by
    rw [hlogz_eq]; field_simp [hlogD_pos.ne']
  -- Build the BoundingSieve instance
  set P : ℕ := ∏ p ∈ Wu41.PS (d * N) 0 z, p
  have hPsq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Wu41.mem_PS.mp hp).1 (Wu41.mem_PS.mp hq).1).mpr hpq))
    (fun p hp => (Wu41.mem_PS.mp hp).1.squarefree)
  have hPpf : P.primeFactors = Wu41.PS (d * N) 0 z :=
    Nat.primeFactors_prod fun p hp => (Wu41.mem_PS.mp hp).1
  let nu : ArithmeticFunction ℝ := ⟨fun q => 1 / (q.totient : ℝ), by simp⟩
  have hnu_mult : nu.IsMultiplicative := ⟨by simp [nu], fun {a b} hab => by
    show 1 / ((a * b).totient : ℝ) = (1 / (a.totient : ℝ)) * (1 / (b.totient : ℝ))
    rw [Nat.totient_mul hab, Nat.cast_mul, one_div_mul_one_div]⟩
  have hp3_of_P : ∀ p, p.Prime → p ∣ P → 3 ≤ p := fun p hp hpd => by
    have hmem : p ∈ Wu41.PS (d * N) 0 z := by
      rw [← hPpf]; exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hPsq.ne_zero⟩
    have hcop := (Wu41.mem_PS.mp hmem).2.2.2
    rcases hp.eq_two_or_odd with rfl | _
    · exfalso
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop
        (dvd_mul_of_dvd_right (even_iff_two_dvd.mp hEven) d)
    · have := hp.two_le; omega
  let bs : BoundingSieve := {
    support := (Wu04.A N).filter (fun a => d ∣ a)
    prodPrimes := P
    prodPrimes_squarefree := hPsq
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := liD (N : ℝ) / (d.totient : ℝ)
    nu := nu
    nu_mult := hnu_mult
    nu_pos_of_prime := fun p hp hpd => by
      show 0 < 1 / (p.totient : ℝ)
      have := Nat.totient_pos.mpr hp.pos; positivity
    nu_lt_one_of_prime := fun p hp hpd => by
      show 1 / (p.totient : ℝ) < 1
      have h3 := hp3_of_P p hp hpd
      rw [Nat.totient_prime hp, div_lt_one (by exact_mod_cast (by omega : 0 < p - 1))]
      exact_mod_cast (by omega : 1 < p - 1) }
  have hbs_P : ∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z := fun p hp => by
    change p ∈ P.primeFactors at hp; rw [hPpf] at hp; exact (Wu41.mem_PS.mp hp).2.2.1
  have hbs_den : LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity bs K := by
    intro w w' hw hww'
    set S := bs.prodPrimes.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w')
    have hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w' := fun p hp => by
      obtain ⟨hp1, hwp, hpw'⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hp1,
        hp3_of_P p (Nat.prime_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp1), hwp, hpw'⟩
    have hpeq : ∏ p ∈ S, (1 - bs.nu p)⁻¹ = ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := (hS p hp).1
      change (1 - 1 / (p.totient : ℝ))⁻¹ = _
      rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    rw [hpeq]
    exact hLD S w w' hw hww' hS
  have hbs_sifted : bs.siftedSum = (Wu41.S (Wu04.A N) d (d * N) z : ℝ) := by
    unfold BoundingSieve.siftedSum Wu41.S
    simp only [bs, Finset.sum_boole, Nat.cast_inj]
    congr 1; ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨haA, hda⟩, hcop⟩
      refine ⟨haA, hda, fun q hq hqz hqdN hqa => ?_⟩
      have hqP : q ∣ P := Finset.dvd_prod_of_mem _ (Wu41.mem_PS.mpr
        ⟨hq, Nat.cast_nonneg q, hqz, (Nat.Prime.coprime_iff_not_dvd hq).mpr hqdN⟩)
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqP hqa))
    · rintro ⟨haA, hda, hsift⟩
      refine ⟨⟨haA, hda⟩, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hqP : q ∣ P := hqd.trans (Nat.gcd_dvd_left _ _)
      have hqmem : q ∈ Wu41.PS (d * N) 0 z := by
        rw [← hPpf]; exact Nat.mem_primeFactors.mpr ⟨hq, hqP, hPsq.ne_zero⟩
      exact hsift q hq (Wu41.mem_PS.mp hqmem).2.2.1
        ((Nat.Prime.coprime_iff_not_dvd hq).mp (Wu41.mem_PS.mp hqmem).2.2.2)
        (hqd.trans (Nat.gcd_dvd_right _ _))
  have hbs_rem : ∀ q ∈ P.divisors.filter (fun q : ℕ => (q : ℝ) < D),
      |bs.rem q| = |piAP (N : ℝ) (d * q) N - liD (N : ℝ) / ((d * q).totient : ℝ)| := by
    intro q hq
    have hqP : q ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos hqP (Nat.pos_of_ne_zero hPsq.ne_zero)
    have hq_cop_dN : q.Coprime (d * N) := by
      have hP_cop : P.Coprime (d * N) := Nat.Coprime.prod_left fun p hp => (Wu41.mem_PS.mp hp).2.2.2
      exact hP_cop.coprime_dvd_left hqP
    have hq_cop_d : d.Coprime q := (hq_cop_dN.coprime_mul_right_right).symm
    have hdq_cop_N : (d * q).Coprime N := hd_cop.mul_left hq_cop_dN.coprime_mul_left_right
    have hmult : bs.multSum q = piAP (N : ℝ) (d * q) N := by
      unfold BoundingSieve.multSum
      simp only [bs, Finset.sum_boole]
      have hf : ((Wu04.A N).filter (fun a => d ∣ a)).filter (fun a => q ∣ a) =
          (Wu04.A N).filter (fun a => d * q ∣ a) := by
        ext a; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨ha, hda⟩, hqa⟩ => ⟨ha, hq_cop_d.mul_dvd_of_dvd_of_dvd hda hqa⟩,
          fun ⟨ha, hdqa⟩ => ⟨⟨ha, (dvd_mul_right d q).trans hdqa⟩, (dvd_mul_left q d).trans hdqa⟩⟩
      rw [hf]
      exact card_A_filter_dvd_eq_piAP_t336 hN4 hEven (by positivity) hdq_cop_N
    have hnu_tot : bs.nu q * bs.totalMass = liD (N : ℝ) / ((d * q).totient : ℝ) := by
      change (1 / (q.totient : ℝ)) * (liD (N : ℝ) / (d.totient : ℝ)) = _
      rw [Nat.totient_mul hq_cop_d, Nat.cast_mul]; ring
    unfold BoundingSieve.rem
    rw [hmult, hnu_tot]
  have hlow1 := LeanLab.AlmostPrimeSums.Decomp1527b.siftedSum_ge_of_lower bs _
    (LeanLab.AlmostPrimeSums.Decomp1527b.rosser_lower_le D)
  have hlow2 := hJR bs z D hz2 hzD hbs_P hbs_den
  have hlow3 := LeanLab.AlmostPrimeSums.Decomp1527b.errSum_rosser_le bs z D
    (le_trans (by nlinarith) hzD) (by nlinarith) hbs_P false
  have hXnn : 0 ≤ bs.totalMass := by
    change 0 ≤ liD (N : ℝ) / (d.totient : ℝ)
    exact div_nonneg (le_trans (Wu04.li_positive (by exact_mod_cast (show 2 < N by omega))).le
      (li_le_liD_t336 N (by omega))) (Nat.cast_nonneg _)
  have hmain_sieve := mul_le_mul_of_nonneg_left hlow2 hXnn
  rw [hbs_sifted, hratio_s, ← (linearSieve_eq_jr1965_t336 hF s (by linarith)).1] at hmain_sieve hlow1
  have herr_eq : ∑ q ∈ bs.prodPrimes.divisors.filter (fun q : ℕ => (q : ℝ) < D), |bs.rem q| =
      ∑ q ∈ P.divisors.filter (fun q : ℕ => (q : ℝ) < D),
        |piAP (N : ℝ) (d * q) N - liD (N : ℝ) / ((d * q).totient : ℝ)| :=
    Finset.sum_congr rfl hbs_rem
  have hC_le : C * Real.log D ^ (-(1 / 3 : ℝ)) ≤ δJR := by
    have hlogD_ge : (C / δJR) ^ 3 ≤ Real.log D := by
      have h1 := hN3 N hN3'
      have h2 : α * Real.log (N : ℝ) ≤ Real.log D := by
        have := Real.log_le_log (by positivity) hD_ge
        rwa [Real.log_rpow (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N)] at this
      linarith
    have hcd : 0 < C / δJR := div_pos hC hδJR
    rw [Real.rpow_neg_eq_inv_rpow]
    have h1 : (Real.log D)⁻¹ ^ (1 / 3 : ℝ) ≤ ((C / δJR) ^ 3)⁻¹ ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hlogD_pos.le)
        ((inv_le_inv₀ hlogD_pos (pow_pos hcd 3)).mpr hlogD_ge) (by norm_num)
    have h2 : ((C / δJR) ^ 3)⁻¹ ^ (1 / 3 : ℝ) = δJR / C := by
      rw [Real.inv_rpow (pow_nonneg hcd.le 3), ← Real.rpow_natCast, ← Real.rpow_mul hcd.le]; norm_num
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at h3
  have hV_eq : ∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p) =
      ∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1)) := by
    change ∏ p ∈ P.primeFactors, (1 - 1 / (p.totient : ℝ)) = _
    rw [hPpf]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := (Wu41.mem_PS.mp hp).1
    rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  have hV_ge := hN1 N hN1' hEven d hd_pos hd_le_N z hz_ge_pow hz_le_N
  have hV_nn : 0 ≤ ∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have h3 := hp3_of_P p (Wu41.mem_PS.mp hp).1 (Finset.dvd_prod_of_mem _ hp)
      have : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < p - 1))).mpr
        (by exact_mod_cast (by omega : 1 ≤ p - 1))
      linarith
  have htarget_main :
      (Wu04.normalized f s - ε / 2) *
        (4 * Wu04.li N * CN (d * N) / ((d.totient : ℝ) * Real.log D)) ≤
      bs.totalMass * ((∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) *
        (f s - C * Real.log D ^ (-(1 / 3 : ℝ)))) := by
    rw [hV_eq]
    have hstep1 : bs.totalMass * ((∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1))) *
          (f s - δJR)) ≤
        bs.totalMass * ((∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1))) *
          (f s - C * Real.log D ^ (-(1 / 3 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hV_nn) hXnn
    refine le_trans ?_ hstep1
    have hfs_sub : 0 ≤ f s - δJR := by
      unfold Wu04.normalized at hnorm_gt
      have hepos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
      have h1 : ε * Real.exp Real.eulerMascheroniConstant < s * f s := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp Real.eulerMascheroniConstant)).mp hnorm_gt
        linarith
      have h2 : s * δJR = ε * Real.exp Real.eulerMascheroniConstant / 4 := by
        simp only [δJR, Real.exp_neg]
        field_simp [hepos.ne', (show s ≠ 0 by linarith)]
      have h3 : s * δJR < s * f s := by linarith
      have h4 : δJR < f s := lt_of_mul_lt_mul_left h3 (by linarith)
      linarith
    have hXge : Wu04.li N / (d.totient : ℝ) ≤ bs.totalMass :=
      div_le_div_of_nonneg_right (li_le_liD_t336 N (by omega)) (Nat.cast_nonneg _)
    have hprod_ge : (Wu04.li N / (d.totient : ℝ)) *
        ((2 * Real.exp (-Real.eulerMascheroniConstant) - ηV) * CN (d * N) / Real.log z *
          (f s - δJR)) ≤
        bs.totalMass * ((∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1))) * (f s - δJR)) := by
      have h1 : (2 * Real.exp (-Real.eulerMascheroniConstant) - ηV) * CN (d * N) / Real.log z *
          (f s - δJR) ≤
          (∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1))) * (f s - δJR) :=
        mul_le_mul_of_nonneg_right hV_ge hfs_sub
      have h2 : 0 ≤ (∏ p ∈ Wu41.PS (d * N) 0 z, (1 - 1 / ((p : ℝ) - 1))) * (f s - δJR) :=
        mul_nonneg hV_nn hfs_sub
      have h3 := mul_le_mul_of_nonneg_left h1
        (div_nonneg (Wu04.li_positive (by exact_mod_cast (show 2 < N by omega))).le (Nat.cast_nonneg _))
      have h4 := mul_le_mul_of_nonneg_right hXge h2
      exact h3.trans h4
    refine le_trans ?_ hprod_ge
    rw [hlogz_eq]
    have hcoef : (Wu04.normalized f s - ε / 2) * 4 ≤
        (2 * Real.exp (-Real.eulerMascheroniConstant) - ηV) * s * (f s - δJR) := by
      unfold Wu04.normalized
      rw [Real.exp_neg]
      have hepos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
      have h1 : s * f s / (2 * Real.exp Real.eulerMascheroniConstant) * 4 =
          2 * (Real.exp Real.eulerMascheroniConstant)⁻¹ * s * f s := by field_simp; ring
      have h2 : ηV * s * f s ≤ ε / 2 := by
        have : ηV * s * f s = (ε / 2) * (f s / (f s + 1)) := by simp only [ηV]; field_simp; ring
        rw [this]
        have : f s / (f s + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith
      have h3 : 2 * (Real.exp Real.eulerMascheroniConstant)⁻¹ * s * δJR = ε / 2 := by
        simp only [δJR, Real.exp_neg]; field_simp; ring
      have h4 : 0 ≤ ηV * s * δJR := by positivity
      nlinarith
    have hfactor_nn : 0 ≤ Wu04.li N * CN (d * N) / ((d.totient : ℝ) * Real.log D) :=
      div_nonneg (mul_nonneg (Wu04.li_positive (by exact_mod_cast (show 2 < N by omega))).le
        (CN_pos _).le) (mul_nonneg (Nat.cast_nonneg _) hlogD_pos.le)
    have hlhs : (Wu04.normalized f s - ε / 2) *
          (4 * Wu04.li N * CN (d * N) / ((d.totient : ℝ) * Real.log D)) =
        ((Wu04.normalized f s - ε / 2) * 4) *
          (Wu04.li N * CN (d * N) / ((d.totient : ℝ) * Real.log D)) := by ring
    have hrhs : Wu04.li N / (d.totient : ℝ) *
          ((2 * Real.exp (-Real.eulerMascheroniConstant) - ηV) * CN (d * N) / (Real.log D / s) *
            (f s - δJR)) =
        ((2 * Real.exp (-Real.eulerMascheroniConstant) - ηV) * s * (f s - δJR)) *
          (Wu04.li N * CN (d * N) / ((d.totient : ℝ) * Real.log D)) := by
      field_simp [hlogD_pos.ne', (show (0 : ℝ) < d.totient by exact_mod_cast Nat.totient_pos.mpr hd_pos).ne']
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hcoef hfactor_nn
  linarith [hlow1, hlow3, hmain_sieve, herr_eq, htarget_main]

private theorem sum_rem_le_bv_t336 {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2)
    (k : ℕ) {s : ℝ} (hs2 : 2 < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ i V Δ, Wu04.UkData δ k N i V Δ →
        ∑ t ∈ Wu41.Tset N i V Δ,
          ∑ q ∈ (∏ p ∈ Wu41.PS (Wu04.modulus t * N) 0
                ((Wu04.Q δ N / Wu04.modulus t) ^ (1 / s)), p).divisors.filter
                (fun q : ℕ => (q : ℝ) < Wu04.Q δ N / Wu04.modulus t),
            |piAP (N : ℝ) (Wu04.modulus t * q) N -
              liD (N : ℝ) / ((Wu04.modulus t * q).totient : ℝ)|
        ≤ K * (N : ℝ) / (Real.log N) ^ (5 * k + 10) := by
  obtain ⟨B, hB, Kbv, hKbv⟩ := bvPi ((6 * k + 10 : ℕ) : ℝ) (by positivity)
  have hlim : Tendsto (fun x : ℝ => Real.log x ^ B / x ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop B hδ).tendsto_div_nhds_zero
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨2 ^ k * max 0 Kbv, by positivity, max 4 ⌈X1⌉₊, fun N hN hEven i V Δ hU => ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNX1 : X1 ≤ (N : ℝ) := le_trans (Nat.le_ceil X1) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hQle : Wu04.Q δ N ≤ Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ B := by
    have hlt := hX1 (N : ℝ) hNX1
    have h1 : Real.log (N : ℝ) ^ B ≤ (N : ℝ) ^ δ := ((div_lt_one (Real.rpow_pos_of_pos hNpos δ)).mp hlt).le
    unfold Wu04.Q
    rw [Real.sqrt_eq_rpow, le_div_iff₀ (Real.rpow_pos_of_pos hlogN B)]
    calc (N : ℝ) ^ (1 / 2 - δ) * Real.log (N : ℝ) ^ B
        ≤ (N : ℝ) ^ (1 / 2 - δ) * (N : ℝ) ^ δ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; ring_nf
  set M := Finset.Icc 1 ⌊Wu04.Q δ N⌋₊
  let a : ℕ → ℕ := fun m => if m.Coprime N then N else 1
  have ha_cop : ∀ m, (a m).Coprime m := fun m => by
    dsimp [a]; split_ifs with h
    · exact h.symm
    · exact Nat.coprime_one_left m
  set F : (Fin i → ℕ) → Finset ℕ := fun t =>
    (∏ p ∈ Wu41.PS (Wu04.modulus t * N) 0
      ((Wu04.Q δ N / Wu04.modulus t) ^ (1 / s)), p).divisors.filter
      (fun q : ℕ => (q : ℝ) < Wu04.Q δ N / Wu04.modulus t)
  set S := (Wu41.Tset N i V Δ).sigma F
  have hsigma : ∑ t ∈ Wu41.Tset N i V Δ, ∑ q ∈ F t,
        |piAP (N : ℝ) (Wu04.modulus t * q) N - liD (N : ℝ) / ((Wu04.modulus t * q).totient : ℝ)| =
      ∑ x ∈ S, |piAP (N : ℝ) (Wu04.modulus x.1 * x.2) (a (Wu04.modulus x.1 * x.2)) -
        liD (N : ℝ) / ((Wu04.modulus x.1 * x.2).totient : ℝ)| := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun q hq => ?_
    have hd_cop : (Wu04.modulus t).Coprime N :=
      Nat.Coprime.prod_left fun j _ => (Wu41.mem_Pset.mp (Fintype.mem_piFinset.mp ht j)).2.2.2
    have hqP : q ∣ ∏ p ∈ Wu41.PS (Wu04.modulus t * N) 0
        ((Wu04.Q δ N / Wu04.modulus t) ^ (1 / s)), p :=
      Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1
    have hq_cop : q.Coprime (Wu04.modulus t * N) :=
      (Nat.Coprime.prod_left fun p hp => (Wu41.mem_PS.mp hp).2.2.2).coprime_dvd_left hqP
    have hm_cop : (Wu04.modulus t * q).Coprime N := hd_cop.mul_left hq_cop.coprime_mul_left_right
    simp only [a, if_pos hm_cop]
  have hmaps : ∀ x ∈ S, Wu04.modulus x.1 * x.2 ∈ M := by
    intro x hx
    obtain ⟨ht, hq⟩ := Finset.mem_sigma.mp hx
    have hd_pos : 0 < Wu04.modulus x.1 := Finset.prod_pos fun j _ => (Wu41.T_prime ht j).pos
    have hPne : (∏ p ∈ Wu41.PS (Wu04.modulus x.1 * N) 0
        ((Wu04.Q δ N / Wu04.modulus x.1) ^ (1 / s)), p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (Wu41.mem_PS.mp hp).1.ne_zero
    have hq_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hq).1)
      (Nat.pos_of_ne_zero hPne)
    have hq_lt : (x.2 : ℝ) < Wu04.Q δ N / (Wu04.modulus x.1 : ℝ) := (Finset.mem_filter.mp hq).2
    have hm_lt : ((Wu04.modulus x.1 * x.2 : ℕ) : ℝ) < Wu04.Q δ N := by
      rw [Nat.cast_mul]
      exact (lt_div_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < Wu04.modulus x.1)).mp hq_lt |> fun h => by linarith
    exact Finset.mem_Icc.mpr ⟨by positivity, Nat.le_floor hm_lt.le⟩
  rw [hsigma, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ m ∈ M,
      ∑ x ∈ S.filter (fun x => Wu04.modulus x.1 * x.2 = m),
        |piAP (N : ℝ) (Wu04.modulus x.1 * x.2) (a (Wu04.modulus x.1 * x.2)) -
          liD (N : ℝ) / ((Wu04.modulus x.1 * x.2).totient : ℝ)| ≤
      (2 * Real.log N) ^ k * |piAP (N : ℝ) m (a m) - liD (N : ℝ) / (m.totient : ℝ)| := by
    intro m hm
    have hconst : ∑ x ∈ S.filter (fun x => Wu04.modulus x.1 * x.2 = m),
        |piAP (N : ℝ) (Wu04.modulus x.1 * x.2) (a (Wu04.modulus x.1 * x.2)) -
          liD (N : ℝ) / ((Wu04.modulus x.1 * x.2).totient : ℝ)| =
      ((S.filter (fun x => Wu04.modulus x.1 * x.2 = m)).card : ℝ) *
        |piAP (N : ℝ) m (a m) - liD (N : ℝ) / (m.totient : ℝ)| := by
      rw [← Finset.sum_const, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hcard_le : (S.filter (fun x => Wu04.modulus x.1 * x.2 = m)).card ≤
        (Fintype.piFinset (fun _ : Fin i => m.primeFactors)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
      · intro x hx
        obtain ⟨hxS, hxm⟩ := Finset.mem_filter.mp hx
        have ht := (Finset.mem_sigma.mp hxS).1
        rw [Fintype.mem_piFinset]
        intro j
        have hjp := Wu41.T_prime ht j
        have hjdvd : x.1 j ∣ m := by
          rw [← hxm]
          exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) x.2
        have hmpos : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        exact Nat.mem_primeFactors.mpr ⟨hjp, hjdvd, hmpos⟩
      · intro x hx y hy hxy
        obtain ⟨hxS, hxm⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyS, hym⟩ := Finset.mem_filter.mp hy
        have hd_pos : 0 < Wu04.modulus x.1 := Finset.prod_pos fun j _ => (Wu41.T_prime (Finset.mem_sigma.mp hxS).1 j).pos
        cases x; cases y
        simp only at hxy hxm hym
        subst hxy
        have : _ = _ := Nat.eq_of_mul_eq_mul_left hd_pos (hxm.trans hym.symm)
        congr
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hpf_le : (m.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).1 with rfl | hm2
      · simp; positivity
      · have hmleN : m ≤ N := by
          have h1 : (m : ℝ) ≤ Wu04.Q δ N := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2)
            (Nat.floor_le (by positivity))
          have h2 : Wu04.Q δ N ≤ (N : ℝ) := by
            unfold Wu04.Q
            calc (N : ℝ) ^ (1 / 2 - δ) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
              _ = (N : ℝ) := Real.rpow_one _
          exact_mod_cast h1.trans h2
        exact (card_primeFactors_le_two_log_t336 m (by omega)).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by omega : 0 < m))
            (by exact_mod_cast hmleN)) (by norm_num))
    have h2log1 : 1 ≤ 2 * Real.log N := by
      have : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
      linarith
    calc ((S.filter (fun x => Wu04.modulus x.1 * x.2 = m)).card : ℝ)
        ≤ (m.primeFactors.card : ℝ) ^ i := by exact_mod_cast hcard_le
      _ ≤ (2 * Real.log N) ^ i := pow_le_pow_left₀ (Nat.cast_nonneg _) hpf_le i
      _ ≤ (2 * Real.log N) ^ k := pow_le_pow_right₀ h2log1 hU.count
  have hsum1 : ∑ m ∈ M, ∑ x ∈ S.filter (fun x => Wu04.modulus x.1 * x.2 = m),
        |piAP (N : ℝ) (Wu04.modulus x.1 * x.2) (a (Wu04.modulus x.1 * x.2)) -
          liD (N : ℝ) / ((Wu04.modulus x.1 * x.2).totient : ℝ)| ≤
      (2 * Real.log N) ^ k * ∑ m ∈ M, |piAP (N : ℝ) m (a m) - liD (N : ℝ) / (m.totient : ℝ)| := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hfiber
  have hMsub : M ⊆ Finset.Icc 1 ⌊Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ B⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono hQle)
  have hbv := hKbv (N : ℝ) (by exact_mod_cast (show 2 ≤ N by omega)) a ha_cop (fun _ => (N : ℝ))
    (fun _ => ⟨Nat.cast_nonneg N, le_rfl⟩)
  have hsumM : ∑ m ∈ M, |piAP (N : ℝ) m (a m) - liD (N : ℝ) / (m.totient : ℝ)| ≤
      max 0 Kbv * (N : ℝ) / (Real.log N) ^ (6 * k + 10) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hMsub fun _ _ _ => abs_nonneg _).trans ?_
    refine hbv.trans ?_
    rw [Real.rpow_natCast]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 0 Kbv) (Nat.cast_nonneg N)) (by positivity)
  refine hsum1.trans ?_
  calc (2 * Real.log N) ^ k * ∑ m ∈ M, |piAP (N : ℝ) m (a m) - liD (N : ℝ) / (m.totient : ℝ)|
      ≤ (2 * Real.log N) ^ k * (max 0 Kbv * (N : ℝ) / (Real.log N) ^ (6 * k + 10)) :=
        mul_le_mul_of_nonneg_left hsumM (by positivity)
    _ = 2 ^ k * max 0 Kbv * (N : ℝ) / (Real.log N) ^ (5 * k + 10) := by
        rw [mul_pow]
        have hpow : (Real.log N) ^ (6 * k + 10) = (Real.log N) ^ k * (Real.log N) ^ (5 * k + 10) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp [hlogN.ne']

private theorem sum_inv_Pset_ge_t336 {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ V Δ : ℝ, (N : ℝ) ^ γ ≤ V → V ≤ (N : ℝ) →
      1 + (Real.log N)⁻¹ ^ 4 ≤ Δ → Δ < 1 + 2 * (Real.log N)⁻¹ ^ 4 →
        1 / (4 * (Real.log N) ^ 5) ≤ ∑ p ∈ Wu41.Pset N (V / Δ) V, (1 : ℝ) / (p : ℝ) := by
  obtain ⟨B, hB, K6, hK6⟩ := pi_sub_liD 6 (by norm_num)
  have hlim1 : Tendsto (fun x : ℝ => Real.log x ^ B / Real.sqrt x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop B (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    refine h.congr' (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.sqrt_eq_rpow]
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (hlim1.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have hlim_pow : Tendsto (fun N : ℕ => (N : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hlim_pow.eventually (eventually_ge_atTop (max X1 8)))
  set C6 : ℝ := 2 * |K6| / γ ^ 6 + 1
  have hlim2 : Tendsto (fun N : ℕ => C6 / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hlim2.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))
  have hlim3 : Tendsto (fun N : ℕ => (2 * Real.log (N : ℝ) + 2) * (Real.log (N : ℝ)) ^ 5 / (N : ℝ) ^ γ)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 6 / x ^ γ) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) hγ).tendsto_div_nhds_zero
      refine h.congr' (Filter.Eventually.of_forall fun x => ?_)
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : Tendsto (fun x : ℝ => (Real.log x) ^ 5 / x ^ γ) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) hγ).tendsto_div_nhds_zero
      refine h.congr' (Filter.Eventually.of_forall fun x => ?_)
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : Tendsto (fun x : ℝ => 2 * ((Real.log x) ^ 6 / x ^ γ) + 2 * ((Real.log x) ^ 5 / x ^ γ))
        atTop (𝓝 (2 * 0 + 2 * 0)) := (h1.const_mul 2).add (h2.const_mul 2)
    rw [mul_zero, add_zero] at h3
    refine (h3.comp tendsto_natCast_atTop_atTop).congr' (Filter.Eventually.of_forall fun N => ?_)
    simp only [Function.comp_apply]; ring
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp (hlim3.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))
  refine ⟨max (max (max N1 N2) N3) 16, fun N hN V Δ hVlo hVhi hΔlo hΔhi => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN3' : N3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 2 ≤ (16 : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_pos 1]
    have h2 : Real.exp 2 ≤ (N : ℝ) := h1.trans (by exact_mod_cast hN16)
    have := Real.log_le_log (Real.exp_pos 2) h2
    rwa [Real.log_exp] at this
  have hlogN : 0 < Real.log (N : ℝ) := by linarith
  have hΔle2 : Δ ≤ 2 := by
    have : (Real.log N)⁻¹ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hlogN (by norm_num)).mpr (by norm_num; linarith)) 4
    linarith
  have hΔpos : 0 < Δ := by linarith [show (0 : ℝ) ≤ (Real.log N)⁻¹ ^ 4 by positivity]
  have hVmax : max X1 8 ≤ V := le_trans (hN1 N hN1') hVlo
  have hV8 : 8 ≤ V := le_trans (le_max_right _ _) hVmax
  have hVX1 : X1 ≤ V := le_trans (le_max_left _ _) hVmax
  have hVpos : 0 < V := by linarith
  have hVΔ_ge2 : 2 ≤ V / Δ := by rw [le_div_iff₀ hΔpos]; linarith
  have hVΔ_le : V / Δ ≤ V := div_le_self hVpos.le (by linarith [show (0 : ℝ) ≤ (Real.log N)⁻¹ ^ 4 by positivity])
  have hlogV_pos : 0 < Real.log V := Real.log_pos (by linarith)
  have hlogV_le : Real.log V ≤ Real.log N := Real.log_le_log hVpos hVhi
  have hlogV_ge : γ * Real.log N ≤ Real.log V := by
    have := Real.log_le_log (by positivity) hVlo
    rwa [Real.log_rpow (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N)] at this
  have hQV : 1 ≤ Real.sqrt V / Real.log V ^ B := by
    have hlt := hX1 V hVX1
    have hsq : 0 < Real.sqrt V := Real.sqrt_pos.mpr hVpos
    have h1 : Real.log V ^ B < Real.sqrt V := (div_lt_one hsq).mp hlt
    exact (one_le_div (Real.rpow_pos_of_pos hlogV_pos B)).mpr h1.le
  have hpiV := hK6 V (by linarith) hQV V hVpos.le le_rfl
  have hpiVΔ := hK6 V (by linarith) hQV (V / Δ) (by positivity) hVΔ_le
  -- Relate card of Pset to piAP V 1 1 - piAP (V / Δ) 1 1
  set A1 := (Finset.Icc 1 ⌊V⌋₊).filter (fun n => n % 1 = 1 % 1 ∧ n.Prime)
  set A2 := (Finset.Icc 1 ⌊V / Δ⌋₊).filter (fun n => n % 1 = 1 % 1 ∧ n.Prime)
  have hA2sub : A2 ⊆ A1 := Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hVΔ_le))
  have hdiff_sub : A1 \ A2 ⊆ Wu41.Pset N (V / Δ) V ∪ insert ⌊V⌋₊ N.primeFactors := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp1).2.2
    have hp_le : p ≤ ⌊V⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have hp_gt : ⌊V / Δ⌋₊ < p := by
      by_contra hle; push_neg at hle
      exact hp2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_lt.le, hle⟩, Nat.mod_one _, hpp⟩)
    have hp_ge_VΔ : V / Δ ≤ (p : ℝ) := by
      have h1 : V / Δ < (⌊V / Δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (V / Δ)
      have h2 : (⌊V / Δ⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
      linarith
    by_cases hpeq : p = ⌊V⌋₊
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_eq hpeq ▸ Finset.mem_insert_self _ _)
    · by_cases hcop : p.Coprime N
      · refine Finset.mem_union_left _ (Wu41.mem_Pset.mpr ⟨hpp, hp_ge_VΔ, ?_, hcop⟩)
        have hlt_fl : p < ⌊V⌋₊ := lt_of_le_of_ne hp_le hpeq
        have : (p : ℝ) < (⌊V⌋₊ : ℝ) := by exact_mod_cast hlt_fl
        exact lt_of_lt_of_le this (Nat.floor_le hVpos.le)
      · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
        have hdvd : p ∣ N := by
          by_contra hndvd
          exact hcop ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hndvd)
        exact Nat.mem_primeFactors.mpr ⟨hpp, hdvd, by omega⟩
  have hcard_diff : piAP V 1 1 - piAP (V / Δ) 1 1 ≤
      ((Wu41.Pset N (V / Δ) V).card : ℝ) + 1 + (N.primeFactors.card : ℝ) := by
    have h1 : (A1 \ A2).card ≤ (Wu41.Pset N (V / Δ) V).card + 1 + N.primeFactors.card := by
      calc (A1 \ A2).card
          ≤ (Wu41.Pset N (V / Δ) V ∪ insert ⌊V⌋₊ N.primeFactors).card := Finset.card_le_card hdiff_sub
        _ ≤ (Wu41.Pset N (V / Δ) V).card + (insert ⌊V⌋₊ N.primeFactors).card := Finset.card_union_le _ _
        _ ≤ (Wu41.Pset N (V / Δ) V).card + (1 + N.primeFactors.card) := by
            gcongr; exact (Finset.card_insert_le _ _).trans (by omega)
        _ = (Wu41.Pset N (V / Δ) V).card + 1 + N.primeFactors.card := by ring
    have h2 : ((A1 \ A2).card : ℝ) = piAP V 1 1 - piAP (V / Δ) 1 1 := by
      rw [Finset.card_sdiff hA2sub, Nat.cast_sub (Finset.card_le_card hA2sub)]; rfl
    have h1r : ((A1 \ A2).card : ℝ) ≤ ((Wu41.Pset N (V / Δ) V).card : ℝ) + 1 + (N.primeFactors.card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hliD_diff : (V - V / Δ - 1) / Real.log V ≤ liD V - liD (V / Δ) := by
    unfold liD liN
    have hsub : Finset.Icc 1 ⌊V / Δ⌋₊ ⊆ Finset.Icc 1 ⌊V⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono hVΔ_le)
    have hsdiff : Finset.Icc 1 ⌊V⌋₊ \ Finset.Icc 1 ⌊V / Δ⌋₊ = Finset.Ioc ⌊V / Δ⌋₊ ⌊V⌋₊ := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
      have h2 : 1 ≤ ⌊V / Δ⌋₊ := Nat.le_floor (by linarith)
      omega
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff]
    have hterm : ∀ n ∈ Finset.Ioc ⌊V / Δ⌋₊ ⌊V⌋₊, (1 : ℝ) / Real.log V ≤ 1 / Real.log (n : ℝ) := by
      intro n hn
      have hn1 : ⌊V / Δ⌋₊ < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : n ≤ ⌊V⌋₊ := (Finset.mem_Ioc.mp hn).2
      have h2le : 2 ≤ ⌊V / Δ⌋₊ := Nat.le_floor hVΔ_ge2
      have hnpos : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hnle : (n : ℝ) ≤ V := le_trans (by exact_mod_cast hn2) (Nat.floor_le hVpos.le)
      exact one_div_le_one_div_of_le (Real.log_pos hnpos) (Real.log_le_log (by linarith) hnle)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc] at hsum
    have hfl : V - V / Δ - 1 ≤ ((⌊V⌋₊ - ⌊V / Δ⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.floor_mono hVΔ_le)]
      have h1 : V - 1 < (⌊V⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one V]
      have h2 : (⌊V / Δ⌋₊ : ℝ) ≤ V / Δ := Nat.floor_le (by positivity)
      linarith
    calc (V - V / Δ - 1) / Real.log V
        = (V - V / Δ - 1) * (1 / Real.log V) := by ring
      _ ≤ ((⌊V⌋₊ - ⌊V / Δ⌋₊ : ℕ) : ℝ) * (1 / Real.log V) :=
          mul_le_mul_of_nonneg_right hfl (by positivity)
      _ ≤ _ := hsum
  have hmain_lo : V / (2 * (Real.log N) ^ 5) - 1 ≤ (V - V / Δ - 1) / Real.log V := by
    have hΔsub : V / (2 * (Real.log N) ^ 4) ≤ V - V / Δ := by
      have heq : V - V / Δ = V * (Δ - 1) / Δ := by field_simp [hΔpos.ne']
      rw [heq]
      have h1 : (Real.log N)⁻¹ ^ 4 ≤ Δ - 1 := by linarith
      have h2 : V * (Real.log N)⁻¹ ^ 4 / 2 ≤ V * (Δ - 1) / Δ := by
        calc V * (Real.log N)⁻¹ ^ 4 / 2
            ≤ V * (Δ - 1) / 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hVpos.le) (by norm_num)
          _ ≤ V * (Δ - 1) / Δ := div_le_div_of_nonneg_left (mul_nonneg hVpos.le (by linarith [show (0 : ℝ) ≤ (Real.log N)⁻¹ ^ 4 by positivity])) hΔpos hΔle2
      have heq2 : V * (Real.log N)⁻¹ ^ 4 / 2 = V / (2 * (Real.log N) ^ 4) := by
        rw [inv_pow]; field_simp [hlogN.ne']
      linarith
    have hdiv : V / (2 * (Real.log N) ^ 5) ≤ (V - V / Δ) / Real.log V := by
      calc V / (2 * (Real.log N) ^ 5)
          = (V / (2 * (Real.log N) ^ 4)) / Real.log N := by field_simp [hlogN.ne']; ring
        _ ≤ (V / (2 * (Real.log N) ^ 4)) / Real.log V :=
            div_le_div_of_nonneg_left (by positivity) hlogV_pos hlogV_le
        _ ≤ (V - V / Δ) / Real.log V := div_le_div_of_nonneg_right hΔsub hlogV_pos.le
    have h1log : 1 / Real.log V ≤ 1 := (div_le_one hlogV_pos).mpr (by
      have h1 : Real.exp 1 ≤ 8 := by have := Real.exp_one_lt_d9; linarith
      have := Real.log_le_log (Real.exp_pos 1) (h1.trans hV8)
      rwa [Real.log_exp] at this)
    rw [sub_div]; linarith
  have herr_pi : 2 * |K6| * V / Real.log V ^ (6 : ℝ) ≤ V / (8 * (Real.log N) ^ 5) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow : (γ * Real.log N) ^ 6 ≤ (Real.log V) ^ 6 := pow_le_pow_left₀ (by positivity) hlogV_ge 6
    have h1 : 2 * |K6| * V / (Real.log V) ^ 6 ≤ (2 * |K6| / γ ^ 6) * V / (Real.log N) ^ 6 := by
      calc 2 * |K6| * V / (Real.log V) ^ 6
          ≤ 2 * |K6| * V / (γ * Real.log N) ^ 6 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = (2 * |K6| / γ ^ 6) * V / (Real.log N) ^ 6 := by rw [mul_pow]; field_simp [hγ.ne', hlogN.ne']
    have h2 : (2 * |K6| / γ ^ 6) / Real.log N ≤ 1 / 8 := by
      have hlt := hN2 N hN2'
      have hle : 2 * |K6| / γ ^ 6 ≤ C6 := by simp only [C6]; linarith
      exact le_trans (div_le_div_of_nonneg_right hle hlogN.le) hlt.le
    have h3 : (2 * |K6| / γ ^ 6) * V / (Real.log N) ^ 6 =
        ((2 * |K6| / γ ^ 6) / Real.log N) * (V / (Real.log N) ^ 5) := by
      field_simp [hlogN.ne']; ring
    have h4 : V / (8 * (Real.log N) ^ 5) = (1 / 8 : ℝ) * (V / (Real.log N) ^ 5) := by ring
    rw [h3] at h1; rw [h4]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have herr_small : 2 + (N.primeFactors.card : ℝ) ≤ V / (8 * (Real.log N) ^ 5) := by
    have hpf := card_primeFactors_le_two_log_t336 N (by omega)
    have hlt := hN3 N hN3'
    have h1 : (2 * Real.log (N : ℝ) + 2) * (Real.log (N : ℝ)) ^ 5 ≤ (1 / 8 : ℝ) * (N : ℝ) ^ γ := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ γ)).mp hlt
      linarith
    have h2 : (2 * Real.log (N : ℝ) + 2) * (Real.log (N : ℝ)) ^ 5 ≤ (1 / 8 : ℝ) * V :=
      h1.trans (mul_le_mul_of_nonneg_left hVlo (by norm_num))
    have h3 : 2 * Real.log (N : ℝ) + 2 ≤ V / (8 * (Real.log N) ^ 5) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (Real.log N) ^ 5)]; linarith
    linarith
  have hpi_diff : liD V - liD (V / Δ) - 2 * |K6| * V / Real.log V ^ (6 : ℝ) ≤
      piAP V 1 1 - piAP (V / Δ) 1 1 := by
    have h1 := (abs_le.mp hpiV).1
    have h2 := (abs_le.mp hpiVΔ).2
    have hKabs : K6 ≤ |K6| := le_abs_self K6
    have h3 : K6 * V / Real.log V ^ (6 : ℝ) ≤ |K6| * V / Real.log V ^ (6 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKabs hVpos.le) (by positivity)
    linarith
  have hcard_ge : V / (4 * (Real.log N) ^ 5) ≤ ((Wu41.Pset N (V / Δ) V).card : ℝ) := by
    have heq : V / (2 * (Real.log N) ^ 5) - V / (8 * (Real.log N) ^ 5) - V / (8 * (Real.log N) ^ 5) =
        V / (4 * (Real.log N) ^ 5) := by ring
    linarith
  calc 1 / (4 * (Real.log N) ^ 5)
      = (V / (4 * (Real.log N) ^ 5)) * (1 / V) := by field_simp [hVpos.ne']
    _ ≤ ((Wu41.Pset N (V / Δ) V).card : ℝ) * (1 / V) :=
        mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    _ = ∑ _p ∈ Wu41.Pset N (V / Δ) V, (1 : ℝ) / V := by simp
    _ ≤ ∑ p ∈ Wu41.Pset N (V / Δ) V, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum fun p hp =>
        one_div_le_one_div_of_le (by exact_mod_cast (Wu41.mem_Pset.mp hp).1.pos)
          (Wu41.mem_Pset.mp hp).2.2.1.le

private theorem Theta_ge_power_log_t336 {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ i V Δ, Wu04.UkData δ k N i V Δ →
        c * (N : ℝ) / (Real.log N) ^ (5 * k + 2) ≤ Wu04.Theta δ N i V Δ := by
  obtain ⟨N1, hN1⟩ := sum_inv_Pset_ge_t336 (γ := δ ^ (k + 1)) (pow_pos hδ _)
  refine ⟨2 * LeanLab.ChenExplicit.twinC / 4 ^ k, by positivity, max N1 4, fun N hN hEven i V Δ hU => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (4 : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) (h1.trans (by exact_mod_cast hN4))
    rwa [Real.log_exp] at this
  have hli : (N : ℝ) / (2 * Real.log N) ≤ Wu04.li N := by
    have h1 := li_ge_sub_div_log_t336 N (by omega)
    have h2 : (N : ℝ) / 2 ≤ (N : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4; linarith
    calc (N : ℝ) / (2 * Real.log N) = ((N : ℝ) / 2) / Real.log N := by ring
      _ ≤ ((N : ℝ) - 2) / Real.log N := div_le_div_of_nonneg_right h2 hlogN.le
      _ ≤ Wu04.li N := h1
  have hterm : ∀ t ∈ Wu41.Tset N i V Δ,
      LeanLab.ChenExplicit.twinC / Real.log N * (1 / (Wu04.modulus t : ℝ)) ≤
      CN (Wu04.modulus t * N) / ((Wu04.modulus t).totient * Real.log (Wu04.Q δ N / Wu04.modulus t)) := by
    intro t ht
    have hd_pos : 0 < Wu04.modulus t := Finset.prod_pos fun j _ => (Wu41.T_prime ht j).pos
    have hphi_pos : (0 : ℝ) < (Wu04.modulus t).totient := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    have hphi_le : ((Wu04.modulus t).totient : ℝ) ≤ (Wu04.modulus t : ℝ) := by
      exact_mod_cast Nat.totient_le _
    have hα : 0 < min (1 / 2 - δ) (δ ^ (k + 1)) := lt_min (by linarith) (pow_pos hδ _)
    have hD_gt1 : 1 < Wu04.Q δ N / (Wu04.modulus t : ℝ) :=
      lt_of_lt_of_le (Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) hα)
        (residual_level_ge_rpow_t336 hδ hδhalf (by omega) hU ht)
    have hD_leN : Wu04.Q δ N / (Wu04.modulus t : ℝ) ≤ (N : ℝ) := by
      have hQle : Wu04.Q δ N ≤ (N : ℝ) := by
        unfold Wu04.Q
        calc (N : ℝ) ^ (1 / 2 - δ) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
      exact le_trans (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by exact_mod_cast hd_pos)) hQle
    have hlogD_pos : 0 < Real.log (Wu04.Q δ N / (Wu04.modulus t : ℝ)) := Real.log_pos hD_gt1
    have hlogD_le : Real.log (Wu04.Q δ N / (Wu04.modulus t : ℝ)) ≤ Real.log N :=
      Real.log_le_log (by linarith) hD_leN
    have hCN_ge : LeanLab.ChenExplicit.twinC ≤ CN (Wu04.modulus t * N) := by
      unfold CN
      have hodd : 1 ≤ oddFactor (Wu04.modulus t * N) := by
        unfold oddFactor
        exact Finset.one_le_prod fun p hp => by
          have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
          exact (one_le_div (by linarith)).mpr (by linarith)
      nlinarith [LeanLab.ChenExplicit.twinC_pos]
    rw [show LeanLab.ChenExplicit.twinC / Real.log N * (1 / (Wu04.modulus t : ℝ)) =
      LeanLab.ChenExplicit.twinC / ((Wu04.modulus t : ℝ) * Real.log N) by ring]
    exact div_le_div₀ (CN_pos _).le hCN_ge (mul_pos hphi_pos hlogD_pos)
      (mul_le_mul hphi_le hlogD_le hlogD_pos.le (Nat.cast_nonneg _))
  have hsum_ge : LeanLab.ChenExplicit.twinC / Real.log N *
      ∑ t ∈ Wu41.Tset N i V Δ, (1 / (Wu04.modulus t : ℝ)) ≤
      ∑ t ∈ Wu41.Tset N i V Δ,
        CN (Wu04.modulus t * N) / ((Wu04.modulus t).totient * Real.log (Wu04.Q δ N / Wu04.modulus t)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hprod_eq : ∑ t ∈ Wu41.Tset N i V Δ, (1 / (Wu04.modulus t : ℝ)) =
      ∏ j : Fin i, ∑ p ∈ Wu41.Pset N (V j / Δ) (V j), (1 / (p : ℝ)) := by
    unfold Wu41.Tset Wu04.modulus
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast; rw [one_div, ← Finset.prod_inv_distrib]; simp [one_div]
  have hV_le_N : ∀ j : Fin i, V j ≤ (N : ℝ) := fun j => by
    have hVj_ge1 : 1 ≤ V j := le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega))
      (pow_nonneg hδ.le _)) (hU.lower j)
    have hprod_ge1 : 1 ≤ ∏ l ∈ Finset.univ.filter (· < j), V l :=
      Finset.one_le_prod fun l _ => le_trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega))
        (pow_nonneg hδ.le _)) (hU.lower l)
    have hlev := hU.level j
    have hsq : V j ^ 2 ≤ Wu04.Q δ N := by nlinarith
    have hQle : Wu04.Q δ N ≤ (N : ℝ) := by
      unfold Wu04.Q
      calc (N : ℝ) ^ (1 / 2 - δ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    nlinarith
  have hprod_ge : (1 / (4 * (Real.log N) ^ 5)) ^ k ≤
      ∏ j : Fin i, ∑ p ∈ Wu41.Pset N (V j / Δ) (V j), (1 / (p : ℝ)) := by
    have hle1 : 1 / (4 * (Real.log N) ^ 5) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by
        have : 1 ≤ (Real.log N) ^ 5 := one_le_pow₀ hlogN_ge1; linarith)
    calc (1 / (4 * (Real.log N) ^ 5)) ^ k
        ≤ (1 / (4 * (Real.log N) ^ 5)) ^ i := pow_le_pow_of_le_one (by positivity) hle1 hU.count
      _ = ∏ _j : Fin i, (1 / (4 * (Real.log N) ^ 5)) := by simp
      _ ≤ ∏ j : Fin i, ∑ p ∈ Wu41.Pset N (V j / Δ) (V j), (1 / (p : ℝ)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
            hN1 N hN1' (V j) Δ (hU.lower j) (hV_le_N j) hU.delta_lower hU.delta_upper
  unfold Wu04.Theta
  have hstep : 4 * ((N : ℝ) / (2 * Real.log N)) *
      (LeanLab.ChenExplicit.twinC / Real.log N * (1 / (4 * (Real.log N) ^ 5)) ^ k) ≤
      4 * Wu04.li N * ∑ t ∈ Wu41.Tset N i V Δ,
        CN (Wu04.modulus t * N) / ((Wu04.modulus t).totient * Real.log (Wu04.Q δ N / Wu04.modulus t)) := by
    have h1 : LeanLab.ChenExplicit.twinC / Real.log N * (1 / (4 * (Real.log N) ^ 5)) ^ k ≤
        ∑ t ∈ Wu41.Tset N i V Δ,
          CN (Wu04.modulus t * N) / ((Wu04.modulus t).totient * Real.log (Wu04.Q δ N / Wu04.modulus t)) := by
      rw [← hprod_eq] at hprod_ge
      exact (mul_le_mul_of_nonneg_left hprod_ge (by positivity)).trans hsum_ge
    exact mul_le_mul (by linarith) h1 (by positivity) (by linarith [Wu04.li_positive (by exact_mod_cast (show 2 < N by omega))])
  refine le_trans ?_ hstep
  rw [one_div, inv_pow, mul_pow, ← pow_mul]
  have heq : 2 * LeanLab.ChenExplicit.twinC / 4 ^ k * (N : ℝ) / (Real.log N) ^ (5 * k + 2) =
      4 * ((N : ℝ) / (2 * Real.log N)) *
        (LeanLab.ChenExplicit.twinC / Real.log N * (4 ^ k * (Real.log N) ^ (5 * k))⁻¹) := by
    rw [pow_add, sq]
    field_simp [hlogN.ne']
    ring
  linarith

theorem leaf_lower_cand_proof_t336 {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 10)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  rcases lt_trichotomy δ (1 / 2) with hδlt | rfl | hδgt
  · by_cases hnorm : Wu04.normalized f s ≤ ε / 2
    · refine ⟨3, fun N hN3 _ _ i V Δ hU => ?_⟩
      have hTheta : 0 ≤ Wu04.Theta δ N i V Δ := Theta_nonneg_t336 hδ hδlt hN3 hU
      have hPhi : 0 ≤ Wu04.Phi δ N i V Δ s := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      nlinarith
    · push_neg at hnorm
      have hs2 : 2 < s := by
        by_contra hle; push_neg at hle
        have hf0 : f s = 0 := (hF.2.2.1 s (by linarith [hs.1]) hle).2
        unfold Wu04.normalized at hnorm
        rw [hf0] at hnorm
        simp at hnorm
        linarith
      obtain ⟨N1, hN1⟩ := per_tuple_sieve_t336 hF hδ hδlt (k := k) hs2 hs.2 hε hnorm
      obtain ⟨Krem, hKrem, N2, hN2⟩ := sum_rem_le_bv_t336 hδ hδlt k hs2
      obtain ⟨cTh, hcTh, N3, hN3⟩ := Theta_ge_power_log_t336 hδ hδlt k
      have hlim : Tendsto (fun N : ℕ => Krem / (Real.log (N : ℝ)) ^ 8) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 8 ≠ 0)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      obtain ⟨N4, hN4⟩ := eventually_atTop.mp
        (hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 * cTh by positivity)))
      refine ⟨max (max (max N1 N2) (max N3 N4)) 4, fun N hN h2 hEven i V Δ hU => ?_⟩
      have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
      have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
      have hN3' : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
      have hN4' : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
      have hN4_ge : 4 ≤ N := le_trans (le_max_right _ _) hN
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hsum_sieve : (Wu04.normalized f s - ε / 2) * Wu04.Theta δ N i V Δ -
          ∑ t ∈ Wu41.Tset N i V Δ,
            ∑ q ∈ (∏ p ∈ Wu41.PS (Wu04.modulus t * N) 0
                  ((Wu04.Q δ N / Wu04.modulus t) ^ (1 / s)), p).divisors.filter
                  (fun q : ℕ => (q : ℝ) < Wu04.Q δ N / Wu04.modulus t),
              |piAP (N : ℝ) (Wu04.modulus t * q) N -
                liD (N : ℝ) / ((Wu04.modulus t * q).totient : ℝ)| ≤
          Wu04.Phi δ N i V Δ s := by
        have hsum := Finset.sum_le_sum fun t ht => hN1 N hN1' hEven i V Δ hU t ht
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
        have hth : ∑ t ∈ Wu41.Tset N i V Δ,
            4 * Wu04.li N * CN (Wu04.modulus t * N) /
              ((Wu04.modulus t).totient * Real.log (Wu04.Q δ N / Wu04.modulus t)) =
            Wu04.Theta δ N i V Δ := by
          unfold Wu04.Theta
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hth] at hsum
        exact hsum
      have hrem_le := hN2 N hN2' hEven i V Δ hU
      have hTh_ge := hN3 N hN3' hEven i V Δ hU
      have hlt := hN4 N hN4'
      have hrem_small : Krem * (N : ℝ) / (Real.log N) ^ (5 * k + 10) ≤
          (ε / 2) * (cTh * (N : ℝ) / (Real.log N) ^ (5 * k + 2)) := by
        have hrew : Krem * (N : ℝ) / (Real.log N) ^ (5 * k + 10) =
            (Krem / (Real.log N) ^ 8) * ((N : ℝ) / (Real.log N) ^ (5 * k + 2)) := by
          rw [show 5 * k + 10 = (5 * k + 2) + 8 by omega, pow_add]
          field_simp [hlogN.ne']
        have hrew2 : (ε / 2) * (cTh * (N : ℝ) / (Real.log N) ^ (5 * k + 2)) =
            (ε / 2 * cTh) * ((N : ℝ) / (Real.log N) ^ (5 * k + 2)) := by ring
        rw [hrew, hrew2]
        exact mul_le_mul_of_nonneg_right hlt.le (by positivity)
      have hrem_Th : Krem * (N : ℝ) / (Real.log N) ^ (5 * k + 10) ≤
          (ε / 2) * Wu04.Theta δ N i V Δ :=
        hrem_small.trans (mul_le_mul_of_nonneg_left hTh_ge (by positivity))
      have heq_coef : (Wu04.normalized f s + -ε) * Wu04.Theta δ N i V Δ =
          (Wu04.normalized f s - ε / 2) * Wu04.Theta δ N i V Δ - (ε / 2) * Wu04.Theta δ N i V Δ := by
        ring
      linarith
  · exact ⟨2, lowerCandidate_of_half_eq_t336 k s ε⟩
  · exact lowerCandidate_of_half_lt_t336 hδgt k hs hε

end LeanLab.ChenDoubleSieve.DecompF6307
