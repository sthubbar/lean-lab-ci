/-
P0044, Cai 2002. Decomposition of the Theorem on pages 597 to 598.
The written proof occupies pages 600 to 604.
AI wrote the Lean code. Binary Goldbach is open.
The four analytic leaves remain CONDITIONAL on the sources named below.
The assembly retains an explicit allowance for the error in display 4.1.
-/
import LeanLab.Cai2002.Sum41
import LeanLab.Cai2002.Numerics
import LeanLab.ChenExplicit.Reductions
import LeanLab.Cai2002.AnalyticInputs118
import LeanLab.Cai2002.Split118SieveTwo
import LeanLab.PNTPort.BVMax.PrimesUncond
import LeanLab.PNTPort.BVMax.PiPi
import LeanLab.Cai2002.Integral44
import LeanLab.Cai2002.Integral47
import LeanLab.Cai2002.Integrals
import LeanLab.Cai2002.SieveFunctions118
import LeanLab.ChenExplicit.LinearSieve
import LeanLab.Cai2002.Normalization118
import LeanLab.Cai2002.Coefficient118
import LeanLab.AlmostPrimeSums.Decomp1527c
import LeanLab.Cai2002.Decomp306a
import LeanLab.Cai2002.Decomp306c
import LeanLab.Cai2002.Decomp306d

open Filter Asymptotics Finset Real intervalIntegral Set
open scoped Topology

namespace LeanLab.Cai2002


/-- Page 599 Lemma 3. The inclusive prime progression counts agree. -/
theorem apCount118_eq_piAP (y : ℝ) (d l : ℕ) :
    (apCount118 y d l : ℝ) = LeanLab.PNTPort.BVMax.piAP y d l := by
  unfold apCount118 LeanLab.PNTPort.BVMax.piAP LeanLab.PNTPort.BVMax.piN
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hprime, hmod⟩
    exact ⟨⟨hprime.one_lt.le, by omega⟩, hmod, hprime⟩
  · rintro ⟨⟨_, hp⟩, hmod, hprime⟩
    exact ⟨by omega, hprime, hmod⟩

/-- Page 599 Lemma 3. The discrete logarithmic integral differs from Li by at most two. -/
theorem liD_sub_li118_bound (y : ℝ) (hy : 2 ≤ y) :
    |LeanLab.PNTPort.BVMax.liD y - li118 y| ≤ 2 := by
  let v : ℝ → ℝ := fun t => 1 / Real.log t
  have hv : AntitoneOn v (Set.Ici 2) := by
    intro a ha b hb hab
    change 2 ≤ a at ha
    exact one_div_le_one_div_of_le (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) hab)
  have hc (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable v MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_const.div (continuousOn_id.log (fun t ht => by
      change t ≠ 0; linarith [ht.1])) (fun t ht => ne_of_gt (Real.log_pos (by
        linarith [ht.1])))
  have hmono (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) : li118 a ≤ li118 b := by
    have hi := intervalIntegral.integral_add_adjacent_intervals (hc 2 a le_rfl ha)
      (hc a b ha hab)
    have hn : 0 ≤ ∫ t in a..b, v t := intervalIntegral.integral_nonneg hab
      (fun t ht => div_nonneg zero_le_one (Real.log_nonneg (by linarith [ht.1])))
    change (∫ t in (2 : ℝ)..a, v t) ≤ ∫ t in (2 : ℝ)..b, v t
    linarith
  let n : ℕ := ⌊y⌋₊
  have hn : 2 ≤ n := Nat.le_floor hy
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyn : y ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one y).le
  have hs : LeanLab.PNTPort.BVMax.liD y = ∑ k ∈ Finset.Icc 2 n, v k := by
    unfold LeanLab.PNTPort.BVMax.liD LeanLab.PNTPort.BVMax.liN
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (show 1 < ⌊y⌋₊ + 1 by omega)]
    simp [v, n, Finset.Ico_add_one_right_eq_Icc]
  have hl : li118 (n + 1) ≤ LeanLab.PNTPort.BVMax.liD y := by
    have hh := (hv.mono (show Set.Icc (2 : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Ici 2 from
      fun _ h => h.1)).integral_le_sum_Ico (show 2 ≤ n + 1 by omega)
    simpa [li118, hs, Finset.Ico_add_one_right_eq_Icc, v, Nat.cast_add, Nat.cast_one] using hh
  have hu : LeanLab.PNTPort.BVMax.liD y ≤ v 2 + li118 n := by
    have hh := (hv.mono (show Set.Icc (2 : ℝ) n ⊆ Set.Ici 2 from
      fun _ h => h.1)).sum_le_integral_Ico hn
    have he (m : ℕ) (hm : 2 ≤ m) :
        (∑ k ∈ Finset.Icc 2 m, v k) = v 2 + ∑ k ∈ Finset.Ico 2 m, v (k + 1) := by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hn, ih]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    rw [hs, he n hn]
    simpa [li118, v, Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_left hh (v 2)
  have hv2 : v 2 ≤ 2 := by
    dsimp [v]
    rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith [Real.log_two_gt_d9]
  rw [abs_of_nonneg (sub_nonneg.mpr ((hmono y (n + 1) hy hyn).trans hl))]
  have hh := hmono n y (by exact_mod_cast hn) hny
  linarith

/-- Page 599 Lemma 3. Bombieri Vinogradov with the paper's continuous Li normalization. -/
theorem bombieriVinogradov118_proved : BombieriVinogradov118 := by
  classical
  intro A hA
  obtain ⟨B₀, hB₀, K₀, hK₀⟩ := LeanLab.PNTPort.BVMax.bvPi A hA
  let B := B₀ + A + 1
  refine ⟨B, by dsimp [B]; linarith, max K₀ 0 + 3, by positivity,
    Real.exp 1, by linarith [Real.add_one_le_exp (1 : ℝ)], ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := (show 2 ≤ Real.exp 1 by
    linarith [Real.add_one_le_exp (1 : ℝ)]).trans hx
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  let T (q : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.range (q + 2)) ×ˢ (Finset.range (⌊x⌋₊ + 1))).filter
      (fun a => Nat.Coprime a.1 q)
  let E (q : ℕ) (a : ℕ × ℕ) : ℝ :=
    |LeanLab.PNTPort.BVMax.piAP (a.2 : ℝ) q a.1 -
      LeanLab.PNTPort.BVMax.liD (a.2 : ℝ) / q.totient|
  have hne (q : ℕ) : (T q).Nonempty := by
    refine ⟨(1, 0), ?_⟩
    simp [T, Nat.coprime_one_left]
  have hm (q : ℕ) := Finset.exists_max_image (T q) (E q) (hne q)
  choose w hw hmax using hm
  have hcop (q : ℕ) : Nat.Coprime (w q).1 q := (Finset.mem_filter.mp (hw q)).2
  have hend (q : ℕ) : 0 ≤ ((w q).2 : ℝ) ∧ ((w q).2 : ℝ) ≤ x := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hh := (Finset.mem_product.mp (Finset.mem_filter.mp (hw q)).1).2
    have hh' : (w q).2 ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hh
    exact (Nat.cast_le.mpr hh').trans (Nat.floor_le hx0.le)
  have hsum := hK₀ x hx2 (fun q => (w q).1) hcop (fun q => ((w q).2 : ℝ)) hend
  have hBB : Real.log x ^ B₀ ≤ Real.log x ^ B :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B]; linarith)
  have hsub : Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊ ⊆
      Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B₀⌋₊ := by
    apply Finset.Icc_subset_Icc_right
    apply Nat.floor_le_floor
    rw [← Real.sqrt_eq_rpow]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hBB
  refine ⟨fun q => E q (w q) + 2, ?_, ?_⟩
  · intro q hq
    refine ⟨by dsimp [E]; positivity, ?_⟩
    intro l hl hcl y hy hyx
    have hmem : (l, ⌊y⌋₊) ∈ T q := by
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by have := Nat.floor_le_floor hyx; omega⟩, hcl⟩
    have hmax' := hmax q (l, ⌊y⌋₊) hmem
    have he : E q (l, ⌊y⌋₊) =
        |LeanLab.PNTPort.BVMax.piAP y q l - LeanLab.PNTPort.BVMax.liD y / q.totient| := by
      simp [E, LeanLab.PNTPort.BVMax.piAP, LeanLab.PNTPort.BVMax.liD]
    rw [he] at hmax'
    have hφ : (1 : ℝ) ≤ q.totient := by
      exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1
    have hcorr : |(LeanLab.PNTPort.BVMax.liD y - li118 y) / q.totient| ≤ 2 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < q.totient)]
      exact (div_le_self (abs_nonneg _) hφ).trans (liD_sub_li118_bound y hy)
    rw [apCount118_eq_piAP]
    have heq : LeanLab.PNTPort.BVMax.piAP y q l - li118 y / q.totient =
        (LeanLab.PNTPort.BVMax.piAP y q l - LeanLab.PNTPort.BVMax.liD y / q.totient) +
          (LeanLab.PNTPort.BVMax.liD y - li118 y) / q.totient := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add hmax' hcorr)
  · rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    have hsum' : ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊,
        E q (w q) ≤ K₀ * x / Real.log x ^ A :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => abs_nonneg _)).trans hsum
    have hBA : Real.log x ^ A ≤ Real.log x ^ B :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B]; linarith)
    have hQ : (⌊x ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊ : ℝ) ≤ x / Real.log x ^ A := by
      calc
        _ ≤ x ^ (1 / 2 : ℝ) / Real.log x ^ B := Nat.floor_le (by positivity)
        _ ≤ x / Real.log x ^ B := by
          rw [← Real.sqrt_eq_rpow]
          exact div_le_div_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))) (by positivity)
        _ ≤ x / Real.log x ^ A := div_le_div_of_nonneg_left hx0.le (by positivity) hBA
    have hh : 0 ≤ x / Real.log x ^ A := by positivity
    have hk : K₀ ≤ max K₀ 0 + 1 := by linarith [le_max_left K₀ 0]
    calc
      _ ≤ K₀ * x / Real.log x ^ A + (x / Real.log x ^ A) * 2 :=
        add_le_add hsum' (mul_le_mul_of_nonneg_right hQ (by norm_num))
      _ = (K₀ + 2) * (x / Real.log x ^ A) := by ring
      _ ≤ (max K₀ 0 + 3) * (x / Real.log x ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hh
      _ = (max K₀ 0 + 3) * x / Real.log x ^ A := by ring

/-- Page 601 display 4.4. The coefficient has a strict reserve of five times ten to minus five. -/
theorem eq44_margin118 :
    let θ : ℝ := 0.95
    12.98975 ≤ 8 / θ ^ 2 * (Real.log (5.5 * θ - 1) +
      ∫ s in (2 : ℝ)..(5.5 * θ - 2),
        Real.log (s - 1) / s * Real.log ((5.5 * θ - 1) / (s + 1))) := by
  simp only
  have e1 : (5.5 : ℝ) * 0.95 - 1 = 4.225 := by norm_num
  have e2 : (5.5 : ℝ) * 0.95 - 2 = 3.225 := by norm_num
  simp only [e1, e2]
  have hcv : ∫ s in (2 : ℝ)..3.225, Real.log (s - 1) / s * Real.log (4.225 / (s + 1)) =
      ∫ u in (1 : ℝ)..2.225, Real.log u / (u + 1) * Real.log (4.225 / (u + 2)) := by
    have := intervalIntegral.integral_comp_add_right
      (fun s : ℝ => Real.log (s - 1) / s * Real.log (4.225 / (s + 1))) (1 : ℝ) (a := 1) (b := 2.225)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2.225 : ℝ) + 1 = 3.225 by norm_num] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    rw [show u + 1 - 1 = u by ring, show u + 1 + 1 = u + 2 by ring]
  rw [hcv]
  have hab : (1 : ℝ) ≤ 2.225 := by norm_num
  have hmono : ∫ u in (1 : ℝ)..2.225, (Rp44 u + P1_44 * (u + 1)⁻¹) ≤
      ∫ u in (1 : ℝ)..2.225, Real.log u / (u + 1) * Real.log (4.225 / (u + 2)) := by
    apply intervalIntegral.integral_mono_on hab (low44_cont.intervalIntegrable_of_Icc hab)
      (F44_cont.intervalIntegrable_of_Icc hab)
    intro u hu
    obtain ⟨h1, h2⟩ := hu
    have hu1 : 0 < u + 1 := by linarith
    have hsp := split44 u
    have hf := log_ge_Lf h1 h2
    have hg := log_ge_Lg h1 h2
    have hg0 := Lg_nonneg h1 h2
    have hl0 : 0 ≤ Real.log u := Real.log_nonneg h1
    have hprod : Lf u * Lg u ≤ Real.log u * Real.log (4.225 / (u + 2)) := by
      nlinarith [mul_nonneg hl0 (sub_nonneg.2 hg), mul_nonneg hg0 (sub_nonneg.2 hf)]
    have : Rp44 u + P1_44 * (u + 1)⁻¹ = Lf u * Lg u / (u + 1) := by
      rw [hsp]; field_simp
    rw [this, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hu1]
    exact hprod
  have hint : ∫ u in (1 : ℝ)..2.225, (Rp44 u + P1_44 * (u + 1)⁻¹) =
      (∫ u in (1 : ℝ)..2.225, Rp44 u) + P1_44 * Real.log (3.225 / 2) := by
    have iR : IntervalIntegrable Rp44 MeasureTheory.volume (1 : ℝ) 2.225 := by
      apply Continuous.intervalIntegrable; unfold Rp44; fun_prop
    have iI : IntervalIntegrable (fun u : ℝ => P1_44 * (u + 1)⁻¹) MeasureTheory.volume (1 : ℝ) 2.225 := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ (by fun_prop)
      intro u hu; have : (1 : ℝ) ≤ u := hu.1; intro h'; linarith
    rw [intervalIntegral.integral_add iR iI, intervalIntegral.integral_const_mul]
    congr 2
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹) (1 : ℝ),
      integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  rw [hint, integral_Rp44] at hmono
  have hP1 : P1_44 < 0 := by unfold P1_44; norm_num
  have hl := mul_le_mul_of_nonpos_left log16125_le hP1.le
  have h4 := log4225_ge
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rC44] at hmono
  unfold P1_44 at hmono hl
  norm_num at hmono hl h4 ⊢
  nlinarith [hmono, hl, h4]

/-- Pages 598 to 599 Lemma 2. The explicit sieve system supplies all four formulas. -/
theorem linear_sieve_formulas118 (F f : ℝ → ℝ)
    (h : LeanLab.ChenExplicit.IsLinearSieveFns F f) : Lemma2Formulas118 f F := by
  apply lemma2_from_delay118 f F h.1
  · exact continuousOn_id.mul (h.2.1.mono (by
      intro x hx; change 0 < x; linarith [hx.1]))
  · exact continuousOn_id.mul (h.2.2.1.mono (by
      intro x hx; change 0 < x; linarith [hx.1]))
  · intro x hx
    exact (h.2.2.2 x hx.1).1
  · intro x hx
    exact (h.2.2.2 x hx.1).2

/-- Page 601 before display 4.4. The logarithmic sieve parameter tends to 5.225. -/
theorem sieve_parameter_limit118 (B : ℝ) :
    Tendsto (fun N : ℕ =>
      log ((N : ℝ) ^ (0.95 / 2 : ℝ) / log N ^ B) / log ((N : ℝ) ^ (1 / 11 : ℝ)))
      atTop (𝓝 5.225) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun N : ℕ => log (log (N : ℝ)) / log N) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have hh := ((tendsto_const_nhds.sub (hsmall.const_mul B)).div_const (1 / 11 : ℝ) :
    Tendsto (fun N : ℕ => ((0.95 / 2 : ℝ) - B * (log (log (N : ℝ)) / log N)) / (1 / 11 : ℝ))
      atTop (𝓝 (((0.95 / 2 : ℝ) - B * 0) / (1 / 11 : ℝ))))
  have hv : (((0.95 / 2 : ℝ) - B * 0) / (1 / 11 : ℝ)) = 5.225 := by ring
  rw [hv] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [log_div (rpow_pos_of_pos hNp _).ne' (rpow_pos_of_pos hLp B).ne',
    log_rpow hNp, log_rpow hLp, log_rpow hNp]
  field_simp

/-- Page 601 display 4.1. Dropping coprimality costs at most one term per prime divisor of N. -/
theorem asift_one_card_le118 (N : ℕ) (θ : ℝ) (hN : 0 < N) :
    (Asift N θ 1).card ≤ Ssift N θ + N.primeFactors.card := by
  classical
  have hsub : Asift N θ 1 ⊆ Pset N θ ∪ N.primeFactors := by
    intro p hp
    obtain ⟨hpN, hprime, hcut, _, hrough⟩ :=
      (show p < N ∧ p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ θ ∧
        1 ∣ N - p ∧ ∀ r ∈ (N - p).primeFactors, (r : ℝ) < z1 N → ¬ r.Coprime N from by
          simpa only [Asift, Finset.mem_filter, Finset.mem_range] using hp)
    by_cases hcop : (N - p).Coprime N
    · apply Finset.mem_union_left
      simp only [Pset, Finset.mem_filter, Finset.mem_range]
      refine ⟨hpN, hprime, hcut, hcop, ?_⟩
      intro r hr
      by_contra hh
      have hdiv := Nat.dvd_of_mem_primeFactors hr
      exact hrough r hr (lt_of_not_ge hh) (hcop.coprime_dvd_left hdiv)
    · apply Finset.mem_union_right
      apply Nat.mem_primeFactors.mpr
      refine ⟨hprime, ?_, by omega⟩
      have hpcop : ¬ p.Coprime N := by
        simpa only [← Nat.coprime_self_sub_left hpN.le] using hcop
      exact not_not.mp (hprime.coprime_iff_not_dvd.not.mp hpcop)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Page 600 before display 4.2. The multiplicative density omega of d divided by d. -/
noncomputable def caiDensity118 : ArithmeticFunction ℝ :=
  ⟨fun d => 1 / (Nat.totient d : ℝ), by simp⟩

/-- Page 600. The reciprocal totient density is multiplicative. -/
theorem caiDensity118_multiplicative : caiDensity118.IsMultiplicative := by
  constructor
  · simp [caiDensity118]
  · intro m n hmn
    change 1 / (Nat.totient (m * n) : ℝ) =
      1 / (Nat.totient m : ℝ) * (1 / (Nat.totient n : ℝ))
    rw [Nat.totient_mul hmn, Nat.cast_mul]
    exact one_div_mul_one_div _ _ |>.symm

/-- Page 600 and page 601 display 4.3. The density is between zero and one at every sieving prime. -/
theorem caiDensity118_prime (N p : ℕ) (he : Even N) (hp : p.Prime) (hc : p.Coprime N) :
    0 ≤ caiDensity118 p ∧ caiDensity118 p < 1 := by
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    exact (Nat.not_coprime_of_dvd_of_dvd (by norm_num) (dvd_refl 2)
      (even_iff_two_dvd.mp he)) hc
  have hpr : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by have := hp.two_le; omega)
  change 0 ≤ 1 / (Nat.totient p : ℝ) ∧ 1 / (Nat.totient p : ℝ) < 1
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  constructor
  · exact div_nonneg zero_le_one (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Page 599 display 3.1. The actual finite sequence consists of N minus each prime at most N to theta. -/
noncomputable def caiSequence118 (N : ℕ) : Finset ℕ := by
  classical exact ((Finset.range N).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ))).image (fun p : ℕ => N - p)

/-- Page 599 display 3.1. Membership in the finite sequence has the exact printed prime cutoff. -/
theorem mem_caiSequence118 (N a : ℕ) :
    a ∈ caiSequence118 N ↔ 0 < a ∧ a < N ∧ (N - a).Prime ∧
      ((N - a : ℕ) : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) := by
  classical
  simp only [caiSequence118, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨p, ⟨hpN, hprime, hcut⟩, rfl⟩
    have hpp := hprime.pos
    have heq : N - (N - p) = p := by omega
    exact ⟨by omega, by omega, by simpa only [heq] using hprime, by simpa only [heq] using hcut⟩
  · rintro ⟨ha0, haN, hprime, hcut⟩
    refine ⟨N - a, ⟨by omega, hprime, hcut⟩, ?_⟩
    omega

/-- Page 599 display 3.1 and page 600. No zero occurs in the support for Theorem 6. -/
theorem zero_not_mem_caiSequence118 (N : ℕ) : 0 ∉ caiSequence118 N := by
  simp [mem_caiSequence118]

/-- Page 600 before display 4.2. The sequence mass equals the inclusive prime count. -/
theorem card_caiSequence118 (N : ℕ) (hN : 2 ≤ N) :
    (caiSequence118 N).card = apCount118 ((N : ℝ) ^ (0.95 : ℝ)) 1 0 := by
  classical
  let T : Finset ℕ := (Finset.range N).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ))
  have hinj : Set.InjOn (N - ·) (T : Set ℕ) := by
    intro p hp q hq hpq
    dsimp only at hpq
    have hpN := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hqN := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    omega
  have hcard : (caiSequence118 N).card = T.card := by
    exact Finset.card_image_of_injOn hinj
  rw [hcard]
  unfold apCount118
  congr 1
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hpN : (N : ℝ) ^ (0.95 : ℝ) < N := by
    calc
      _ < (N : ℝ) ^ (1 : ℝ) := rpow_lt_rpow_of_exponent_lt hNr (by norm_num)
      _ = N := rpow_one _
  ext p
  simp only [T, Finset.mem_filter, Finset.mem_range, Nat.mod_one, and_true]
  constructor
  · rintro ⟨_, hprime, hcut⟩
    exact ⟨by have := Nat.le_floor hcut; omega, hprime⟩
  · rintro ⟨hp, hprime⟩
    have hcut : (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) :=
      (Nat.cast_le.mpr (show p ≤ ⌊(N : ℝ) ^ (0.95 : ℝ)⌋₊ by omega)).trans
        (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _))
    have hpN' : p < N := by exact_mod_cast hcut.trans_lt hpN
    exact ⟨hpN', hprime, hcut⟩

/-- Page 601 display 4.1. Coprimality to the sieve prime product is the exact roughness condition. -/
theorem cai_sift_iff118 (N a : ℕ) (ha : 0 < a) :
    Nat.Coprime a
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p) ↔
      ∀ r ∈ a.primeFactors, (r : ℝ) < z1 N → ¬ r.Coprime N := by
  classical
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h r hr hrz hc
    have hp := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    have hm : r ∈ LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N) := by
      simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil,
        Set.mem_ofPred_eq]
      exact ⟨hrz, hp, hc⟩
    exact (hp.coprime_iff_not_dvd.mp (h r hm).symm) hd
  · intro h p hp
    have hm : (p : ℝ) < z1 N ∧ p.Prime ∧ p.Coprime N := by
      simpa only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil,
        Set.mem_ofPred_eq] using hp
    apply Nat.Coprime.symm
    apply hm.2.1.coprime_iff_not_dvd.mpr
    intro hd
    exact h p (Nat.mem_primeFactors.mpr ⟨hm.2.1, hd, ha.ne'⟩) hm.1 hm.2.2

/-- Page 603 display 4.11. Averaging reciprocal totients gives a tail with one extra logarithm. -/
theorem reciprocal_totient_tail118 :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M → ∀ Q : ℕ,
      (∑ m ∈ Finset.Icc M Q, (1 : ℝ) / ((m : ℝ) * m.totient)) ≤
        K * (1 + log Q) / M := by
  obtain ⟨K, hK, hsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  refine ⟨K, hK, fun M hM Q => ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  calc
    _ ≤ ∑ m ∈ Finset.Icc M Q, (1 / (M : ℝ)) * (1 / (m.totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [← one_div_mul_one_div]
      apply mul_le_mul_of_nonneg_right
      · exact one_div_le_one_div_of_le hMpos (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
      · positivity
    _ = (1 / (M : ℝ)) * ∑ m ∈ Finset.Icc M Q, (1 / (m.totient : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (1 / (M : ℝ)) * ∑ m ∈ Finset.Icc 1 Q, (1 / (m.totient : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Icc_subset_Icc_left hM
      · intro m _ _; positivity
    _ ≤ (1 / (M : ℝ)) * (K * (1 + log Q)) :=
      mul_le_mul_of_nonneg_left (hsum Q) (by positivity)
    _ = _ := by ring

/-- Page 603 display 4.11 and page 604. An extra logarithm in the reciprocal totient tail is harmless. -/
theorem remainder_log_cube_small118 (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (10 / 11 : ℝ) * (1 + log N) ^ 3 ≤
        η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  have hc := LeanLab.ChenExplicit.twinC_pos
  have ho : (fun n : ℕ => log (n : ℝ) ^ 5) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (9 / 220 : ℝ)) := by
    have h := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
      (s := 9 / 220) (by norm_num)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
    convert h using 1 <;> simp only [Function.comp_def]
    ext n
    exact (Real.rpow_natCast _ 5).symm
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (ho.bound (show 0 < η * LeanLab.ChenExplicit.twinC / 8 by positivity))
  refine ⟨max n0 (max 2 ⌈exp 1⌉₊), fun N hN => ?_⟩
  have hn : n0 ≤ N := (le_max_left ..).trans hN
  have hN2 : 2 ≤ N := (le_max_left 2 _).trans ((le_max_right ..).trans hN)
  have heN : exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right 2 _).trans ((le_max_right ..).trans hN)))
  have hL1 : 1 ≤ log (N : ℝ) := by simpa using log_le_log (exp_pos 1) heN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) ^ 2 := by positivity
  have hh := hn0 N hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_pos (rpow_pos_of_pos hNpos _)] at hh
  have hC : LeanLab.ChenExplicit.twinC ≤ C N := by
    unfold C
    exact le_mul_of_one_le_right hc.le (LeanLab.ChenExplicit.one_le_oddFactor N)
  have hpow : (N : ℝ) ^ (0.95 : ℝ) =
      (N : ℝ) ^ (10 / 11 : ℝ) * (N : ℝ) ^ (9 / 220 : ℝ) := by
    rw [← rpow_add hNpos]
    norm_num
  have hcube : (1 + log (N : ℝ)) ^ 3 * log N ^ 2 ≤ 8 * log N ^ 5 := by
    have hh : (1 + log (N : ℝ)) ^ 3 ≤ (2 * log N) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (log (N : ℝ)))
    nlinarith only [hh']
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  calc
    _ = (N : ℝ) ^ (10 / 11 : ℝ) * ((1 + log N) ^ 3 * log N ^ 2) := by ring
    _ ≤ (N : ℝ) ^ (10 / 11 : ℝ) * (8 * log N ^ 5) :=
      mul_le_mul_of_nonneg_left hcube (rpow_pos_of_pos hNpos _).le
    _ ≤ (N : ℝ) ^ (10 / 11 : ℝ) *
        (8 * ((η * LeanLab.ChenExplicit.twinC / 8) * (N : ℝ) ^ (9 / 220 : ℝ))) := by
      gcongr
    _ = η * (LeanLab.ChenExplicit.twinC * (N : ℝ) ^ (0.95 : ℝ)) := by rw [hpow]; ring
    _ ≤ η * (C N * (N : ℝ) ^ (0.95 : ℝ)) := by gcongr

/-- Page 601 display 4.6. The remainder indices with one large prime and only small other factors have no repetitions. -/
theorem sieve_one_remainder_sum118 (T : Finset (ℕ × ℕ)) (z : ℝ) (D : ℕ)
    (hT : ∀ b ∈ T, b.1.Prime ∧ z ≤ (b.1 : ℝ) ∧ 0 < b.2 ∧
      (∀ p ∈ b.2.primeFactors, (p : ℝ) < z) ∧ b.1 * b.2 ≤ D)
    (R : ℕ → ℝ) (hR : ∀ m ∈ Finset.Icc 1 D, 0 ≤ R m) :
    (∑ b ∈ T, R (b.1 * b.2)) ≤ ∑ m ∈ Finset.Icc 1 D, R m := by
  classical
  have hinj : Set.InjOn (fun b : ℕ × ℕ => b.1 * b.2) (T : Set (ℕ × ℕ)) := by
    intro b hb c hc heq
    rcases b with ⟨q, d⟩
    rcases c with ⟨r, e⟩
    obtain ⟨hq, hqz, hd, hdf, _⟩ := hT (q, d) hb
    obtain ⟨hr, hrz, he, hef, _⟩ := hT (r, e) hc
    change q * d = r * e at heq
    have hdiv : q ∣ r * e := by rw [← heq]; exact dvd_mul_right q d
    rcases hq.dvd_mul.mp hdiv with hqr | hqe
    · have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
      subst r
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hq.pos heq)
    · have hmem : q ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqe, he.ne'⟩
      have hh := hef q hmem
      linarith
  have hsub : T.image (fun b => b.1 * b.2) ⊆ Finset.Icc 1 D := by
    intro m hm
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
    have hh := hT b hb
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hh.1.pos hh.2.2.1, hh.2.2.2.2⟩
  calc
    _ = ∑ m ∈ T.image (fun b => b.1 * b.2), R m := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hR m hm)

/-- Page 601 display 4.1. The finite product sieve counts the same primes as Asift with q equal to one. -/
theorem cai_sifted_card118 (N : ℕ) :
    let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
    ((caiSequence118 N).filter (fun a => a.Coprime PP)).card = (Asift N 0.95 1).card := by
  classical
  dsimp only
  apply Finset.card_bij (fun a _ => N - a)
  · intro a ha
    obtain ⟨haseq, hcop⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha0, haN, hprime, hcut⟩ := (mem_caiSequence118 N a).mp haseq
    have hrough := (cai_sift_iff118 N a ha0).mp hcop
    have hback : N - (N - a) = a := by omega
    simp only [Asift, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hprime, hcut, one_dvd _, ?_⟩
    simpa only [hback] using hrough
  · intro a ha b hb heq
    have haN := ((mem_caiSequence118 N a).mp (Finset.mem_filter.mp ha).1).2.1
    have hbN := ((mem_caiSequence118 N b).mp (Finset.mem_filter.mp hb).1).2.1
    change N - a = N - b at heq
    omega
  · intro p hp
    obtain ⟨hpN, hprime, hcut, _, hrough⟩ :=
      (show p < N ∧ p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) ∧
        1 ∣ N - p ∧ ∀ r ∈ (N - p).primeFactors, (r : ℝ) < z1 N → ¬ r.Coprime N from by
          simpa only [Asift, Finset.mem_filter, Finset.mem_range] using hp)
    have hp0 := hprime.pos
    have hback : N - (N - p) = p := by omega
    refine ⟨N - p, ?_, hback⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_caiSequence118 N (N - p)).mpr ?_, ?_⟩
    · refine ⟨by omega, by omega, ?_, ?_⟩
      · simpa only [hback] using hprime
      · simpa only [hback] using hcut
    · exact (cai_sift_iff118 N (N - p) (by omega)).mpr hrough
/-- Page 601 display 4.4 before limits. Theorem 6 applies to the exact finite Cai sequence.
CONDITIONAL ON Theorem6Stmt, the global function system and the displayed dimension condition. -/
theorem cai_lower_of_theorem6_118
    (h6 : LeanLab.ChenExplicit.Theorem6Stmt) (F f : ℝ → ℝ)
    (hFns : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (N : ℕ) (he : Even N) (hz : 2 ≤ z1 N)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε ≤ 1 / 100000)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q.Coprime N)
    (hdim : ∀ u : ℝ, 1 < u → u < z1 N →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N)).filter
          (fun p : ℕ => p ∉ Q ∧ u ≤ (p : ℝ)), (1 - caiDensity118 p)⁻¹ <
          (1 + ε) * (Real.log (z1 N) / Real.log u))
    (D : ℝ) (hD : (z1 N) ^ 2 ≤ D) :
    let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
    let s : ℝ := Real.log D / Real.log (z1 N)
    (f s - ε * 107 * Real.exp 2 * LeanLab.ChenExplicit.hSieve s) *
      ((caiSequence118 N).card : ℝ) *
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
          {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), (1 - caiDensity118 p)) -
      (∑ d ∈ PP.divisors.filter (fun d : ℕ => (d : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D),
        |(((caiSequence118 N).filter (fun n : ℕ => d ∣ n)).card : ℝ) -
          ((caiSequence118 N).card : ℝ) * caiDensity118 d|) ≤ (Asift N 0.95 1).card := by
  classical
  let A := caiSequence118 N
  let P : Set ℕ := {p : ℕ | p.Prime ∧ p.Coprime N}
  let a : ℕ → ℝ := fun n => if n ∈ A then 1 else 0
  have h := h6 F f hFns 100000 106 107 (by norm_num [LeanLab.ChenExplicit.table1])
    ε hε hεmax A a (zero_not_mem_caiSequence118 N)
    (fun n => by dsimp [a]; split_ifs <;> norm_num)
    (fun n hn => by simp [a, hn]) P (fun p hp => hp.1) (z1 N) hz
    (fun _ => caiDensity118) (fun _ => caiDensity118_multiplicative)
    (fun _ p hp => caiDensity118_prime N p he hp.1 hp.2)
    Q hQ (fun _ u hu huz => hdim u hu huz) D
  have hl := h.2 hD
  dsimp only at hl ⊢
  have ha (n : ℕ) (hn : n ∈ A) : a n = 1 := by simp [a, hn]
  have hS : (∑ n ∈ A, if n.Coprime
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P (z1 N), p) then a n else 0) =
      ((Asift N 0.95 1).card : ℝ) := by
    calc
      _ = ∑ n ∈ A, if n.Coprime
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P (z1 N), p) then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [ha n hn]
      _ = _ := by
        rw [Finset.sum_boole]
        exact_mod_cast cai_sifted_card118 N
  have hX : (∑ n ∈ A, a n * ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P (z1 N),
      (1 - caiDensity118 p)) = ((caiSequence118 N).card : ℝ) *
        ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P (z1 N), (1 - caiDensity118 p) := by
    calc
      _ = ∑ _n ∈ A, ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P (z1 N),
          (1 - caiDensity118 p) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [ha n hn, one_mul]
      _ = _ := by simp [A]
  have hr (d : ℕ) :
      (∑ n ∈ A, if d ∣ n then a n else 0) - (∑ n ∈ A, a n * caiDensity118 d) =
      (((caiSequence118 N).filter (fun n : ℕ => d ∣ n)).card : ℝ) -
        ((caiSequence118 N).card : ℝ) * caiDensity118 d := by
    have h1 : (∑ n ∈ A, if d ∣ n then a n else 0) =
        ∑ n ∈ A, if d ∣ n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [ha n hn]
    have h2 : (∑ n ∈ A, a n * caiDensity118 d) =
        ∑ _n ∈ A, caiDensity118 d := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [ha n hn, one_mul]
    rw [h1, h2, Finset.sum_boole]
    simp [A]
  rw [hS, hX] at hl
  simp_rw [hr] at hl
  simpa only [P, mul_assoc, Nat.cast_ofNat] using hl

/-- CITED. Pages 603 to 604 display 4.13. Huxley's short interval theorem and partial summation.
Only the even sequence of N used in the paper is asserted. This is a paper statement requiring review. -/
def HuxleyDisplay413118 : Prop :=
  Tendsto (fun n : ℕ =>
    let N : ℕ := 2 * n
    (∑ e ∈ switchedE118 N,
      (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e))) *
      log N / (N : ℝ) ^ (0.95 : ℝ)) atTop
      (𝓝 (∫ t in (2.29 : ℝ)..10, log (2.29 - 3.29 / (t + 1)) / t))

/-- Pages 603 to 604 display 4.13. The stated limit gives an upper main term with every positive reserve.
CONDITIONAL ON HuxleyDisplay413118. -/
theorem huxley_mainTerm_upper118 (hH : HuxleyDisplay413118) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      let N : ℕ := 2 * n
      (∑ e ∈ switchedE118 N,
        (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e))) ≤
        ((∫ t in (2.29 : ℝ)..10, log (2.29 - 3.29 / (t + 1)) / t) + δ) *
          (N : ℝ) ^ (0.95 : ℝ) / log N := by
  have hlim := hH.eventually (eventually_lt_nhds (show
    (∫ t in (2.29 : ℝ)..10, log (2.29 - 3.29 / (t + 1)) / t) <
      (∫ t in (2.29 : ℝ)..10, log (2.29 - 3.29 / (t + 1)) / t) + δ by linarith))
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp hlim
  refine ⟨max n0 1, fun n hn => ?_⟩
  have hnn : n0 ≤ n := (le_max_left ..).trans hn
  have hn1 : 1 ≤ n := (le_max_right ..).trans hn
  have hN : (1 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 1 < 2 * n by omega)
  have hL : 0 < log ((2 * n : ℕ) : ℝ) := log_pos hN
  have hp : 0 < ((2 * n : ℕ) : ℝ) ^ (0.95 : ℝ) := rpow_pos_of_pos (by linarith) _
  have hh := (lt_div_iff₀ hL).mpr ((div_lt_iff₀ hp).mp (hn0 n hnn))
  exact hh.le

/-- Page 603 display 4.11. The finite divisor rearrangement has an adequate logarithmic tail bound. -/
theorem reciprocal_totient_divisor_tail118 :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M → ∀ D : ℕ,
      (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
        ∑ m ∈ d.divisors.filter (fun m => M ≤ m), (1 / (m : ℝ))) ≤
          K * (1 + log D) ^ 2 / M := by
  classical
  obtain ⟨K1, hK1, htail⟩ := reciprocal_totient_tail118
  obtain ⟨K2, hK2, hsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  refine ⟨K1 * K2, mul_pos hK1 hK2, fun M hM D => ?_⟩
  let L : ℝ := 1 + log D
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hrearr :
      (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
        ∑ m ∈ d.divisors.filter (fun m => M ≤ m), (1 / (m : ℝ))) =
      ∑ m ∈ Finset.Icc M D, (1 / (m : ℝ)) *
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => m ∣ d), (1 / (d.totient : ℝ)) := by
    have hf (d : ℕ) (hd : d ∈ Finset.Icc 1 D) :
        d.divisors.filter (fun m => M ≤ m) = (Finset.Icc M D).filter (fun m => m ∣ d) := by
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hmd, _⟩, hMm⟩
        have hmD := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hmd).trans (Finset.mem_Icc.mp hd).2
        exact ⟨⟨hMm, hmD⟩, hmd⟩
      · rintro ⟨⟨hMm, _⟩, hmd⟩
        exact ⟨⟨hmd, hd0⟩, hMm⟩
    calc
      _ = ∑ d ∈ Finset.Icc 1 D, ∑ m ∈ Finset.Icc M D,
          if m ∣ d then (1 / (d.totient : ℝ)) * (1 / (m : ℝ)) else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [hf d hd, Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        split_ifs <;> simp
      _ = ∑ m ∈ Finset.Icc M D, ∑ d ∈ Finset.Icc 1 D,
          if m ∣ d then (1 / (d.totient : ℝ)) * (1 / (m : ℝ)) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        split_ifs <;> simp [mul_comm]
  rw [hrearr]
  calc
    _ ≤ ∑ m ∈ Finset.Icc M D, (1 / (m : ℝ)) *
        ((1 / (m.totient : ℝ)) * ∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ))) := by
      apply Finset.sum_le_sum
      intro m hm
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact LeanLab.PNTPort.BV.sum_dvd_inv_totient_le
        (hM.trans (Finset.mem_Icc.mp hm).1) D
    _ = (∑ m ∈ Finset.Icc M D, (1 : ℝ) / ((m : ℝ) * m.totient)) *
        ∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ ≤ (K1 * L / M) * (K2 * L) := by
      apply mul_le_mul (htail M hM D) (hsum D)
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · positivity
    _ = K1 * K2 * (1 + log D) ^ 2 / M := by dsimp [L]; ring

/-- Page 602 display 4.7. The exact polynomial certificate leaves a strict upper reserve. -/
theorem eq47_margin118 :
    let θ : ℝ := 0.95
  8 / θ ^ 2 * (Real.log ((11 * θ - 2) / (3.29 * θ - 2)) +
    ∫ s in (2 : ℝ)..(5.5 * θ - 2),
      Real.log (s - 1) / s * Real.log ((5.5 * θ - 1) * (5.5 * θ - 1 - s) / (s + 1))) ≤ 18.73465 := by
  simp only
  have e1 : (5.5 : ℝ) * 0.95 - 1 = 4.225 := by norm_num
  have e2 : (5.5 : ℝ) * 0.95 - 2 = 3.225 := by norm_num
  have e3 : ((11 : ℝ) * 0.95 - 2) / (3.29 * 0.95 - 2) = 16900 / 2251 := by norm_num
  simp only [e1, e2, e3]
  have hcv : ∫ s in (2 : ℝ)..3.225, Real.log (s - 1) / s * Real.log (4.225 * (4.225 - s) / (s + 1)) =
      ∫ u in (1 : ℝ)..2.225, Real.log u / (u + 1) * Real.log (4.225 * (3.225 - u) / (u + 2)) := by
    have := intervalIntegral.integral_comp_add_right
      (fun s : ℝ => Real.log (s - 1) / s * Real.log (4.225 * (4.225 - s) / (s + 1))) (1 : ℝ)
      (a := 1) (b := 2.225)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2.225 : ℝ) + 1 = 3.225 by norm_num] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    rw [show u + 1 - 1 = u by ring, show u + 1 + 1 = u + 2 by ring,
      show (4.225 : ℝ) - (u + 1) = 3.225 - u by ring]
  rw [hcv]
  have hab : (1 : ℝ) ≤ 2.225 := by norm_num
  have hmono : ∫ u in (1 : ℝ)..2.225, Real.log u / (u + 1) * Real.log (4.225 * (3.225 - u) / (u + 2))
      ≤ ∫ u in (1 : ℝ)..2.225, (Rp47 u + P1_47 * (u + 1)⁻¹) := by
    apply intervalIntegral.integral_mono_on hab (F47_cont.intervalIntegrable_of_Icc hab)
      (up47_cont.intervalIntegrable_of_Icc hab)
    intro u hu
    obtain ⟨h1, h2⟩ := hu
    have hu1 : 0 < u + 1 := by linarith
    have hsp := split47 u
    have hf := log_le_Uf h1 h2
    have hg := g47_le h1 h2
    have hg0 := g47_nonneg h1 h2
    have hl0 : 0 ≤ Real.log u := Real.log_nonneg h1
    have hprod : Real.log u * Real.log (4.225 * (3.225 - u) / (u + 2)) ≤ Uf u * Ug u := by
      nlinarith [mul_nonneg (hl0.trans hf) (sub_nonneg.2 hg), mul_nonneg hg0 (sub_nonneg.2 hf)]
    have : Rp47 u + P1_47 * (u + 1)⁻¹ = Uf u * Ug u / (u + 1) := by
      rw [hsp]; field_simp
    rw [this, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hu1]
    exact hprod
  have hint : ∫ u in (1 : ℝ)..2.225, (Rp47 u + P1_47 * (u + 1)⁻¹) =
      (∫ u in (1 : ℝ)..2.225, Rp47 u) + P1_47 * Real.log (3.225 / 2) := by
    have iR : IntervalIntegrable Rp47 MeasureTheory.volume (1 : ℝ) 2.225 := by
      apply Continuous.intervalIntegrable; unfold Rp47; fun_prop
    have iI : IntervalIntegrable (fun u : ℝ => P1_47 * (u + 1)⁻¹) MeasureTheory.volume (1 : ℝ) 2.225 := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ (by fun_prop)
      intro u hu; have : (1 : ℝ) ≤ u := hu.1; intro h'; linarith
    rw [intervalIntegral.integral_add iR iI, intervalIntegral.integral_const_mul]
    congr 2
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹) (1 : ℝ),
      integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  rw [hint, integral_Rp47] at hmono
  have hP1 : 0 < P1_47 := by unfold P1_47; norm_num
  have hl := mul_le_mul_of_nonneg_left log16125_le45 hP1.le
  have h4 := logT1_le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rC47] at hmono
  unfold P1_47 at hmono hl
  norm_num at hmono hl h4 ⊢
  nlinarith [hmono, hl, h4]


/-- Page 604 display 4.14. The exact polynomial certificate leaves a strict upper reserve. -/
theorem eq414_margin118 :
    let θ : ℝ := 0.95
  8 / (2 * θ - 1) * ∫ t in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (t + 1)) / t ≤ 6.8085 := by
  simp only
  rw [change_var]
  have hab : (1 / 11 : ℝ) ≤ 100 / 329 := by norm_num
  have hmono : ∫ s in (1 / 11 : ℝ)..(100 / 329), Real.log (2.29 - 3.29 * s) * (1 / s + 1 / (1 - s))
      ≤ ∫ s in (1 / 11 : ℝ)..(100 / 329), Qv (vf s) * (1 / s + 1 / (1 - s)) := by
    apply intervalIntegral.integral_mono_on hab (h_cont.intervalIntegrable_of_Icc hab)
      (Q_cont.intervalIntegrable_of_Icc hab)
    intro s hs
    have hw : 0 ≤ 1 / s + 1 / (1 - s) := by
      have h1 : (1 / 11 : ℝ) ≤ s := hs.1
      have h2 : s ≤ (100 / 329 : ℝ) := hs.2
      have : 0 < 1 - s := by linarith
      have : 0 < s := by linarith
      positivity
    exact mul_le_mul_of_nonneg_right (log_le_Qv hs) hw
  have hsplit : ∫ s in (1 / 11 : ℝ)..(100 / 329), Qv (vf s) * (1 / s + 1 / (1 - s)) =
      (∫ s in (1 / 11 : ℝ)..(100 / 329), Rp s) + Qv (vf 0) * (∫ s in (1 / 11 : ℝ)..(100 / 329), s⁻¹)
        + Qv (vf 1) * (∫ s in (1 / 11 : ℝ)..(100 / 329), (1 - s)⁻¹) := by
    have hc : ∫ s in (1 / 11 : ℝ)..(100 / 329), Qv (vf s) * (1 / s + 1 / (1 - s)) =
        ∫ s in (1 / 11 : ℝ)..(100 / 329), (Rp s + Qv (vf 0) * s⁻¹ + Qv (vf 1) * (1 - s)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hab] at hs
      have h1 : (1 / 11 : ℝ) ≤ s := hs.1
      have h2 : s ≤ (100 / 329 : ℝ) := hs.2
      exact split_Q (by intro h'; linarith) (by intro h'; linarith)
    rw [hc]
    have iR : IntervalIntegrable Rp MeasureTheory.volume (1 / 11 : ℝ) (100 / 329) := by
      apply Continuous.intervalIntegrable; unfold Rp; fun_prop
    have i1 := (inv_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab).const_mul (Qv (vf 0))
    have i2 := (inv1_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab).const_mul (Qv (vf 1))
    rw [intervalIntegral.integral_add (iR.add i1) i2, intervalIntegral.integral_add iR i1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hinv : ∫ s in (1 / 11 : ℝ)..(100 / 329), s⁻¹ = Real.log (1100 / 329) := by
    rw [integral_inv_of_pos (by norm_num) (by norm_num)]; norm_num
  have hinv1 : ∫ s in (1 / 11 : ℝ)..(100 / 329), (1 - s)⁻¹ = Real.log (3290 / 2519) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) (1 : ℝ),
      integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  rw [hsplit, hinv, hinv1, integral_Rp] at hmono
  have hQ0 : 0 < Qv (vf 0) := by unfold Qv vf; norm_num
  have hQ1 : 0 < Qv (vf 1) := by unfold Qv vf; norm_num
  have l1 := mul_le_mul_of_nonneg_left log_ba_le hQ0.le
  have l2 := mul_le_mul_of_nonneg_left log_r2_le hQ1.le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rC] at hmono
  norm_num [Qv, vf] at hmono l1 l2
  norm_num
  linarith


/-- Page 604 display 4.15. The exact polynomial certificate leaves a strict upper reserve. -/
theorem eq415_margin118 :
    let θ : ℝ := 0.95
  8 / (2 * θ - 1) * ∫ t in (2 : ℝ)..2.29, Real.log (t - 1) / t ≤ 0.15635 := by
  simp only
  have hcont : ContinuousOn (fun t : ℝ => Real.log (t - 1) / t) (Set.uIcc 2 2.29) := by
    rw [Set.uIcc_of_le (by norm_num)]
    apply ContinuousOn.div
    · apply ContinuousOn.log (continuousOn_id.sub continuousOn_const)
      intro t ht; show t - 1 ≠ 0; have := ht.1; intro h'; linarith
    · exact continuousOn_id
    · intro t ht; have := ht.1; intro h'; linarith
  have hI : ∫ t in (2 : ℝ)..2.29, Real.log (t - 1) / t ≤
      ∫ t in (2 : ℝ)..2.29, Lp (t - 2) * Qp (t - 2) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable)
    · apply Continuous.intervalIntegrable
      unfold Lp Qp; fun_prop
    · intro t ht; exact integrand_le ht
  have hJ : ∫ t in (2 : ℝ)..2.29, Lp (t - 2) * Qp (t - 2) =
      ∫ u in (0 : ℝ)..0.29, Lp u * Qp u := by
    rw [intervalIntegral.integral_comp_sub_right (fun u => Lp u * Qp u)]
    norm_num
  rw [hJ, integral_LpQp] at hI
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cP] at hI
  norm_num at hI
  have h8 : (0 : ℝ) < 8 / (2 * 0.95 - 1) := by norm_num
  calc 8 / (2 * (0.95 : ℝ) - 1) * ∫ t in (2 : ℝ)..2.29, Real.log (t - 1) / t
      ≤ 8 / (2 * 0.95 - 1) * (∫ t in (2 : ℝ)..2.29, Real.log (t - 1) / t) := le_refl _
    _ ≤ 0.15635 := by
      have := mul_le_mul_of_nonneg_left hI h8.le
      norm_num at this ⊢
      linarith




/-- Pages 600 to 601 display 4.2. Divisibility in the actual sequence is exactly prime progression counting. -/
theorem card_caiSequence118_dvd (N d : ℕ) (hN : 2 ≤ N) :
    ((caiSequence118 N).filter (fun a => d ∣ a)).card =
      apCount118 ((N : ℝ) ^ (0.95 : ℝ)) d N := by
  classical
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hpN : (N : ℝ) ^ (0.95 : ℝ) < N := by
    calc
      _ < (N : ℝ) ^ (1 : ℝ) := rpow_lt_rpow_of_exponent_lt hNr (by norm_num)
      _ = N := rpow_one _
  unfold apCount118
  apply Finset.card_bij (fun a _ => N - a)
  · intro a ha
    obtain ⟨haseq, hd⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha0, haN, hprime, hcut⟩ := (mem_caiSequence118 N a).mp haseq
    have hback : N - (N - a) = a := by omega
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have := Nat.le_floor hcut; omega, hprime, ?_⟩
    apply (Nat.modEq_iff_dvd' (show N - a ≤ N by omega)).mpr
    simpa only [hback] using hd
  · intro a ha b hb heq
    have haN := ((mem_caiSequence118 N a).mp (Finset.mem_filter.mp ha).1).2.1
    have hbN := ((mem_caiSequence118 N b).mp (Finset.mem_filter.mp hb).1).2.1
    change N - a = N - b at heq
    omega
  · intro p hp
    obtain ⟨hpfl, hprime, hmod⟩ := (show p < ⌊(N : ℝ) ^ (0.95 : ℝ)⌋₊ + 1 ∧
        p.Prime ∧ p % d = N % d from by simpa only [Finset.mem_filter, Finset.mem_range] using hp)
    have hcut : (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) :=
      (Nat.cast_le.mpr (show p ≤ ⌊(N : ℝ) ^ (0.95 : ℝ)⌋₊ by omega)).trans
        (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _))
    have hpless : p < N := by exact_mod_cast hcut.trans_lt hpN
    have hp0 := hprime.pos
    have hback : N - (N - p) = p := by omega
    refine ⟨N - p, Finset.mem_filter.mpr ⟨?_, ?_⟩, hback⟩
    · apply (mem_caiSequence118 N (N - p)).mpr
      refine ⟨by omega, by omega, ?_, ?_⟩
      · simpa only [hback] using hprime
      · simpa only [hback] using hcut
    · exact (Nat.modEq_iff_dvd' hpless.le).mp hmod
/-- Page 601 display 4.2 with prime count mass as required by Theorem 6.
The actual sequence remainders have an unconditional Bombieri Vinogradov bound. -/
theorem cai_remainder_level118 (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 4 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
          log ((N : ℝ) ^ (0.95 : ℝ)) ^ B⌋₊).filter (fun d => N.Coprime d),
        |(((caiSequence118 N).filter (fun n => d ∣ n)).card : ℝ) -
          ((caiSequence118 N).card : ℝ) * caiDensity118 d|) ≤
        K * (N : ℝ) ^ (0.95 : ℝ) / log ((N : ℝ) ^ (0.95 : ℝ)) ^ A := by
  classical
  obtain ⟨B, hB, K, hK⟩ := LeanLab.PNTPort.BVMax.bvPiPi A hA
  refine ⟨B, hB, max K 0 + 1, by positivity, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx : 2 ≤ (N : ℝ) ^ (0.95 : ℝ) := by
    calc
      2 = (4 : ℝ) ^ (1 / 2 : ℝ) := by rw [← sqrt_eq_rpow]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := rpow_le_rpow (by norm_num)
        (by exact_mod_cast hN) (by norm_num)
      _ ≤ (N : ℝ) ^ (0.95 : ℝ) := rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  let a : ℕ → ℕ := fun d => if N.Coprime d then N else 1
  have ha (d : ℕ) : (a d).Coprime d := by
    dsimp [a]
    split_ifs with h
    · exact h
    · exact Nat.coprime_one_left _
  have hh := hK ((N : ℝ) ^ (0.95 : ℝ)) hx a ha
    (fun _ => (N : ℝ) ^ (0.95 : ℝ)) (fun _ => ⟨by positivity, le_rfl⟩)
  have hsub :
      (∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
          log ((N : ℝ) ^ (0.95 : ℝ)) ^ B⌋₊).filter (fun d => N.Coprime d),
        |(((caiSequence118 N).filter (fun n => d ∣ n)).card : ℝ) -
          ((caiSequence118 N).card : ℝ) * caiDensity118 d|) ≤
      ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
          log ((N : ℝ) ^ (0.95 : ℝ)) ^ B⌋₊,
        |LeanLab.PNTPort.BVMax.piAP ((N : ℝ) ^ (0.95 : ℝ)) d (a d) -
          LeanLab.PNTPort.BVMax.piAP ((N : ℝ) ^ (0.95 : ℝ)) 1 1 / d.totient| := by
    calc
      _ = ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
          log ((N : ℝ) ^ (0.95 : ℝ)) ^ B⌋₊).filter (fun d => N.Coprime d),
          |LeanLab.PNTPort.BVMax.piAP ((N : ℝ) ^ (0.95 : ℝ)) d (a d) -
            LeanLab.PNTPort.BVMax.piAP ((N : ℝ) ^ (0.95 : ℝ)) 1 1 / d.totient| := by
        apply Finset.sum_congr rfl
        intro d hd
        have hc := (Finset.mem_filter.mp hd).2
        rw [card_caiSequence118_dvd N d hN2, card_caiSequence118 N hN2,
          apCount118_eq_piAP, apCount118_eq_piAP]
        have hmass : LeanLab.PNTPort.BVMax.piAP ((N : ℝ) ^ (0.95 : ℝ)) 1 0 =
            LeanLab.PNTPort.BVMax.piAP ((N : ℝ) ^ (0.95 : ℝ)) 1 1 := by
          simp [LeanLab.PNTPort.BVMax.piAP, LeanLab.PNTPort.BVMax.piN]
        rw [hmass]
        simp only [a, ite_eq_left hc]
        congr 1
        change _ - _ * (1 / (d.totient : ℝ)) = _ - _ / (d.totient : ℝ)
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  have hLpos : 0 < log ((N : ℝ) ^ (0.95 : ℝ)) := log_pos (by linarith [hx])
  refine (hsub.trans hh).trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_right (by linarith [le_max_left K 0])
  positivity

/-- LEAF. Page 597 definition of C and page 604 final comparison.
The main scale is strictly positive once N is at least two. -/
theorem leaf118_scale_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2 := by
  have hC : 0 < C N := by
    unfold C
    exact mul_pos LeanLab.ChenExplicit.twinC_pos
      (lt_of_lt_of_le zero_lt_one (LeanLab.ChenExplicit.one_le_oddFactor N))
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  exact div_pos (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _))
    (sq_pos_of_pos (Real.log_pos hNr))

/-- Page 601 display 4.4 and BJS Theorem 6. A positive epsilon fits inside the strict reserve. -/
theorem sieve_epsilon_margin118 (loss : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 100000 ∧
      12.9897 + ε * loss <
        8 / (0.95 : ℝ) ^ 2 * (log (5.5 * 0.95 - 1) +
          ∫ s in (2 : ℝ)..(5.5 * 0.95 - 2),
            log (s - 1) / s * log ((5.5 * 0.95 - 1) / (s + 1))) := by
  let ε := min (1 / 100000 : ℝ) (0.000025 / (|loss| + 1))
  have hden : 0 < |loss| + 1 := by positivity
  have he : 0 < ε := lt_min (by norm_num) (div_pos (by norm_num) hden)
  have hel : ε ≤ 0.000025 / (|loss| + 1) := min_le_right _ _
  have hbound : ε * (|loss| + 1) ≤ 0.000025 := (le_div_iff₀ hden).mp hel
  have hl : loss ≤ |loss| + 1 := by linarith [le_abs_self loss]
  have hm : ε * loss ≤ 0.000025 := (mul_le_mul_of_nonneg_left hl he.le).trans hbound
  refine ⟨ε, he, min_le_left _ _, ?_⟩
  have h := eq44_margin118
  dsimp at h
  linarith

/-- Pages 599 and 601. Integration by parts converts the lower sieve nested integral to display 4.4. -/
theorem nested_integral44_118 :
    (∫ t in (3 : ℝ)..4.225, (1 / t) *
      ∫ u in (2 : ℝ)..(t - 1), log (u - 1) / u) =
    ∫ u in (2 : ℝ)..3.225, log (u - 1) / u * log (4.225 / (u + 1)) := by
  let v : ℝ → ℝ := fun u => log (u - 1) / u
  let G : ℝ → ℝ := fun t => ∫ u in (2 : ℝ)..(t - 1), v u
  have hv (u : ℝ) (hu : 1 < u) : ContinuousAt v u := by
    exact (((continuousAt_id.sub continuousAt_const).log (by dsimp; linarith)).div
      continuousAt_id (by dsimp; linarith))
  have hvi (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
      IntervalIntegrable v MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    apply (hv x ?_).continuousWithinAt
    rw [Set.mem_uIcc] at hx
    rcases hx with hx | hx <;> linarith [hx.1]
  have hmeas : Measurable v := by dsimp [v]; fun_prop
  have hG (t : ℝ) (ht : 2 < t) : HasDerivAt G (v (t - 1)) t := by
    have hh := (integral_hasDerivAt_right (hvi 2 (t - 1) (by norm_num) (by linarith))
      hmeas.aestronglyMeasurable.stronglyMeasurableAtFilter
      (hv (t - 1) (by linarith))).comp t ((hasDerivAt_id t).sub_const 1)
    convert! hh using 1 <;> simp only [mul_one]
  have hu' : IntervalIntegrable (fun t => v (t - 1)) MeasureTheory.volume (3 : ℝ) 4.225 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    intro t ht
    exact (ContinuousAt.comp (f := fun x : ℝ => x - 1) (x := t)
      (hv (t - 1) (by linarith [ht.1]))
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have hv' : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume (3 : ℝ) 4.225 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact continuousOn_id.inv₀ (by intro t ht; dsimp; linarith [ht.1])
  have hip := integral_mul_deriv_eq_deriv_mul
    (u := G) (v := log) (u' := fun t => v (t - 1)) (v' := fun t => t⁻¹)
    (fun t ht => hG t (by rw [Set.uIcc_of_le (by norm_num)] at ht; linarith [ht.1]))
    (fun t ht => hasDerivAt_log (by rw [Set.uIcc_of_le (by norm_num)] at ht; linarith [ht.1]))
    hu' hv'
  have hG3 : G 3 = 0 := by norm_num [G]
  have hG4 : G 4.225 = ∫ u in (2 : ℝ)..3.225, v u := by norm_num [G]
  have hcv : (∫ t in (3 : ℝ)..4.225, v (t - 1) * log t) =
      ∫ u in (2 : ℝ)..3.225, v u * log (u + 1) := by
    have hh := integral_comp_sub_right (fun u => v u * log (u + 1)) 1 (a := 3) (b := 4.225)
    simpa only [sub_add_cancel, show (3 : ℝ) - 1 = 2 by norm_num,
      show (4.225 : ℝ) - 1 = 3.225 by norm_num] using hh
  rw [hG3, hG4, hcv, zero_mul, sub_zero] at hip
  have hlog (u : ℝ) (hu : u ∈ uIcc (2 : ℝ) 3.225) :
      log (4.225 / (u + 1)) = log 4.225 - log (u + 1) := by
    rw [Set.uIcc_of_le (by norm_num)] at hu
    exact log_div (by norm_num) (by linarith [hu.1])
  calc
    _ = ∫ t in (3 : ℝ)..4.225, G t * t⁻¹ := by
      apply integral_congr; intro t _; dsimp [G, v]; ring
    _ = (∫ u in (2 : ℝ)..3.225, v u) * log 4.225 -
        ∫ u in (2 : ℝ)..3.225, v u * log (u + 1) := hip
    _ = ∫ u in (2 : ℝ)..3.225, v u * log 4.225 - v u * log (u + 1) := by
      rw [integral_sub, integral_mul_const]
      · exact (hvi 2 3.225 (by norm_num) (by norm_num)).mul_const _
      · apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
        intro u hu
        exact ((hv u (by linarith [hu.1])).mul
          ((continuousAt_id.add continuousAt_const).log (by dsimp; linarith [hu.1]))).continuousWithinAt
    _ = _ := by
      apply integral_congr
      intro u hu
      dsimp only
      rw [hlog u hu]
      dsimp [v]
      ring
/-- Pages 599 and 601 display 4.4. The lower sieve coefficient has the paper's normalization.
CONDITIONAL ON the linear sieve function system. -/
theorem lower_sieve_coefficient118 (F f : ℝ → ℝ)
    (h : LeanLab.ChenExplicit.IsLinearSieveFns F f) :
    22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) * f 5.225 =
      8 / (0.95 : ℝ) ^ 2 * (log (5.5 * 0.95 - 1) +
        ∫ s in (2 : ℝ)..(5.5 * 0.95 - 2),
          log (s - 1) / s * log ((5.5 * 0.95 - 1) / (s + 1))) := by
  have hf : f (5.225 : ℝ) = 2 * exp eulerMascheroniConstant / 5.225 *
      (log 4.225 + ∫ t in (3 : ℝ)..4.225, (1 / t) *
        ∫ u in (2 : ℝ)..(t - 1), log (u - 1) / u) := by
    convert (linear_sieve_formulas118 F f h).2.2.2 (5.225 : ℝ) (by norm_num) using 1 <;> norm_num
  rw [hf, nested_integral44_118, exp_neg]
  norm_num only [show (5.5 : ℝ) * 0.95 - 1 = 4.225 by norm_num,
    show (5.5 : ℝ) * 0.95 - 2 = 3.225 by norm_num]
  field_simp
  <;> ring

/-- Page 601 display 4.4 and BJS Theorem 6 Table 1. The explicit lower sieve retains a strict margin.
CONDITIONAL ON the linear sieve function system. -/
theorem explicit_lower_epsilon118 (F f : ℝ → ℝ)
    (h : LeanLab.ChenExplicit.IsLinearSieveFns F f) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 100000 ∧
      12.9897 < 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
        (f 5.225 - ε * 107 * exp 2 * LeanLab.ChenExplicit.hSieve 5.225) := by
  obtain ⟨ε, he, hemax, hmargin⟩ := sieve_epsilon_margin118
    (22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
      (107 * exp 2 * LeanLab.ChenExplicit.hSieve 5.225))
  rw [← lower_sieve_coefficient118 F f h] at hmargin
  refine ⟨ε, he, hemax, ?_⟩
  have heq : 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
      (f 5.225 - ε * 107 * exp 2 * LeanLab.ChenExplicit.hSieve 5.225) =
      22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) * f 5.225 -
        ε * (22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
          (107 * exp 2 * LeanLab.ChenExplicit.hSieve 5.225)) := by ring
  rw [heq]
  linarith


/-- Page 601 display 4.4. The strict reserve absorbs an arbitrary small additive coefficient loss.
CONDITIONAL on the displayed asymptotic lower estimate for a sequence a. -/
theorem sieve_lower_of_asymptotic118 (a : ℕ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (8 / (0.95 : ℝ) ^ 2 * (log (5.5 * 0.95 - 1) +
        ∫ s in (2 : ℝ)..(5.5 * 0.95 - 2),
          log (s - 1) / s * log ((5.5 * 0.95 - 1) / (s + 1))) - δ) *
        (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) ≤ a N) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      12.9897 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) ≤ a N := by
  obtain ⟨N0, hN0⟩ := h 0.00005 (by norm_num)
  refine ⟨max N0 2, fun N he hN => ?_⟩
  have hn0 : N0 ≤ N := (le_max_left ..).trans hN
  have hn2 : 2 ≤ N := (le_max_right ..).trans hN
  have hp := (leaf118_scale_pos N hn2).le
  have hc := eq44_margin118
  dsimp at hc
  have hd : 12.9897 ≤ 8 / (0.95 : ℝ) ^ 2 * (log (5.5 * 0.95 - 1) +
      ∫ s in (2 : ℝ)..(5.5 * 0.95 - 2),
        log (s - 1) / s * log ((5.5 * 0.95 - 1) / (s + 1))) - 0.00005 := by linarith
  exact (mul_le_mul_of_nonneg_right hd hp).trans (hN0 N he hn0)

/-- Page 601 display 4.3. Mertens normalization at Cai's lower sieve cutoff.
CONDITIONAL ON the ordinary Mertens product limit. -/
theorem mertens_normalization118
    (hM : Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * log z)
      atTop (𝓝 (exp (-eulerMascheroniConstant)))) :
    Tendsto (fun N : ℕ =>
      (∏ p ∈ (range N).filter (fun p : ℕ =>
          p.Prime ∧ 2 < p ∧ (p : ℝ) < z1 N ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1))) * log (z1 N) /
          (2 * exp (-eulerMascheroniConstant) * C N)) atTop (𝓝 1) := by
  have h := LeanLab.AlmostPrimeSums.Decomp1527c.mertens_twin_of_euler_product
    (1 / 11 : ℝ) (by norm_num) (by norm_num) hM
  have he (N : ℕ) : LeanLab.ChenExplicit.U N =
      2 * exp (-eulerMascheroniConstant) * C N := by
    unfold LeanLab.ChenExplicit.U C
    ring
  convert h using 1
  simp only [he, z1]
  funext N
  congr 3

/-- Page 601 display 4.3. The Mertens normalization constant equals the sieve local product.
This is the exact constant matching used before applying the limiting product. -/
theorem mertens_constant118 (N : ℕ) (hN : N ≠ 0) (he : Even N) :
    exp (-eulerMascheroniConstant) *
      (sieveLocal118 N 2 *
        (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, sieveLocal118 N p)) =
      2 * exp (-eulerMascheroniConstant) * C N := by
  rw [sieve_constant118 N hN he]
  ring

/-- Pages 599 and 603 Lemma 4. The actual switched coefficient satisfies Wu's hypothesis. -/
theorem wu_coefficient118 (N : ℕ) :
    (fun x : ℝ => ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, (switchedMultiplicity118 N a : ℝ) ^ 2 / (a : ℝ))
      =O[atTop] (fun x : ℝ => log x ^ (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (exp 1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    apply sum_nonneg; intro a ha; positivity), Real.rpow_one,
    Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by
      exact (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx))]
  exact switchedMultiplicity118_log_bound N x hx

/-- Pages 603 to 604 display 4.12. Wu's theorem specializes to the actual switched coefficient.
CONDITIONAL ON WuMeanValue118. Constants remain dependent on N as in the cited statement. -/
theorem wu_specialization118 (hWu : WuMeanValue118) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 2 ≤ x0 ∧
        ∀ x : ℝ, x0 ≤ x → ∃ R : ℕ → ℝ,
          (∀ d ∈ Finset.Icc 1 ⌊x ^ (0.95 - 1 / 2 : ℝ) / log x ^ B⌋₊,
            0 ≤ R d ∧ ∀ l : ℕ, l < d → Nat.Coprime l d →
              ∀ h : ℝ, 0 ≤ h → h ≤ x ^ (0.95 : ℝ) →
                ∀ z : ℝ, x / 2 ≤ z → z ≤ x →
                  |∑ a ∈ (Finset.Icc 1 ⌊x ^ (2 / 3 : ℝ)⌋₊).filter (fun a => Nat.Coprime a d),
                    (switchedMultiplicity118 N a : ℝ) * shortError118 z h a d l| ≤ R d) ∧
          (∑ d ∈ Finset.Icc 1 ⌊x ^ (0.95 - 1 / 2 : ℝ) / log x ^ B⌋₊, R d) ≤
            K * x ^ (0.95 : ℝ) / log x ^ (5 : ℝ) := by
  obtain ⟨B, hB, hrest⟩ := hWu 1 (by norm_num) 5 (by norm_num)
  refine ⟨B, hB, fun N => ?_⟩
  exact hrest (fun a => (switchedMultiplicity118 N a : ℝ)) (wu_coefficient118 N)
    0.95 (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Page 603 display 4.12. A rowwise eventual bound does not give a uniform diagonal estimate.
This is a quantifier obstruction for the current WuMeanValue118 interface, not a paper counterexample. -/
theorem wu_uniformity_obstruction118 :
    ∃ E : ℕ → ℝ → ℝ,
      (∀ N : ℕ, ∀ᶠ x : ℝ in atTop, E N x = 0) ∧
      (∀ N : ℕ, E N (N : ℝ) = (N : ℝ) ^ (0.95 : ℝ)) ∧
      ¬ ∃ K x0 : ℝ, 0 < K ∧ 2 ≤ x0 ∧ ∀ N : ℕ, x0 ≤ (N : ℝ) →
        E N (N : ℝ) ≤ K * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 5 := by
  let E : ℕ → ℝ → ℝ := fun N x => if x ≤ (N : ℝ) then x ^ (0.95 : ℝ) else 0
  refine ⟨E, ?_, ?_, ?_⟩
  · intro N
    filter_upwards [eventually_gt_atTop (N : ℝ)] with x hx
    simp [E, not_le.mpr hx]
  · intro N
    simp [E]
  · rintro ⟨K, x0, hK, hx0, hbound⟩
    have hlog : Tendsto (fun N : ℕ => log (N : ℝ) ^ 5) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp
        (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N, hNx0, hNK, hN2⟩ :=
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x0)).and
        ((hlog.eventually (eventually_gt_atTop K)).and
          (eventually_ge_atTop (2 : ℕ)))).exists
    have hp : 0 < (N : ℝ) ^ (0.95 : ℝ) :=
      rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    have hl : 0 < log (N : ℝ) ^ 5 := pow_pos (log_pos (by
      exact_mod_cast (show 1 < N by omega))) _
    have hb := hbound N hNx0
    simp only [E, le_refl, ite_true] at hb
    have hc := (le_div_iff₀ hl).mp hb
    have hd : log (N : ℝ) ^ 5 ≤ K := by
      apply (mul_le_mul_iff_right₀ hp).mp
      simpa only [mul_comm] using hc
    exact (not_lt_of_ge hd) hNK

/-- LEAF. Page 601 display 4.1 with the explicit loss already proved in Sum41.
This is the weighted sieve reduction, before any analytic estimates. -/
theorem leaf118_weighted (N : ℕ) (hN : 177147 ≤ N) :
    (Ssift N 0.95 : ℝ) - (S1 N 0.95 : ℝ) / 2 - (S2 N 0.95 : ℝ) / 2 -
      (S3 N 0.95 : ℝ) - 3 * (N : ℝ) ^ (10 / 11 : ℝ) ≤ (S N 0.95 : ℝ) := by
  exact eq41_printed N 0.95 hN

/-- LEAF. Pages 601 and 604, absorption of the error in display 4.1.
The exponent 10/11 is smaller than 0.95 and C has a uniform positive lower bound. -/
theorem leaf118_loss :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      3 * (N : ℝ) ^ (10 / 11 : ℝ) ≤
        0.05 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  have hc := LeanLab.ChenExplicit.twinC_pos
  have ho : (fun n : ℕ => Real.log (n : ℝ) ^ 2) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (9 / 220 : ℝ)) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (s := 9 / 220) (by norm_num)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.rpow_two] using h
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (ho.bound (show 0 < 0.05 * LeanLab.ChenExplicit.twinC / 3 by positivity))
  refine ⟨max n0 2, fun N hN => ?_⟩
  have hn : n0 ≤ N := (le_max_left ..).trans hN
  have hN2 : 2 ≤ N := (le_max_right ..).trans hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 0 < Real.log (N : ℝ) ^ 2 := sq_pos_of_pos (Real.log_pos hNr)
  have hh := hn0 N hn
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at hh
  have hC : LeanLab.ChenExplicit.twinC ≤ C N := by
    unfold C
    exact le_mul_of_one_le_right hc.le (LeanLab.ChenExplicit.one_le_oddFactor N)
  have hpow : (N : ℝ) ^ (0.95 : ℝ) =
      (N : ℝ) ^ (10 / 11 : ℝ) * (N : ℝ) ^ (9 / 220 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  calc
    3 * (N : ℝ) ^ (10 / 11 : ℝ) * Real.log (N : ℝ) ^ 2 ≤
        3 * (N : ℝ) ^ (10 / 11 : ℝ) *
          ((0.05 * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) ^ (9 / 220 : ℝ)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 0.05 * (LeanLab.ChenExplicit.twinC * (N : ℝ) ^ (0.95 : ℝ)) := by
      rw [hpow]
      ring
    _ ≤ 0.05 * (C N * (N : ℝ) ^ (0.95 : ℝ)) := by
      gcongr

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Sieving primes for even N are odd. Cai page 600 and page 601 equation 4.3. -/
theorem cai_primes_odd306 (N p : ℕ) (he : Even N) (hp : p.Prime) (hc : p.Coprime N) :
    p.Prime ∧ 2 < p := by
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    exact (Nat.not_coprime_of_dvd_of_dvd (by norm_num) (dvd_refl 2)
      (even_iff_two_dvd.mp he)) hc
  exact ⟨hp, by have := hp.two_le; omega⟩


/-- The actual reciprocal totient density satisfies the uniform dimension condition
with one fixed initial cutoff. Cai page 601 and Theorem 6 page 4 equation 4. -/
theorem cai_dimension306 (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℝ, 3 ≤ w ∧ ∀ N : ℕ, Even N → w < z1 N →
      ∀ u : ℝ, 1 < u → u < z1 N →
        ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn
          {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N)).filter
          (fun p : ℕ => p ∉ LeanLab.ChenExplicit.primesBelowIn
            {p : ℕ | p.Prime ∧ p.Coprime N} w ∧ u ≤ (p : ℝ)),
          (1 - caiDensity118 p)⁻¹ < (1 + ε) * (log (z1 N) / log u) := by
  classical
  obtain ⟨w, hw, hd⟩ := sieve_dimension306 ε hε
  refine ⟨w, hw, fun N he hwz u hu huz => ?_⟩
  have hP : ∀ p ∈ {p : ℕ | p.Prime ∧ p.Coprime N}, p.Prime ∧ 2 < p :=
    fun p hp => cai_primes_odd306 N p he hp.1 hp.2
  have hh := hd {p : ℕ | p.Prime ∧ p.Coprime N} hP (z1 N) hwz u hu huz
  convert hh using 1
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := by
    have hpz := (Finset.mem_filter.mp hp).1
    simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hpz
    exact hpz.2.1
  have hval : caiDensity118 p = 1 / ((p : ℝ) - 1) := by
    change 1 / (p.totient : ℝ) = _
    rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one]
  rw [hval]


/-- The global construction supplies all four printed formulas without a differential hypothesis.
Cai Lemma 2 pages 598 to 599. -/
theorem linear_sieve_formulas306 : Lemma2Formulas118 sieveLower306 sieveUpper306 := by
  exact linear_sieve_formulas118 sieveUpper306 sieveLower306 sieveFns306


/-- Cai's actual product normalization is unconditional on the Mertens input.
Page 601 equation 4.3. -/
theorem cai_mertens_normalization306 :
    Tendsto (fun N : ℕ =>
      (∏ p ∈ (range N).filter (fun p : ℕ =>
          p.Prime ∧ 2 < p ∧ (p : ℝ) < z1 N ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1))) * log (z1 N) /
          (2 * exp (-eulerMascheroniConstant) * C N)) atTop (𝓝 1) := by
  exact mertens_normalization118 LeanLab.AlmostPrimeSums.Decomp1527c.mertens_euler_product


/-- The exact finite q divisor support gives the sifted count in S1.
Cai page 601 equation 4.5. No residue or endpoint is dropped. -/
theorem cai_sifted_q_card306 (N q : ℕ) :
    let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
    (((caiSequence118 N).filter (fun a => q ∣ a)).filter
      (fun a => a.Coprime PP)).card = (Asift N 0.95 q).card := by
  classical
  dsimp only
  apply Finset.card_bij (fun a _ => N - a)
  · intro a ha
    obtain ⟨haq, hcop⟩ := Finset.mem_filter.mp ha
    obtain ⟨haseq, hqa⟩ := Finset.mem_filter.mp haq
    obtain ⟨ha0, haN, hprime, hcut⟩ := (mem_caiSequence118 N a).mp haseq
    have hrough := (cai_sift_iff118 N a ha0).mp hcop
    have hback : N - (N - a) = a := by omega
    simp only [Asift, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hprime, hcut, ?_, ?_⟩
    · simpa only [hback] using hqa
    · simpa only [hback] using hrough
  · intro a ha b hb heq
    have haN := ((mem_caiSequence118 N a).mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2.1
    have hbN := ((mem_caiSequence118 N b).mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2.1
    change N - a = N - b at heq
    omega
  · intro p hp
    obtain ⟨hpN, hprime, hcut, hq, hrough⟩ :=
      (show p < N ∧ p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) ∧
        q ∣ N - p ∧ ∀ r ∈ (N - p).primeFactors, (r : ℝ) < z1 N → ¬ r.Coprime N from by
          simpa only [Asift, Finset.mem_filter, Finset.mem_range] using hp)
    have hp0 := hprime.pos
    have hback : N - (N - p) = p := by omega
    refine ⟨N - p, ?_, hback⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, hq⟩, ?_⟩
    · apply (mem_caiSequence118 N (N - p)).mpr
      refine ⟨by omega, by omega, ?_, ?_⟩
      · simpa only [hback] using hprime
      · simpa only [hback] using hcut
    · exact (cai_sift_iff118 N (N - p) (by omega)).mpr hrough


/-- Theorem 6 gives the upper bound for each actual q divisor support in S1.
Cai page 601 equation 4.5. CONDITIONAL ON leaf306_theorem6.
The mass is the exact finite q divisible cardinality and the Q times D remainder is retained. -/
theorem cai_upper_q_finite306 (ε : ℝ) (hε : 0 < ε) (hεmax : ε ≤ 1 / 100000) :
    ∃ w : ℝ, 3 ≤ w ∧ ∀ N : ℕ, Even N → w < z1 N →
      ∀ q : ℕ, ∀ D : ℝ, z1 N ≤ D →
      let A : Finset ℕ := (caiSequence118 N).filter (fun a => q ∣ a)
      let Q : Finset ℕ := LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} w
      let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
      let s : ℝ := log D / log (z1 N)
      (Asift N 0.95 q).card ≤
        (sieveUpper306 s + ε * 106 * exp 2 * LeanLab.ChenExplicit.hSieve s) * (A.card : ℝ) *
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
            {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), (1 - caiDensity118 p)) +
        (∑ d ∈ PP.divisors.filter (fun d : ℕ => (d : ℝ) < (∏ p ∈ Q, (p : ℝ)) * D),
          |(((A.filter (fun n : ℕ => d ∣ n)).card : ℝ) -
            (A.card : ℝ) * caiDensity118 d)|) := by
  classical
  obtain ⟨w, hw, hd⟩ := cai_dimension306 ε hε
  refine ⟨w, hw, fun N he hwz q D hD => ?_⟩
  have hA : 0 ∉ (caiSequence118 N).filter (fun a => q ∣ a) := by
    intro h
    exact zero_not_mem_caiSequence118 N (Finset.mem_filter.mp h).1
  have h := theorem6_cardinality306 leaf306_theorem6
    ((caiSequence118 N).filter (fun a => q ∣ a)) hA
    {p : ℕ | p.Prime ∧ p.Coprime N} (fun p hp => hp.1)
    (z1 N) (by linarith) caiDensity118 caiDensity118_multiplicative
    (fun p hp => caiDensity118_prime N p he hp.1 hp.2)
    (LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} w)
    (fun p hp => by
      simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hp
      exact hp.2) ε hε hεmax (hd N he hwz) D
  have hu := h.1 hD
  dsimp only at hu ⊢
  rw [cai_sifted_q_card306 N q] at hu
  exact hu


/-- For even N, the actual sieve product equals the product used by the proved Mertens limit.
Cai page 601 equation 4.3. -/
theorem cai_product_eq306 (N : ℕ) (he : Even N) (hN : 2 ≤ N) :
    (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), (1 - caiDensity118 p)) =
      ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < z1 N ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)) := by
  classical
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hzN : z1 N ≤ N := by
    change (N : ℝ) ^ (1 / 11 : ℝ) ≤ N
    simpa using rpow_le_rpow_of_exponent_le hNr (by norm_num : (1 / 11 : ℝ) ≤ 1)
  have hset : LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N) =
      (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < z1 N ∧ ¬ p ∣ N) := by
    ext p
    simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hpc, hp, hcop⟩
      have hpz : (p : ℝ) < z1 N := Nat.lt_ceil.mp hpc
      have hpN : p < N := by exact_mod_cast hpz.trans_le hzN
      exact ⟨hpN, hp, (cai_primes_odd306 N p he hp hcop).2, hpz,
        hp.coprime_iff_not_dvd.mp hcop⟩
    · rintro ⟨_, hp, _, hpz, hpn⟩
      exact ⟨Nat.lt_ceil.mpr hpz, hp, hp.coprime_iff_not_dvd.mpr hpn⟩
  rw [hset]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2.1
  change (1 - 1 / (p.totient : ℝ)) = _
  rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one]

/-- The normalized odd product in Cai page 601 equation 4.3. -/
noncomputable def caiProductNorm306 (N : ℕ) : ℝ :=
  (∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
    (p : ℝ) < z1 N ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) * log (z1 N) /
      (2 * exp (-eulerMascheroniConstant) * C N)


/-- The normalized product used in the lower main term tends to one.
Cai page 601 equation 4.3. -/
theorem cai_product_norm_limit306 : Tendsto caiProductNorm306 atTop (𝓝 1) :=
  cai_mertens_normalization306


/-- The actual sieve product is positive for even N.
Cai page 601 equation 4.3. -/
theorem cai_product_pos306 (N : ℕ) (he : Even N) :
    0 < ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), (1 - caiDensity118 p) := by
  classical
  apply Finset.prod_pos
  intro p hp
  simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hp
  exact sub_pos.mpr (caiDensity118_prime N p he hp.2.1 hp.2.2).2


/-- Exact normalization of the finite lower main term.
Cai page 601 equations 4.3 and 4.4. -/
theorem cai_mainTerm_identity306 (N : ℕ) (he : Even N) (hN : 2 ≤ N) (t : ℝ) :
    (22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) * t * caiProductNorm306 N) *
      (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) =
        t * ((N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N)) *
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
            {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), (1 - caiDensity118 p)) := by
  classical
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 < C N := by
    unfold C
    exact mul_pos LeanLab.ChenExplicit.twinC_pos
      (lt_of_lt_of_le zero_lt_one (LeanLab.ChenExplicit.one_le_oddFactor N))
  rw [cai_product_eq306 N he hN]
  unfold caiProductNorm306 z1
  rw [log_rpow hNp]
  field_simp [hC.ne', hLp.ne', exp_ne_zero]
  ring

/-- Coprime divisibility filters combine without loss.
Cai page 601 equation 4.6. -/
theorem cai_q_filter306 (A : Finset ℕ) (q d : ℕ) (hqd : q.Coprime d) :
    (A.filter (fun a => q ∣ a)).filter (fun a => d ∣ a) =
      A.filter (fun a => q * d ∣ a) := by
  classical
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨ha, hq⟩, hd⟩
    exact ⟨ha, hqd.mul_dvd_of_dvd_of_dvd hq hd⟩
  · rintro ⟨ha, hprod⟩
    exact ⟨⟨ha, dvd_trans (dvd_mul_right q d) hprod⟩,
      dvd_trans (dvd_mul_left d q) hprod⟩


/-- The exact q support remainder has an explicit correction to the full sequence center.
Cai page 601 equations 4.5 and 4.6. -/
theorem cai_q_remainder_identity306 (N q d : ℕ) (hqd : q.Coprime d) :
    ((((caiSequence118 N).filter (fun a => q ∣ a)).filter (fun a => d ∣ a)).card : ℝ) -
      (((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) * caiDensity118 d =
    ((((caiSequence118 N).filter (fun a => q * d ∣ a)).card : ℝ) -
      ((caiSequence118 N).card : ℝ) * caiDensity118 (q * d)) -
    ((((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) -
      ((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiDensity118 d := by
  rw [cai_q_filter306 _ q d hqd,
    caiDensity118_multiplicative.map_mul_of_coprime hqd]
  ring


/-- The recentered q support remainder has no hidden loss term.
Cai page 601 equation 4.6. -/
theorem cai_q_remainder_bound306 (N q d : ℕ) (hqd : q.Coprime d) :
    |((((caiSequence118 N).filter (fun a => q ∣ a)).filter (fun a => d ∣ a)).card : ℝ) -
      (((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) * caiDensity118 d| ≤
    |(((caiSequence118 N).filter (fun a => q * d ∣ a)).card : ℝ) -
      ((caiSequence118 N).card : ℝ) * caiDensity118 (q * d)| +
    |(((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) -
      ((caiSequence118 N).card : ℝ) * caiDensity118 q| * caiDensity118 d := by
  rw [cai_q_remainder_identity306 N q d hqd, sub_eq_add_neg]
  have hg : 0 ≤ caiDensity118 d := by
    change 0 ≤ 1 / (d.totient : ℝ)
    positivity
  simpa only [abs_neg, abs_mul, abs_of_nonneg hg] using
    abs_add_le
      ((((caiSequence118 N).filter (fun a => q * d ∣ a)).card : ℝ) -
        ((caiSequence118 N).card : ℝ) * caiDensity118 (q * d))
      (-(((((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) -
        ((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiDensity118 d))

/-- LEAF. Page 602 display 4.7, including its sufficiently large threshold.
External inputs: Iwaniec's linear sieve and the Pan and Pan Bombieri theorem,
Lemmas 1 to 3 here. The integral constant alone is already proved in Integral47. -/
theorem leaf118_sieve_one :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S1 N 0.95 : ℝ) ≤
        18.7347 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  let sieveOneCoefficient337 : ℝ :=
      8 / (0.95 : ℝ) ^ 2 * (log ((11 * 0.95 - 2) / (3.29 * 0.95 - 2)) +
        ∫ s in (2 : ℝ)..(5.5 * 0.95 - 2),
          log (s - 1) / s * log ((5.5 * 0.95 - 1) * (5.5 * 0.95 - 1 - s) / (s + 1)))
  let sieveOnePrimeSum337 := fun (N : ℕ) =>
      22 * exp (-Real.eulerMascheroniConstant) / 0.95 *
        ∑ q ∈ (Finset.range (N + 1)).filter (fun q : ℕ =>
          q.Prime ∧ z1 N ≤ (q : ℝ) ∧ (q : ℝ) < z2 N),
          sieveUpper306 (5.5 * 0.95 - 11 * log q / log N) / (q : ℝ)
  let caiRemainder337 := fun (N d : ℕ) =>
      |(((caiSequence118 N).filter (fun a => d ∣ a)).card : ℝ) -
        ((caiSequence118 N).card : ℝ) * caiDensity118 d|
  let upperLevel337 := fun (N : ℕ) (B k : ℝ) (q : ℕ) =>
      ((N : ℝ) ^ (0.95 / 2 : ℝ) / log N ^ B) / (k * q)
  let upperParam337 := fun (N : ℕ) (B k : ℝ) (q : ℕ) =>
      log (upperLevel337 N B k q) / log (z1 N)
  let upperPhi337 := fun (ε s : ℝ) =>
      sieveUpper306 s + ε * 106 * exp 2 * LeanLab.ChenExplicit.hSieve s
  let caiV337 := fun (N : ℕ) =>
      ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N),
        (1 - caiDensity118 p)
  have sieve_upper_of_limit337 : ∀ (a m : ℕ → ℝ) (c k : ℝ) (hck : c < k)
    (hm : Tendsto m atTop (𝓝 c))
    (ha : ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      a N ≤ (m N + δ) * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2)),
      ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
          a N ≤ k * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := fun a m c k hck hm ha =>
     by
      let δ := (k - c) / 3
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨N0, hN0⟩ := ha δ hδ
      have hnear : ∀ᶠ N : ℕ in atTop, m N < c + δ :=
        hm.eventually (eventually_lt_nhds (by linarith : c < c + δ))
      obtain ⟨N1, hN1⟩ := eventually_atTop.mp hnear
      refine ⟨max 2 (max N0 N1), fun N he hN => ?_⟩
      have h2 : 2 ≤ N := (le_max_left ..).trans hN
      have h0 : N0 ≤ N := (le_max_left N0 N1).trans ((le_max_right ..).trans hN)
      have h1 : N1 ≤ N := (le_max_right N0 N1).trans ((le_max_right ..).trans hN)
      apply (hN0 N he h0).trans
      apply mul_le_mul_of_nonneg_right _ (leaf118_scale_pos N h2).le
      have := hN1 N h1
      dsimp [δ] at *
      linarith
  have sieve_one_recenter_sum337 :
      ∃ K : ℝ, 0 < K ∧ ∀ (N D : ℕ) (z : ℝ) (T : Finset (ℕ × ℕ)),
          (∀ b ∈ T, b.1.Prime ∧ z ≤ (b.1 : ℝ) ∧ 0 < b.2 ∧
            (∀ p ∈ b.2.primeFactors, (p : ℝ) < z) ∧
            b.1 * b.2 ≤ D ∧ N.Coprime (b.1 * b.2)) →
          (∑ b ∈ T,
            |((((caiSequence118 N).filter (fun a => b.1 ∣ a)).filter
                (fun a => b.2 ∣ a)).card : ℝ) -
              (((caiSequence118 N).filter (fun a => b.1 ∣ a)).card : ℝ) * caiDensity118 b.2|) ≤
            (1 + K * (1 + log D)) *
              ∑ m ∈ (Finset.Icc 1 D).filter (fun m => N.Coprime m), caiRemainder337 N m :=
     by
      classical
      obtain ⟨K, hK, hden⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
      refine ⟨K, hK, fun N D z T hT => ?_⟩
      let U := (Finset.Icc 1 D).filter (fun m => N.Coprime m)
      have hqd (b : ℕ × ℕ) (hb : b ∈ T) : b.1.Coprime b.2 := by
        obtain ⟨hq, hqz, hd, hdf, _, _⟩ := hT b hb
        apply hq.coprime_iff_not_dvd.mpr
        intro hdiv
        have hh := hdf b.1 (Nat.mem_primeFactors.mpr ⟨hq, hdiv, hd.ne'⟩)
        linarith
      have hfirst : (∑ b ∈ T, caiRemainder337 N (b.1 * b.2)) ≤
          ∑ m ∈ U, caiRemainder337 N m := by
        have hh := sieve_one_remainder_sum118 T z D
          (fun b hb => by
            obtain ⟨hq, hqz, hd, hdf, hbd, _⟩ := hT b hb
            exact ⟨hq, hqz, hd, hdf, hbd⟩)
          (fun m => if N.Coprime m then caiRemainder337 N m else 0)
          (fun m _ => by
            split_ifs
            · exact abs_nonneg _
            · exact le_refl 0)
        have heq : (∑ b ∈ T, if N.Coprime (b.1 * b.2) then
            caiRemainder337 N (b.1 * b.2) else 0) =
            ∑ b ∈ T, caiRemainder337 N (b.1 * b.2) := by
          apply sum_congr rfl
          intro b hb
          rw [ite_eq_left (hT b hb).2.2.2.2.2]
        rw [heq, ← Finset.sum_filter] at hh
        exact hh
      have hsub : T ⊆ U ×ˢ Finset.Icc 1 D := by
        intro b hb
        obtain ⟨hq, _, hd, _, hbd, hc⟩ := hT b hb
        have hp : 0 < b.1 * b.2 := Nat.mul_pos hq.pos hd
        have hqle : b.1 ≤ b.1 * b.2 := Nat.le_of_dvd hp (dvd_mul_right _ _)
        have hdle : b.2 ≤ b.1 * b.2 := Nat.le_of_dvd hp (dvd_mul_left _ _)
        exact mem_product.mpr ⟨mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.pos, hqle.trans hbd⟩,
          hc.coprime_dvd_right (dvd_mul_right _ _)⟩, Finset.mem_Icc.mpr ⟨hd, hdle.trans hbd⟩⟩
      have hcorrection : (∑ b ∈ T, caiRemainder337 N b.1 * caiDensity118 b.2) ≤
          (∑ m ∈ U, caiRemainder337 N m) * (K * (1 + log D)) := by
        calc
          _ ≤ ∑ b ∈ U ×ˢ Finset.Icc 1 D, caiRemainder337 N b.1 * caiDensity118 b.2 :=
            sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => by
              dsimp [caiRemainder337, caiDensity118]; positivity)
          _ = (∑ m ∈ U, caiRemainder337 N m) * ∑ d ∈ Finset.Icc 1 D, caiDensity118 d := by
            simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left (hden D) (by
            apply Finset.sum_nonneg
            intro m _
            exact abs_nonneg _)
      calc
        _ ≤ ∑ b ∈ T, (caiRemainder337 N (b.1 * b.2) +
            caiRemainder337 N b.1 * caiDensity118 b.2) :=
          sum_le_sum (fun b hb => cai_q_remainder_bound306 N b.1 b.2 (hqd b hb))
        _ = (∑ b ∈ T, caiRemainder337 N (b.1 * b.2)) +
            ∑ b ∈ T, caiRemainder337 N b.1 * caiDensity118 b.2 := sum_add_distrib
        _ ≤ (∑ m ∈ U, caiRemainder337 N m) +
            (∑ m ∈ U, caiRemainder337 N m) * (K * (1 + log D)) :=
          add_le_add hfirst hcorrection
        _ = _ := by ring
  have sieve_one_recenter_small337 : ∀ (η : ℝ) (hη : 0 < η),
      ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
          let D : ℕ := ⌊Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
            log ((N : ℝ) ^ (0.95 : ℝ)) ^ B⌋₊
          ∀ (z : ℝ) (T : Finset (ℕ × ℕ)),
            (∀ b ∈ T, b.1.Prime ∧ z ≤ (b.1 : ℝ) ∧ 0 < b.2 ∧
              (∀ p ∈ b.2.primeFactors, (p : ℝ) < z) ∧
              b.1 * b.2 ≤ D ∧ N.Coprime (b.1 * b.2)) →
            (∑ b ∈ T,
              |((((caiSequence118 N).filter (fun a => b.1 ∣ a)).filter
                  (fun a => b.2 ∣ a)).card : ℝ) -
                (((caiSequence118 N).filter (fun a => b.1 ∣ a)).card : ℝ) * caiDensity118 b.2|) ≤
              η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := fun η hη =>
     by
      classical
      obtain ⟨Kr, hKr, hrec⟩ := sieve_one_recenter_sum337
      obtain ⟨B, hB, Kv, hKv, hbv⟩ := cai_remainder_level118 4 (by norm_num)
      let H : ℝ := (1 + 2 * Kr) * Kv / (0.95 : ℝ) ^ 4
      have hH : 0 < H := by dsimp [H]; positivity
      have hηC : 0 < η * LeanLab.ChenExplicit.twinC :=
        mul_pos hη LeanLab.ChenExplicit.twinC_pos
      have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
        tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      obtain ⟨n0, hn0⟩ := eventually_atTop.mp
        (hlog.eventually_ge_atTop (max 2 (H / (η * LeanLab.ChenExplicit.twinC))))
      refine ⟨B, hB, max 4 n0, fun N hN => ?_⟩
      dsimp only
      intro z T hT
      have hN4 : 4 ≤ N := (le_max_left ..).trans hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hL2 : 2 ≤ log (N : ℝ) :=
        (le_max_left ..).trans (hn0 N ((le_max_right ..).trans hN))
      have hLH : H / (η * LeanLab.ChenExplicit.twinC) ≤ log (N : ℝ) :=
        (le_max_right ..).trans (hn0 N ((le_max_right ..).trans hN))
      have hLp : 0 < log (N : ℝ) := by linarith
      let D : ℕ := ⌊Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
        log ((N : ℝ) ^ (0.95 : ℝ)) ^ B⌋₊
      have hDcast : (D : ℝ) ≤ N := by
        have hx1 : 1 ≤ (N : ℝ) ^ (0.95 : ℝ) :=
          one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
        have hxN : (N : ℝ) ^ (0.95 : ℝ) ≤ N := by
          simpa using rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num : (0.95 : ℝ) ≤ 1)
        have hden1 : 1 ≤ log ((N : ℝ) ^ (0.95 : ℝ)) ^ B := by
          apply one_le_rpow _ hB.le
          rw [log_rpow hNp]
          nlinarith
        exact (Nat.floor_le (by positivity)).trans
          ((div_le_self (sqrt_nonneg _) hden1).trans
            ((sqrt_le_self_iff.mpr (Or.inr hx1)).trans hxN))
      have hlogD : log (D : ℝ) ≤ log (N : ℝ) := by
        by_cases hD0 : D = 0
        · simp only [hD0, Nat.cast_zero, log_zero]
          linarith
        · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hD0) hDcast
      have hcoef : 1 + Kr * (1 + log D) ≤ (1 + 2 * Kr) * log N := by
        nlinarith [mul_nonneg hKr.le (sub_nonneg.mpr hlogD)]
      have hcoef0 : 0 ≤ 1 + Kr * (1 + log D) := by positivity
      have hsmall : H / log (N : ℝ) ≤ η * LeanLab.ChenExplicit.twinC := by
        apply (div_le_iff₀ hLp).mpr
        have hh := (div_le_iff₀ hηC).mp hLH
        linarith
      have hC : LeanLab.ChenExplicit.twinC ≤ C N := by
        unfold C
        exact le_mul_of_one_le_right LeanLab.ChenExplicit.twinC_pos.le
          (LeanLab.ChenExplicit.one_le_oddFactor N)
      have h0 := hrec N D z T hT
      have h1 : (∑ m ∈ (Finset.Icc 1 D).filter (fun m => N.Coprime m), caiRemainder337 N m) ≤
          Kv * (N : ℝ) ^ (0.95 : ℝ) / log ((N : ℝ) ^ (0.95 : ℝ)) ^ (4 : ℝ) := hbv N hN4
      apply h0.trans
      calc
        _ ≤ (1 + Kr * (1 + log D)) *
            (Kv * (N : ℝ) ^ (0.95 : ℝ) / log ((N : ℝ) ^ (0.95 : ℝ)) ^ (4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hcoef0
        _ ≤ ((1 + 2 * Kr) * log N) *
            (Kv * (N : ℝ) ^ (0.95 : ℝ) / log ((N : ℝ) ^ (0.95 : ℝ)) ^ (4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef (by rw [log_rpow hNp]; positivity)
        _ = (H / log (N : ℝ)) * ((N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
          rw [log_rpow hNp, rpow_ofNat, mul_pow]
          dsimp [H]
          field_simp
          <;> ring
        _ ≤ (η * LeanLab.ChenExplicit.twinC) *
            ((N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) :=
          mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = η * (LeanLab.ChenExplicit.twinC * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hη.le
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right hC (rpow_pos_of_pos hNp _).le
  have prime_reciprocal_block_limit337 : ∀ (a b : ℝ) (ha : 0 < a) (hab : a < b),
      Tendsto (fun N : ℕ =>
          ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime,
            (1 : ℝ) / p) atTop (𝓝 (log (b / a))) := fun a b ha hab =>
     by
      have hb : 0 < b := ha.trans hab
      have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
        tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
        (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
      have herr : Tendsto (fun N : ℕ => 4 / (a * log (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop ha hlog)
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [eventually_ge_atTop (2 : ℕ), hpow.eventually_ge_atTop 2,
        herr.eventually (gt_mem_nhds hε)] with N hN hy hsmall
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hL0 : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
      have hxy : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
        rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hab.le
      have hh := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy hxy
      have hmain : log (log ((N : ℝ) ^ b)) - log (log ((N : ℝ) ^ a)) =
          log (b / a) := by
        rw [log_rpow hN0, log_rpow hN0,
          log_mul hb.ne' hL0.ne', log_mul ha.ne' hL0.ne', log_div hb.ne' ha.ne']
        ring
      rw [hmain, log_rpow hN0] at hh
      rw [Real.dist_eq]
      exact hh.trans_lt hsmall
  have upper_q_parameter_identity337 : ∀ (N q : ℕ) (hN : 2 ≤ N) (hq : 0 < q)

    (B k : ℝ) (hk : 0 < k),
      log (((N : ℝ) ^ (0.95 / 2 : ℝ) / log N ^ B) / (k * q)) / log (z1 N) =
          5.225 - 11 * log q / log N -
            (11 * B * (log (log N) / log N) + (11 * log k) / log N) := fun N q hN hq B k hk =>
     by
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hqp : (0 : ℝ) < q := by exact_mod_cast hq
      have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
      rw [log_div (div_pos (rpow_pos_of_pos hNp _) (rpow_pos_of_pos hLp _)).ne'
        (mul_pos hk hqp).ne', log_div (rpow_pos_of_pos hNp _).ne' (rpow_pos_of_pos hLp _).ne',
        log_rpow hNp, log_rpow hLp, log_mul hk.ne' hqp.ne']
      unfold z1
      rw [log_rpow hNp]
      field_simp
      <;> ring
  have upper_q_parameter_uniform337 : ∀ (B k : ℝ) (hk : 0 < k) (η : ℝ) (hη : 0 < η),
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ q ∈ Q1 N,
          |sieveUpper306 (log (((N : ℝ) ^ (0.95 / 2 : ℝ) / log N ^ B) / (k * q)) / log (z1 N)) -
            sieveUpper306 (5.225 - 11 * log q / log N)| ≤ η := fun B k hk η hη =>
     by
      have hF : ContinuousOn sieveUpper306 (Set.Icc (1.8 : ℝ) 4.3) :=
        sieveFns306.2.1.mono (by intro s hs; change 0 < s; linarith [hs.1])
      obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hF) η hη
      have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
        tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hsmall : Tendsto (fun N : ℕ => log (log (N : ℝ)) / log N) atTop (𝓝 0) :=
        isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
      have hshift : Tendsto (fun N : ℕ =>
          11 * B * (log (log (N : ℝ)) / log N) + (11 * log k) / log N) atTop (𝓝 0) := by
        simpa using (hsmall.const_mul (11 * B)).add (tendsto_const_nhds.div_atTop hlog)
      have hrad : 0 < min δ (0.05 : ℝ) := lt_min hδ (by norm_num)
      have hnear := hshift.eventually (Metric.ball_mem_nhds (0 : ℝ) hrad)
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hnear
      obtain ⟨n0, hn0⟩ := eventually_atTop.mp hnear
      refine ⟨max 2 n0, fun N hN q hq => ?_⟩
      have hN2 : 2 ≤ N := (le_max_left ..).trans hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
      obtain ⟨_, hprime, hqlo, hqhi, _⟩ :=
        (show q < N + 1 ∧ q.Prime ∧ z1 N ≤ (q : ℝ) ∧ (q : ℝ) < z2 N ∧ q.Coprime N from by
          simpa only [Q1, mem_filter, Finset.mem_range] using hq)
      have hqp : (0 : ℝ) < q := by exact_mod_cast hprime.pos
      have hlo : (1 / 11 : ℝ) ≤ log q / log N := by
        have hh := log_le_log (rpow_pos_of_pos hNp (1 / 11 : ℝ)) hqlo
        rw [log_rpow hNp] at hh
        apply (le_div_iff₀ hLp).mpr
        linarith
      have hhi : log q / log N ≤ (1 / 3.29 : ℝ) := by
        have hh := log_lt_log hqp hqhi
        unfold z2 at hh
        rw [log_rpow hNp] at hh
        apply (div_le_iff₀ hLp).mpr
        linarith
      let t : ℝ := 5.225 - 11 * log q / log N
      let v : ℝ := 11 * B * (log (log (N : ℝ)) / log N) + (11 * log k) / log N
      have hv : |v| < min δ 0.05 := hn0 N ((le_max_right ..).trans hN)
      have ht : t ∈ Set.Icc (1.8 : ℝ) 4.3 := by
        dsimp [t]
        simp only [mul_div_assoc]
        constructor <;> linarith
      have htv : t - v ∈ Set.Icc (1.8 : ℝ) 4.3 := by
        have hvsmall : |v| < 0.05 := hv.trans_le (min_le_right ..)
        have hvbounds := abs_lt.mp hvsmall
        dsimp [t]
        simp only [mul_div_assoc]
        constructor <;> linarith
      rw [upper_q_parameter_identity337 N q hN2 hprime.pos B k hk]
      have hh := hmod (t - v) htv t ht (by
        rw [Real.dist_eq, show t - v - t = -v by ring, abs_neg]
        exact hv.trans_le (min_le_left ..))
      exact (show |sieveUpper306 (t - v) - sieveUpper306 t| < η from hh).le
  have F_small337 : ∀ (u : ℝ) (h0 : 0 < u) (h3 : u ≤ 3),
      sieveUpper306 u = 2 * exp eulerMascheroniConstant / u := fun u h0 h3 =>
      linear_sieve_formulas306.1 u h0 h3
  have F_large337 : ∀ (u : ℝ) (h3 : 3 ≤ u) (h5 : u ≤ 5),
      sieveUpper306 u = 2 * exp eulerMascheroniConstant / u *
          (1 + ∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t) := fun u h3 h5 =>
      linear_sieve_formulas306.2.1 u ⟨h3, h5⟩
  have hasDerivAt_phi_gen337 : ∀ (c u : ℝ) (h0 : 0 < u) (hc : u < c),
      HasDerivAt (fun v : ℝ => log v - log (c - v)) (1 / u + 1 / (c - u)) u := fun c u h0 hc =>
     by
      have hc0 : (c - u) ≠ 0 := by intro h; linarith
      have h1 : HasDerivAt (fun v : ℝ => c - v) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub c
      have h2 : HasDerivAt (fun v : ℝ => log (c - v)) (-(1 / (c - u))) u := by
        have hh := (hasDerivAt_log hc0).comp u h1
        simp only [Function.comp_def] at hh
        simpa [one_div] using hh
      have h3 : HasDerivAt (fun v : ℝ => log v) (1 / u) u := by
        simpa [one_div] using hasDerivAt_log h0.ne'
      have hsub := h3.sub h2
      convert hsub using 1
      ring
  have hasDerivAt_phi337 : ∀ (u : ℝ) (h0 : 0 < u) (hc : u < 5.225),
      HasDerivAt (fun v : ℝ => log v - log (5.225 - v)) (1 / u + 1 / (5.225 - u)) u := fun u h0 hc =>
      hasDerivAt_phi_gen337 5.225 u h0 hc
  have contOn_K_integrand337 :
      ContinuousOn (fun t : ℝ => log (t - 1) / t) (Set.Ioi (1 : ℝ)) :=
     by
      apply ContinuousOn.div
      · apply continuousOn_of_forall_continuousAt
        intro t ht
        simp only [Set.mem_Ioi] at ht
        exact (Real.continuousAt_log (by intro h; linarith)).comp (by fun_prop)
      · fun_prop
      · intro t ht
        simp only [Set.mem_Ioi] at ht
        intro h
        linarith
  have intervalIntegrable_K_integrand337 : ∀ (b : ℝ) (hb : 2 ≤ b),
      IntervalIntegrable (fun t : ℝ => log (t - 1) / t) MeasureTheory.volume 2 b := fun b hb =>
     by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_of_forall_continuousAt
      intro t ht
      have hmin : (2 : ℝ) ≤ min 2 b := le_min le_rfl hb
      have h2 : (2 : ℝ) ≤ t := le_trans hmin ht.1
      apply ContinuousAt.div
      · exact (Real.continuousAt_log (by intro h; linarith)).comp (by fun_prop)
      · fun_prop
      · intro h; linarith
  have hasDerivAt_K337 : ∀ (u : ℝ) (h3 : 3 ≤ u),
      HasDerivAt (fun v : ℝ => ∫ t in (2 : ℝ)..(v - 1), log (t - 1) / t)
          (log (u - 2) / (u - 1)) u := fun u h3 =>
     by
      have hu1 : (2 : ℝ) ≤ u - 1 := by linarith
      have hcont : ContinuousAt (fun t : ℝ => log (t - 1) / t) (u - 1) := by
        apply ContinuousAt.div
        · have hinner : ContinuousAt (fun t : ℝ => t - 1) (u - 1) := by fun_prop
          exact hinner.log (by show u - 1 - 1 ≠ 0; intro h; linarith)
        · fun_prop
        · intro h; linarith
      have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => log (t - 1) / t)
          (𝓝 (u - 1)) MeasureTheory.volume :=
        contOn_K_integrand337.stronglyMeasurableAtFilter isOpen_Ioi (u - 1) (by
          show (1 : ℝ) < u - 1
          linarith)
      have hd := intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_K_integrand337 (u - 1) hu1) hmeas hcont
      have hderiv := hd.comp u ((hasDerivAt_id u).sub_const 1)
      have hval : log (u - 1 - 1) / (u - 1) * 1 = log (u - 2) / (u - 1) := by
        rw [mul_one, show u - 1 - 1 = u - 2 by ring]
      rw [hval] at hderiv
      simpa only [Function.comp_def, id_eq] using hderiv
  have integral_phi_deriv337 : ∀ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 5.225),
      ∫ u in a..b, (1 / u + 1 / (5.225 - u)) =
          (log b - log (5.225 - b)) - (log a - log (5.225 - a)) := fun a b ha hab hb =>
     by
      have hcont : ContinuousOn (fun v : ℝ => log v - log (5.225 - v)) (Set.Icc a b) := by
        apply ContinuousOn.sub
        · apply continuousOn_of_forall_continuousAt
          intro u hu
          exact Real.continuousAt_log (by linarith [hu.1])
        · apply continuousOn_of_forall_continuousAt
          intro u hu
          exact (Real.continuousAt_log (by intro h; linarith [hu.2, hb])).comp (by fun_prop)
      have hderiv : ∀ u ∈ Set.Ioo a b,
          HasDerivAt (fun v : ℝ => log v - log (5.225 - v)) (1 / u + 1 / (5.225 - u)) u := by
        intro u hu
        exact hasDerivAt_phi337 u (lt_trans ha hu.1) (lt_trans hu.2 hb)
      have hint : IntervalIntegrable (fun u : ℝ => 1 / u + 1 / (5.225 - u)) MeasureTheory.volume a b := by
        apply ContinuousOn.intervalIntegrable
        apply continuousOn_of_forall_continuousAt
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le ha (le_trans (le_min le_rfl hab) hu.1)
        have huc : u < 5.225 := lt_of_le_of_lt (by simpa [max_eq_right hab] using hu.2) hb
        apply ContinuousAt.add
        · exact continuousAt_const.div continuousAt_id hu0.ne'
        · exact continuousAt_const.div (by fun_prop) (by intro h; linarith)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
  have integral_one_div_mul_sub337 : ∀ (c a b : ℝ) (hc : 0 < c)

    (ha : 0 < a) (hab : a ≤ b) (hb : b < c),
      ∫ u in a..b, 1 / (u * (c - u)) =
          (1 / c) * (log b - log (c - b) - (log a - log (c - a))) := fun c a b hc ha hab hb =>
     by
      have hcont : ContinuousOn (fun v : ℝ => (1 / c) * (log v - log (c - v))) (Set.Icc a b) := by
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.sub
        · apply continuousOn_of_forall_continuousAt
          intro u hu
          exact Real.continuousAt_log (by linarith [hu.1])
        · apply continuousOn_of_forall_continuousAt
          intro u hu
          exact (Real.continuousAt_log (by intro h; linarith [hu.2, hb])).comp (by fun_prop)
      have hderiv : ∀ u ∈ Set.Ioo a b,
          HasDerivAt (fun v : ℝ => (1 / c) * (log v - log (c - v))) (1 / (u * (c - u))) u := by
        intro u hu
        have hu0 : 0 < u := lt_trans ha hu.1
        have huc : u < c := lt_trans hu.2 hb
        have h := (hasDerivAt_phi_gen337 c u hu0 huc).const_mul (1 / c)
        convert h using 1
        field_simp
        ring
      have hint : IntervalIntegrable (fun u : ℝ => 1 / (u * (c - u))) MeasureTheory.volume a b := by
        apply ContinuousOn.intervalIntegrable
        apply continuousOn_of_forall_continuousAt
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le ha (le_trans (le_min le_rfl hab) hu.1)
        have huc : u < c := lt_of_le_of_lt (by simpa [max_eq_right hab] using hu.2) hb
        apply ContinuousAt.div continuousAt_const
        · fun_prop
        · intro h
          rcases mul_eq_zero.mp h with h' | h'
          · linarith
          · linarith
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
      rw [this]
      ring
  have integrable_F_div337 : ∀ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 5.225),
      IntervalIntegrable (fun u : ℝ => sieveUpper306 u / (5.225 - u)) MeasureTheory.volume a b := fun a b ha hab hb =>
     by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_of_forall_continuousAt
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le ha (le_trans (le_min le_rfl hab) hu.1)
      have huc : u < 5.225 := lt_of_le_of_lt (by simpa [max_eq_right hab] using hu.2) hb
      exact (sieveFns306.2.1).continuousAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu0)) |>.div
        (by fun_prop) (by intro h; linarith)
  have integrable_one_div_add337 : ∀ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 5.225),
      IntervalIntegrable (fun u : ℝ => 1 / u + 1 / (5.225 - u)) MeasureTheory.volume a b := fun a b ha hab hb =>
     by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_of_forall_continuousAt
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le ha (le_trans (le_min le_rfl hab) hu.1)
      have huc : u < 5.225 := lt_of_le_of_lt (by simpa [max_eq_right hab] using hu.2) hb
      exact (continuousAt_const.div continuousAt_id hu0.ne').add
        (continuousAt_const.div (by fun_prop) (by intro h; linarith))
  have integrable_K_mul337 :
      IntervalIntegrable (fun u : ℝ => (∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t) *
          (1 / u + 1 / (5.225 - u))) MeasureTheory.volume 3 4.225 :=
     by
      have h3hi : (3 : ℝ) ≤ 4.225 := by norm_num
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul
      · apply continuousOn_of_forall_continuousAt
        intro u hu
        obtain ⟨h1, -⟩ := hu
        have hu3 : (3 : ℝ) ≤ u := le_trans (le_min le_rfl h3hi) h1
        exact (hasDerivAt_K337 u hu3).continuousAt
      · apply continuousOn_of_forall_continuousAt
        intro u hu
        obtain ⟨h1, h2⟩ := hu
        have hu3 : (3 : ℝ) ≤ u := le_trans (le_min le_rfl h3hi) h1
        have hu4 : u ≤ 4.225 := le_trans h2 (le_of_eq (max_eq_right h3hi))
        exact (continuousAt_const.div continuousAt_id (by show u ≠ 0; linarith)).add
          (continuousAt_const.div (by fun_prop) (by show 5.225 - u ≠ 0; intro h; linarith))
  have integral_F_split337 :
      ∫ u in (5.225 - 11 * (1 / 3.29))..(4.225), sieveUpper306 u / (5.225 - u) =
          (2 * exp eulerMascheroniConstant / 5.225) *
            (((log 4.225 - log (5.225 - 4.225)) -
              (log (5.225 - 11 * (1 / 3.29)) -
                log (5.225 - (5.225 - 11 * (1 / 3.29))))) +
            ∫ u in (3 : ℝ)..(4.225), (∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t) *
              (1 / u + 1 / (5.225 - u))) :=
     by
      have hlo0 : (0 : ℝ) < 5.225 - 11 * (1 / 3.29) := by norm_num
      have hlo3 : 5.225 - 11 * (1 / 3.29) ≤ (3 : ℝ) := by
        have h : (5.225 : ℝ) - 11 * (1 / 3.29) = 24761 / 13160 := by norm_num
        rw [h]; norm_num
      have h3hi : (3 : ℝ) ≤ 4.225 := by norm_num
      have hhi5 : (4.225 : ℝ) < 5.225 := by norm_num
      have hlow : ∀ u ∈ Set.uIcc (5.225 - 11 * (1 / 3.29)) (3 : ℝ),
          sieveUpper306 u / (5.225 - u) =
            (2 * exp eulerMascheroniConstant / 5.225) * (1 / u + 1 / (5.225 - u)) := by
        intro u hu
        obtain ⟨h1, h2⟩ := hu
        have hu0 : 0 < u := lt_of_lt_of_le hlo0 (le_trans (le_min le_rfl hlo3) h1)
        have hu3 : u ≤ 3 := le_trans h2 (le_of_eq (max_eq_right hlo3))
        have hne : (5.225 - u) ≠ 0 := by intro h; linarith
        rw [F_small337 u hu0 hu3]
        field_simp
        ring
      have hhigh : ∀ u ∈ Set.uIcc (3 : ℝ) (4.225),
          sieveUpper306 u / (5.225 - u) =
            (2 * exp eulerMascheroniConstant / 5.225) *
              ((1 + ∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t) * (1 / u + 1 / (5.225 - u))) := by
        intro u hu
        obtain ⟨h1, h2⟩ := hu
        have hu3 : 3 ≤ u := le_trans (le_min le_rfl h3hi) h1
        have hu5 : u ≤ 5 := le_trans (le_trans h2 (le_of_eq (max_eq_right h3hi))) (by norm_num)
        have hne : (5.225 - u) ≠ 0 := by intro h; linarith
        have hu0 : (0 : ℝ) < u := lt_of_lt_of_le (by norm_num) hu3
        rw [F_large337 u hu3 hu5]
        field_simp
        ring
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (integrable_F_div337 (5.225 - 11 * (1 / 3.29)) 3 hlo0 hlo3 (by norm_num))
        (integrable_F_div337 3 4.225 (by norm_num) h3hi hhi5)
      rw [← hsplit, intervalIntegral.integral_congr hlow, intervalIntegral.integral_congr hhigh]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hKr : (fun u : ℝ => (1 + ∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t) *
            (1 / u + 1 / (5.225 - u)))
          = fun u : ℝ => (1 / u + 1 / (5.225 - u)) +
            (∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t) * (1 / u + 1 / (5.225 - u)) := by
        funext u; ring
      rw [hKr, intervalIntegral.integral_add
        (integrable_one_div_add337 3 4.225 (by norm_num) h3hi hhi5) integrable_K_mul337]
      have hAdj := intervalIntegral.integral_add_adjacent_intervals
        (integrable_one_div_add337 (5.225 - 11 * (1 / 3.29)) 3 hlo0 hlo3 (by norm_num))
        (integrable_one_div_add337 3 4.225 (by norm_num) h3hi hhi5)
      have hPhi := integral_phi_deriv337 (5.225 - 11 * (1 / 3.29)) 4.225 hlo0 (by linarith) hhi5
      rw [← mul_add, ← add_assoc, hAdj, hPhi]
  have integral_K_by_parts337 :
      ∫ u in (3 : ℝ)..(4.225), (∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t) *
            (1 / u + 1 / (5.225 - u)) =
          (∫ t in (2 : ℝ)..(4.225 - 1), log (t - 1) / t) *
              (log 4.225 - log (5.225 - 4.225)) -
            ∫ u in (3 : ℝ)..(4.225), (log (u - 2) / (u - 1)) * (log u - log (5.225 - u)) :=
     by
      have h3hi : (3 : ℝ) ≤ 4.225 := by norm_num
      have hcont_K : ContinuousOn (fun u : ℝ => ∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t)
          (Set.uIcc (3 : ℝ) 4.225) := by
        apply continuousOn_of_forall_continuousAt
        intro u hu
        obtain ⟨h1, -⟩ := hu
        have hu3 : (3 : ℝ) ≤ u := le_trans (le_min le_rfl h3hi) h1
        exact (hasDerivAt_K337 u hu3).continuousAt
      have hcont_phi : ContinuousOn (fun u : ℝ => log u - log (5.225 - u))
          (Set.uIcc (3 : ℝ) 4.225) := by
        apply ContinuousOn.sub
        · apply continuousOn_of_forall_continuousAt
          intro u hu
          obtain ⟨h1, -⟩ := hu
          have hu3 : (3 : ℝ) ≤ u := le_trans (le_min le_rfl h3hi) h1
          exact Real.continuousAt_log (by linarith)
        · apply continuousOn_of_forall_continuousAt
          intro u hu
          obtain ⟨-, h2⟩ := hu
          have hu4 : u ≤ 4.225 := le_trans h2 (le_of_eq (max_eq_right h3hi))
          have hinner : ContinuousAt (fun v : ℝ => 5.225 - v) u := by fun_prop
          exact hinner.log (by show 5.225 - u ≠ 0; intro h; linarith)
      have hderiv_K : ∀ u ∈ Set.Ioo (min (3 : ℝ) 4.225) (max (3 : ℝ) 4.225),
          HasDerivAt (fun u : ℝ => ∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t)
            (log (u - 2) / (u - 1)) u := by
        intro u hu
        rw [min_eq_left h3hi, max_eq_right h3hi] at hu
        exact hasDerivAt_K337 u (le_of_lt hu.1)
      have hderiv_phi : ∀ u ∈ Set.Ioo (min (3 : ℝ) 4.225) (max (3 : ℝ) 4.225),
          HasDerivAt (fun u : ℝ => log u - log (5.225 - u)) (1 / u + 1 / (5.225 - u)) u := by
        intro u hu
        rw [min_eq_left h3hi, max_eq_right h3hi] at hu
        exact hasDerivAt_phi337 u (by linarith [hu.1]) (by linarith [hu.2])
      have hint_K' : IntervalIntegrable (fun u : ℝ => log (u - 2) / (u - 1)) MeasureTheory.volume 3 4.225 := by
        apply ContinuousOn.intervalIntegrable
        apply continuousOn_of_forall_continuousAt
        intro u hu
        obtain ⟨h1, -⟩ := hu
        have hu3 : (3 : ℝ) ≤ u := le_trans (le_min le_rfl h3hi) h1
        apply ContinuousAt.div
        · have hinner : ContinuousAt (fun v : ℝ => v - 2) u := by fun_prop
          exact hinner.log (by show u - 2 ≠ 0; intro h; linarith)
        · fun_prop
        · intro h; linarith
      have hmain := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hcont_K hcont_phi hderiv_K hderiv_phi hint_K'
        (integrable_one_div_add337 3 4.225 (by norm_num) h3hi (by norm_num))
      rw [hmain]
      have hK3 : (∫ t in (2 : ℝ)..(3 - 1), log (t - 1) / t) = 0 := by
        norm_num
      rw [hK3, zero_mul, sub_zero]
  have integral_Kprime_phi337 :
      ∫ u in (3 : ℝ)..(4.225), (log (u - 2) / (u - 1)) * (log u - log (5.225 - u)) =
          ∫ t in (2 : ℝ)..(4.225 - 1),
            log (t - 1) / t * (log (t + 1) - log (5.225 - (t + 1))) :=
     by
      have h := intervalIntegral.integral_comp_add_right (a := (2 : ℝ)) (b := 4.225 - 1)
        (f := fun u : ℝ => log (u - 2) / (u - 1) * (log u - log (5.225 - u))) 1
      have h2 : (∫ x in (2 : ℝ)..(4.225 - 1),
          log (x + 1 - 2) / (x + 1 - 1) * (log (x + 1) - log (5.225 - (x + 1)))) =
          ∫ x in (3 : ℝ)..(4.225), log (x - 2) / (x - 1) * (log x - log (5.225 - x)) := by
        rw [h]; norm_num
      rw [← h2]
      apply intervalIntegral.integral_congr
      intro t ht
      simp only
      rw [show t + 1 - 2 = t - 1 by ring, show t + 1 - 1 = t by ring]
  have integral_paper_split337 :
      ∫ s in (2 : ℝ)..(4.225 - 1), log (s - 1) / s * log (4.225 * (4.225 - s) / (s + 1)) =
          (∫ t in (2 : ℝ)..(4.225 - 1), log (t - 1) / t) * log 4.225 -
            ∫ t in (2 : ℝ)..(4.225 - 1), log (t - 1) / t * (log (t + 1) - log (4.225 - t)) :=
     by
      have hb : (2 : ℝ) ≤ 4.225 - 1 := by norm_num
      have hpt : ∀ s ∈ Set.uIcc (2 : ℝ) (4.225 - 1),
          log (4.225 * (4.225 - s) / (s + 1)) = log 4.225 + (log (4.225 - s) - log (s + 1)) := by
        intro s hs
        obtain ⟨h1, h2⟩ := hs
        have h1' : (2 : ℝ) ≤ s := le_trans (le_min le_rfl hb) h1
        have h2' : s ≤ 4.225 - 1 := le_trans h2 (le_of_eq (max_eq_right hb))
        have hs1 : (0 : ℝ) < s + 1 := by linarith
        have hs2 : (0 : ℝ) < 4.225 - s := by linarith
        rw [log_div (by positivity) hs1.ne', log_mul (by norm_num) hs2.ne']
        ring
      have hInt1 : IntervalIntegrable (fun t : ℝ => log (t - 1) / t) MeasureTheory.volume 2 (4.225 - 1) :=
        intervalIntegrable_K_integrand337 (4.225 - 1) hb
      have hcont : ContinuousOn (fun s : ℝ => log (s - 1) / s) (Set.uIcc (2 : ℝ) (4.225 - 1)) := by
        apply continuousOn_of_forall_continuousAt
        intro s hs
        obtain ⟨h1, h2⟩ := hs
        have h1' : (2 : ℝ) ≤ s := le_trans (le_min le_rfl hb) h1
        apply ContinuousAt.div
        · have hi : ContinuousAt (fun v : ℝ => v - 1) s := by fun_prop
          exact hi.log (by show s - 1 ≠ 0; intro h; linarith)
        · fun_prop
        · intro h; linarith
      have hInt2 : IntervalIntegrable (fun s : ℝ => log (s - 1) / s *
          (log (4.225 - s) - log (s + 1))) MeasureTheory.volume 2 (4.225 - 1) := by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.mul hcont
        apply ContinuousOn.sub
        · apply continuousOn_of_forall_continuousAt
          intro s hs
          obtain ⟨h1, h2⟩ := hs
          have h2' : s ≤ 4.225 - 1 := le_trans h2 (le_of_eq (max_eq_right hb))
          have hi : ContinuousAt (fun v : ℝ => 4.225 - v) s := by fun_prop
          exact hi.log (by show 4.225 - s ≠ 0; intro h; linarith)
        · apply continuousOn_of_forall_continuousAt
          intro s hs
          obtain ⟨h1, h2⟩ := hs
          have h1' : (2 : ℝ) ≤ s := le_trans (le_min le_rfl hb) h1
          have hi : ContinuousAt (fun v : ℝ => v + 1) s := by fun_prop
          exact hi.log (by show s + 1 ≠ 0; intro h; linarith)
      have hpt' : ∀ s ∈ Set.uIcc (2 : ℝ) (4.225 - 1),
          log (s - 1) / s * log (4.225 * (4.225 - s) / (s + 1)) =
            log (s - 1) / s * (log 4.225 + (log (4.225 - s) - log (s + 1))) := by
        intro s hs; rw [hpt s hs]
      rw [intervalIntegral.integral_congr hpt']
      have hpt2 : ∀ s ∈ Set.uIcc (2 : ℝ) (4.225 - 1),
          log (s - 1) / s * (log 4.225 + (log (4.225 - s) - log (s + 1))) =
            log (s - 1) / s * log 4.225 +
              log (s - 1) / s * (log (4.225 - s) - log (s + 1)) := by
        intro s hs; ring
      rw [intervalIntegral.integral_congr hpt2,
        intervalIntegral.integral_add ((hInt1.mul_const (log 4.225)) ) hInt2,
        intervalIntegral.integral_mul_const]
      have hpt3 : ∀ s ∈ Set.uIcc (2 : ℝ) (4.225 - 1),
          log (s - 1) / s * (log (4.225 - s) - log (s + 1)) =
            -(log (s - 1) / s * (log (s + 1) - log (4.225 - s))) := by
        intro s hs; ring
      rw [intervalIntegral.integral_congr hpt3, intervalIntegral.integral_neg]
      ring
  have coeff_eq_integral337 :
      sieveOneCoefficient337 =
          (22 * exp (-eulerMascheroniConstant) / 0.95) *
            ∫ u in (5.225 - 11 * (1 / 3.29))..(4.225), sieveUpper306 u / (5.225 - u) :=
     by
      have hlo_ne : (5.225 : ℝ) - 11 * (1 / 3.29) ≠ 0 := by
        have h : (5.225 : ℝ) - 11 * (1 / 3.29) = 24761 / 13160 := by norm_num
        rw [h]; norm_num
      have hJ : (∫ t in (2 : ℝ)..(4.225 - 1),
            log (t - 1) / t * (log (t + 1) - log (5.225 - (t + 1)))) =
          ∫ t in (2 : ℝ)..(4.225 - 1), log (t - 1) / t * (log (t + 1) - log (4.225 - t)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        simp only
        rw [show 5.225 - (t + 1) = 4.225 - t by ring]
      have hDel : (log 4.225 - (log (5.225 - 11 * (1 / 3.29)) -
            log (5.225 - (5.225 - 11 * (1 / 3.29))))) =
          log ((11 * 0.95 - 2) / (3.29 * 0.95 - 2)) := by
        have h2 : (5.225 : ℝ) - (5.225 - 11 * (1 / 3.29)) = 11 * (1 / 3.29) := by ring
        rw [h2,
          show log 4.225 - (log (5.225 - 11 * (1 / 3.29)) - log (11 * (1 / 3.29))) =
            log 4.225 - log (5.225 - 11 * (1 / 3.29)) + log (11 * (1 / 3.29)) by ring,
          ← log_div (by norm_num : (4.225 : ℝ) ≠ 0) hlo_ne,
          ← Real.log_mul (x := 4.225 / (5.225 - 11 * (1 / 3.29))) (y := 11 * (1 / 3.29))
            (by positivity) (by positivity)]
        congr 1
        norm_num
      have hcoef : (22 * exp (-eulerMascheroniConstant) / 0.95) *
          (2 * exp eulerMascheroniConstant / 5.225) = 8 / 0.95 ^ 2 := by
        rw [exp_neg]
        field_simp
        norm_num
      have hP : (∫ s in (2 : ℝ)..(5.5 * 0.95 - 2), log (s - 1) / s *
            log ((5.5 * 0.95 - 1) * (5.5 * 0.95 - 1 - s) / (s + 1))) =
          ∫ s in (2 : ℝ)..(4.225 - 1), log (s - 1) / s * log (4.225 * (4.225 - s) / (s + 1)) := by
        have h1 : (5.5 : ℝ) * 0.95 - 2 = 4.225 - 1 := by norm_num
        have h2 : (5.5 : ℝ) * 0.95 - 1 = 4.225 := by norm_num
        rw [h1, h2]
      rw [integral_F_split337, integral_K_by_parts337, integral_Kprime_phi337, hJ,
        show (5.225 : ℝ) - 4.225 = 1 by norm_num, log_one, sub_zero,
        ← integral_paper_split337]
      unfold sieveOneCoefficient337
      rw [hP, hDel, ← mul_assoc, hcoef]
  have rpow_le_iff_log_div337 : ∀ {N p : ℕ} (hN : 1 < N) (hp : 0 < p) (c : ℝ),
      (N : ℝ) ^ c ≤ (p : ℝ) ↔ c ≤ log p / log N := fun {N p} hN hp c =>
     by
      have hNp : (0 : ℝ) < N := by
        have : (1 : ℝ) < N := by exact_mod_cast hN
        linarith
      have hpp : (0 : ℝ) < p := by exact_mod_cast hp
      have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
      rw [← Real.log_le_log_iff (rpow_pos_of_pos hNp c) hpp, Real.log_rpow hNp,
        le_div_iff₀ hL]
  have log_div_lt_iff_rpow337 : ∀ {N p : ℕ} (hN : 1 < N) (hp : 0 < p) (c : ℝ),
      log p / log N < c ↔ (p : ℝ) < (N : ℝ) ^ c := fun {N p} hN hp c =>
     by
      have hNp : (0 : ℝ) < N := by
        have : (1 : ℝ) < N := by exact_mod_cast hN
        linarith
      have hpp : (0 : ℝ) < p := by exact_mod_cast hp
      have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
      rw [← Real.log_lt_log_iff hpp (rpow_pos_of_pos hNp c), Real.log_rpow hNp,
        div_lt_iff₀ hL]
  have sum_sdiff_bound337 : ∀ (β : ℕ → ℝ) (S T : Finset ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (h1 : (S \ T).card ≤ 1) (h2 : (T \ S).card ≤ 1)
    (hS : ∀ p ∈ S, |β p| ≤ B) (hT : ∀ p ∈ T, |β p| ≤ B),
      |∑ p ∈ S, β p - ∑ p ∈ T, β p| ≤ 2 * B := fun β S T B hB0 h1 h2 hS hT =>
     by
      have hST : S \ (S ∩ T) = S \ T := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hTS : T \ (S ∩ T) = T \ S := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hSsplit : ∑ p ∈ S \ T, β p + ∑ p ∈ S ∩ T, β p = ∑ p ∈ S, β p := by
        have h := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := S) (f := β) (Finset.inter_subset_left)
        rw [hST] at h
        exact h
      have hTsplit : ∑ p ∈ T \ S, β p + ∑ p ∈ S ∩ T, β p = ∑ p ∈ T, β p := by
        have h := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := T) (f := β) (Finset.inter_subset_right)
        rw [hTS] at h
        exact h
      have key : ∀ Z : Finset ℕ, Z.card ≤ 1 → (∀ p ∈ Z, |β p| ≤ B) →
          |∑ p ∈ Z, β p| ≤ B := by
        intro Z hZ hb
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_card_nsmul Z (fun p => |β p|) B hb) ?_
        have hc : ((Z.card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hZ
        calc Z.card • B = ((Z.card : ℕ) : ℝ) * B := by rw [nsmul_eq_mul]
          _ ≤ 1 * B := by gcongr
          _ = B := one_mul B
      have hb1 : |∑ p ∈ S \ T, β p| ≤ B :=
        key _ h1 (fun p hp => hS p (Finset.mem_sdiff.mp hp).1)
      have hb2 : |∑ p ∈ T \ S, β p| ≤ B :=
        key _ h2 (fun p hp => hT p (Finset.mem_sdiff.mp hp).1)
      have hdiff : ∑ p ∈ S, β p - ∑ p ∈ T, β p =
          ∑ p ∈ S \ T, β p - ∑ p ∈ T \ S, β p := by
        rw [← hSsplit, ← hTsplit]; ring
      rw [hdiff]
      calc |∑ p ∈ S \ T, β p - ∑ p ∈ T \ S, β p|
          ≤ |∑ p ∈ S \ T, β p| + |∑ p ∈ T \ S, β p| := by
            simpa using abs_sub_le (∑ p ∈ S \ T, β p) 0 (∑ p ∈ T \ S, β p)
        _ ≤ B + B := add_le_add hb1 hb2
        _ = 2 * B := by ring
  have prime_filter_sdiff_card337 : ∀ {N : ℕ} {a b c : ℝ}

    (hNb : (N : ℝ) ^ b ≤ N),
      ((((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)).filter
            (fun p : ℕ => (N : ℝ) ^ c ≤ (p : ℝ))) \
          ((Finset.Ioc ⌊(N : ℝ) ^ c⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime)).card ≤ 1 := fun {N} {a b c} hNb =>
     by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      have key : ∀ r : ℕ, r ∈ (((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)).filter
            (fun p : ℕ => (N : ℝ) ^ c ≤ (p : ℝ))) \
          ((Finset.Ioc ⌊(N : ℝ) ^ c⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime) → (r : ℝ) = (N : ℝ) ^ c := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_sdiff.mp hr
        have hrc : (N : ℝ) ^ c ≤ (r : ℝ) := (Finset.mem_filter.mp hr1).2
        have hinner := (Finset.mem_filter.mp hr1).1
        have hprime : r.Prime := (Finset.mem_filter.mp hinner).2.1
        have hrb : (r : ℝ) < (N : ℝ) ^ b := (Finset.mem_filter.mp hinner).2.2.2
        by_cases hA : ⌊(N : ℝ) ^ c⌋₊ < r
        · exfalso
          have hB : ¬ (r ≤ ⌊(N : ℝ) ^ b⌋₊) := by
            intro hB'
            exact hr2 (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA, hB'⟩, hprime⟩)
          have h1 : ⌊(N : ℝ) ^ b⌋₊ + 1 ≤ r := by omega
          have h2 : (r : ℝ) < (⌊(N : ℝ) ^ b⌋₊ : ℝ) + 1 := by
            have := Nat.lt_floor_add_one ((N : ℝ) ^ b)
            push_cast
            linarith
          have h3 : (⌊(N : ℝ) ^ b⌋₊ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
          linarith
        · have hple : r ≤ ⌊(N : ℝ) ^ c⌋₊ := le_of_not_gt hA
          have h4 : (r : ℝ) ≤ (N : ℝ) ^ c :=
            le_trans (by exact_mod_cast hple) (Nat.floor_le (by positivity))
          linarith
      have : (p : ℝ) = (q : ℝ) := by rw [key p hp, key q hq]
      exact_mod_cast this
  have prime_filter_sdiff_card337' : ∀ {N : ℕ} {a b c : ℝ} (hac : a ≤ c) (hcb : c < b)

    (hNb : (N : ℝ) ^ b ≤ N),
      (((Finset.Ioc ⌊(N : ℝ) ^ c⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime) \
          (((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)).filter
            (fun p : ℕ => (N : ℝ) ^ c ≤ (p : ℝ)))).card ≤ 1 := fun {N} {a b c} hac hcb hNb =>
     by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      have key : ∀ r : ℕ, r ∈ ((Finset.Ioc ⌊(N : ℝ) ^ c⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime) \
          (((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)).filter
            (fun p : ℕ => (N : ℝ) ^ c ≤ (p : ℝ))) → (r : ℝ) = (N : ℝ) ^ b := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_sdiff.mp hr
        obtain ⟨hrIoc, hprime⟩ := Finset.mem_filter.mp hr1
        obtain ⟨hrc, hrb⟩ := Finset.mem_Ioc.mp hrIoc
        have hrge : (N : ℝ) ^ c ≤ (r : ℝ) := by
          have h5 : (⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1 ≤ (r : ℝ) := by
            exact_mod_cast (show ⌊(N : ℝ) ^ c⌋₊ + 1 ≤ r by omega)
          have h6 : (N : ℝ) ^ c < (⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          linarith
        have hle : (r : ℝ) ≤ (N : ℝ) ^ b := by
          have h3 : (⌊(N : ℝ) ^ b⌋₊ : ℝ) ≤ (N : ℝ) ^ b := Nat.floor_le (by positivity)
          exact le_trans (by exact_mod_cast hrb) h3
        by_contra hne
        have hrlt : (r : ℝ) < (N : ℝ) ^ b := lt_of_le_of_ne hle hne
        have hmem : r ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)).filter
            (fun p : ℕ => (N : ℝ) ^ c ≤ (p : ℝ)) := by
          have hN1 : (1 : ℝ) ≤ N := by
            have h2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hprime.two_le
            linarith [hle, hNb]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hprime,
            le_trans (rpow_le_rpow_of_exponent_le hN1 hac) hrge, hrlt⟩, hrge⟩
          have hrN : (r : ℝ) < (N : ℝ) := lt_of_lt_of_le hrlt hNb
          have : r < N := by exact_mod_cast hrN
          omega
        exact hr2 hmem
      have : (p : ℝ) = (q : ℝ) := by rw [key p hp, key q hq]
      exact_mod_cast this
  have leaf_vs_Ioc337 : ∀ (N : ℕ) (a b c : ℝ) (ha : 0 < a) (hac : a ≤ c) (hcb : c < b)

    (hb1 : b ≤ 1) (hN2 : 2 ≤ N),
      |((((Finset.range (N + 1)).filter (fun p : ℕ =>
                p.Prime ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)).filter
                (fun p : ℕ => (N : ℝ) ^ c ≤ (p : ℝ))).sum (fun p : ℕ => (1 : ℝ) / (p : ℝ)))
            - (((Finset.Ioc ⌊(N : ℝ) ^ c⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime).sum
                (fun p : ℕ => (1 : ℝ) / (p : ℝ)))| ≤
          2 * ((N : ℝ) ^ a)⁻¹ := fun N a b c ha hac hcb hb1 hN2 =>
     by
      have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
      have hNp : (0 : ℝ) < N := by linarith
      have hNb : (N : ℝ) ^ b ≤ N := by
        have h1 : (N : ℝ) ^ b ≤ (N : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hN1.le hb1
        simpa using h1
      refine sum_sdiff_bound337 (fun p : ℕ => (1 : ℝ) / (p : ℝ)) _ _ _ (by positivity)
        (prime_filter_sdiff_card337 hNb) (prime_filter_sdiff_card337' hac hcb hNb) ?_ ?_
      · intro p hp
        have hpc : (N : ℝ) ^ c ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
        have hpge : (N : ℝ) ^ a ≤ (p : ℝ) :=
          le_trans (rpow_le_rpow_of_exponent_le hN1.le hac) hpc
        have hp0 : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (rpow_pos_of_pos hNp a) hpge
        rw [abs_of_pos (by positivity)]
        simpa [one_div] using inv_anti₀ (rpow_pos_of_pos hNp a) hpge
      · intro p hp
        obtain ⟨hIoc, -⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpc, -⟩ := Finset.mem_Ioc.mp hIoc
        have h1 : (⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
          exact_mod_cast (show ⌊(N : ℝ) ^ c⌋₊ + 1 ≤ p by omega)
        have h2 : (N : ℝ) ^ c < (⌊(N : ℝ) ^ c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hpge : (N : ℝ) ^ a ≤ (p : ℝ) :=
          le_trans (rpow_le_rpow_of_exponent_le hN1.le hac) (le_of_lt (lt_of_lt_of_le h2 h1))
        have hp0 : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (rpow_pos_of_pos hNp a) hpge
        rw [abs_of_pos (by positivity)]
        simpa [one_div] using inv_anti₀ (rpow_pos_of_pos hNp a) hpge
  have leaf_partial_tendsto337 : ∀ (a b c : ℝ) (ha : 0 < a) (hac : a ≤ c) (hcb : c < b),
      Tendsto (fun N : ℕ => ((Finset.Ioc ⌊(N : ℝ) ^ c⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime).sum
            (fun p : ℕ => (1 : ℝ) / (p : ℝ))) atTop (𝓝 (log (b / c))) := fun a b c ha hac hcb =>
      prime_reciprocal_block_limit337 c b (ha.trans_le hac) hcb
  have leaf_partial_tendsto_leaf337 : ∀ (a b c : ℝ) (ha : 0 < a) (hac : a ≤ c) (hcb : c < b)

    (hb1 : b ≤ 1),
      Tendsto (fun N : ℕ =>
            let S : Finset ℕ := (((Finset.range (N + 1)).filter (fun p : ℕ =>
              p.Prime ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)).filter
              (fun p : ℕ => (N : ℝ) ^ c ≤ (p : ℝ)));
            S.sum (fun p : ℕ => (1 : ℝ) / (p : ℝ))) atTop (𝓝 (log (b / c))) := fun a b c ha hac hcb hb1 =>
     by
      have hNp : Tendsto (fun N : ℕ => ((N : ℝ) ^ a)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        have h0 : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
          (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
        exact tendsto_inv_atTop_zero.comp h0
      have hdiff : Tendsto (fun N : ℕ =>
          (let S : Finset ℕ := (((Finset.range (N + 1)).filter (fun p : ℕ =>
              p.Prime ∧ (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)).filter
              (fun p : ℕ => (N : ℝ) ^ c ≤ (p : ℝ)));
            S.sum (fun p : ℕ => (1 : ℝ) / (p : ℝ)))
          - ((Finset.Ioc ⌊(N : ℝ) ^ c⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime).sum
              (fun p : ℕ => (1 : ℝ) / (p : ℝ))) atTop (𝓝 (0 : ℝ)) := by
        have hb : Tendsto (fun N : ℕ => 2 * ((N : ℝ) ^ a)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa using hNp.const_mul (2 : ℝ)
        refine squeeze_zero_norm' (a := fun N : ℕ => 2 * ((N : ℝ) ^ a)⁻¹) ?_ hb
        filter_upwards [eventually_ge_atTop 2] with N hN
        exact leaf_vs_Ioc337 N a b c ha hac hcb hb1 hN
      have h := (leaf_partial_tendsto337 a b c ha hac hcb).add hdiff
      simpa using h
  have step_index337 : ∀ {a h t : ℝ} {k : ℕ} (hh : 0 < h) (hat : a ≤ t)

    (htb : t ≤ a + (k : ℝ) * h),
      a + ((min k ⌊(t - a) / h⌋₊ : ℕ) : ℝ) * h ≤ t ∧
          t < a + (((min k ⌊(t - a) / h⌋₊ : ℕ) : ℝ) + 1) * h := fun {a h t} {k} hh hat htb =>
     by
      have h0 : (0 : ℝ) ≤ (t - a) / h := div_nonneg (by linarith) hh.le
      have hfloor : ((⌊(t - a) / h⌋₊ : ℕ) : ℝ) ≤ (t - a) / h := Nat.floor_le h0
      have hupper : (t - a) / h < ((⌊(t - a) / h⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmin : ((min k ⌊(t - a) / h⌋₊ : ℕ) : ℝ) ≤ ((⌊(t - a) / h⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast min_le_right k ⌊(t - a) / h⌋₊
      constructor
      · have h3 : ((min k ⌊(t - a) / h⌋₊ : ℕ) : ℝ) * h ≤ t - a := by
          have h4 : ((min k ⌊(t - a) / h⌋₊ : ℕ) : ℝ) * h ≤ ((⌊(t - a) / h⌋₊ : ℕ) : ℝ) * h :=
            mul_le_mul_of_nonneg_right hmin hh.le
          have h5 : ((⌊(t - a) / h⌋₊ : ℕ) : ℝ) * h ≤ t - a := (le_div_iff₀ hh).mp hfloor
          linarith
        linarith
      · by_cases hmk : ⌊(t - a) / h⌋₊ ≤ k
        · have hmeq : min k ⌊(t - a) / h⌋₊ = ⌊(t - a) / h⌋₊ := min_eq_right hmk
          rw [hmeq]
          have h5 : (t - a) / h * h < (((⌊(t - a) / h⌋₊ : ℕ) : ℝ) + 1) * h :=
            mul_lt_mul_of_pos_right hupper hh
          have h6 : (t - a) / h * h = t - a := div_mul_cancel₀ _ (ne_of_gt hh)
          linarith
        · have hkm : k < ⌊(t - a) / h⌋₊ := not_le.mp hmk
          have hmeq : min k ⌊(t - a) / h⌋₊ = k := min_eq_left hkm.le
          rw [hmeq]
          push_cast
          linarith
  have step_telescope337 : ∀ (f x : ℕ → ℝ) (k : ℕ),
      ∑ i ∈ Finset.range k, f i * (x (i + 1) - x i) =
          f 0 * (x k - x 0) +
            ∑ i ∈ Finset.range k, (f (i + 1) - f i) * (x k - x (i + 1)) := fun f x k =>
     by
      induction k with
      | zero => simp
      | succ n ih =>
        have hshift : ∑ i ∈ Finset.range n, (f (i + 1) - f i) * (x (n + 1) - x (i + 1)) =
            ∑ i ∈ Finset.range n, (f (i + 1) - f i) * (x n - x (i + 1)) +
              (∑ i ∈ Finset.range n, (f (i + 1) - f i)) * (x (n + 1) - x n) := by
          rw [Finset.sum_mul]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have htel : ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 :=
          Finset.sum_range_sub f n
        simp only [Finset.sum_range_succ]
        rw [ih, hshift, htel]
        ring
  have step_core337 : ∀ (F : ℕ → ℝ) {k m : ℕ} (hm : m ≤ k),
      ∑ i ∈ Finset.range k, (F (i + 1) - F i) * (if m ≤ i then (1 : ℝ) else 0) =
          F k - F m := fun F {k m} hm =>
     by
      have hfil : (Finset.range k).filter (fun i => m ≤ i) = Finset.range k \ Finset.range m := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
        omega
      have hstep : ∑ i ∈ Finset.range k, (F (i + 1) - F i) * (if m ≤ i then (1 : ℝ) else 0) =
          ∑ i ∈ (Finset.range k).filter (fun i => m ≤ i), (F (i + 1) - F i) := by
        have hcongr : ∑ i ∈ Finset.range k, (F (i + 1) - F i) * (if m ≤ i then (1 : ℝ) else 0) =
            ∑ i ∈ Finset.range k, (if m ≤ i then (F (i + 1) - F i) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> ring
        rw [hcongr, ← Finset.sum_filter]
      rw [hstep, hfil]
      have hsplit := Finset.sum_sdiff (s₁ := Finset.range m) (s₂ := Finset.range k)
        (f := fun i => (F (i + 1) - F i)) (Finset.range_subset_range.mpr hm)
      have hk := Finset.sum_range_sub F k
      have hmm := Finset.sum_range_sub F m
      linarith
  have step_pointwise337 : ∀ (f : ℝ → ℝ) {a h : ℝ} {k : ℕ} (hh : 0 < h) (t ω : ℝ)
    (hat : a ≤ t) (htb : t ≤ a + (k : ℝ) * h)
    (huc : ∀ x ∈ Set.Icc a (a + (k : ℝ) * h), ∀ y ∈ Set.Icc a (a + (k : ℝ) * h),
      |x - y| < h → |f x - f y| ≤ ω),
      |f t - (f (a + (k : ℝ) * h) - ∑ i ∈ Finset.range k,
            (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (if t < a + ((i : ℝ) + 1) * h then (1 : ℝ) else 0))| ≤ ω := fun f {a h} {k} hh t ω hat htb huc =>
     by
      set m : ℕ := min k ⌊(t - a) / h⌋₊ with hmdef
      obtain ⟨hm1, hm2⟩ := step_index337 (k := k) hh hat htb
      have hmle : m ≤ k := min_le_left k _
      have hmcast : ((m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmle
      have hid : ∀ i ∈ Finset.range k,
          (t < a + ((i : ℝ) + 1) * h) ↔ (m ≤ i) := by
        intro i _
        constructor
        · intro hlt
          have h2 : (m : ℝ) * h < ((i : ℝ) + 1) * h := by
            have h1 : a + (m : ℝ) * h < a + ((i : ℝ) + 1) * h := lt_of_le_of_lt hm1 hlt
            linarith
          have h3 : (m : ℝ) < ((i : ℝ) + 1) := by
            by_contra hcon
            push_neg at hcon
            have h4 : ((i : ℝ) + 1) * h ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hcon hh.le
            linarith
          have hZ : (m : ℤ) < (i : ℤ) + 1 := by exact_mod_cast h3
          have hZle : (m : ℤ) ≤ (i : ℤ) := by omega
          exact_mod_cast hZle
        · intro hmi
          have h1 : a + ((m : ℝ) + 1) * h ≤ a + ((i : ℝ) + 1) * h := by
            have hcast : ((m : ℝ) + 1) ≤ ((i : ℝ) + 1) := by
              have : (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast hmi
              linarith
            nlinarith [hh]
          linarith
      have hsum : ∑ i ∈ Finset.range k,
          (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
            (if t < a + ((i : ℝ) + 1) * h then (1 : ℝ) else 0) =
          ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
            (if m ≤ i then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiff := hid i hi
        by_cases h : t < a + ((i : ℝ) + 1) * h
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
      rw [hsum]
      have hcore : ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
          (if m ≤ i then (1 : ℝ) else 0) = f (a + (k : ℝ) * h) - f (a + (m : ℝ) * h) := by
        have hsame : ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
            (if m ≤ i then (1 : ℝ) else 0) =
            ∑ i ∈ Finset.range k, ((fun j : ℕ => f (a + (j : ℝ) * h)) (i + 1) -
              (fun j : ℕ => f (a + (j : ℝ) * h)) i) * (if m ≤ i then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          beta_reduce
          rw [show ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 by push_cast; ring]
        rw [hsame, step_core337 (fun j : ℕ => f (a + (j : ℝ) * h)) hmle]
      rw [hcore]
      have hmem1 : t ∈ Set.Icc a (a + (k : ℝ) * h) := ⟨hat, htb⟩
      have hmem2 : a + (m : ℝ) * h ∈ Set.Icc a (a + (k : ℝ) * h) :=
        ⟨by nlinarith [hh], by nlinarith [hh, hmcast]⟩
      have hdist : |t - (a + (m : ℝ) * h)| < h := by
        rw [abs_lt]
        constructor <;> linarith
      have hfin := huc t hmem1 (a + (m : ℝ) * h) hmem2 hdist
      convert hfin using 2
      ring
  have sum_ite_compl337 : ∀ (S : Finset ℕ) (c : ℝ),
      ∑ p ∈ S, (if (p : ℝ) < c then (1 : ℝ) / (p : ℝ) else 0) +
            ∑ p ∈ S, (if c ≤ (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0) =
          ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := fun S c =>
     by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : (p : ℝ) < c
      · rw [if_pos h, if_neg (not_le.mpr h)]; ring
      · rw [if_neg h, if_pos (le_of_not_gt h)]; ring
  have step_sum_identity337 : ∀ (S : Finset ℕ) {N : ℕ} (hN : 1 < N) (f : ℝ → ℝ)

    {a h : ℝ} {k : ℕ} (hS : ∀ p ∈ S, 1 ≤ p),
      ∑ p ∈ S, (f (a + (k : ℝ) * h) -
            ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (if log p / log N < a + ((i : ℝ) + 1) * h then (1 : ℝ) else 0)) / (p : ℝ) =
          f (a + (k : ℝ) * h) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) -
            ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (∑ p ∈ S, (if (p : ℝ) < (N : ℝ) ^ (a + ((i : ℝ) + 1) * h) then
                (1 : ℝ) / (p : ℝ) else 0)) := fun S {N} hN f {a h} {k} hS =>
     by
      have hstep1 : ∑ p ∈ S, (f (a + (k : ℝ) * h) -
            ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (if log p / log N < a + ((i : ℝ) + 1) * h then (1 : ℝ) else 0)) / (p : ℝ) =
          ∑ p ∈ S, (f (a + (k : ℝ) * h) -
            ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (if (p : ℝ) < (N : ℝ) ^ (a + ((i : ℝ) + 1) * h) then (1 : ℝ) else 0)) / (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hcond : ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (if log p / log N < a + ((i : ℝ) + 1) * h then (1 : ℝ) else 0) =
            ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (if (p : ℝ) < (N : ℝ) ^ (a + ((i : ℝ) + 1) * h) then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          have hiff := log_div_lt_iff_rpow337 hN (hS p hp) (a + ((i : ℝ) + 1) * h)
          rw [if_congr hiff rfl rfl]
        rw [hcond]
      rw [hstep1]
      have hstep2 : ∀ p ∈ S, (f (a + (k : ℝ) * h) -
            ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (if (p : ℝ) < (N : ℝ) ^ (a + ((i : ℝ) + 1) * h) then (1 : ℝ) else 0)) / (p : ℝ) =
          f (a + (k : ℝ) * h) * (1 / (p : ℝ)) -
            ∑ i ∈ Finset.range k, (if (p : ℝ) < (N : ℝ) ^ (a + ((i : ℝ) + 1) * h) then
              (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) / (p : ℝ) else 0) := by
        intro p _
        have hinner : ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (if (p : ℝ) < (N : ℝ) ^ (a + ((i : ℝ) + 1) * h) then (1 : ℝ) else 0) =
            ∑ i ∈ Finset.range k, (if (p : ℝ) < (N : ℝ) ^ (a + ((i : ℝ) + 1) * h) then
              (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> ring
        rw [hinner, sub_div]
        have hfin : (∑ i ∈ Finset.range k, (if (p : ℝ) < (N : ℝ) ^ (a + ((i : ℝ) + 1) * h) then
              (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) else 0)) / (p : ℝ) =
            ∑ i ∈ Finset.range k, (if (p : ℝ) < (N : ℝ) ^ (a + ((i : ℝ) + 1) * h) then
              (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) / (p : ℝ) else 0) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> ring
        rw [hfin]
        simp only [one_div, div_eq_mul_inv]
        ring
      rw [Finset.sum_congr rfl hstep2, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> ring
  have block_bound337 : ∀ (f : ℝ → ℝ) {x y ω : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hω : 0 ≤ ω)
    (hint : IntervalIntegrable (fun t : ℝ => f t / t) MeasureTheory.volume x y)
    (hosc : ∀ t ∈ Set.Icc x y, |f t - f x| ≤ ω),
      |(∫ t in x..y, f t / t) - f x * (log y - log x)| ≤ ω * (log y - log x) := fun f {x y ω} hx hxy hω hint hosc =>
     by
      have hzero : (0 : ℝ) ∉ Set.uIcc x y := by
        intro h
        rw [Set.uIcc_of_le hxy] at h
        exact absurd h.1 (not_le.mpr hx)
      have hlog : ∫ t in x..y, (1 : ℝ) / t = log y - log x := by
        rw [integral_one_div hzero, Real.log_div (by linarith) hx.ne']
      have hg1 : IntervalIntegrable (fun t : ℝ => f x * (1 / t)) MeasureTheory.volume x y := by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.div continuousOn_const continuousOn_id
        intro t ht
        have hm : t ∈ Set.Icc x y := by simpa [Set.uIcc_of_le hxy] using ht
        exact ne_of_gt (lt_of_lt_of_le hx hm.1)
      have hg3 : IntervalIntegrable (fun t : ℝ => (f t - f x) / t) MeasureTheory.volume x y := by
        have hh := hint.sub hg1
        convert hh using 1
        funext t
        ring
      have hcomp : (∫ t in x..y, f t / t) =
          f x * (log y - log x) + ∫ t in x..y, (f t - f x) / t := by
        have hpt : ∀ t : ℝ, f t / t = f x * (1 / t) + (f t - f x) / t := by
          intro t; ring
        calc (∫ t in x..y, f t / t)
            = ∫ t in x..y, (f x * (1 / t) + (f t - f x) / t) :=
              intervalIntegral.integral_congr (fun t _ => hpt t)
          _ = (∫ t in x..y, f x * (1 / t)) + ∫ t in x..y, (f t - f x) / t := by
              rw [intervalIntegral.integral_add hg1 hg3]
          _ = f x * (log y - log x) + ∫ t in x..y, (f t - f x) / t := by
              rw [intervalIntegral.integral_const_mul, hlog]
      have hg4 : IntervalIntegrable (fun t : ℝ => ω / t) MeasureTheory.volume x y := by
        have hfun : (fun t : ℝ => ω / t) = fun t => ω * (1 / t) := by funext t; ring
        rw [hfun]
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.div continuousOn_const continuousOn_id
        intro t ht
        have hm : t ∈ Set.Icc x y := by simpa [Set.uIcc_of_le hxy] using ht
        exact ne_of_gt (lt_of_lt_of_le hx hm.1)
      have hval : (∫ t in x..y, ω / t) = ω * (log y - log x) := by
        have hfun : (fun t : ℝ => ω / t) = fun t => ω * (1 / t) := by funext t; ring
        rw [hfun, intervalIntegral.integral_const_mul, hlog]
      rw [hcomp]
      have hstep : f x * (log y - log x) + (∫ t in x..y, (f t - f x) / t) -
          f x * (log y - log x) = ∫ t in x..y, (f t - f x) / t := by ring
      rw [hstep, ← hval]
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs hxy) ?_
      apply intervalIntegral.integral_mono_on hxy hg3.abs hg4
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
      rw [abs_div, abs_of_pos ht0, div_le_div_iff_of_pos_right ht0]
      exact hosc t ht
  have grid_integral_approx337 : ∀ (f : ℝ → ℝ) {a b h ω : ℝ} {k : ℕ} (hk : 0 < k)
    (hh : 0 < h) (hb : a + (k : ℝ) * h = b) (ha : 0 < a) (hω : 0 ≤ ω)
    (hint : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      IntervalIntegrable (fun t : ℝ => f t / t) MeasureTheory.volume u v)
    (huc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| ≤ h → |f x - f y| ≤ ω),
      |(∑ i ∈ Finset.range k, f (a + (i : ℝ) * h) *
            (log (a + ((i : ℝ) + 1) * h) - log (a + (i : ℝ) * h))) -
          ∫ t in a..b, f t / t| ≤ ω * log (b / a) := fun f {a b h ω} {k} hk hh hb ha hω hint huc =>
     by
      have hmem : ∀ i ≤ k, a + (i : ℝ) * h ∈ Set.Icc a b := by
        intro i hi
        have hi' : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have h1 : a ≤ a + (i : ℝ) * h := by
          have := mul_nonneg hi0 hh.le
          linarith
        have h2 : a + (i : ℝ) * h ≤ b := by
          rw [← hb]
          nlinarith [hh, hi']
        exact ⟨h1, h2⟩
      have hmem' : ∀ i : ℕ, i + 1 ≤ k → a + ((i : ℝ) + 1) * h ∈ Set.Icc a b := by
        intro i hi
        have h1 : a + ((i + 1 : ℕ) : ℝ) * h ∈ Set.Icc a b := hmem (i + 1) hi
        have h2 : a + ((i + 1 : ℕ) : ℝ) * h = a + ((i : ℝ) + 1) * h := by
          push_cast
          ring
        rwa [h2] at h1
      have hpos : ∀ i ≤ k, (0 : ℝ) < a + (i : ℝ) * h := by
        intro i hi
        have h1 := (hmem i hi).1
        linarith
      have hpos' : ∀ i : ℕ, i + 1 ≤ k → (0 : ℝ) < a + ((i : ℝ) + 1) * h := by
        intro i hi
        have h1 := (hmem' i hi).1
        linarith
      have hle : ∀ i < k, a + (i : ℝ) * h ≤ a + ((i : ℝ) + 1) * h := by
        intro i _
        have h1 : (i : ℝ) * h ≤ (i : ℝ) * h + h := le_add_of_nonneg_right hh.le
        have h2 : (i : ℝ) * h + h = ((i : ℝ) + 1) * h := by ring
        linarith
      have hblock : ∀ i ∈ Finset.range k,
          |f (a + (i : ℝ) * h) *
              (log (a + ((i : ℝ) + 1) * h) - log (a + (i : ℝ) * h)) -
            (∫ t in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), f t / t)| ≤
          ω * (log (a + ((i : ℝ) + 1) * h) - log (a + (i : ℝ) * h)) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hosc : ∀ t ∈ Set.Icc (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h),
            |f t - f (a + (i : ℝ) * h)| ≤ ω := by
          intro t ht
          have htm : t ∈ Set.Icc a b := by
            refine ⟨le_trans (hmem i (le_of_lt hik)).1 ht.1, ?_⟩
            rw [← hb]
            have h2 : (i : ℝ) + 1 ≤ (k : ℝ) := by
              have : i + 1 ≤ k := Nat.succ_le_of_lt hik
              exact_mod_cast this
            nlinarith [hh, ht.2]
          have hd : |t - (a + (i : ℝ) * h)| ≤ h := by
            rw [abs_le]
            constructor <;> linarith [ht.1, ht.2]
          exact huc t htm (a + (i : ℝ) * h) (hmem i (le_of_lt hik)) hd
        rw [abs_sub_comm]
        exact block_bound337 f (hpos i (le_of_lt hik)) (hle i hik) hω
          (hint _ (hmem i (le_of_lt hik)) _ (hmem' i (Nat.succ_le_of_lt hik))) hosc
      have hsplit : ∀ m ≤ k, (∑ i ∈ Finset.range m,
          (∫ t in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), f t / t)) =
          ∫ t in a..(a + (m : ℝ) * h), f t / t := by
        intro m hm
        induction m with
        | zero =>
          have h0 : a + ((0 : ℕ) : ℝ) * h = a := by norm_num
          simp [h0]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have hfirst : IntervalIntegrable (fun t : ℝ => f t / t) MeasureTheory.volume
              a (a + (n : ℝ) * h) := by
            have h0 : a + ((0 : ℕ) : ℝ) * h = a := by norm_num
            simpa [h0] using hint _ (hmem 0 (Nat.zero_le k)) _ (hmem n (by omega))
          have hsecond : IntervalIntegrable (fun t : ℝ => f t / t) MeasureTheory.volume
              (a + (n : ℝ) * h) (a + ((n : ℝ) + 1) * h) :=
            hint _ (hmem n (by omega)) _ (hmem' n (by omega))
          rw [← intervalIntegral.integral_add_adjacent_intervals hfirst hsecond]
      have hkk : (∑ i ∈ Finset.range k,
          (∫ t in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), f t / t)) =
          ∫ t in a..b, f t / t := by
        rw [hsplit k le_rfl, hb]
      have hfin : (∑ i ∈ Finset.range k, f (a + (i : ℝ) * h) *
            (log (a + ((i : ℝ) + 1) * h) - log (a + (i : ℝ) * h))) -
          ∫ t in a..b, f t / t =
          ∑ i ∈ Finset.range k, (f (a + (i : ℝ) * h) *
            (log (a + ((i : ℝ) + 1) * h) - log (a + (i : ℝ) * h)) -
            ∫ t in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), f t / t) := by
        rw [← hkk, Finset.sum_sub_distrib]
      rw [hfin]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum hblock) ?_
      have hgen : ∀ m : ℕ, (∑ i ∈ Finset.range m,
          (log (a + ((i : ℝ) + 1) * h) - log (a + (i : ℝ) * h))) =
          log (a + (m : ℝ) * h) - log a := by
        intro m
        induction m with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : a + ((n : ℝ) + 1) * h = a + ((n + 1 : ℕ) : ℝ) * h := by push_cast; ring
          rw [h1]
          ring
      have htel : (∑ i ∈ Finset.range k,
          (log (a + ((i : ℝ) + 1) * h) - log (a + (i : ℝ) * h))) = log (b / a) := by
        have hbpos : (0 : ℝ) < b := by
          have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have h2 : (0 : ℝ) < (k : ℝ) * h := mul_pos h1 hh
          linarith [hb, ha, h2]
        rw [hgen k, hb, Real.log_div (ne_of_gt hbpos) ha.ne']
      rw [← Finset.mul_sum, htel]
  have limit_comb_eq_grid337 : ∀ (f : ℝ → ℝ) {a b h : ℝ} {k : ℕ} (hh : 0 < h)

    (hb : a + (k : ℝ) * h = b) (ha : 0 < a),
      f b * log (b / a) -
            ∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (log (b / a) - log (b / (a + ((i : ℝ) + 1) * h))) =
          ∑ i ∈ Finset.range k, f (a + (i : ℝ) * h) *
            (log (a + ((i : ℝ) + 1) * h) - log (a + (i : ℝ) * h)) := fun f {a b h} {k} hh hb ha =>
     by
      -- positivity of the grid points
      have hbpos : (0 : ℝ) < b := by
        have h1 : (0 : ℝ) ≤ (k : ℝ) * h := by
          have := Nat.cast_nonneg (α := ℝ) k
          positivity
        linarith
      have hcpos : ∀ i : ℕ, (0 : ℝ) < a + ((i : ℝ) + 1) * h := by
        intro i
        have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        nlinarith [hh, ha]
      have hL : log (b / a) = log b - log a :=
        Real.log_div (ne_of_gt hbpos) ha.ne'
      have hc : ∀ i : ℕ, log (b / (a + ((i : ℝ) + 1) * h)) =
          log b - log (a + ((i : ℝ) + 1) * h) := by
        intro i
        exact Real.log_div (ne_of_gt hbpos) (hcpos i).ne'
      -- the summation-by-parts identity
      have hcast1 : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := fun i => by push_cast; ring
      have htel := step_telescope337 (fun i : ℕ => f (a + (i : ℝ) * h))
        (fun i : ℕ => log (a + (i : ℝ) * h)) k
      simp only [hcast1] at htel
      -- the total increment
      have hsumgen : ∀ m : ℕ, (∑ i ∈ Finset.range m,
          (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h))) = f (a + (m : ℝ) * h) - f a := by
        intro m
        induction m with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : a + ((n : ℝ) + 1) * h = a + ((n + 1 : ℕ) : ℝ) * h := by push_cast; ring
          rw [h1]
          ring
      have hsumΔ : (∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h))) =
          f b - f a := by
        rw [hsumgen k, hb]
      -- rewrite the summands
      have hterm : ∀ i ∈ Finset.range k,
          (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
            (log (b / a) - log (b / (a + ((i : ℝ) + 1) * h))) =
          (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
            (log (a + ((i : ℝ) + 1) * h) - log a) := by
        intro i _
        rw [hL, hc i]
        ring
      rw [Finset.sum_congr rfl hterm, htel]
      -- both sides are now explicit; kill the difference with the total increment
      have hsplit : (∑ i ∈ Finset.range k,
            (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
              (log (a + ((i : ℝ) + 1) * h) - log a)) +
          (∑ i ∈ Finset.range k, (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
            (log b - log (a + ((i : ℝ) + 1) * h))) =
          (f b - f a) * (log b - log a) := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ i ∈ Finset.range k,
            (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
                (log (a + ((i : ℝ) + 1) * h) - log a) +
              (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) *
                (log b - log (a + ((i : ℝ) + 1) * h)) =
            (f (a + ((i : ℝ) + 1) * h) - f (a + (i : ℝ) * h)) * (log b - log a) := by
          intro i _
          ring
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hsumΔ]
      simp only [Nat.cast_zero, zero_mul, add_zero, hb] at hsplit ⊢
      rw [hL]
      linarith [hsplit]
  have f_contOn337 : ∀ {a b : ℝ} (ha : 0 < a) (hb5 : b < 5.225 / 11),
      ContinuousOn (fun u : ℝ => sieveUpper306 (5.225 - 11 * u)) (Set.Icc a b) := fun {a b} ha hb5 =>
     by
      refine sieveFns306.2.1.comp (by fun_prop) ?_
      intro u hu
      show (0 : ℝ) < 5.225 - 11 * u
      have hub : u ≤ b := hu.2
      nlinarith
  have upper_sum_tendsto337 : ∀ (k : ℕ) (h : ℝ) (hk : 0 < k) (hh : 0 < h)

    (hhb : (1 / 11 : ℝ) + (k : ℝ) * h = 1 / 3.29) {i : ℕ} (hi : i ∈ Finset.range k),
      Tendsto (fun N : ℕ => ∑ p ∈ (((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))).filter
            (fun p : ℕ => (N : ℝ) ^ ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h) ≤ (p : ℝ))),
            (1 : ℝ) / (p : ℝ)) atTop
          (𝓝 (Real.log ((1 / 3.29) / ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)))) := fun k h hk hh hhb {i} hi =>
     by
      have ha0 : (0 : ℝ) < 1 / 11 := by norm_num
      have hab : (1 / 11 : ℝ) < 1 / 3.29 := by norm_num
      have hb1 : (1 / 3.29 : ℝ) ≤ 1 := by norm_num
      have hik : i < k := Finset.mem_range.mp hi
      have hi1 : ((i : ℝ) + 1) ≤ (k : ℝ) := by
        have : i + 1 ≤ k := Nat.succ_le_of_lt hik
        exact_mod_cast this
      have hcle : (1 / 11 : ℝ) ≤ (1 / 11 : ℝ) + ((i : ℝ) + 1) * h := by
        have : (0 : ℝ) ≤ ((i : ℝ) + 1) * h := by positivity
        linarith
      have hcbr : (1 / 11 : ℝ) + ((i : ℝ) + 1) * h ≤ 1 / 3.29 := by
        rw [← hhb]
        nlinarith
      rcases lt_or_eq_of_le hcbr with hlt | heq
      · exact leaf_partial_tendsto_leaf337 (1 / 11) (1 / 3.29) ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)
          ha0 hcle hlt hb1
      · -- the threshold is the upper endpoint: the set is empty
        have hlog0 : Real.log ((1 / 3.29) / ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)) = 0 := by
          have hpos : (0 : ℝ) < (1 / 11 : ℝ) + ((i : ℝ) + 1) * h := by
            have h0 : (0 : ℝ) ≤ ((i : ℝ) + 1) * h := by positivity
            linarith
          rw [← heq]
          rw [div_self (ne_of_gt hpos), Real.log_one]
        rw [hlog0]
        refine Tendsto.congr' (Filter.Eventually.of_forall (fun N => ?_)) tendsto_const_nhds
        simp only
        have hempty : ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))).filter
            (fun p : ℕ => (N : ℝ) ^ ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h) ≤ (p : ℝ)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
          obtain ⟨-, -, -, hplt⟩ := Finset.mem_filter.mp hp1
          rw [heq] at hp2
          exact absurd hp2 (not_le.mpr hplt)
        rw [hempty]
        simp
  have step_limit337 : ∀ (k : ℕ) (h : ℝ) (hk : 0 < k) (hh : 0 < h)

    (hhb : (1 / 11 : ℝ) + (k : ℝ) * h = 1 / 3.29),
      Tendsto (fun N : ℕ => ∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
            (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * h)) -
              ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)) -
                sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * h))) *
                (if Real.log p / Real.log N < (1 / 11 : ℝ) + ((i : ℝ) + 1) * h then (1 : ℝ) else 0)) /
              (p : ℝ)) atTop
          (𝓝 (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * h)) *
              Real.log ((1 / 3.29) / (1 / 11)) -
            ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)) -
              sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * h))) *
              (Real.log ((1 / 3.29) / (1 / 11)) -
                Real.log ((1 / 3.29) / ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h))))) := fun k h hk hh hhb =>
     by
      classical
      -- the reciprocal mass of the base set
      have hSlim : Tendsto (fun N : ℕ => ∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
          p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
          (1 : ℝ) / (p : ℝ)) atTop (𝓝 (Real.log ((1 / 3.29) / (1 / 11)))) := by
        have hbase := leaf_partial_tendsto_leaf337 (1 / 11) (1 / 3.29) (1 / 11)
          (by norm_num) le_rfl (by norm_num) (by norm_num)
        refine hbase.congr' (Filter.Eventually.of_forall (fun N => ?_))
        simp only
        congr 1
        exact Finset.filter_true_of_mem (fun p hp => (Finset.mem_filter.mp hp).2.2.1)
      -- the complementary prefixes
      have hQlim : ∀ i ∈ Finset.range k, Tendsto (fun N : ℕ => ∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
          p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
          (if (p : ℝ) < (N : ℝ) ^ ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h) then (1 : ℝ) / (p : ℝ) else 0))
          atTop (𝓝 (Real.log ((1 / 3.29) / (1 / 11)) -
            Real.log ((1 / 3.29) / ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)))) := by
        intro i hi
        have hupper := upper_sum_tendsto337 k h hk hh hhb hi
        have hbase := leaf_partial_tendsto_leaf337 (1 / 11) (1 / 3.29) (1 / 11)
          (by norm_num) le_rfl (by norm_num) (by norm_num)
        have hSlim' : Tendsto (fun N : ℕ => ∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
            (1 : ℝ) / (p : ℝ)) atTop (𝓝 (Real.log ((1 / 3.29) / (1 / 11)))) := by
          refine hbase.congr' (Filter.Eventually.of_forall (fun N => ?_))
          simp only
          congr 1
          exact Finset.filter_true_of_mem (fun p hp => (Finset.mem_filter.mp hp).2.2.1)
        have hdiff := hSlim'.sub hupper
        refine hdiff.congr' (Filter.Eventually.of_forall (fun N => ?_))
        simp only
        rw [← Finset.sum_filter]
        have hsplit := Finset.sum_filter_add_sum_filter_not
          (((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))))
          (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h))
          (fun p : ℕ => (1 : ℝ) / (p : ℝ))
        have hneg : ((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))).filter
            (fun p : ℕ => ¬ (p : ℝ) < (N : ℝ) ^ ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)) =
            ((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧
            (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))).filter
            (fun p : ℕ => (N : ℝ) ^ ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h) ≤ (p : ℝ)) := by
          apply Finset.filter_congr
          intro p _
          exact not_lt
        rw [hneg] at hsplit
        linarith [hsplit]

      -- the identity for each N
      have hpoint : ∀ᶠ N : ℕ in atTop, (∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
            (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * h)) -
              ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)) -
                sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * h))) *
                (if Real.log p / Real.log N < (1 / 11 : ℝ) + ((i : ℝ) + 1) * h then (1 : ℝ) else 0)) /
              (p : ℝ)) =
          sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * h)) *
              (∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
                p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
                (1 : ℝ) / (p : ℝ)) -
            ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)) -
              sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * h))) *
              (∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
                p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
                (if (p : ℝ) < (N : ℝ) ^ ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h) then (1 : ℝ) / (p : ℝ) else 0)) := by
        filter_upwards [eventually_ge_atTop 2] with N hN
        exact step_sum_identity337 ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ)))
          (by omega : 1 < N) (fun u : ℝ => sieveUpper306 (5.225 - 11 * u))
          (a := (1 / 11 : ℝ)) (h := h) (k := k)
          (fun p hp => by
            have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
            have h2 := hpp.two_le
            omega)
      -- the limit of the explicit combination
      have hcomb : Tendsto (fun N : ℕ =>
          sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * h)) *
              (∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
                p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
                (1 : ℝ) / (p : ℝ)) -
            ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)) -
              sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * h))) *
              (∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
                p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
                (if (p : ℝ) < (N : ℝ) ^ ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h) then (1 : ℝ) / (p : ℝ) else 0)))
          atTop (𝓝 (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * h)) *
              Real.log ((1 / 3.29) / (1 / 11)) -
            ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)) -
              sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * h))) *
              (Real.log ((1 / 3.29) / (1 / 11)) -
                Real.log ((1 / 3.29) / ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h))))) := by
        have h1 := hSlim.const_mul (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * h)))
        have h2 := tendsto_finset_sum (Finset.range k) (fun i hi => (hQlim i hi).const_mul
          (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * h)) -
            sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * h))))
        exact h1.sub h2
      exact hcomb.congr' (hpoint.mono (fun N hN => hN.symm))
  have abs_sub_le_add337 : ∀ (a b c : ℝ),
      |a - c| ≤ |a - b| + |b - c| := fun a b c =>
     by
      have h : a - c = (a - b) + (b - c) := by ring
      calc |a - c| = |(a - b) + (b - c)| := by rw [h]
        _ ≤ |a - b| + |b - c| := abs_add_le _ _
  have subst337a :
      ∫ u in (1 / 11 : ℝ)..(1 / 3.29), sieveUpper306 (5.225 - 11 * u) / u =
          ∫ s in (5.225 - 11 * (1 / 3.29))..(4.225), sieveUpper306 s / (5.225 - s) :=
     by
      have h := intervalIntegral.integral_comp_sub_mul (f := fun s : ℝ => sieveUpper306 s / (5.225 - s))
        (c := (11 : ℝ)) (by norm_num) (d := (5.225 : ℝ)) (a := (1 / 11 : ℝ)) (b := (1 / 3.29 : ℝ))
      have hden : ∀ x : ℝ, (5.225 : ℝ) - (5.225 - 11 * x) = 11 * x := fun x => by ring
      simp only [smul_eq_mul, hden, show (5.225 : ℝ) - 11 * (1 / 11) = 4.225 by norm_num] at h
      have hstep : ∫ x in (1 / 11 : ℝ)..(1 / 3.29), sieveUpper306 (5.225 - 11 * x) / (11 * x) =
          (1 / 11) * ∫ x in (1 / 11 : ℝ)..(1 / 3.29), sieveUpper306 (5.225 - 11 * x) / x := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x hx
        have hxpos : (0 : ℝ) < x := by
          rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith
          · linarith
        have hx0 : x ≠ 0 := ne_of_gt hxpos
        field_simp
      rw [hstep] at h
      rw [show (11 : ℝ)⁻¹ = 1 / 11 by norm_num] at h
      exact mul_left_cancel₀ (by norm_num : (1 / 11 : ℝ) ≠ 0) h
  have prime_sum_limit337 :
      Tendsto (fun N : ℕ => ∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
            sieveUpper306 (5.225 - 11 * (Real.log p / Real.log N)) / (p : ℝ)) atTop
          (𝓝 (∫ u in (1 / 11 : ℝ)..(1 / 3.29), sieveUpper306 (5.225 - 11 * u) / u)) :=
     by
      classical
      have ha0 : (0 : ℝ) < 1 / 11 := by norm_num
      have hb5 : (1 / 3.29 : ℝ) < 5.225 / 11 := by norm_num
      have hL0 : 0 < Real.log ((1 / 3.29) / (1 / 11)) := by
        apply Real.log_pos; norm_num
      have hfont : ContinuousOn (fun u : ℝ => sieveUpper306 (5.225 - 11 * u))
          (Set.Ioo (0 : ℝ) (5.225 / 11)) := by
        refine sieveFns306.2.1.comp (by fun_prop) ?_
        intro u hu
        show (0 : ℝ) < 5.225 - 11 * u
        nlinarith [hu.2]
      have hcont' : ContinuousOn (fun t : ℝ => sieveUpper306 (5.225 - 11 * t) / t)
          (Set.Ioo (0 : ℝ) (5.225 / 11)) :=
        hfont.div continuousOn_id (fun t ht => ne_of_gt ht.1)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε4 : 0 < ε / 4 := by linarith
      set ω : ℝ := ε / (4 * (Real.log ((1 / 3.29) / (1 / 11)) + 1)) with hωdef
      have hω1 : 0 < Real.log ((1 / 3.29) / (1 / 11)) + 1 := by linarith
      have hω0 : 0 < ω := by
        rw [hωdef]
        exact div_pos hε (by positivity)
      have hωL : ω * (Real.log ((1 / 3.29) / (1 / 11)) + 1) = ε / 4 := by
        rw [hωdef]; field_simp
      have hucall : UniformContinuousOn (fun u : ℝ => sieveUpper306 (5.225 - 11 * u))
          (Set.Icc (1 / 11) (1 / 3.29)) := by
        apply isCompact_Icc.uniformContinuousOn_of_continuous
        refine hfont.mono ?_
        intro u hu
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp hucall ω hω0
      obtain ⟨k, hk0, hkh⟩ : ∃ k : ℕ, 0 < k ∧ ((1 / 3.29 : ℝ) - 1 / 11) / δ < (k : ℝ) := by
        obtain ⟨n, hn⟩ := exists_nat_gt (((1 / 3.29 : ℝ) - 1 / 11) / δ)
        exact ⟨n + 1, Nat.succ_pos n, by push_cast; linarith⟩
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
      set hte : ℝ := ((1 / 3.29 : ℝ) - 1 / 11) / (k : ℝ) with hhdef
      have hh0 : 0 < hte := by
        rw [hhdef]; exact div_pos (by norm_num) hkR
      have hhδ : hte ≤ δ := by
        rw [hhdef, div_le_iff₀ hkR]
        have h2 := (div_lt_iff₀ hδ0).mp hkh
        linarith
      have hhb : (1 / 11 : ℝ) + (k : ℝ) * hte = 1 / 3.29 := by
        rw [hhdef]; field_simp; ring
      -- the oscillation bound on the grid
      have huc' : ∀ x ∈ Set.Icc (1 / 11 : ℝ) ((1 / 11 : ℝ) + (k : ℝ) * hte),
          ∀ y ∈ Set.Icc (1 / 11 : ℝ) ((1 / 11 : ℝ) + (k : ℝ) * hte),
          |x - y| ≤ hte → |sieveUpper306 (5.225 - 11 * x) - sieveUpper306 (5.225 - 11 * y)| ≤ ω := by
        intro x hx y hy hxy
        rw [hhb] at hx hy
        have h := hδ x hx y hy (le_trans hxy hhδ)
        simpa [Real.dist_eq] using h
      have huc_lt : ∀ x ∈ Set.Icc (1 / 11 : ℝ) ((1 / 11 : ℝ) + (k : ℝ) * hte),
          ∀ y ∈ Set.Icc (1 / 11 : ℝ) ((1 / 11 : ℝ) + (k : ℝ) * hte),
          |x - y| < hte → |sieveUpper306 (5.225 - 11 * x) - sieveUpper306 (5.225 - 11 * y)| ≤ ω :=
        fun x hx y hy h => huc' x hx y hy h.le
      -- integrability of the coefficient integrand
      have hint : ∀ u ∈ Set.Icc (1 / 11 : ℝ) ((1 / 11 : ℝ) + (k : ℝ) * hte),
          ∀ v ∈ Set.Icc (1 / 11 : ℝ) ((1 / 11 : ℝ) + (k : ℝ) * hte),
          IntervalIntegrable (fun t : ℝ => sieveUpper306 (5.225 - 11 * t) / t)
            MeasureTheory.volume u v := by
        intro u hu v hv
        rw [hhb] at hu hv
        have hsmall : (0 : ℝ) < min u v := lt_min (by linarith [hu.1]) (by linarith [hv.1])
        have hbig : max u v < 5.225 / 11 :=
          lt_of_le_of_lt (max_le (by linarith [hu.2]) (by linarith [hv.2])) hb5
        have hmono : ContinuousOn (fun t : ℝ => sieveUpper306 (5.225 - 11 * t) / t)
            (Set.uIcc u v) := by
          apply ContinuousOn.mono hcont'
          intro t ht
          exact ⟨lt_of_lt_of_le hsmall ht.1, lt_of_le_of_lt ht.2 hbig⟩
        exact ContinuousOn.intervalIntegrable hmono
      -- the grid sum against the integral
      have hfb : sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * hte)) =
          sieveUpper306 (5.225 - 11 * (1 / 3.29 : ℝ)) := by rw [hhb]
      have hGJ0 : |(sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * hte)) *
              Real.log (((1 / 11 : ℝ) + (k : ℝ) * hte) / (1 / 11)) -
            ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * hte)) -
              sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * hte))) *
              (Real.log (((1 / 11 : ℝ) + (k : ℝ) * hte) / (1 / 11)) -
                Real.log (((1 / 11 : ℝ) + (k : ℝ) * hte) / ((1 / 11 : ℝ) + ((i : ℝ) + 1) * hte)))) -
          ∫ u in (1 / 11 : ℝ)..((1 / 11 : ℝ) + (k : ℝ) * hte), sieveUpper306 (5.225 - 11 * u) / u| ≤
          ω * Real.log (((1 / 11 : ℝ) + (k : ℝ) * hte) / (1 / 11)) := by
        have h := grid_integral_approx337 (fun u : ℝ => sieveUpper306 (5.225 - 11 * u))
          (a := (1 / 11 : ℝ)) (b := ((1 / 11 : ℝ) + (k : ℝ) * hte)) (h := hte) (k := k) (ω := ω)
          hk0 hh0 rfl ha0 hω0.le hint huc'
        rw [limit_comb_eq_grid337 (fun u : ℝ => sieveUpper306 (5.225 - 11 * u))
          (a := (1 / 11 : ℝ)) (b := ((1 / 11 : ℝ) + (k : ℝ) * hte)) (h := hte) (k := k) hh0 rfl ha0]
        exact h
      -- the two sums and the limit values
      set A : ℕ → ℝ := fun N => ∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
          p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
          sieveUpper306 (5.225 - 11 * (Real.log p / Real.log N)) / (p : ℝ) with hA
      set B : ℕ → ℝ := fun N => ∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
          p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
          (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * hte)) -
              ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * hte)) -
                sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * hte))) *
                (if Real.log p / Real.log N < (1 / 11 : ℝ) + ((i : ℝ) + 1) * hte then (1 : ℝ) else 0)) /
              (p : ℝ) with hB
      set S : ℕ → ℝ := fun N => ∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
          p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
          (1 : ℝ) / (p : ℝ) with hS
      set L : ℝ := sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * hte)) *
              Real.log ((1 / 3.29) / (1 / 11)) -
            ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * hte)) -
              sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * hte))) *
              (Real.log ((1 / 3.29) / (1 / 11)) -
                Real.log ((1 / 3.29) / ((1 / 11 : ℝ) + ((i : ℝ) + 1) * hte))) with hL
      set J : ℝ := ∫ u in (1 / 11 : ℝ)..(1 / 3.29), sieveUpper306 (5.225 - 11 * u) / u with hJ
      have hGJ : |L - J| ≤ ω * Real.log ((1 / 3.29) / (1 / 11)) := by
        rw [hL, hJ]
        have h1 := hGJ0
        rw [hhb] at h1
        rw [← hfb] at h1
        exact h1
      have hstepB : Tendsto B atTop (𝓝 L) := by
        rw [hB, hL]
        exact step_limit337 k hte hk0 hh0 hhb
      have hSlimS : Tendsto S atTop (𝓝 (Real.log ((1 / 3.29) / (1 / 11)))) := by
        rw [hS]
        refine Tendsto.congr' (Filter.Eventually.of_forall (fun N => ?_))
          (leaf_partial_tendsto_leaf337 (1 / 11) (1 / 3.29) (1 / 11)
            (by norm_num) le_rfl (by norm_num) (by norm_num))
        simp only
        congr 1
        exact Finset.filter_true_of_mem (fun p hp => (Finset.mem_filter.mp hp).2.2.1)
      -- the difference of the two sums, termwise
      have hdiff : ∀ᶠ N : ℕ in atTop, |A N - B N| ≤ ω * S N := by
        filter_upwards [eventually_ge_atTop 2] with N hN
        have hN1 : 1 < N := by omega
        have hterm : ∀ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
            |sieveUpper306 (5.225 - 11 * (Real.log p / Real.log N)) -
              (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * hte)) -
                ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * hte)) -
                  sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * hte))) *
                  (if Real.log p / Real.log N < (1 / 11 : ℝ) + ((i : ℝ) + 1) * hte then (1 : ℝ) else 0))| ≤ ω := by
          intro p hp
          obtain ⟨-, hprime, hpa, hpb⟩ := Finset.mem_filter.mp hp
          have hpp : 0 < p := hprime.pos
          have ht1 : (1 / 11 : ℝ) ≤ Real.log p / Real.log N :=
            (rpow_le_iff_log_div337 hN1 hpp (1 / 11)).mp hpa
          have ht2 : Real.log p / Real.log N ≤ (1 / 11 : ℝ) + (k : ℝ) * hte := by
            rw [hhb]
            exact le_of_lt ((log_div_lt_iff_rpow337 hN1 hpp (1 / 3.29)).mpr hpb)
          exact step_pointwise337 (fun u : ℝ => sieveUpper306 (5.225 - 11 * u)) hh0
            (Real.log p / Real.log N) ω ht1 ht2 huc_lt
        have hpos : ∀ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
            (0 : ℝ) < (p : ℝ) := by
          intro p hp
          have := (Finset.mem_filter.mp hp).2.1.pos
          exact_mod_cast this
        have hsplit : A N - B N = ∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
            ((sieveUpper306 (5.225 - 11 * (Real.log p / Real.log N)) -
              (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * hte)) -
                ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * hte)) -
                  sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * hte))) *
                  (if Real.log p / Real.log N < (1 / 11 : ℝ) + ((i : ℝ) + 1) * hte then (1 : ℝ) else 0))) /
              (p : ℝ)) := by
          rw [hA, hB, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro p _
          ring
        rw [hsplit]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have h2 : ∀ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
            |((sieveUpper306 (5.225 - 11 * (Real.log p / Real.log N)) -
              (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (k : ℝ) * hte)) -
                ∑ i ∈ Finset.range k, (sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + ((i : ℝ) + 1) * hte)) -
                  sieveUpper306 (5.225 - 11 * ((1 / 11 : ℝ) + (i : ℝ) * hte))) *
                  (if Real.log p / Real.log N < (1 / 11 : ℝ) + ((i : ℝ) + 1) * hte then (1 : ℝ) else 0))) /
              (p : ℝ))| ≤ ω * (1 / (p : ℝ)) := by
          intro p hp
          rw [abs_div, abs_of_pos (hpos p hp)]
          have h := div_le_div_of_nonneg_right (hterm p hp) (le_of_lt (hpos p hp))
          simpa [div_eq_mul_inv] using h
        refine (Finset.sum_le_sum h2).trans ?_
        rw [hS, ← Finset.mul_sum]
      -- bounds
      have hSbound : ∀ᶠ N : ℕ in atTop, S N ≤ Real.log ((1 / 3.29) / (1 / 11)) + 1 :=
        hSlimS.eventually (eventually_le_nhds (by linarith))
      obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hstepB.eventually (Metric.ball_mem_nhds _ hε4))
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp hdiff
      obtain ⟨N3, hN3⟩ := eventually_atTop.mp hSbound
      refine ⟨max N1 (max N2 N3), fun N hN => ?_⟩
      have hN1' : N1 ≤ N := (le_max_left _ _).trans hN
      have hN2' : N2 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
      have hN3' : N3 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
      have hb1 := hN1 N hN1'
      have hb2 := hN2 N hN2'
      have hb3 := hN3 N hN3'
      have hAB : |A N - B N| ≤ ω * (Real.log ((1 / 3.29) / (1 / 11)) + 1) :=
        le_trans hb2 (mul_le_mul_of_nonneg_left hb3 hω0.le)
      have hB2 : |B N - L| ≤ ε / 4 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hb1.le
      have hLJ : |L - J| ≤ ω * (Real.log ((1 / 3.29) / (1 / 11)) + 1) :=
        le_trans hGJ (mul_le_mul_of_nonneg_left (by linarith) hω0.le)
      have h1 : |A N - L| ≤ ω * (Real.log ((1 / 3.29) / (1 / 11)) + 1) + ε / 4 := by
        have h := abs_sub_le_add337 (A N) (B N) L
        linarith
      have h2 : |A N - J| ≤ 3 * (ε / 4) := by
        have h := abs_sub_le_add337 (A N) L J
        have hval : ω * (Real.log ((1 / 3.29) / (1 / 11)) + 1) + ε / 4 +
            ω * (Real.log ((1 / 3.29) / (1 / 11)) + 1) = 3 * (ε / 4) := by
          rw [hωL]; ring
        linarith
      rw [Real.dist_eq]
      change |A N - J| < ε
      linarith
  have sieveOnePrimeSum337_eq_integral337 : ∀ (N : ℕ),
      sieveOnePrimeSum337 N = (22 * Real.exp (-Real.eulerMascheroniConstant) / 0.95) *
          (∑ p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
            p.Prime ∧ (N : ℝ) ^ (1 / 11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (1 / 3.29 : ℝ))),
            sieveUpper306 (5.225 - 11 * (Real.log p / Real.log N)) / (p : ℝ)) := fun N =>
     by
      unfold sieveOnePrimeSum337 z1 z2
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      have harg : (5.5 : ℝ) * 0.95 - 11 * Real.log p / Real.log N
          = 5.225 - 11 * (Real.log p / Real.log N) := by ring
      rw [harg]
  have leaf337_one_prime_sum :
      Tendsto sieveOnePrimeSum337 atTop (𝓝 sieveOneCoefficient337) :=
     by
      have hmain := prime_sum_limit337
      have hmul := hmain.const_mul (22 * Real.exp (-Real.eulerMascheroniConstant) / 0.95)
      have hval : (22 * Real.exp (-Real.eulerMascheroniConstant) / 0.95) *
          (∫ u in (1 / 11 : ℝ)..(1 / 3.29), sieveUpper306 (5.225 - 11 * u) / u) =
          sieveOneCoefficient337 := by
        rw [subst337a, ← coeff_eq_integral337]
      rw [← hval]
      refine Tendsto.congr' (Filter.Eventually.of_forall (fun N => ?_)) hmul
      exact (sieveOnePrimeSum337_eq_integral337 N).symm
  have upper_q_param_range337 : ∀ (B k : ℝ) (hk : 0 < k),
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ q ∈ Q1 N,
          upperParam337 N B k q ∈ Set.Icc (1.8 : ℝ) 4.3 := fun B k hk =>
     by
      have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
        tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hsmall : Tendsto (fun N : ℕ => log (log (N : ℝ)) / log N) atTop (𝓝 0) :=
        isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
      have hshift : Tendsto (fun N : ℕ =>
          11 * B * (log (log (N : ℝ)) / log N) + (11 * log k) / log N) atTop (𝓝 0) := by
        simpa using (hsmall.const_mul (11 * B)).add (tendsto_const_nhds.div_atTop hlog)
      have hnear := hshift.eventually
        (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 0.05))
      simp only [Real.dist_eq, sub_zero] at hnear
      obtain ⟨n0, hn0⟩ := eventually_atTop.mp hnear
      refine ⟨max 2 n0, fun N hN q hq => ?_⟩
      have hN2 : 2 ≤ N := (le_max_left ..).trans hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
      obtain ⟨_, hprime, hqlo, hqhi, _⟩ :=
        (show q < N + 1 ∧ q.Prime ∧ z1 N ≤ (q : ℝ) ∧ (q : ℝ) < z2 N ∧ q.Coprime N from by
          simpa only [Q1, mem_filter, Finset.mem_range] using hq)
      have hqp : (0 : ℝ) < q := by exact_mod_cast hprime.pos
      have hlo : (1 / 11 : ℝ) ≤ log q / log N := by
        have hh := log_le_log (rpow_pos_of_pos hNp (1 / 11 : ℝ)) hqlo
        rw [log_rpow hNp] at hh
        apply (le_div_iff₀ hLp).mpr
        linarith
      have hhi : log q / log N ≤ (1 / 3.29 : ℝ) := by
        have hh := log_lt_log hqp hqhi
        unfold z2 at hh
        rw [log_rpow hNp] at hh
        apply (div_le_iff₀ hLp).mpr
        linarith
      have hv := abs_lt.mp (hn0 N ((le_max_right ..).trans hN))
      unfold upperParam337 upperLevel337
      rw [upper_q_parameter_identity337 N q hN2 hprime.pos B k hk]
      simp only [mul_div_assoc] at hv ⊢
      constructor <;> nlinarith [hv.1, hv.2]
  have hSieve_bounds337 : ∀ (s : ℝ),
      0 ≤ LeanLab.ChenExplicit.hSieve s ∧ LeanLab.ChenExplicit.hSieve s ≤ exp (-2) := fun s =>
     by
      unfold LeanLab.ChenExplicit.hSieve
      split_ifs with h1 h2
      · exact ⟨(exp_pos _).le, le_rfl⟩
      · exact ⟨(exp_pos _).le, exp_le_exp.mpr (by linarith)⟩
      · push Not at h1 h2
        have hs : 0 < s := by linarith
        refine ⟨by positivity, ?_⟩
        have h3 : 3 * s⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hs]
          linarith
        calc 3 * s⁻¹ * exp (-s) ≤ 1 * exp (-s) :=
              mul_le_mul_of_nonneg_right h3 (exp_pos _).le
          _ ≤ exp (-2) := by
              rw [one_mul]
              exact exp_le_exp.mpr (by linarith)
  have upper_phi_bound337 : ∀ (ε : ℝ) (hε : 0 ≤ ε),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (1.8 : ℝ) 4.3,
          0 ≤ upperPhi337 ε s ∧ upperPhi337 ε s ≤ M := fun ε hε =>
     by
      have hF : ContinuousOn sieveUpper306 (Set.Icc (1.8 : ℝ) 4.3) :=
        sieveFns306.2.1.mono (by intro s hs; change 0 < s; linarith [hs.1])
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
      refine ⟨|M0| + ε * 106, by positivity, fun s hs => ?_⟩
      have hs0 : 0 < s := by linarith [hs.1]
      have hFp := sieveUpper_pos306 s hs0
      obtain ⟨h0, h1⟩ := hSieve_bounds337 s
      have hb := hM0 s hs
      rw [Real.norm_eq_abs, abs_of_pos hFp] at hb
      have he : exp 2 * exp (-2) = 1 := by rw [← exp_add]; norm_num
      unfold upperPhi337
      constructor
      · have : 0 ≤ ε * 106 * exp 2 * LeanLab.ChenExplicit.hSieve s := by positivity
        linarith
      · have hh : ε * 106 * exp 2 * LeanLab.ChenExplicit.hSieve s ≤ ε * 106 * exp 2 * exp (-2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have hh2 : ε * 106 * exp 2 * exp (-2) = ε * 106 := by
          rw [mul_assoc, he, mul_one]
        linarith [le_abs_self M0]
  have caiV337_bounds : ∀ (N : ℕ) (he : Even N),
      0 < caiV337 N ∧ caiV337 N ≤ 1 := fun N he =>
     by
      classical
      refine ⟨cai_product_pos306 N he, ?_⟩
      apply Finset.prod_le_one₀
      · intro p hp
        simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hp
        exact sub_nonneg.mpr (caiDensity118_prime N p he hp.2.1 hp.2.2).2.le
      · intro p hp
        simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hp
        linarith [(caiDensity118_prime N p he hp.2.1 hp.2.2).1]
  have z2_below_level337 : ∀ (B : ℝ) (hB : 0 ≤ B),
      ∀ᶠ N : ℕ in atTop, z2 N ≤
          Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) / log ((N : ℝ) ^ (0.95 : ℝ)) ^ B := fun B hB =>
     by
      have hc : (0 : ℝ) < 0.475 - 1 / 3.29 := by norm_num
      have ho := (isLittleO_log_rpow_rpow_atTop B hc).tendsto_div_nhds_zero
      have hev := (ho.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hev, eventually_ge_atTop (3 : ℕ)] with N hN hN3
      simp only [Function.comp_def] at hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      have hLp : 0 < log (N : ℝ) := log_pos hN1
      have hpc : 0 < (N : ℝ) ^ (0.475 - 1 / 3.29 : ℝ) := rpow_pos_of_pos hNp _
      have hlogB : log (N : ℝ) ^ B < (N : ℝ) ^ (0.475 - 1 / 3.29 : ℝ) := by
        have := (div_lt_one hpc).mp hN
        exact this
      have hl95 : 0 < log ((N : ℝ) ^ (0.95 : ℝ)) := by
        rw [log_rpow hNp]; positivity
      have hle : log ((N : ℝ) ^ (0.95 : ℝ)) ^ B ≤ log (N : ℝ) ^ B := by
        apply rpow_le_rpow hl95.le _ hB
        rw [log_rpow hNp]; nlinarith
      have hsq : Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) =
          (N : ℝ) ^ (1 / 3.29 : ℝ) * (N : ℝ) ^ (0.475 - 1 / 3.29 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← rpow_mul hNp.le, ← rpow_add hNp]
        norm_num
      rw [hsq, le_div_iff₀ (rpow_pos_of_pos hl95 B)]
      unfold z2
      have hz : 0 < (N : ℝ) ^ (1 / 3.29 : ℝ) := rpow_pos_of_pos hNp _
      nlinarith [mul_le_mul_of_nonneg_left hle hz.le, mul_lt_mul_of_pos_left hlogB hz]
  have sieve_one_mass_small337 : ∀ (η : ℝ) (hη : 0 < η),
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
          (∑ q ∈ Q1 N, caiRemainder337 N q) ≤
            η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := fun η hη =>
     by
      classical
      obtain ⟨B, hB, K, hK, hbv⟩ := cai_remainder_level118 5 (by norm_num)
      let c : ℝ := η * LeanLab.ChenExplicit.twinC * (0.95 : ℝ) ^ 5
      have hc : 0 < c := by
        dsimp [c]
        exact mul_pos (mul_pos hη LeanLab.ChenExplicit.twinC_pos) (by norm_num)
      have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
        tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      obtain ⟨n0, hn0⟩ := eventually_atTop.mp
        (hlog.eventually (eventually_ge_atTop (max 1 (K / c))))
      obtain ⟨n1, hn1⟩ := eventually_atTop.mp (z2_below_level337 B hB.le)
      refine ⟨max (max n0 n1) 4, fun N hN => ?_⟩
      have hN4 : 4 ≤ N := (le_max_right ..).trans hN
      have hNn0 : n0 ≤ N := (le_max_left ..).trans ((le_max_left ..).trans hN)
      have hNn1 : n1 ≤ N := (le_max_right ..).trans ((le_max_left ..).trans hN)
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hL1 : 1 ≤ log (N : ℝ) := (le_max_left ..).trans (hn0 N hNn0)
      have hLK : K / c ≤ log (N : ℝ) := (le_max_right ..).trans (hn0 N hNn0)
      have hlogp : 0 < log (N : ℝ) := by linarith
      have hKlog : K ≤ c * log N ^ 3 := by
        have hh := (div_le_iff₀ hc).mp hLK
        have hp : log (N : ℝ) ≤ log N ^ 3 := le_self_pow₀ hL1 (by norm_num)
        exact hh.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp hc.le)
      have hsub : (∑ q ∈ Q1 N, caiRemainder337 N q) ≤
          ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
              log ((N : ℝ) ^ (0.95 : ℝ)) ^ B⌋₊).filter (fun d => N.Coprime d),
            caiRemainder337 N d := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨_, hprime, _, hqhi, hcop⟩ :=
            (show q < N + 1 ∧ q.Prime ∧ z1 N ≤ (q : ℝ) ∧ (q : ℝ) < z2 N ∧ q.Coprime N from by
              simpa only [Q1, mem_filter, Finset.mem_range] using hq)
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_lt.le, ?_⟩, hcop.symm⟩
          exact Nat.le_floor (hqhi.le.trans (hn1 N hNn1))
        · intro d _ _
          exact abs_nonneg _
      have hb := hsub.trans (hbv N hN4)
      refine hb.trans ?_
      rw [log_rpow hNp]
      have hC : LeanLab.ChenExplicit.twinC ≤ C N := by
        unfold C
        exact le_mul_of_one_le_right LeanLab.ChenExplicit.twinC_pos.le
          (LeanLab.ChenExplicit.one_le_oddFactor N)
      have hmain : K * (N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N) ^ (5 : ℝ) ≤
          η * (LeanLab.ChenExplicit.twinC * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
        rw [rpow_ofNat, mul_pow]
        apply (div_le_iff₀ (by positivity : 0 < (0.95 : ℝ) ^ 5 * log (N : ℝ) ^ 5)).mpr
        have hh := mul_le_mul_of_nonneg_right hKlog (rpow_pos_of_pos hNp (0.95 : ℝ)).le
        dsimp [c] at hh
        convert hh using 1 <;> field_simp [ne_of_gt hlogp]
      exact hmain.trans (by gcongr)
  have li118_upper337 : ∀ (η : ℝ) (hη : 0 < η),
      ∀ᶠ x : ℝ in atTop, li118 x ≤ (1 + η) * x / log x := fun η hη =>
     by
      set θ : ℝ := min (1 / 2) (η / 4) with hθdef
      have hθ0 : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
      have hθ2 : θ ≤ η / 4 := min_le_right _ _
      have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
      have ho := (isLittleO_log_rpow_rpow_atTop 1 hθ0).tendsto_div_nhds_zero
      have hev := ho.eventually (eventually_lt_nhds
        (show (0 : ℝ) < η / 2 * log 2 by positivity))
      have hy : Tendsto (fun x : ℝ => x ^ (1 - θ)) atTop atTop :=
        tendsto_rpow_atTop (by linarith)
      filter_upwards [hev, eventually_ge_atTop (3 : ℝ), hy.eventually_ge_atTop 2]
        with x hx hx3 hy2
      have hxp : 0 < x := by linarith
      have hlx : 0 < log x := log_pos (by linarith)
      set y : ℝ := x ^ (1 - θ) with hydef
      have hyx : y ≤ x := by
        have := rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
          (show 1 - θ ≤ 1 by linarith)
        simpa using this
      have hly : log y = (1 - θ) * log x := by rw [hydef, log_rpow hxp]
      have hlyp : 0 < log y := by rw [hly]; nlinarith
      have hc (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
          IntervalIntegrable (fun t : ℝ => 1 / log t) MeasureTheory.volume u v := by
        apply ContinuousOn.intervalIntegrable_of_Icc huv
        exact continuousOn_const.div
          (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [ht.1]))
          (fun t ht => ne_of_gt (log_pos (by linarith [ht.1])))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hc 2 y le_rfl hy2) (hc y x hy2 hyx)
      have h1 : (∫ t in (2 : ℝ)..y, 1 / log t) ≤ ∫ _t in (2 : ℝ)..y, 1 / log 2 :=
        intervalIntegral.integral_mono_on hy2 (hc 2 y le_rfl hy2) intervalIntegrable_const
          (fun t ht => one_div_le_one_div_of_le hlog2 (log_le_log (by norm_num) ht.1))
      have h2 : (∫ t in y..x, 1 / log t) ≤ ∫ _t in y..x, 1 / log y :=
        intervalIntegral.integral_mono_on hyx (hc y x hy2 hyx) intervalIntegrable_const
          (fun t ht => one_div_le_one_div_of_le hlyp (log_le_log (by linarith) ht.1))
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
      have hli : li118 x ≤ (y - 2) * (1 / log 2) + (x - y) * (1 / log y) := by
        unfold li118
        rw [← hsplit]
        linarith
      -- tail: y / log 2 ≤ η / 2 * x / log x
      have htail : y * (1 / log 2) ≤ η / 2 * x / log x := by
        have hxθ : 0 < x ^ θ := rpow_pos_of_pos hxp θ
        have hx' : log x / x ^ θ < η / 2 * log 2 := by simpa using hx
        have hyeq : y * x ^ θ = x := by
          rw [hydef, ← rpow_add hxp]; simp
        rw [div_lt_iff₀ hxθ] at hx'
        rw [le_div_iff₀ hlx]
        have : y * (1 / log 2) * log x * log 2 ≤ η / 2 * x * log 2 := by
          have hh : y * log x ≤ y * (η / 2 * log 2 * x ^ θ) :=
            mul_le_mul_of_nonneg_left hx'.le (by positivity)
          have hh2 : y * (η / 2 * log 2 * x ^ θ) = η / 2 * log 2 * x := by
            calc y * (η / 2 * log 2 * x ^ θ) = η / 2 * log 2 * (y * x ^ θ) := by ring
              _ = η / 2 * log 2 * x := by rw [hyeq]
          field_simp
          nlinarith
        nlinarith
      have hmain : (x - y) * (1 / log y) ≤ (1 + η / 2) * x / log x := by
        rw [hly]
        have hθ' : 1 / (1 - θ) ≤ 1 + η / 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have : (x - y) * (1 / ((1 - θ) * log x)) ≤ x * (1 / ((1 - θ) * log x)) :=
          mul_le_mul_of_nonneg_right (by linarith [rpow_pos_of_pos hxp (1 - θ)])
            (by have : 0 < (1 - θ) * log x := by nlinarith
                positivity)
        calc (x - y) * (1 / ((1 - θ) * log x)) ≤ x * (1 / ((1 - θ) * log x)) := this
          _ = (1 / (1 - θ)) * x / log x := by field_simp
          _ ≤ (1 + η / 2) * x / log x := by
            apply div_le_div_of_nonneg_right _ hlx.le
            exact mul_le_mul_of_nonneg_right hθ' hxp.le
      have hy2' : (y - 2) * (1 / log 2) ≤ y * (1 / log 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have : (1 + η / 2) * x / log x + η / 2 * x / log x = (1 + η) * x / log x := by ring
      linarith
  have primeCount_upper337 : ∀ (δ : ℝ) (hδ : 0 < δ),
      ∀ᶠ x : ℝ in atTop, (apCount118 x 1 0 : ℝ) ≤ (1 + δ) * x / log x := fun δ hδ =>
     by
      obtain ⟨B, hB, K, hK, x0, hx0, hbv⟩ := bombieriVinogradov118_proved 3 (by norm_num)
      have hsmall : Tendsto (fun x : ℝ => log x ^ B / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_rpow_atTop B (s := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
      have herr : Tendsto (fun x : ℝ => K / log x ^ 2) atTop (𝓝 0) := by
        have hlog2 : Tendsto (fun x : ℝ => log x ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_atTop
        exact hlog2.const_div_atTop K
      filter_upwards [eventually_ge_atTop x0, hsmall.eventually (eventually_lt_nhds
          (by norm_num : (0 : ℝ) < 1)), herr.eventually (eventually_lt_nhds (half_pos hδ)),
          li118_upper337 (δ / 2) (half_pos hδ)] with x hx hs he hli
      have hx2 : 2 ≤ x := hx0.trans hx
      have hxp : 0 < x := by linarith
      have hlp : 0 < log x := log_pos (by linarith)
      have hpB : 0 < log x ^ B := rpow_pos_of_pos hlp B
      have hpX : 0 < x ^ (1 / 2 : ℝ) := rpow_pos_of_pos hxp _
      have hlevel : 1 ≤ x ^ (1 / 2 : ℝ) / log x ^ B := by
        apply (one_le_div hpB).mpr
        exact (by simpa using (div_lt_iff₀ hpX).mp hs : log x ^ B < x ^ (1 / 2 : ℝ)).le
      have hmem : 1 ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) / log x ^ B⌋₊ :=
        Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hlevel)⟩
      obtain ⟨R, hR, hsum⟩ := hbv x hx
      have hfirst := Finset.single_le_sum (f := R) (fun d hd => (hR d hd).1) hmem
      have hpoint := (hR 1 hmem).2 0 (by norm_num) (by norm_num) x hx2 le_rfl
      norm_num only [Nat.totient_one, Nat.cast_one, div_one] at hpoint
      have habs : |(apCount118 x 1 0 : ℝ) - li118 x| ≤ K * x / log x ^ (3 : ℝ) :=
        hpoint.trans (hfirst.trans hsum)
      have hpi : (apCount118 x 1 0 : ℝ) ≤ li118 x + K * x / log x ^ (3 : ℝ) := by
        linarith [(abs_le.mp habs).2]
      have herror : K * x / log x ^ (3 : ℝ) ≤ δ / 2 * x / log x := by
        rw [rpow_ofNat]
        have hh : K / log x ^ 2 * (x / log x) ≤ δ / 2 * (x / log x) :=
          mul_le_mul_of_nonneg_right he.le (by positivity)
        have e1 : K * x / log x ^ 3 = K / log x ^ 2 * (x / log x) := by
          field_simp
        have e2 : δ / 2 * x / log x = δ / 2 * (x / log x) := by ring
        rw [e1, e2]
        exact hh
      have : (1 + δ / 2) * x / log x + δ / 2 * x / log x = (1 + δ) * x / log x := by ring
      linarith
  have sieveUpper_ge337 : ∀ (s : ℝ) (hs : 0 < s),
      2 * exp eulerMascheroniConstant / s ≤ sieveUpper306 s := fun s hs =>
      div_le_div_of_nonneg_right (sieveStage_bounds306 ⌈s⌉₊ s).1 hs.le
  have limit_arg_range337 : ∀ (N q : ℕ) (hN : 2 ≤ N) (hprime : q.Prime)

    (hqlo : z1 N ≤ (q : ℝ)) (hqhi : (q : ℝ) < z2 N),
      5.225 - 11 * log q / log N ∈ Set.Icc (1.8 : ℝ) 4.3 := fun N q hN hprime hqlo hqhi =>
     by
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
      have hqp : (0 : ℝ) < q := by exact_mod_cast hprime.pos
      have hlo : (1 / 11 : ℝ) ≤ log q / log N := by
        have hh := log_le_log (rpow_pos_of_pos hNp (1 / 11 : ℝ)) hqlo
        rw [log_rpow hNp] at hh
        apply (le_div_iff₀ hLp).mpr
        linarith
      have hhi : log q / log N ≤ (1 / 3.29 : ℝ) := by
        have hh := log_lt_log hqp hqhi
        unfold z2 at hh
        rw [log_rpow hNp] at hh
        apply (div_le_iff₀ hLp).mpr
        linarith
      simp only [mul_div_assoc]
      constructor <;> linarith
  have leaf337_one_main_term : ∀ (δ : ℝ) (hδ : 0 < δ),
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 100000 ∧ ∀ B k : ℝ, 0 < k →
          ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
            (∑ q ∈ Q1 N, upperPhi337 ε (upperParam337 N B k q) *
                (((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiV337 N) ≤
              (sieveOnePrimeSum337 N + δ) * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := fun δ hδ =>
     by
      classical
      set Pa : ℝ := |sieveOneCoefficient337 + 1| + 1 with hPa
      have hPa0 : 0 < Pa := by positivity
      set η : ℝ := min 1 (δ / (15 * Pa)) with hηdef
      have hη0 : 0 < η := lt_min one_pos (by positivity)
      have hη1 : η ≤ 1 := min_le_left _ _
      have hηδ : 15 * η * Pa ≤ δ := by
        have h := min_le_right 1 (δ / (15 * Pa))
        rw [← hηdef, le_div_iff₀ (by positivity)] at h
        linarith
      set m : ℝ := 2 * exp eulerMascheroniConstant / 4.3 with hm
      have hm0 : 0 < m := by positivity
      set ε : ℝ := min (1 / 100000) (η * m / 212) with hεdef
      have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε1 : ε ≤ 1 / 100000 := min_le_left _ _
      have hε2 : ε ≤ η * m / 212 := min_le_right _ _
      refine ⟨ε, hε0, hε1, fun B k hk => ?_⟩
      set G : ℝ := 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) with hG
      have hG0 : 0 < G := by positivity
      obtain ⟨n1, hn1⟩ := upper_q_parameter_uniform337 B k hk (η * m / 2) (by positivity)
      obtain ⟨n2, hn2⟩ := upper_q_param_range337 B k hk
      have hz : ∀ᶠ N : ℕ in atTop, 1 + 1 / η ≤ z1 N :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 11)).comp
          tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
      have hmass := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.95)).comp
        tendsto_natCast_atTop_atTop).eventually (primeCount_upper337 η hη0)
      have hnorm := cai_product_norm_limit306.eventually
        (eventually_le_nhds (show (1 : ℝ) < 1 + η by linarith))
      have hP := leaf337_one_prime_sum.eventually
        (eventually_le_nhds (show sieveOneCoefficient337 < sieveOneCoefficient337 + 1 by linarith))
      have hall : ∀ᶠ N : ℕ in atTop, Even N →
          (∑ q ∈ Q1 N, upperPhi337 ε (upperParam337 N B k q) *
              (((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiV337 N) ≤
            (sieveOnePrimeSum337 N + δ) * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
        filter_upwards [hz, hmass, hnorm, hP, eventually_ge_atTop n1, eventually_ge_atTop n2,
          eventually_ge_atTop (2 : ℕ)] with N hzN hmN hnN hPN hN1 hN2 hN
        intro he
        have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
        have hK : 0 < C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2 := leaf118_scale_pos N hN
        set K0 : ℝ := C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2 with hK0
        obtain ⟨hV0, hV1⟩ := caiV337_bounds N he
        set X : ℝ := (N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N) with hX
        have hA : ((caiSequence118 N).card : ℝ) ≤ (1 + η) * X := by
          rw [card_caiSequence118 N hN]
          have h := hmN
          simp only [Function.comp_def] at h
          rw [log_rpow hNp] at h
          rw [hX, ← mul_div_assoc]
          exact h
        have hid := cai_mainTerm_identity306 N he hN 1
        have hnorm0 : 0 < caiProductNorm306 N := by
          have h1 : 0 ≤ X * caiV337 N := by positivity
          have h2 : (22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) * 1 *
              caiProductNorm306 N) * K0 = 1 * X * caiV337 N := hid
          by_contra hc
          push Not at hc
          have : (22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) * 1 *
              caiProductNorm306 N) * K0 ≤ 0 := by
            apply mul_nonpos_of_nonpos_of_nonneg _ hK.le
            apply mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
          have hXV : 0 < X * caiV337 N := mul_pos (by positivity) hV0
          linarith
        have hAV : ((caiSequence118 N).card : ℝ) * caiV337 N ≤ (1 + η) ^ 2 * G * K0 := by
          have h1 : ((caiSequence118 N).card : ℝ) * caiV337 N ≤ (1 + η) * X * caiV337 N :=
            mul_le_mul_of_nonneg_right hA hV0.le
          have h2 : X * caiV337 N = G * caiProductNorm306 N * K0 := by
            rw [hX, hG, hK0]
            unfold caiV337
            linarith [hid]
          have h3 : G * caiProductNorm306 N * K0 ≤ G * (1 + η) * K0 := by
            apply mul_le_mul_of_nonneg_right _ hK.le
            exact mul_le_mul_of_nonneg_left hnN hG0.le
          calc ((caiSequence118 N).card : ℝ) * caiV337 N ≤ (1 + η) * (X * caiV337 N) := by
                linarith
            _ = (1 + η) * (G * caiProductNorm306 N * K0) := by rw [h2]
            _ ≤ (1 + η) * (G * (1 + η) * K0) := mul_le_mul_of_nonneg_left h3 (by linarith)
            _ = (1 + η) ^ 2 * G * K0 := by ring
        -- termwise bound
        have hterm : ∀ q ∈ Q1 N, upperPhi337 ε (upperParam337 N B k q) *
            (((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiV337 N ≤
            ((1 + η) ^ 4 * K0) * (G * (sieveUpper306 (5.225 - 11 * log q / log N) / q)) := by
          intro q hq
          obtain ⟨_, hprime, hqlo, hqhi, hcopq⟩ :=
            (show q < N + 1 ∧ q.Prime ∧ z1 N ≤ (q : ℝ) ∧ (q : ℝ) < z2 N ∧ q.Coprime N from by
              simpa only [Q1, mem_filter, Finset.mem_range] using hq)
          have hqp : (0 : ℝ) < q := by exact_mod_cast hprime.pos
          have ht := limit_arg_range337 N q hN hprime hqlo hqhi
          set t : ℝ := 5.225 - 11 * log q / log N with htdef
          have hFt : m ≤ sieveUpper306 t := by
            have h := sieveUpper_ge337 t (by linarith [ht.1])
            refine le_trans ?_ h
            exact div_le_div_of_nonneg_left (by positivity) (by linarith [ht.1]) ht.2
          have hsr := hn2 N hN2 q hq
          have hu := hn1 N hN1 q hq
          have hs_eq : log (((N : ℝ) ^ (0.95 / 2 : ℝ) / log N ^ B) / (k * q)) / log (z1 N) =
              upperParam337 N B k q := rfl
          rw [hs_eq] at hu
          obtain ⟨hh0, hh1⟩ := hSieve_bounds337 (upperParam337 N B k q)
          have hphi : upperPhi337 ε (upperParam337 N B k q) ≤ (1 + η) * sieveUpper306 t := by
            unfold upperPhi337
            have he2 : ε * 106 * exp 2 * LeanLab.ChenExplicit.hSieve (upperParam337 N B k q)
                ≤ ε * 106 := by
              have h := mul_le_mul_of_nonneg_left hh1 (show 0 ≤ ε * 106 * exp 2 by positivity)
              have he : exp 2 * exp (-2) = 1 := by rw [← exp_add]; norm_num
              calc _ ≤ ε * 106 * exp 2 * exp (-2) := h
                _ = ε * 106 := by rw [mul_assoc, he, mul_one]
            have hF : sieveUpper306 (upperParam337 N B k q) - sieveUpper306 t ≤ η * m / 2 :=
              (abs_le.mp hu).2
            have hηF := mul_le_mul_of_nonneg_left hFt hη0.le
            have hε3 : ε * 106 ≤ η * m / 2 := by linarith
            nlinarith
          have hphi0 : 0 ≤ upperPhi337 ε (upperParam337 N B k q) :=
            ((upper_phi_bound337 ε hε0.le).choose_spec.2 _ hsr).1
          have hg : caiDensity118 q ≤ (1 + η) / q := by
            change 1 / (Nat.totient q : ℝ) ≤ _
            rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one]
            have hq1 : 1 + 1 / η ≤ (q : ℝ) := hzN.trans hqlo
            have hqm : 0 < (q : ℝ) - 1 := by
              have : 0 < 1 / η := by positivity
              linarith
            rw [div_le_div_iff₀ hqm hqp]
            have : 1 + η ≤ η * q := by
              have h := mul_le_mul_of_nonneg_left hq1 hη0.le
              rw [mul_add, mul_one_div_cancel hη0.ne'] at h
              linarith
            have hexp : (1 + η) * ((q : ℝ) - 1) = q + η * q - 1 - η := by ring
            rw [hexp]
            linarith
          have hg0 : 0 ≤ caiDensity118 q := (caiDensity118_prime N q he hprime hcopq).1
          have hFt0 : 0 ≤ sieveUpper306 t := le_trans hm0.le hFt
          calc upperPhi337 ε (upperParam337 N B k q) *
                (((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiV337 N
              = upperPhi337 ε (upperParam337 N B k q) * caiDensity118 q *
                (((caiSequence118 N).card : ℝ) * caiV337 N) := by ring
            _ ≤ ((1 + η) * sieveUpper306 t) * ((1 + η) / q) * ((1 + η) ^ 2 * G * K0) := by
              apply mul_le_mul (mul_le_mul hphi hg hg0 (by positivity)) hAV
                (mul_nonneg (Nat.cast_nonneg _) hV0.le) (by positivity)
            _ = ((1 + η) ^ 4 * K0) * (G * (sieveUpper306 t / q)) := by
              field_simp
        -- the prime sum dominates
        have hsub : (∑ q ∈ Q1 N, G * (sieveUpper306 (5.225 - 11 * log q / log N) / q)) ≤
            sieveOnePrimeSum337 N := by
          unfold sieveOnePrimeSum337
          rw [show (5.5 : ℝ) * 0.95 = 5.225 by norm_num]
          have hGe : 22 * exp (-eulerMascheroniConstant) / 0.95 = G := by rw [hG]; ring
          rw [hGe, ← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ hG0.le
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            obtain ⟨hlt, hprime, hqlo, hqhi, _⟩ :=
              (show q < N + 1 ∧ q.Prime ∧ z1 N ≤ (q : ℝ) ∧ (q : ℝ) < z2 N ∧ q.Coprime N from by
                simpa only [Q1, mem_filter, Finset.mem_range] using hq)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hprime, hqlo, hqhi⟩
          · intro q hq _
            obtain ⟨_, hprime, hqlo, hqhi⟩ := Finset.mem_filter.mp hq
            have ht := limit_arg_range337 N q hN hprime hqlo hqhi
            exact div_nonneg (sieveUpper_pos306 _ (by linarith [ht.1])).le (Nat.cast_nonneg _)
        have hP0 : 0 ≤ sieveOnePrimeSum337 N := by
          unfold sieveOnePrimeSum337
          rw [show (5.5 : ℝ) * 0.95 = 5.225 by norm_num]
          apply mul_nonneg (by positivity)
          apply Finset.sum_nonneg
          intro q hq
          obtain ⟨_, hprime, hqlo, hqhi⟩ := Finset.mem_filter.mp hq
          have ht := limit_arg_range337 N q hN hprime hqlo hqhi
          exact div_nonneg (sieveUpper_pos306 _ (by linarith [ht.1])).le (Nat.cast_nonneg _)
        have hPle : sieveOnePrimeSum337 N ≤ Pa := by
          have := le_abs_self (sieveOneCoefficient337 + 1)
          linarith
        have hsum := Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at hsum
        have q2 : η ^ 2 ≤ η := by nlinarith
        have q3 : η ^ 3 ≤ η := by
          have : η ^ 3 = η ^ 2 * η := by ring
          nlinarith [pow_pos hη0 2]
        have q4 : η ^ 4 ≤ η := by
          have : η ^ 4 = η ^ 3 * η := by ring
          nlinarith [pow_pos hη0 3]
        have hpow : (1 + η) ^ 4 ≤ 1 + 15 * η := by
          have : (1 + η) ^ 4 = 1 + 4 * η + 6 * η ^ 2 + 4 * η ^ 3 + η ^ 4 := by ring
          linarith
        have h1 : ((1 + η) ^ 4 * K0) *
            (∑ q ∈ Q1 N, G * (sieveUpper306 (5.225 - 11 * log q / log N) / q)) ≤
            ((1 + η) ^ 4 * K0) * sieveOnePrimeSum337 N :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
        have h2 : ((1 + η) ^ 4 * K0) * sieveOnePrimeSum337 N ≤
            (sieveOnePrimeSum337 N + δ) * K0 := by
          have h3 : (1 + η) ^ 4 * sieveOnePrimeSum337 N ≤ sieveOnePrimeSum337 N + δ := by
            nlinarith [mul_le_mul_of_nonneg_right hpow hP0, mul_le_mul_of_nonneg_left hPle hη0.le]
          nlinarith
        linarith
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp hall
      exact ⟨N0, fun N he hN => hN0 N hN he⟩
  have level_cut337 : ∀ (N : ℕ) (hN : 2 ≤ N) (B k : ℝ) (hB : 0 ≤ B) (hk : 0 < k)

    (q : ℕ) (hq : 0 < q) (x : ℝ) (hx : x ≤ k * upperLevel337 N B k q),
      (q : ℝ) * x ≤ Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) / log ((N : ℝ) ^ (0.95 : ℝ)) ^ B := fun N hN B k hB hk q hq x hx =>
     by
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
      have hqp : (0 : ℝ) < q := by exact_mod_cast hq
      have hl95 : 0 < log ((N : ℝ) ^ (0.95 : ℝ)) := by
        rw [log_rpow hNp]; positivity
      have hle : log ((N : ℝ) ^ (0.95 : ℝ)) ^ B ≤ log (N : ℝ) ^ B := by
        apply rpow_le_rpow hl95.le _ hB
        rw [log_rpow hNp]; nlinarith
      have hid : (q : ℝ) * (k * upperLevel337 N B k q) = (N : ℝ) ^ (0.95 / 2 : ℝ) / log N ^ B := by
        unfold upperLevel337
        field_simp
      have hsq : Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) = (N : ℝ) ^ (0.95 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← rpow_mul hNp.le]
        norm_num
      calc (q : ℝ) * x ≤ (q : ℝ) * (k * upperLevel337 N B k q) :=
            mul_le_mul_of_nonneg_left hx hqp.le
        _ = (N : ℝ) ^ (0.95 / 2 : ℝ) / log N ^ B := hid
        _ ≤ _ := by
            rw [hsq]
            exact div_le_div_of_nonneg_left (rpow_pos_of_pos hNp _).le
              (rpow_pos_of_pos hl95 B) hle
  have leaf337_one_sieve :
      ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
          (S1 N 0.95 : ℝ) ≤ (sieveOnePrimeSum337 N + δ) *
            (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) :=
     by
      classical
      intro δ hδ
      obtain ⟨ε, hε, hεmax, hmainε⟩ := leaf337_one_main_term (δ / 3) (by positivity)
      obtain ⟨w, hw, hupper⟩ := cai_upper_q_finite306 ε hε hεmax
      obtain ⟨M, hM0, hM⟩ := upper_phi_bound337 ε hε.le
      have hk0 : 0 ≤ ∏ p ∈ oddSievePrimes306 w, (p : ℝ) :=
        Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
      have hk : 0 < 1 + ∏ p ∈ oddSievePrimes306 w, (p : ℝ) := by linarith
      obtain ⟨B, hB, nR, hR⟩ := sieve_one_recenter_small337 (δ / 3) (by positivity)
      obtain ⟨nM, hmain⟩ := hmainε B (1 + ∏ p ∈ oddSievePrimes306 w, (p : ℝ)) hk
      obtain ⟨nP, hP⟩ := upper_q_param_range337 B (1 + ∏ p ∈ oddSievePrimes306 w, (p : ℝ)) hk
      obtain ⟨nD, hD⟩ := sieve_one_mass_small337 (δ / 3 / (M + 1)) (by positivity)
      obtain ⟨nz, hz⟩ := eventually_atTop.mp
        (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 11)).comp
          tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop w))
      refine ⟨max (max (max nR nM) (max nP nD)) (max nz 2), fun N he hN => ?_⟩
      simp only [max_le_iff] at hN
      obtain ⟨⟨⟨hNR, hNM⟩, hNP, hND⟩, hNz, hN2⟩ := hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
      have hz1 : 1 < z1 N := by
        unfold z1
        exact one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) (by norm_num)
      have hK : 0 < C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2 := leaf118_scale_pos N hN2
      obtain ⟨hV0, hV1⟩ := caiV337_bounds N he
      have hwz : w < z1 N := by
        have := hz N hNz
        simpa only [Function.comp_def, z1] using this
      let Qw : Finset ℕ := LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} w
      let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
      let kk : ℝ := 1 + ∏ p ∈ oddSievePrimes306 w, (p : ℝ)
      let f : ℕ × ℕ → ℝ := fun b =>
        |((((caiSequence118 N).filter (fun a => b.1 ∣ a)).filter (fun a => b.2 ∣ a)).card : ℝ) -
          (((caiSequence118 N).filter (fun a => b.1 ∣ a)).card : ℝ) * caiDensity118 b.2|
      let Rq : ℕ → ℝ := fun q => ∑ d ∈ PP.divisors.filter
          (fun d : ℕ => (d : ℝ) < (∏ p ∈ Qw, (p : ℝ)) * upperLevel337 N B kk q), f (q, d)
      have hQw : (∏ p ∈ Qw, (p : ℝ)) ≤ kk := by
        have := sieve_exceptional_product306 w {p : ℕ | p.Prime ∧ p.Coprime N}
          (fun p hp => cai_primes_odd306 N p he hp.1 hp.2)
        dsimp only [kk, Qw]
        linarith
      have hper : ∀ q ∈ Q1 N, ((Asift N 0.95 q).card : ℝ) ≤
          upperPhi337 ε (upperParam337 N B kk q) *
              (((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiV337 N +
            M * caiRemainder337 N q + Rq q := by
        intro q hq
        have hqprime : q.Prime := (Finset.mem_filter.mp hq).2.1
        have hqp : (0 : ℝ) < q := by exact_mod_cast hqprime.pos
        have hrange := hP N hNP q hq
        have hDpos : 0 < upperLevel337 N B kk q := by
          unfold upperLevel337
          exact div_pos (div_pos (rpow_pos_of_pos hNp _) (rpow_pos_of_pos hLp _)) (mul_pos hk hqp)
        have hlev : z1 N ≤ upperLevel337 N B kk q := by
          have h1 : 1 ≤ upperParam337 N B kk q := by linarith [hrange.1]
          unfold upperParam337 at h1
          have hlz : 0 < log (z1 N) := log_pos hz1
          rw [le_div_iff₀ hlz, one_mul] at h1
          exact (log_le_log_iff (by linarith) hDpos).mp h1
        have hu := hupper N he hwz q (upperLevel337 N B kk q) hlev
        obtain ⟨hφ0, hφM⟩ := hM _ hrange
        have hr : (((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) ≤
            ((caiSequence118 N).card : ℝ) * caiDensity118 q + caiRemainder337 N q := by
          unfold caiRemainder337
          have := le_abs_self ((((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) -
            ((caiSequence118 N).card : ℝ) * caiDensity118 q)
          linarith
        have hφV : upperPhi337 ε (upperParam337 N B kk q) * caiV337 N ≤ M := by nlinarith
        have hrem0 : 0 ≤ caiRemainder337 N q := abs_nonneg _
        change ((Asift N 0.95 q).card : ℝ) ≤ upperPhi337 ε (upperParam337 N B kk q) *
          (((caiSequence118 N).filter (fun a => q ∣ a)).card : ℝ) * caiV337 N + Rq q at hu
        nlinarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hφ0 hV0.le),
          mul_le_mul_of_nonneg_right hφV hrem0]
      have hsum : (S1 N 0.95 : ℝ) ≤ ∑ q ∈ Q1 N,
          (upperPhi337 ε (upperParam337 N B kk q) *
              (((caiSequence118 N).card : ℝ) * caiDensity118 q) * caiV337 N +
            M * caiRemainder337 N q + Rq q) := by
        unfold S1
        push_cast
        exact Finset.sum_le_sum hper
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      -- the recentered remainder
      let T : Finset (ℕ × ℕ) := ((Q1 N) ×ˢ PP.divisors).filter
        (fun b : ℕ × ℕ => (b.2 : ℝ) < (∏ p ∈ Qw, (p : ℝ)) * upperLevel337 N B kk b.1)
      have hT : ∑ q ∈ Q1 N, Rq q = ∑ b ∈ T, f b := by
        simp only [T, Rq, Finset.sum_filter, Finset.sum_product]
      have hcN : N.Coprime PP := Nat.coprime_prod_right_iff.mpr (fun p hp => by
        simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hp
        exact hp.2.2.symm)
      have hRT := hR N hNR (z1 N) T (by
        intro b hb
        obtain ⟨hbprod, hblt⟩ := Finset.mem_filter.mp hb
        obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hbprod
        obtain ⟨_, hprime, hqlo, _, hcop⟩ :=
          (show b.1 < N + 1 ∧ b.1.Prime ∧ z1 N ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) < z2 N ∧
              b.1.Coprime N from by simpa only [Q1, mem_filter, Finset.mem_range] using hb1)
        have hd0 := Nat.pos_of_mem_divisors hb2
        have hdvd := (Nat.mem_divisors.mp hb2).1
        refine ⟨hprime, hqlo, hd0, ?_, ?_, ?_⟩
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpPP := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
          obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpPP
          simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter,
            Finset.mem_range] at hr
          have hreq : p = r := (Nat.prime_dvd_prime_iff_eq hpp hr.2.1).mp hpr
          have hrlt : r < ⌈z1 N⌉₊ := hr.1
          rw [hreq]
          exact Nat.lt_ceil.mp hrlt
        · apply Nat.le_floor
          push_cast
          apply level_cut337 N hN2 B kk hB.le hk b.1 hprime.pos
          have hDpos : 0 < upperLevel337 N B kk b.1 := by
            unfold upperLevel337
            exact div_pos (div_pos (rpow_pos_of_pos hNp _) (rpow_pos_of_pos hLp _))
              (mul_pos hk (by exact_mod_cast hprime.pos))
          nlinarith [mul_le_mul_of_nonneg_right hQw hDpos.le]
        · exact Nat.Coprime.mul_right hcop.symm (hcN.coprime_dvd_right hdvd))
      have hRsum : ∑ q ∈ Q1 N, Rq q ≤ δ / 3 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
        rw [hT]
        exact hRT
      have hmainN := hmain N he hNM
      have hDN := hD N hND
      have hfrac : M * (δ / 3 / (M + 1)) ≤ δ / 3 := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith
      have hMY : M * ∑ q ∈ Q1 N, caiRemainder337 N q ≤
          δ / 3 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
        calc M * ∑ q ∈ Q1 N, caiRemainder337 N q ≤
              M * (δ / 3 / (M + 1) * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2)) :=
            mul_le_mul_of_nonneg_left hDN hM0
          _ = (M * (δ / 3 / (M + 1))) * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hK.le
      nlinarith [hsum, hmainN, hRsum, hMY]
  have sieve_one_supply337 :
      ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
          (S1 N 0.95 : ℝ) ≤
            18.7347 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) :=
     by
      refine sieve_upper_of_limit337 (fun N => (S1 N 0.95 : ℝ)) sieveOnePrimeSum337
        sieveOneCoefficient337 18.7347 ?_ leaf337_one_prime_sum leaf337_one_sieve
      have h : sieveOneCoefficient337 ≤ 18.73465 := eq47_margin118
      linarith
  exact sieve_one_supply337

set_option maxHeartbeats 200000
set_option maxRecDepth 1000

/-- LEAF. Page 604 display 4.14, including its sufficiently large threshold.
External inputs: Iwaniec's linear sieve, Wu 1993, Quart. J. Math. 44,
pages 109 to 128, and Huxley's short interval prime number theorem in display 4.13.
The integral constant alone is already proved in Integral414. -/
theorem leaf118_sieve_two :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S2 N 0.95 : ℝ) ≤
        6.8086 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  -- PROVED from Split118SieveTwo.leaf118_sieve_two_split118Two (same statement,
  -- Conditional on leaf118Two_linear_sieve / leaf118Two_remainder / leaf118Two_huxley,
  -- the Iwaniec linear sieve / Wu mean value / Huxley short-interval walls).
  exact leaf118_sieve_two_split118Two

/-- LEAF. Page 604 display 4.15, including its sufficiently large threshold.
External inputs: the same switching, linear sieve, Wu mean value theorem and
Huxley short interval theorem as display 4.14.
The integral constant alone is already proved in Integrals. -/
theorem leaf118_sieve_three :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S3 N 0.95 : ℝ) ≤
        0.1564 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  -- ATTEMPT three 4: Linear sieve, Wu and Huxley unformalized.
  sorry

/-- The strict lower coefficient reserve is available for the constructed global functions.
Cai page 601 equation 4.4. No sieve count estimate is asserted here. -/
theorem explicit_lower_epsilon306 :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 100000 ∧
      12.9897 < 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
        (sieveLower306 5.225 - ε * 107 * exp 2 * LeanLab.ChenExplicit.hSieve 5.225) := by
  exact explicit_lower_epsilon118 sieveUpper306 sieveLower306 sieveFns306

/-- The actual finite lower sieve has only the cited Theorem 6 as an analytic input.
The dimension cutoff is supplied uniformly and every Q times D remainder is retained.
Cai page 601 before equation 4.4. CONDITIONAL ON leaf306_theorem6.
The final mass and remainder limits needed by leaf118_sieve_lower are separate obligations. -/
theorem cai_lower_finite306 (ε : ℝ) (hε : 0 < ε) (hεmax : ε ≤ 1 / 100000) :
    ∃ w : ℝ, 3 ≤ w ∧ ∀ N : ℕ, Even N → 2 ≤ N → w < z1 N →
      ∀ D : ℝ, (z1 N) ^ 2 ≤ D →
      let Q : Finset ℕ := LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} w
      let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
      let s : ℝ := log D / log (z1 N)
      (sieveLower306 s - ε * 107 * exp 2 * LeanLab.ChenExplicit.hSieve s) *
        ((caiSequence118 N).card : ℝ) *
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
            {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), (1 - caiDensity118 p)) -
        (∑ d ∈ PP.divisors.filter (fun d : ℕ => (d : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D),
          |(((caiSequence118 N).filter (fun n : ℕ => d ∣ n)).card : ℝ) -
            ((caiSequence118 N).card : ℝ) * caiDensity118 d|) - (N.primeFactors.card : ℝ) ≤
          (Ssift N 0.95 : ℝ) := by
  classical
  obtain ⟨w, hw, hd⟩ := cai_dimension306 ε hε
  refine ⟨w, hw, fun N he hN hwz D hD => ?_⟩
  have hQ : ∀ q ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} w, q.Prime ∧ q.Coprime N :=
    fun q hq => by
      simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hq
      exact hq.2
  have hl := cai_lower_of_theorem6_118 leaf306_theorem6 sieveUpper306 sieveLower306
    sieveFns306 N he (by linarith) ε hε hεmax _ hQ (hd N he hwz) D hD
  have hc := asift_one_card_le118 N 0.95 (by omega)
  have hcr : ((Asift N 0.95 1).card : ℝ) ≤
      (Ssift N 0.95 : ℝ) + (N.primeFactors.card : ℝ) := by exact_mod_cast hc
  dsimp only at hl ⊢
  linarith

#print axioms cai_primes_odd306
#print axioms cai_dimension306
#print axioms linear_sieve_formulas306
#print axioms explicit_lower_epsilon306
#print axioms cai_mertens_normalization306
#print axioms cai_lower_finite306

#print axioms cai_sifted_q_card306

#print axioms cai_upper_q_finite306

/-- The exact Q times D remainder is negligible at a level reduced by one fixed factor.
Cai page 601 equation 4.2 and Theorem 6 page 5 equation 10.
The fixed factor bounds all exceptional products uniformly in N. -/
theorem cai_remainder_small306 (w : ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      let Q : Finset ℕ := LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} w
      let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
      let L : ℝ := Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
        log ((N : ℝ) ^ (0.95 : ℝ)) ^ B
      let D : ℝ := L / (1 + ∏ p ∈ oddSievePrimes306 w, (p : ℝ))
      (∑ d ∈ PP.divisors.filter (fun d : ℕ => (d : ℝ) < (∏ p ∈ Q, (p : ℝ)) * D),
        |(((caiSequence118 N).filter (fun n : ℕ => d ∣ n)).card : ℝ) -
          ((caiSequence118 N).card : ℝ) * caiDensity118 d|) ≤
        η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  classical
  obtain ⟨B, hB, K, hK, hbv⟩ := cai_remainder_level118 5 (by norm_num)
  let c : ℝ := η * LeanLab.ChenExplicit.twinC * (0.95 : ℝ) ^ 5
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (mul_pos hη LeanLab.ChenExplicit.twinC_pos) (by norm_num)
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (hlog.eventually (eventually_ge_atTop (max 1 (K / c))))
  refine ⟨B, hB, max n0 4, fun N he hN => ?_⟩
  have hN4 : 4 ≤ N := (le_max_right ..).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ log (N : ℝ) := (le_max_left ..).trans (hn0 N ((le_max_left ..).trans hN))
  have hLK : K / c ≤ log (N : ℝ) :=
    (le_max_right ..).trans (hn0 N ((le_max_left ..).trans hN))
  have hlogp : 0 < log (N : ℝ) := by linarith
  have hKlog : K ≤ c * log N ^ 3 := by
    have hh := (div_le_iff₀ hc).mp hLK
    have hp : log (N : ℝ) ≤ log N ^ 3 := le_self_pow₀ hL1 (by norm_num)
    exact hh.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp hc.le)
  let M : ℝ := ∏ p ∈ oddSievePrimes306 w, (p : ℝ)
  let L : ℝ := Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
    log ((N : ℝ) ^ (0.95 : ℝ)) ^ B
  have hM : 0 ≤ M := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hL : 0 ≤ L := by
    dsimp [L]
    rw [log_rpow hNp]
    exact div_nonneg (sqrt_nonneg _) (rpow_pos_of_pos (mul_pos (by norm_num) hlogp) B).le
  have hD : 0 ≤ L / (1 + M) := div_nonneg hL (by linarith)
  have hQ := sieve_exceptional_product306 w
    {p : ℕ | p.Prime ∧ p.Coprime N}
    (fun p hp => cai_primes_odd306 N p he hp.1 hp.2)
  have hcut : (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} w, (p : ℝ)) * (L / (1 + M)) ≤ L := by
    calc
      _ ≤ M * (L / (1 + M)) := mul_le_mul_of_nonneg_right hQ hD
      _ ≤ L := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1 + M)]
        nlinarith
  have hs := sieve_divisor_remainder306 N
    {p : ℕ | p.Prime ∧ p.Coprime N} (fun p hp => hp.2) (z1 N)
    (LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} w)
    (L / (1 + M)) L hcut
    (fun d => |(((caiSequence118 N).filter (fun n : ℕ => d ∣ n)).card : ℝ) -
      ((caiSequence118 N).card : ℝ) * caiDensity118 d|) (fun _ => abs_nonneg _)
  have hb := hs.trans (hbv N hN4)
  dsimp only at hb ⊢
  refine hb.trans ?_
  rw [log_rpow hNp]
  have hC : LeanLab.ChenExplicit.twinC ≤ C N := by
    unfold C
    exact le_mul_of_one_le_right LeanLab.ChenExplicit.twinC_pos.le
      (LeanLab.ChenExplicit.one_le_oddFactor N)
  have hmain : K * (N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N) ^ (5 : ℝ) ≤
      η * (LeanLab.ChenExplicit.twinC * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
    rw [rpow_ofNat, mul_pow]
    apply (div_le_iff₀ (by positivity : 0 < (0.95 : ℝ) ^ 5 * log (N : ℝ) ^ 5)).mpr
    have hh := mul_le_mul_of_nonneg_right hKlog (rpow_pos_of_pos hNp (0.95 : ℝ)).le
    dsimp [c] at hh
    convert hh using 1 <;> field_simp [ne_of_gt hlogp]
  exact hmain.trans (by gcongr)

#print axioms cai_remainder_small306

/-- The elementary lower bound for the logarithmic integral used in the lower sieve mass.
Cai page 601 equation 4.4. -/
theorem li118_lower306 (x : ℝ) (hx : 2 ≤ x) :
    (x - 2) / log x ≤ li118 x := by
  have hc : ContinuousOn (fun t : ℝ => 1 / log t) (Icc 2 x) := by
    apply continuousOn_const.div
    · exact continuousOn_id.log (fun t ht => by dsimp; linarith [ht.1])
    · intro t ht
      exact ne_of_gt (log_pos (by linarith [ht.1]))
  have hi := integral_mono_on (μ := MeasureTheory.volume) hx (intervalIntegrable_const (c := 1 / log x))
    (hc.intervalIntegrable_of_Icc hx) (fun t ht =>
      one_div_le_one_div_of_le (log_pos (by linarith [ht.1]))
        (log_le_log (by linarith [ht.1]) ht.2))
  calc
    _ = ∫ _t in (2 : ℝ)..x, 1 / log x := by
      simp only [integral_const, smul_eq_mul]
      ring
    _ ≤ _ := hi
#print axioms li118_lower306

/-- The actual inclusive prime mass has the elementary asymptotic lower bound.
Cai page 601 before equation 4.4, derived from the proved continuous Li distribution theorem. -/
theorem primeCount_lower306 (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1 - δ) * x / log x ≤ (apCount118 x 1 0 : ℝ) := by
  obtain ⟨B, hB, K, hK, x0, hx0, hbv⟩ := bombieriVinogradov118_proved 3 (by norm_num)
  have hsmall : Tendsto (fun x : ℝ => log x ^ B / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop B (s := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  have herr : Tendsto (fun x : ℝ => 2 / x + K / log x ^ 2) atTop (𝓝 0) := by
    have hlog2 : Tendsto (fun x : ℝ => log x ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_atTop
    simpa using (tendsto_id.const_div_atTop (2 : ℝ)).add (hlog2.const_div_atTop K)
  filter_upwards [eventually_ge_atTop x0, hsmall.eventually (eventually_lt_nhds
      (by norm_num : (0 : ℝ) < 1)), herr.eventually (eventually_lt_nhds hδ)] with x hx hs he
  have hx2 : 2 ≤ x := hx0.trans hx
  have hxp : 0 < x := by linarith
  have hlp : 0 < log x := log_pos (by linarith)
  have hpB : 0 < log x ^ B := rpow_pos_of_pos hlp B
  have hpX : 0 < x ^ (1 / 2 : ℝ) := rpow_pos_of_pos hxp _
  have hlevel : 1 ≤ x ^ (1 / 2 : ℝ) / log x ^ B := by
    apply (one_le_div hpB).mpr
    exact (by simpa using (div_lt_iff₀ hpX).mp hs : log x ^ B < x ^ (1 / 2 : ℝ)).le
  have hmem : 1 ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) / log x ^ B⌋₊ :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hlevel)⟩
  obtain ⟨R, hR, hsum⟩ := hbv x hx
  have hfirst := Finset.single_le_sum (f := R) (fun d hd => (hR d hd).1) hmem
  have hpoint := (hR 1 hmem).2 0 (by norm_num) (by norm_num) x hx2 le_rfl
  norm_num only [Nat.totient_one, Nat.cast_one, div_one] at hpoint
  have habs : |(apCount118 x 1 0 : ℝ) - li118 x| ≤ K * x / log x ^ (3 : ℝ) :=
    hpoint.trans (hfirst.trans hsum)
  have hlower := li118_lower306 x hx2
  have hpi : li118 x - K * x / log x ^ (3 : ℝ) ≤ (apCount118 x 1 0 : ℝ) := by
    linarith [(abs_le.mp habs).1]
  have halg : (1 - δ) * x / log x ≤ (x - 2) / log x - K * x / log x ^ (3 : ℝ) := by
    rw [rpow_ofNat, div_le_iff₀ hlp]
    have herror : 2 + K * x / log x ^ 2 ≤ δ * x := by
      have hh := mul_le_mul_of_nonneg_right he.le hxp.le
      have heq : (2 / x + K / log x ^ 2) * x = 2 + K * x / log x ^ 2 := by
        field_simp [hxp.ne', hlp.ne']
      rw [heq] at hh
      exact hh
    have heq : ((x - 2) / log x - K * x / log x ^ 3) * log x =
        x - 2 - K * x / log x ^ 2 := by
      field_simp [hlp.ne']
    rw [heq]
    linarith
  exact halg.trans (by linarith)
#print axioms primeCount_lower306

/-- The prime divisor loss is negligible relative to the final scale.
Cai page 601 equations 4.1 and 4.4. -/
theorem cai_primeFactors_small306 (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N.primeFactors.card : ℝ) ≤ η * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) := by
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hc : 0 < η * LeanLab.ChenExplicit.twinC * log 2 :=
    mul_pos (mul_pos hη LeanLab.ChenExplicit.twinC_pos) h2
  have ho : (fun N : ℕ => log (N : ℝ) ^ 3) =o[atTop]
      (fun N : ℕ => (N : ℝ) ^ (0.95 : ℝ)) := by
    simpa only [Function.comp_def, rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (s := 0.95) (by norm_num)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (ho.bound hc)
  refine ⟨max n0 2, fun N hN => ?_⟩
  have hn2 : 2 ≤ N := (le_max_right ..).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hb := hn0 N ((le_max_left ..).trans hN)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_pos (rpow_pos_of_pos hNp _)] at hb
  have hcard := LeanLab.HeathBrown1985.card_primeFactors_mul_log_two_le N (by omega)
  have hh := mul_le_mul_of_nonneg_right hcard (sq_nonneg (log (N : ℝ)))
  have hsmall : (N.primeFactors.card : ℝ) * log N ^ 2 ≤
      η * LeanLab.ChenExplicit.twinC * (N : ℝ) ^ (0.95 : ℝ) := by
    apply (mul_le_mul_iff_right₀ h2).mp
    nlinarith only [hh, hb]
  have hC : LeanLab.ChenExplicit.twinC ≤ C N := by
    unfold C
    exact le_mul_of_one_le_right LeanLab.ChenExplicit.twinC_pos.le
      (LeanLab.ChenExplicit.one_le_oddFactor N)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos hLp)).mpr
  calc
    _ ≤ η * LeanLab.ChenExplicit.twinC * (N : ℝ) ^ (0.95 : ℝ) := hsmall
    _ = η * (LeanLab.ChenExplicit.twinC * (N : ℝ) ^ (0.95 : ℝ)) := by ring
    _ ≤ η * (C N * (N : ℝ) ^ (0.95 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hC (rpow_pos_of_pos hNp (0.95 : ℝ)).le) hη.le
#print axioms cai_primeFactors_small306

/-- Reducing the distribution level by a fixed positive factor preserves the sieve parameter limit.
Cai page 601 before equation 4.4 and BJS page 5 equation 10. -/
theorem cai_parameter_limit306 (B q : ℝ) (hq : 0 < q) :
    Tendsto (fun N : ℕ =>
      log (Real.sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
        (q * log ((N : ℝ) ^ (0.95 : ℝ)) ^ B)) / log (z1 N)) atTop (𝓝 5.225) := by
  have hlogZ : Tendsto (fun N : ℕ => log (z1 N)) atTop atTop :=
    tendsto_log_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 11)).comp
      tendsto_natCast_atTop_atTop)
  have hq' : 0 < q * (0.95 : ℝ) ^ B := mul_pos hq (rpow_pos_of_pos (by norm_num) B)
  have hh := (sieve_parameter_limit118 B).sub (hlogZ.const_div_atTop (log (q * (0.95 : ℝ) ^ B)))
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsqrt : sqrt ((N : ℝ) ^ (0.95 : ℝ)) = (N : ℝ) ^ (0.95 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul hNp.le]
    norm_num
  have hlogpow : log ((N : ℝ) ^ (0.95 : ℝ)) ^ B = (0.95 : ℝ) ^ B * log N ^ B := by
    rw [log_rpow hNp, mul_rpow (by norm_num : (0 : ℝ) ≤ 0.95) hLp.le]
  have hD : sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
      (q * log ((N : ℝ) ^ (0.95 : ℝ)) ^ B) =
      ((N : ℝ) ^ (0.95 / 2 : ℝ) / log N ^ B) / (q * (0.95 : ℝ) ^ B) := by
    rw [hsqrt, hlogpow]
    ring
  rw [hD, log_div (div_pos (rpow_pos_of_pos hNp _) (rpow_pos_of_pos hLp B)).ne' hq'.ne']
  dsimp only [z1]
  ring
#print axioms cai_parameter_limit306

#print axioms cai_product_eq306

#print axioms cai_product_norm_limit306
#print axioms cai_product_pos306
#print axioms cai_mainTerm_identity306

/-- The reduced distribution level eventually exceeds the square of the sieve cutoff.
Cai page 601 equation 4.4 and BJS page 5 equation 6. -/
theorem cai_level_admissible306 (B q : ℝ) (hq : 0 < q) :
    ∀ᶠ N : ℕ in atTop, (z1 N) ^ 2 ≤
      sqrt ((N : ℝ) ^ (0.95 : ℝ)) / (q * log ((N : ℝ) ^ (0.95 : ℝ)) ^ B) := by
  have hs := (cai_parameter_limit306 B q hq).eventually
    (eventually_gt_nhds (by norm_num : (2 : ℝ) < 5.225))
  filter_upwards [hs, eventually_ge_atTop (2 : ℕ)] with N hpar hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hz : 0 < z1 N := rpow_pos_of_pos hNp _
  have hlz : 0 < log (z1 N) := by
    rw [z1, log_rpow hNp]
    positivity
  have hD : 0 < sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
      (q * log ((N : ℝ) ^ (0.95 : ℝ)) ^ B) := by
    apply div_pos (sqrt_pos.mpr (rpow_pos_of_pos hNp _))
    apply mul_pos hq
    rw [log_rpow hNp]
    exact rpow_pos_of_pos (mul_pos (by norm_num) hLp) B
  rw [← log_le_log_iff (sq_pos_of_pos hz) hD, log_pow]
  exact ((lt_div_iff₀ hlz).mp hpar).le
#print axioms cai_level_admissible306

/-- The corrected lower main coefficient has its exact limiting value.
Cai page 601 equation 4.4 with BJS page 5 equations 6 and 7. -/
theorem cai_corrected_limit306 (ε B q : ℝ) (hq : 0 < q) :
    Tendsto (fun N : ℕ =>
      let s : ℝ := log (sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
        (q * log ((N : ℝ) ^ (0.95 : ℝ)) ^ B)) / log (z1 N)
      (22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
        (sieveLower306 s - ε * 107 * exp 2 * LeanLab.ChenExplicit.hSieve s)) * caiProductNorm306 N)
      atTop (𝓝 (22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
        (sieveLower306 5.225 - ε * 107 * exp 2 * LeanLab.ChenExplicit.hSieve 5.225))) := by
  have hp := cai_parameter_limit306 B q hq
  have hf : ContinuousAt sieveLower306 5.225 := by
    exact sieveScaled_continuous306.snd.continuousAt.div continuousAt_id (by norm_num)
  have he := continuousAt_hSieve306 5.225 (by norm_num)
  have hc := (hf.tendsto.comp hp).sub
    ((he.tendsto.comp hp).const_mul (ε * 107 * exp 2))
  have hh := (hc.const_mul (22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant))).mul
    cai_product_norm_limit306
  simpa only [Function.comp_def, mul_one] using hh
#print axioms cai_corrected_limit306

/-- The lower asymptotic leaf follows from Theorem 6 and the proved reductions.
Cai page 601 equation 4.4. CONDITIONAL ON Theorem6Stmt. -/
theorem cai_lower_asymptotic306 (h6 : LeanLab.ChenExplicit.Theorem6Stmt) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      12.9897 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) ≤ (Ssift N 0.95 : ℝ) := by
  classical
  obtain ⟨ε, hε, hεmax, hcε⟩ := explicit_lower_epsilon306
  let c : ℝ := 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
    (sieveLower306 5.225 - ε * 107 * exp 2 * LeanLab.ChenExplicit.hSieve 5.225)
  have hc : 12.9897 < c := hcε
  have hcpos : 0 < c := by linarith
  let η : ℝ := (c - 12.9897) / 8
  have hη : 0 < η := by dsimp [η]; linarith
  have hηc : η < c := by dsimp [η]; linarith
  let δ : ℝ := η / c
  have hδ : 0 < δ := div_pos hη hcpos
  have hδ1 : δ < 1 := (div_lt_one hcpos).mpr hηc
  have hδc : δ * c = η := by dsimp [δ]; field_simp
  have hreserve : 12.9897 + 2 * η ≤ (1 - δ) * (c - η) := by
    have hh := mul_nonneg hδ.le hη.le
    dsimp [η] at *
    nlinarith
  obtain ⟨w, hw, hdim⟩ := cai_dimension306 ε hε
  let q : ℝ := 1 + ∏ p ∈ oddSievePrimes306 w, (p : ℝ)
  have hq : 0 < q := by
    have hh : 0 ≤ ∏ p ∈ oddSievePrimes306 w, (p : ℝ) :=
      Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
    dsimp [q]
    linarith
  obtain ⟨B, hB, nR, hR⟩ := cai_remainder_small306 w η hη
  obtain ⟨nP, hP⟩ := cai_primeFactors_small306 η hη
  have hcoef := (cai_corrected_limit306 ε B q hq).eventually
    (eventually_gt_nhds (show c - η < c by linarith))
  have hlevel := cai_level_admissible306 B q hq
  have hz : ∀ᶠ N : ℕ in atTop, w < z1 N :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 11)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop w)
  have hmass := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.95)).comp
    tendsto_natCast_atTop_atTop).eventually (primeCount_lower306 δ hδ)
  have hall : ∀ᶠ N : ℕ in atTop, Even N →
      12.9897 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) ≤ (Ssift N 0.95 : ℝ) := by
    filter_upwards [hcoef, hlevel, hz, hmass, eventually_ge_atTop nR,
      eventually_ge_atTop nP, eventually_ge_atTop (2 : ℕ)] with N hcoefN hlevelN hzN hmN hnR hnP hN
    intro he
    let D : ℝ := sqrt ((N : ℝ) ^ (0.95 : ℝ)) / (q * log ((N : ℝ) ^ (0.95 : ℝ)) ^ B)
    let s : ℝ := log D / log (z1 N)
    let φ : ℝ := sieveLower306 s - ε * 107 * exp 2 * LeanLab.ChenExplicit.hSieve s
    let V : ℝ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), (1 - caiDensity118 p)
    let K0 : ℝ := C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2
    let A : ℝ := 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) * φ * caiProductNorm306 N
    let Q : Finset ℕ := LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} w
    let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
    let R : ℝ := ∑ d ∈ PP.divisors.filter (fun d : ℕ => (d : ℝ) < (∏ p ∈ Q, (p : ℝ)) * D),
      |(((caiSequence118 N).filter (fun n : ℕ => d ∣ n)).card : ℝ) -
        ((caiSequence118 N).card : ℝ) * caiDensity118 d|
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    have hC : 0 < C N := by
      unfold C
      exact mul_pos LeanLab.ChenExplicit.twinC_pos
        (lt_of_lt_of_le zero_lt_one (LeanLab.ChenExplicit.one_le_oddFactor N))
    have hlogz : 0 < log (z1 N) := by rw [z1, log_rpow hNp]; positivity
    have hV : 0 < V := cai_product_pos306 N he
    have hK : 0 < K0 := leaf118_scale_pos N hN
    have hnorm : 0 < caiProductNorm306 N := by
      unfold caiProductNorm306
      rw [← cai_product_eq306 N he hN]
      exact div_pos (mul_pos hV hlogz) (mul_pos (by positivity) hC)
    change c - η < A at hcoefN
    have hA : 0 < A := (show 0 < c - η by linarith).trans hcoefN
    have hφ : 0 < φ := pos_of_mul_pos_right (pos_of_mul_pos_left hA hnorm.le)
      (show 0 ≤ 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) by positivity)
    have hm : (1 - δ) * ((N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N)) ≤
        ((caiSequence118 N).card : ℝ) := by
      rw [card_caiSequence118 N hN]
      simpa only [Function.comp_def, log_rpow hNp, mul_div_assoc] using hmN
    have hid : A * K0 = φ * ((N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N)) * V :=
      cai_mainTerm_identity306 N he hN φ
    have hmain : (1 - δ) * (A * K0) ≤ φ * ((caiSequence118 N).card : ℝ) * V := by
      rw [hid]
      calc
        _ = φ * ((1 - δ) * ((N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N))) * V := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφ.le) hV.le
    have hmain' : (12.9897 + 2 * η) * K0 ≤ φ * ((caiSequence118 N).card : ℝ) * V := by
      calc
        _ ≤ ((1 - δ) * (c - η)) * K0 := mul_le_mul_of_nonneg_right hreserve hK.le
        _ = (1 - δ) * ((c - η) * K0) := by ring
        _ ≤ (1 - δ) * (A * K0) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcoefN.le hK.le) (by linarith)
        _ ≤ _ := hmain
    have hrem : R ≤ η * K0 := by
      simpa only [R, K0, Q, PP, D, q, div_div, mul_comm] using hR N he hnR
    have hpf : (N.primeFactors.card : ℝ) ≤ η * K0 := hP N hnP
    have hQ : ∀ p ∈ Q, p.Prime ∧ p.Coprime N := by
      intro p hp
      simp only [Q, LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hp
      exact hp.2
    have hl := cai_lower_of_theorem6_118 h6 sieveUpper306 sieveLower306 sieveFns306
      N he (by linarith) ε hε hεmax Q hQ (hdim N he hzN) D hlevelN
    have has := asift_one_card_le118 N 0.95 (by omega)
    have has' : ((Asift N 0.95 1).card : ℝ) ≤ (Ssift N 0.95 : ℝ) +
        (N.primeFactors.card : ℝ) := by exact_mod_cast has
    change φ * ((caiSequence118 N).card : ℝ) * V - R ≤ ((Asift N 0.95 1).card : ℝ) at hl
    change 12.9897 * K0 ≤ (Ssift N 0.95 : ℝ)
    nlinarith only [hmain', hrem, hpf, hl, has']
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hall
  exact ⟨N0, fun N he hN => hN0 N hN he⟩
#print axioms cai_lower_asymptotic306

/-- LEAF. Page 601 display 4.4, including its sufficiently large threshold.
External inputs: Iwaniec, Rosser's sieve, 1981, pages 203 to 230;
Pan and Pan, Goldbach Conjecture, 1992, pages 175 to 176, Lemmas 2 and 3 here.
The integral constant alone is already proved in Integral44. -/
theorem leaf118_sieve_lower :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      12.9897 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) ≤
        (Ssift N 0.95 : ℝ) := by
  -- CONDITIONAL ON the single cited finite linear sieve input.
  exact cai_lower_asymptotic306 leaf306_theorem6

#print axioms leaf118_sieve_lower

/-- The exact cited MainTheorem, assembled from the leaves.
CONDITIONAL on the four analytic leaves. No sorry occurs in this assembly. -/
theorem main_theorem_decomp118 : MainTheorem := by
  obtain ⟨n0, h0⟩ := leaf118_loss
  obtain ⟨n1, h1⟩ := leaf118_sieve_lower
  obtain ⟨n2, h2⟩ := leaf118_sieve_one
  obtain ⟨n3, h3⟩ := leaf118_sieve_two
  obtain ⟨n4, h4⟩ := leaf118_sieve_three
  refine ⟨max 177147 (max n0 (max n1 (max n2 (max n3 n4)))), ?_⟩
  intro N he hN
  have hcut : 177147 ≤ N := (le_max_left ..).trans hN
  have hrest := (le_max_right ..).trans hN
  have hn0 : n0 ≤ N := (le_max_left ..).trans hrest
  have hrest := (le_max_right ..).trans hrest
  have hn1 : n1 ≤ N := (le_max_left ..).trans hrest
  have hrest := (le_max_right ..).trans hrest
  have hn2 : n2 ≤ N := (le_max_left ..).trans hrest
  have hrest := (le_max_right ..).trans hrest
  have hn3 : n3 ≤ N := (le_max_left ..).trans hrest
  have hn4 : n4 ≤ N := (le_max_right ..).trans hrest
  have hp := leaf118_scale_pos N (by omega)
  have hw := leaf118_weighted N hcut
  have hl := h0 N hn0
  have hs := h1 N he hn1
  have hs1 := h2 N he hn2
  have hs2 := h3 N he hn3
  have hs3 := h4 N he hn4
  have htarget :
      0.01 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) < (S N 0.95 : ℝ) := by
    linarith
  simpa only [mul_div_assoc, mul_assoc] using htarget


#print axioms cai_q_filter306
#print axioms cai_q_remainder_identity306
#print axioms cai_q_remainder_bound306

/-- A sieving divisor below z is coprime to a prime at least z.
Cai page 601 equations 4.5 and 4.6. -/
theorem sieve_q_coprime306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℝ) (q d : ℕ) (hq : q.Prime) (hqz : z ≤ (q : ℝ))
    (hd : d ∣ ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, p) : q.Coprime d := by
  classical
  have hc : q.Coprime (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have hp' := hp
    simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter, Finset.mem_range] at hp'
    have hprime := hP p hp'.2
    apply hq.coprime_iff_not_dvd.mpr
    intro hdiv
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hdiv
    have hpz := Nat.lt_ceil.mp hp'.1
    subst p
    linarith
  exact hc.coprime_dvd_right hd
#print axioms sieve_q_coprime306

/-- Freezing F at the worst endpoint gives a coefficient above the required S1 bound.
Derived negative strategy check for Cai page 602 equation 4.7. -/
theorem sieve_one_max_candidate_large306 :
    (18.7347 : ℝ) < 44 / (0.95 * (5.225 - 11 / 3.29)) * log (11 / 3.29) := by
  have hl : 1 ≤ log (11 / 3.29 : ℝ) := by
    apply (le_log_iff_exp_le (by norm_num)).mpr
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hc : (18.7347 : ℝ) < 44 / (0.95 * (5.225 - 11 / 3.29)) := by norm_num
  exact hc.trans_le (le_mul_of_one_le_right (by norm_num) hl)

/-- Losing one logarithm in a coarse switched mass candidate cannot give the final scale.
Derived negative strategy check for Cai page 604 equations 4.14 and 4.15. -/
theorem switched_coarse_not_bigO306 :
    ¬ ((fun x : ℝ => x ^ (0.95 : ℝ) / log x) =O[atTop]
      (fun x : ℝ => x ^ (0.95 : ℝ) / log x ^ 2)) := by
  intro h
  obtain ⟨K, hK⟩ := h.bound
  obtain ⟨x, hb, hx⟩ := (hK.and (eventually_ge_atTop (exp (max (K + 1) 1)))).exists
  have hxp : 0 < x := (exp_pos _).trans_le hx
  have hlog : max (K + 1) 1 ≤ log x := by
    simpa using log_le_log (exp_pos _) hx
  have hLp : 0 < log x := by linarith [le_max_right (K + 1) (1 : ℝ)]
  have hp : 0 < x ^ (0.95 : ℝ) := rpow_pos_of_pos hxp _
  rw [Real.norm_eq_abs, abs_of_pos (div_pos hp hLp),
    Real.norm_eq_abs, abs_of_pos (div_pos hp (sq_pos_of_pos hLp))] at hb
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (log x))
  have hh' : x ^ (0.95 : ℝ) * log x ≤ K * x ^ (0.95 : ℝ) := by
    convert hh using 1 <;> field_simp [hLp.ne']
  have hLK : log x ≤ K := (mul_le_mul_iff_left₀ hp).mp (by simpa only [mul_comm] using hh')
  linarith [le_max_left (K + 1) (1 : ℝ)]
#print axioms sieve_one_max_candidate_large306
#print axioms switched_coarse_not_bigO306

/-- The square root modulus range for Lemma 3 at the fixed product e is too short.
Cai pages 602 to 603, displays 4.9 and 4.10. The comparison even allows the full
square root range before any logarithmic loss in Lemma 3. -/
theorem switched_long_bv_level_lt714 (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ e : ℝ, (N : ℝ) ^ (1 / 3 : ℝ) ≤ e →
      ((N : ℝ) / e) ^ (1 / 2 : ℝ) < (N : ℝ) ^ (0.45 : ℝ) / log N ^ B := by
  have hlog := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 7 / 60)).tendsto_div_nhds_zero
  have hevent := (hlog.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hevent, eventually_ge_atTop (2 : ℕ)] with N hratio hN e he
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hthird : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := rpow_pos_of_pos hN0 _
  have hfirst : ((N : ℝ) / e) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      ((N : ℝ) / e) ^ (1 / 2 : ℝ) ≤
          ((N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
        rpow_le_rpow (div_nonneg hN0.le (hthird.le.trans he))
          (div_le_div_of_nonneg_left hN0.le hthird he) (by norm_num)
      _ = (N : ℝ) ^ (1 / 3 : ℝ) := by
        have hrewrite := (rpow_sub hN0 (1 : ℝ) (1 / 3)).symm
        rw [rpow_one] at hrewrite
        rw [hrewrite, ← rpow_mul hN0.le]
        congr 1
        norm_num
  refine hfirst.trans_lt ?_
  simp only [Function.comp_def] at hratio
  have hp : 0 < (N : ℝ) ^ (7 / 60 : ℝ) := rpow_pos_of_pos hN0 _
  have hlogs : log N ^ B < (N : ℝ) ^ (7 / 60 : ℝ) := by
    simpa using (div_lt_iff₀ hp).mp hratio
  have hlp : 0 < log N ^ B := rpow_pos_of_pos (log_pos hN1) _
  rw [lt_div_iff₀ hlp]
  calc
    _ < (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (7 / 60 : ℝ) :=
      mul_lt_mul_of_pos_left hlogs hthird
    _ = _ := by rw [← rpow_add hN0]; norm_num

/-- The relaxed switched index sequence before sieving, with multiplicities retained.
Cai pages 602 to 603 equations 4.8 to 4.10. E is the selected prime pair product region. -/
noncomputable def switchedIndex306 (N : ℕ) (E : Finset ℕ) : Finset (ℕ × ℕ) :=
  (E ×ˢ range N).filter (fun b => b.2.Prime ∧ b.2.Coprime N ∧
    (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < (b.1 * b.2 : ℕ) ∧ b.1 * b.2 < N)

/-- The finite positive support of the switched arithmetic weights.
Cai page 602, L before equation 4.9. -/
noncomputable def switchedSupport306 (N : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (switchedIndex306 N E).image (fun b => N - b.1 * b.2)

/-- The multiplicity of each value in the switched sequence.
Cai pages 602 to 603 equations 4.8 to 4.10 and BJS page 4 weighted sequence A. -/
noncomputable def switchedWeight306 (N : ℕ) (E : Finset ℕ) (l : ℕ) : ℕ :=
  ((switchedIndex306 N E).filter (fun b => N - b.1 * b.2 = l)).card

/-- Zero is excluded from the switched support by the strict product endpoint.
Cai page 602 equation 4.8. -/
theorem zero_not_mem_switchedSupport306 (N : ℕ) (E : Finset ℕ) :
    0 ∉ switchedSupport306 N E := by
  intro h
  obtain ⟨b, hb, heq⟩ := mem_image.mp h
  have hprod := (mem_filter.mp hb).2.2.2.2
  change N - b.1 * b.2 = 0 at heq
  omega

/-- The switched arithmetic weights vanish outside their finite support.
BJS page 4 finite support specialization. -/
theorem switchedWeight_off_support306 (N : ℕ) (E : Finset ℕ) (l : ℕ)
    (hl : l ∉ switchedSupport306 N E) : switchedWeight306 N E l = 0 := by
  unfold switchedWeight306
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro b hb heq
  exact hl (mem_image.mpr ⟨b, hb, heq⟩)

/-- The mass of the arithmetic weights is the indexed switched count.
Cai page 602 equation 4.8 and BJS page 5 equation 11. -/
theorem switchedWeight_mass306 (N : ℕ) (E : Finset ℕ) :
    (∑ l ∈ switchedSupport306 N E, switchedWeight306 N E l) =
      (switchedIndex306 N E).card := by
  exact (Finset.card_eq_sum_card_image (fun b : ℕ × ℕ => N - b.1 * b.2)
    (switchedIndex306 N E)).symm

/-- Every selection of switched values preserves their full indexed multiplicity.
Cai equations 4.8 to 4.10 and BJS page 4 equations 3 to 4. -/
theorem switchedWeight_selection306 (N : ℕ) (E : Finset ℕ)
    (F : ℕ → Prop) [DecidablePred F] :
    (∑ l ∈ (switchedSupport306 N E).filter F, switchedWeight306 N E l) =
      ((switchedIndex306 N E).filter (fun b => F (N - b.1 * b.2))).card := by
  classical
  change (∑ l ∈ (switchedSupport306 N E).filter F,
    ((switchedIndex306 N E).filter (fun b => N - b.1 * b.2 = l)).card) = _
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  apply Finset.filter_congr
  intro b hb
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_image.mpr ⟨b, hb, rfl⟩, h⟩⟩
example : 1 ∈ switchedSupport306 6 {1} := by
  have hpow : 1 < (6 : ℝ) ^ (0.95 : ℝ) := one_lt_rpow (by norm_num) (by norm_num)
  have hi : (1, 5) ∈ switchedIndex306 6 {1} := by
    simp only [switchedIndex306, Finset.mem_filter, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_range, one_mul]
    refine ⟨⟨by trivial, by norm_num⟩, by norm_num, by norm_num, ?_, by norm_num⟩
    linarith
  exact mem_image.mpr ⟨(1, 5), hi, by norm_num⟩

#print axioms zero_not_mem_switchedSupport306
#print axioms switchedWeight_off_support306
#print axioms switchedWeight_mass306
#print axioms switchedWeight_selection306

/-- The dimension bound is uniform at any sufficiently large real sifting cutoff.
Cai page 601 equation 4.3 and page 603 equation 4.10. -/
theorem cai_dimension_at306 (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℝ, 3 ≤ w ∧ ∀ N : ℕ, Even N → ∀ z : ℝ, w < z →
      ∀ u : ℝ, 1 < u → u < z →
        ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn
          {p : ℕ | p.Prime ∧ p.Coprime N} z).filter
          (fun p : ℕ => p ∉ LeanLab.ChenExplicit.primesBelowIn
            {p : ℕ | p.Prime ∧ p.Coprime N} w ∧ u ≤ (p : ℝ)),
          (1 - caiDensity118 p)⁻¹ < (1 + ε) * (log z / log u) := by
  classical
  obtain ⟨w, hw, hd⟩ := sieve_dimension306 ε hε
  refine ⟨w, hw, fun N he z hwz u hu huz => ?_⟩
  have hP : ∀ p ∈ {p : ℕ | p.Prime ∧ p.Coprime N}, p.Prime ∧ 2 < p :=
    fun p hp => cai_primes_odd306 N p he hp.1 hp.2
  have hh := hd {p : ℕ | p.Prime ∧ p.Coprime N} hP z hwz u hu huz
  convert hh using 1
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := by
    have hpz := (Finset.mem_filter.mp hp).1
    simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hpz
    exact hpz.2.1
  change (1 - 1 / (p.totient : ℝ))⁻¹ = _
  rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one]

/-- Theorem 6 applies to the exact weighted switched index sequence at any admissible cutoff.
Cai equations 4.8 to 4.10 and the analogous all large region in equation 4.15.
CONDITIONAL ON Theorem6Stmt. Multiplicities and the complete Q times D remainder are retained. -/
theorem switched_upper_finite306 (h6 : LeanLab.ChenExplicit.Theorem6Stmt)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε ≤ 1 / 100000) :
    ∃ w : ℝ, 3 ≤ w ∧ ∀ N : ℕ, Even N → ∀ E : Finset ℕ,
      ∀ z : ℝ, w < z → ∀ D : ℝ, z ≤ D →
      let T : Finset (ℕ × ℕ) := switchedIndex306 N E
      let Q : Finset ℕ := LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} w
      let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} z, p
      let s : ℝ := log D / log z
      ((T.filter (fun b => (N - b.1 * b.2).Coprime PP)).card : ℝ) ≤
        (sieveUpper306 s + ε * 106 * exp 2 * LeanLab.ChenExplicit.hSieve s) * (T.card : ℝ) *
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
            {p : ℕ | p.Prime ∧ p.Coprime N} z, (1 - caiDensity118 p)) +
        (∑ d ∈ PP.divisors.filter (fun d : ℕ => (d : ℝ) < (∏ p ∈ Q, (p : ℝ)) * D),
          |(((T.filter (fun b => d ∣ N - b.1 * b.2)).card : ℝ) -
            (T.card : ℝ) * caiDensity118 d)|) := by
  classical
  obtain ⟨w, hw, hd⟩ := cai_dimension_at306 ε hε
  refine ⟨w, hw, fun N he E z hwz D hD => ?_⟩
  let T := switchedIndex306 N E
  let supp := switchedSupport306 N E
  let a : ℕ → ℝ := fun l => (switchedWeight306 N E l : ℝ)
  have h := h6 sieveUpper306 sieveLower306 sieveFns306
    100000 106 107 (by norm_num [LeanLab.ChenExplicit.table1]) ε hε hεmax
    supp a (zero_not_mem_switchedSupport306 N E) (fun _ => Nat.cast_nonneg _)
    (fun l hl => by dsimp [a]; rw [switchedWeight_off_support306 N E l hl]; norm_num)
    {p : ℕ | p.Prime ∧ p.Coprime N} (fun p hp => hp.1) z (by linarith)
    (fun _ => caiDensity118) (fun _ => caiDensity118_multiplicative)
    (fun _ p hp => caiDensity118_prime N p he hp.1 hp.2)
    (LeanLab.ChenExplicit.primesBelowIn {p : ℕ | p.Prime ∧ p.Coprime N} w)
    (fun p hp => by
      simp only [LeanLab.ChenExplicit.primesBelowIn, Finset.mem_filter] at hp
      exact hp.2) (fun _ => hd N he z hwz) D
  have hu := h.1 hD
  have hsel (F : ℕ → Prop) [DecidablePred F] :
      (∑ l ∈ supp, if F l then a l else 0) =
        ((T.filter (fun b => F (N - b.1 * b.2))).card : ℝ) := by
    change (∑ l ∈ switchedSupport306 N E,
      if F l then (switchedWeight306 N E l : ℝ) else 0) = _
    rw [← Finset.sum_filter]
    exact_mod_cast switchedWeight_selection306 N E F
  have hX (v : ℝ) : (∑ l ∈ supp, a l * v) = (T.card : ℝ) * v := by
    rw [← Finset.sum_mul]
    congr 1
    change (∑ l ∈ switchedSupport306 N E, (switchedWeight306 N E l : ℝ)) =
      ((switchedIndex306 N E).card : ℝ)
    exact_mod_cast switchedWeight_mass306 N E
  dsimp only at hu ⊢
  simp_rw [hsel, hX] at hu
  simpa only [T, mul_assoc, Nat.cast_ofNat] using hu
#print axioms cai_dimension_at306
#print axioms switched_upper_finite306

end LeanLab.Cai2002
