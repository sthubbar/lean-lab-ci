import LeanLab.Halupczok2012.V2Conditional1208
import LeanLab.Halupczok2012.MajorSigma806
import LeanLab.Halupczok2012.BrunTitchmarsh806
import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.Languasco2004.Decomp531a

/-!
The finite Fourier estimate in Perelli and Pintz 1993 page 44.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory
open LeanLab.Halupczok2012.Decomp398a
open scoped Classical ArithmeticFunction.vonMangoldt

/-- Perelli and Pintz 1993 page 44 display 3. Parseval bounds the squared
norm of a finite Mangoldt polynomial on a subset of an entire period. -/
theorem pp_window_mangoldt_parseval {X R t : ℝ} {s : Set ℝ}
    (hsub : s ⊆ Set.Icc t (t + 1)) :
    (∫ α in s, ‖∑ n ∈ kRange X R, (Λ n : ℂ) * phase ((n : ℝ) * α)‖ ^ 2) ≤
      ∑ n ∈ kRange X R, (Λ n) ^ 2 := by
  let K := kRange X R
  let b (n : ℕ) : ℂ := if n ∈ K then (Λ n : ℂ) else 0
  let M := ⌈X + R⌉₊ + 1
  let f (α : ℝ) := ‖∑ n ∈ K, (Λ n : ℂ) * phase ((n : ℝ) * α)‖ ^ 2
  have hc : Continuous f := by
    unfold f phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hperiod : Function.Periodic f 1 := by
    intro α
    dsimp only [f]
    congr 2
    apply sum_congr rfl
    intro n _
    rw [mul_add, mul_one, phase_add,
      show phase (n : ℝ) = 1 by exact LeanLab.PNTPort.LargeSieve.e_int (n : ℤ), mul_one]
  have hK : K ⊆ range M := by
    intro n hn
    have hn' := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_range.mpr (Nat.lt_succ_of_le hn'.2)
  have hfilter : (range M).filter (· ∈ K) = K :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr hK)
  have hterm (α : ℝ) (n : ℕ) : b n * LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α) =
      if n ∈ K then (Λ n : ℂ) * phase ((n : ℝ) * α) else 0 := by
    by_cases hn : n ∈ K <;> simp [b, hn, phase]
  have hsum (α : ℝ) :
      (∑ n ∈ range M, b n * LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * α)) =
        ∑ n ∈ K, (Λ n : ℂ) * phase ((n : ℝ) * α) := by
    rw [sum_congr rfl (fun n _ => hterm α n), ← sum_filter, hfilter]
  have hnorm (n : ℕ) : ‖b n‖ ^ 2 = if n ∈ K then (Λ n) ^ 2 else 0 := by
    by_cases hn : n ∈ K
    · simp [b, hn, Complex.norm_real, Real.norm_eq_abs]
    · simp [b, hn]
  change (∫ α in s, f α) ≤ _
  calc
    _ ≤ ∫ α in Set.Icc t (t + 1), f α :=
      setIntegral_mono_set hc.integrableOn_Icc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
    _ = ∫ α in t..(t + 1), f α := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    _ = ∫ α in (-1 / 2 : ℝ)..(1 / 2), f α := by
      convert hperiod.intervalIntegral_add_eq t (-1 / 2) using 2; norm_num
    _ = ∑ n ∈ range M, ‖b n‖ ^ 2 := by
      simp only [f, ← hsum]
      simpa only [neg_div] using LeanLab.PNTPort.Gallagher.parseval b M
    _ = _ := by rw [sum_congr rfl (fun n _ => hnorm n), ← sum_filter, hfilter]

/-- Perelli and Pintz 1993 page 44 display 3. The finite even
Fourier kernel is at most three halves of the stated cutoff
away from half integers. -/
theorem pp_even_kernel_off_lattice {N H x : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H)
    (hx : 2 * x ≠ (round (2 * x) : ℤ)) :
    ‖∑ k ∈ kRange (N / 2) (H / 2), phase ((2 * (k : ℝ)) * x)‖ ≤
      (3 / 2 : ℝ) * kern H x := by
  let s := kRange (N / 2) (H / 2)
  have hH0 : 0 ≤ H := by linarith
  have hcap : ‖∑ k ∈ s, phase ((2 * (k : ℝ)) * x)‖ ≤ (3 / 2 : ℝ) * H := by
    calc
      _ ≤ ∑ k ∈ s, ‖phase ((2 * (k : ℝ)) * x)‖ := norm_sum_le _ _
      _ = (s.card : ℝ) := by simp [norm_phase]
      _ ≤ H / 2 + 1 := card_kRange_le (by positivity)
      _ ≤ _ := by linarith
  have hI : s = Ioc ⌊N / 2⌋₊ ⌊N / 2 + H / 2⌋₊ := by
    ext k
    change k ∈ (Icc 0 ⌈N / 2 + H / 2⌉₊).filter
        (fun n : ℕ => N / 2 < n ∧ (n : ℝ) ≤ N / 2 + H / 2) ↔ _
    rw [mem_filter, mem_Ioc, Nat.floor_lt (by linarith), Nat.le_floor_iff (by linarith)]
    constructor
    · exact And.right
    · intro h
      exact ⟨mem_Icc.mpr ⟨Nat.zero_le _, by exact_mod_cast h.2.trans (Nat.le_ceil _)⟩, h⟩
  have hnear : ‖∑ k ∈ s, phase ((2 * (k : ℝ)) * x)‖ ≤ 1 / nnd (2 * x) := by
    rw [hI, ← Ico_add_one_add_one_eq_Ioc]
    have hident (k : ℕ) :
        phase ((2 * (k : ℝ)) * x) =
          LeanLab.Languasco2004.Decomp279b.phase ((k : ℝ) * (2 * x)) := by
      rw [show 2 * (k : ℝ) * x = (k : ℝ) * (2 * x) by ring]
      unfold phase LeanLab.PNTPort.LargeSieve.e LeanLab.Languasco2004.Decomp279b.phase
      congr 1
      push_cast
      ring
    simp_rw [hident]
    rw [LeanLab.Languasco2004.Decomp531a.phase_interval_geometric, norm_mul,
      LeanLab.Languasco2004.Decomp489g.phase_norm, one_mul]
    simpa [nnd, one_div] using LeanLab.Languasco2004.Decomp531a.geometric_nearest_inverse hx _
  change _ ≤ (3 / 2 : ℝ) * min H (1 / nnd (2 * x))
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min hcap (hnear.trans ?_)
  have : 0 ≤ 1 / nnd (2 * x) := one_div_nonneg.mpr (abs_nonneg _)
  linarith


/-- LEAF: Perelli and Pintz 1993 page 44 display 3.
The squared Fourier coefficients on the short even window obey
the weighted minor arc estimate. Class MEDIUM. -/
theorem leaf_B1_proved : type_of% leaf_B1 := by
  refine ⟨3 / 2, by norm_num, ?_⟩
  intro ε A N Y c M hε hA hN hY hYN hc hM hSum1 hSum2 hweighted
  let s := minorArcs N Y ε A
  let t := 1 / Qs Y ε
  let μ := volume.restrict s
  let K := kRange (N / 2) (Hs Y ε / 2)
  let f := firstPoly N Y
  let g := secondPoly Y
  let p (n : ℕ) (x : ℝ) := phase (-(2 * (n : ℝ)) * x)
  let W (x y : ℝ) := ‖∑ n ∈ K, p n x * (starRingEnd ℂ) (p n y)‖
  let P := c * Y * Real.log N
  have hsub : s ⊆ Set.Icc t (t + 1) := by
    intro x hx
    have hh : x ∈ arcBase Y ε := hx.1
    change x ∈ Set.Icc t (1 + t) at hh
    simpa only [add_comm 1 t] using hh
  have hH : 1 ≤ Hs Y ε :=
    Real.one_le_rpow hY (by linarith)
  have hP : 0 ≤ P := by
    have := Real.log_nonneg (by linarith : 1 ≤ N)
    dsimp [P]
    positivity
  have hf : Continuous f := by
    unfold f firstPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hg : Continuous g := by
    unfold g secondPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hp (n : ℕ) : Continuous (p n) := by
    unfold p phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hW (x : ℝ) : Continuous (W x) := by
    apply Continuous.norm
    exact continuous_finsetSum _ (fun n _ =>
      continuous_const.mul (Complex.conjCLE.continuous.comp (hp n)))
  have hLp (v : ℝ → ℂ) (hv : Continuous v) :
      MemLp v 2 μ := by
    exact (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr
      ((hv.norm.pow 2).integrableOn_Icc.mono_set hsub)
  have hC (n : ℕ) (_hn : n ∈ K) :
      Integrable (fun x => (f x * g x) * p n x) μ :=
    ((hf.mul hg).mul (hp n)).integrableOn_Icc.mono_set hsub
  have hWoff (x : ℝ) : ∀ᵐ y ∂μ, W x y ≤ (3 / 2 : ℝ) * kern (Hs Y ε) (y - x) := by
    have hzero : volume (Set.range (fun z : ℤ => x + (z : ℝ) / 2)) = 0 :=
      (Set.countable_range _).measure_zero volume
    have ha : ∀ᵐ y ∂volume, y ∉ Set.range (fun z : ℤ => x + (z : ℝ) / 2) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hzero
    filter_upwards [ae_restrict_of_ae ha] with y hy
    have hy' : 2 * (y - x) ≠ (round (2 * (y - x)) : ℤ) := by
      intro he
      exact hy ⟨round (2 * (y - x)), by linarith⟩
    have hcphase (u v : ℝ) :
        phase u * (starRingEnd ℂ) (phase v) = phase (u - v) := by
      have he (w : ℝ) : phase w = LeanLab.Languasco2004.Decomp279b.phase w := by
        unfold phase LeanLab.PNTPort.LargeSieve.e LeanLab.Languasco2004.Decomp279b.phase
        congr 1
        push_cast
        ring
      simp only [he, LeanLab.Languasco2004.Decomp531a.phase_mul_conj]
    dsimp only [W, p]
    simp_rw [hcphase, show ∀ n : ℕ,
      -(2 * (n : ℝ)) * x - -(2 * (n : ℝ)) * y = (2 * (n : ℝ)) * (y - x) by intro n; ring]
    exact pp_even_kernel_off_lattice (by linarith) hH hy'
  have hm (x : ℝ) : (∫ y, ‖g y‖ ^ 2 * W x y ^ 2 ∂μ) ≤ ((3 / 2 : ℝ) * M) ^ 2 := by
    let d (y : ℝ) := kern (Hs Y ε) (y - x)
    have hd0 (y : ℝ) : 0 ≤ d y :=
      le_min (by linarith) (one_div_nonneg.mpr (abs_nonneg _))
    have hdH (y : ℝ) : d y ≤ Hs Y ε := min_le_left _ _
    have hd : Measurable d := by
      have hnd : Measurable nnd := by
        unfold nnd
        simp_rw [abs_sub_round_eq_min]
        exact measurable_fract.min (measurable_const.sub measurable_fract)
      exact measurable_const.min (measurable_const.div
        (hnd.comp ((measurable_id.sub_const x).const_mul 2)))
    have hnorm : Integrable (fun y => ‖g y‖ ^ 2 * d y ^ 2) μ := by
      apply Integrable.mono' ((hg.norm.pow 2).integrableOn_Icc.mono_set hsub
        |>.mul_const (Hs Y ε ^ 2))
      · exact ((hg.norm.pow 2).measurable.mul (hd.pow_const 2)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd0 y) (hdH y) 2) (sq_nonneg _)
    calc
      _ ≤ ∫ y, (3 / 2 : ℝ) ^ 2 * (‖g y‖ ^ 2 * d y ^ 2) ∂μ := by
        apply integral_mono_ae (((hg.norm.pow 2).mul ((hW x).pow 2)).integrableOn_Icc.mono_set hsub)
          (hnorm.const_mul _)
        filter_upwards [hWoff x] with y hy
        rw [show (3 / 2 : ℝ) ^ 2 * (‖g y‖ ^ 2 * d y ^ 2) =
          ‖g y‖ ^ 2 * ((3 / 2 : ℝ) * d y) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _)
      _ = (3 / 2 : ℝ) ^ 2 * weightedS2 N Y ε A x := by
        rw [integral_const_mul]
        rfl
      _ ≤ (3 / 2 : ℝ) ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_left (hweighted x) (sq_nonneg _)
      _ = _ := by ring
  have hsup {X R : ℝ} (hXR : X + R ≤ N) :
      (∑ n ∈ kRange X R, (Λ n) ^ 2) ≤
        Real.log N * ∑ n ∈ kRange X R, Λ n := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have hnN := (mem_filter.mp hn).2.2.trans hXR
    have hΛ : Λ n ≤ Real.log N := by
      rcases n.eq_zero_or_pos with rfl | hn0
      · simpa using Real.log_nonneg (by linarith : 1 ≤ N)
      · exact (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans
          (Real.log_le_log (Nat.cast_pos.mpr hn0) hnN)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hΛ (ArithmeticFunction.vonMangoldt_nonneg)
  have hE₁ : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ P :=
    (pp_window_mangoldt_parseval hsub).trans ((hsup (by linarith)).trans (by
      dsimp [P]
      linarith [mul_le_mul_of_nonneg_left hSum1 (Real.log_nonneg (by linarith : 1 ≤ N))]))
  have hE₂ : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ P :=
    (pp_window_mangoldt_parseval hsub).trans ((hsup (by simpa using hYN)).trans (by
      dsimp [P]
      linarith [mul_le_mul_of_nonneg_left hSum2 (Real.log_nonneg (by linarith : 1 ≤ N))]))
  have hbound := LeanLab.Languasco2004.Decomp531a.finite_energy_of_kernel μ K f g p W
    (sq_nonneg ((3 / 2 : ℝ) * M)) (hLp f hf) (hLp g hg) hC (fun _ _ => le_rfl)
    (fun x => (memLp_two_iff_integrable_sq_norm (hg.norm.mul (hW x)).aestronglyMeasurable).mpr
      (((hg.norm.mul (hW x)).norm.pow 2).integrableOn_Icc.mono_set hsub)) hm
  have hfin : (∑ n ∈ K, ‖∫ x, f x * g x * p n x ∂μ‖ ^ 2) ^ 2 ≤
      P ^ 3 * ((3 / 2 : ℝ) * M) ^ 2 := by
    refine hbound.trans ?_
    rw [pow_succ P 2]
    gcongr
  have hpw : (P ^ (3 / 2 : ℝ)) ^ 2 = P ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP]
    norm_num
  have hstep : (∑ n ∈ K, ‖∫ x, f x * g x * p n x ∂μ‖ ^ 2) ≤
      (3 / 2 : ℝ) * P ^ (3 / 2 : ℝ) * M := by
    rw [← hpw] at hfin
    apply le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by norm_num) (by positivity)
    convert hfin using 1; ring
  simpa only [arcCoeff, f, g, p, μ, s, Nat.cast_mul, Nat.cast_ofNat] using hstep

/-- LEAF: Perelli and Pintz 1993 page 44 displays 3 and 5.
The minor arc energy estimate follows from the stated local mean
square by the proved finite Fourier and weighted window estimates.
Class MEDIUM. -/
theorem minor_energy_of_display5
    (hDisplay5 : ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → Split398aMinor.Display5 ε A) :
    ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
        ‖arcCoeff N Y (2 * k) (arcBase Y ε \ majorArcs N Y ε A)‖ ^ 2 ≤
        C * Y ^ (1 / 3 + ε) * Y ^ 2 * Real.log N ^ (-A) := by
  intro ε A hε hε3 hA
  obtain ⟨c, hc, hbt⟩ := leaf_B1_bt_proved
  obtain ⟨N1, hN1⟩ := hbt ε hε
  obtain ⟨C1, hC1, h1⟩ := leaf_B1_proved
  obtain ⟨C2, hC2, h2⟩ := Split398aMinor.leaf_B2
  obtain ⟨C5, N5, h5⟩ := hDisplay5 ε A hε hε3 hA
  set C5' := max C5 0 with hC5'
  have hC5'0 : 0 ≤ C5' := le_max_right _ _
  refine ⟨C1 * c ^ (3 / 2 : ℝ) * Real.sqrt (C2 * C5'), max 3 (max N1 N5), ?_⟩
  intro N Y hN hlow hYN
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hNN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNN5 : N5 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN1' : (1 : ℝ) ≤ N := by linarith
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hN1' (by linarith)).trans hlow
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < Real.log N := Real.log_pos (by linarith)
  obtain ⟨hS1, hS2⟩ := hN1 N Y hNN1 hlow hYN
  set H := Split398aMinor.Hs Y ε with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg hY0.le _
  set V := C5' * Y * Real.log N ^ (-(2 * A + 3)) with hV
  have hV0 : 0 ≤ V := by positivity
  have hloc : ∀ ξ : ℝ, Split398aMinor.localS2 N Y ε A ξ ≤ V := by
    intro ξ
    refine (h5 N Y hNN5 hlow hYN ξ).trans ?_
    have : 0 ≤ Y * Real.log N ^ (-(2 * A + 3)) := by positivity
    have hle : C5 ≤ C5' := le_max_left _ _
    rw [hV, mul_assoc C5', mul_assoc C5]
    exact mul_le_mul_of_nonneg_right hle this
  have hw := h2 ε A N Y V hε hA hN3 hY1 hYN hV0 hloc
  set M := Real.sqrt (C2 * H ^ 2 * V) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hwM : ∀ ξ : ℝ, Split398aMinor.weightedS2 N Y ε A ξ ≤ M ^ 2 := by
    intro ξ
    rw [hM, Real.sq_sqrt (by positivity)]
    exact hw ξ
  have hmain := h1 ε A N Y c M hε hA hN3 hY1 hYN hc.le hM0 hS1 hS2 hwM
  have hMval : M = Real.sqrt (C2 * C5') * H * Real.sqrt Y *
      Real.log N ^ (-(A + 3 / 2)) := by
    rw [hM, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    symm
    have hsq1 : Real.sqrt (C2 * C5') ^ 2 = C2 * C5' := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hsq3 : (Real.log N ^ (-(A + 3 / 2))) ^ 2 = Real.log N ^ (-(2 * A + 3)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1; push_cast; ring
    calc (Real.sqrt (C2 * C5') * H * Real.sqrt Y * Real.log N ^ (-(A + 3 / 2))) ^ 2
        = Real.sqrt (C2 * C5') ^ 2 * H ^ 2 * Real.sqrt Y ^ 2 *
            (Real.log N ^ (-(A + 3 / 2))) ^ 2 := by ring
      _ = C2 * H ^ 2 * V := by rw [hsq1, hsq2, hsq3, hV]; ring
  have hpow : (c * Y * Real.log N) ^ (3 / 2 : ℝ) * Real.sqrt Y *
      Real.log N ^ (-(A + 3 / 2)) = c ^ (3 / 2 : ℝ) * Y ^ 2 * Real.log N ^ (-A) := by
    rw [Real.mul_rpow (by positivity) hL0.le, Real.mul_rpow hc.le hY0.le,
      Real.sqrt_eq_rpow]
    have e1 : Y ^ (3 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y ^ 2 := by
      rw [← Real.rpow_add hY0]; norm_num
    have e2 : Real.log N ^ (3 / 2 : ℝ) * Real.log N ^ (-(A + 3 / 2)) =
        Real.log N ^ (-A) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    calc c ^ (3 / 2 : ℝ) * Y ^ (3 / 2 : ℝ) * Real.log N ^ (3 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) *
          Real.log N ^ (-(A + 3 / 2))
        = c ^ (3 / 2 : ℝ) * (Y ^ (3 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) *
            (Real.log N ^ (3 / 2 : ℝ) * Real.log N ^ (-(A + 3 / 2))) := by ring
      _ = _ := by rw [e1, e2]
  calc ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
        ‖arcCoeff N Y (2 * k) (arcBase Y ε \ majorArcs N Y ε A)‖ ^ 2
      = ∑ k ∈ kRange (N / 2) (Split398aMinor.Hs Y ε / 2),
          ‖arcCoeff N Y (2 * k) (Split398aMinor.minorArcs N Y ε A)‖ ^ 2 := rfl
    _ ≤ C1 * (c * Y * Real.log N) ^ (3 / 2 : ℝ) * M := hmain
    _ = C1 * Real.sqrt (C2 * C5') * H *
          ((c * Y * Real.log N) ^ (3 / 2 : ℝ) * Real.sqrt Y *
            Real.log N ^ (-(A + 3 / 2))) := by rw [hMval]; ring
    _ = C1 * c ^ (3 / 2 : ℝ) * Real.sqrt (C2 * C5') * Y ^ (1 / 3 + ε) * Y ^ 2 *
          Real.log N ^ (-A) := by rw [hpow, hH, Split398aMinor.Hs]; ring

/-- LEAF: Perelli and Pintz 1993 pages 44 to 46 displays 4,
6, 8, 11 and 12. This evaluates the major arc energy from the
remaining tail and remainder estimates. Class MEDIUM. -/
theorem major_energy_of_remaining_inputs
    (h5 : Split398aMajor.A5Stmt) (h6 : Split398aMajor.ShortSW)
    (h7 : Split398aMajor.ShortSW → Split398aMajor.A7Stmt)
    (h8 : Split398aMajor.LongSW → Split398aMajor.A8Stmt) :
    type_of% LeanLab.Halupczok2012.Decomp398a.major_energy :=
  Split398aMajor.a10_assembly (Split398aMajor.a2_split Split398aMajor.a1_arcs_disjoint)
    (Split398aMajor.a4_sigma1_proved Split398aMajor.a3_T_integral) h5 (h7 h6)
    (h8 (Split398aMajor.longSW_of_shortSW h6)) Split398aMajor.a9_cauchy_schwarz

/-- Perelli and Pintz 1993 page 44 displays 1 and 2.
The Goldbach mean square for epsilon below one third follows from
the remaining major arc inputs and the local minor arc mean square. -/
theorem pp1993_of_remaining_inputs
    (h5 : Split398aMajor.A5Stmt) (h6 : Split398aMajor.ShortSW)
    (h7 : Split398aMajor.ShortSW → Split398aMajor.A7Stmt)
    (h8 : Split398aMajor.LongSW → Split398aMajor.A8Stmt)
    (hDisplay5 : ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → Split398aMinor.Display5 ε A) :
  ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ, N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
    ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
        (ppR (2 * k) N Y - S (2 * k) * ppM (2 * k) N Y) ^ 2 ≤
      C * Y ^ (1 / 3 + ε) * Y ^ 2 * Real.log N ^ (-A) :=
  V2Conditional1208.pp_small (major_energy_of_remaining_inputs h5 h6 h7 h8)
    (minor_energy_of_display5 hDisplay5)

end LeanLab.Halupczok2012.Split398aMinor
