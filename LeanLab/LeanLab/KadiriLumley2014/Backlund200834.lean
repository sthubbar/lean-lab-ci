/-
P0059 arXiv 1407.7902v1, page 6 display 2.32 and page 11 Theorem 3.2 part d.
Backlund's first 79 zeros give the count in the initial range through 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.CountEndpoint399
import LeanLab.KadiriLumley2014.SmallRosserCount807
import LeanLab.HelfgottMajor.BacklundRightHalf1129
import Batteries.Tactic.OpenPrivate
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

namespace LeanLab.KadiriLumley2014.Task834

open Real Set Complex Finset Task259 Task399
open LeanLab.HelfgottMajor.BacklundRightHalf1129
open scoped Topology

open private sampleQuarter sampleHeight ratioLog piGuess pi_error sample_ratio_log
  sample_height_bounds signed_samples from LeanLab.HelfgottMajor.BacklundNumerics755
open private backlund_count_exhaustion from LeanLab.HelfgottMajor.BacklundRightHalf1129

/-- The sampled heights that bracket the first 79 zeros are increasing. -/
private theorem sample_heights_mono : StrictMono (sampleHeight : Fin 80 → ℝ) := by
  have h : ∀ i j : Fin 80, i < j → sampleQuarter i < sampleQuarter j := by decide +kernel
  intro i j hij
  dsimp [sampleHeight]
  exact div_lt_div_of_pos_right (by exact_mod_cast h i j hij) (by norm_num)

/-- Page 5 Section 2.5. Each pair of consecutive Backlund samples brackets a
critical line zero, and these brackets are disjoint. -/
private theorem sampled_ordinates :
    ∃ f : Fin 79 → ℝ, StrictMono f ∧
      ∀ i, f i ∈ Set.Ioo (sampleHeight i.castSucc : ℝ) (sampleHeight i.succ) ∧
        riemannZeta (1 / 2 + f i * I) = 0 := by
  classical
  have hzero (i : Fin 79) :
      ∃ x ∈ Set.Ioo (sampleHeight i.castSucc : ℝ) (sampleHeight i.succ), hardyZ x = 0 := by
    have hle : (sampleHeight i.castSucc : ℝ) ≤ sampleHeight i.succ :=
      sample_heights_mono.monotone (by change i.val ≤ i.val + 1; omega)
    have hl := signed_samples i.castSucc
    have hu := signed_samples i.succ
    change (if i.val % 2 = 0 then hardyZ (sampleHeight i.castSucc) < 0
      else 0 < hardyZ (sampleHeight i.castSucc)) at hl
    change (if (i.val + 1) % 2 = 0 then hardyZ (sampleHeight i.succ) < 0
      else 0 < hardyZ (sampleHeight i.succ)) at hu
    by_cases hi : i.val % 2 = 0
    · have hj : ¬ (i.val + 1) % 2 = 0 := by omega
      exact intermediate_value_Ioo hle continuous_hardyZ.continuousOn
        ⟨by simpa [hi] using hl, by simpa [hj] using hu⟩
    · have hj : (i.val + 1) % 2 = 0 := by omega
      exact intermediate_value_Ioo' hle continuous_hardyZ.continuousOn
        ⟨by simpa [hj] using hu, by simpa [hi] using hl⟩
  choose f hf hg using hzero
  refine ⟨f, ?_, fun i => ⟨hf i, (hardyZ_eq_zero_iff _).mp (hg i)⟩⟩
  intro i j hij
  have hsep : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
  exact (hf i).2.trans_le ((sample_heights_mono.monotone hsep).trans (hf j).1.le)

/-- Page 5 Section 2.5. A positive zero sum supported below 200 is the
finite sum of its weights on the sampled critical line zeros. -/
private theorem positiveZeroSum_sampled_ordinates
    {f : Fin 79 → ℝ} (hf : StrictMono f)
    (hzero : ∀ i, f i ∈ Set.Ioo (sampleHeight i.castSucc : ℝ) (sampleHeight i.succ) ∧
      riemannZeta (1 / 2 + f i * I) = 0)
    (φ : ℂ → ℝ)
    (hcut : ∀ z : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      200 ≤ (z : ℂ).im → φ z = 0) :
    positiveZeroSum φ = ∑ i, φ (1 / 2 + f i * I) := by
  classical
  let Z := {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}
  have hstrip (i : Fin 79) :
      0 < f i ∧ f i < 200 ∧ riemannZeta (1 / 2 + f i * I) = 0 := by
    have h := (hzero i).1
    exact ⟨((by norm_num : (0 : ℝ) < 14).trans_le (sample_height_bounds i.castSucc).1).trans h.1,
      h.2.trans_le (sample_height_bounds i.succ).2, (hzero i).2⟩
  let g (i : Fin 79) : Z := ⟨1 / 2 + f i * I, (hzero i).2, by norm_num, by norm_num⟩
  have hgim (i : Fin 79) : (g i).1.im = f i := by simp [g]
  have hginj : Function.Injective g := by
    intro i j hij
    apply hf.injective
    simpa only [hgim] using congrArg (fun z : Z => z.1.im) hij
  have hcover : Finset.univ.image g = positiveZerosBelow 200 := by
    ext z
    rw [Finset.mem_image, mem_positiveZerosBelow]
    constructor
    · rintro ⟨i, -, rfl⟩
      rw [hgim]
      exact ⟨(hstrip i).1, (hstrip i).2.1⟩
    · intro h
      have hset := (backlund_count_exhaustion f hf.injective hstrip).2
      have hz : z.1 ∈ Set.range (fun i => (1 / 2 : ℂ) + f i * I) := by
        rw [hset]
        exact ⟨z.2.1, z.2.2.1, z.2.2.2, h.1, h.2⟩
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩
  rw [positiveZeroSum_eq_finite 200 φ hcut, ← hcover, Finset.sum_image hginj.injOn]
  have hmult (i : Fin 79) : analyticOrderNatAt riemannZeta (g i : ℂ) = 1 := by
    apply backlund_strip_zeros_simple (g i).2.1 (g i).2.2.1 (g i).2.2.2
    · rw [hgim]; exact (hstrip i).1
    · rw [hgim]; exact (hstrip i).2.1
  simp only [hmult, Nat.cast_one, one_mul, g]

/-- Page 5 Section 2.5. The strict count through 200 is the number of
sampled ordinates strictly below the requested height. -/
private theorem zeroCount_sampled_ordinates
    {f : Fin 79 → ℝ} (hf : StrictMono f)
    (hzero : ∀ i, f i ∈ Set.Ioo (sampleHeight i.castSucc : ℝ) (sampleHeight i.succ) ∧
      riemannZeta (1 / 2 + f i * I) = 0)
    {T : ℝ} (hT : T ≤ 200) :
    zeroCount T = ((Finset.univ.filter fun i => f i < T).card : ℝ) := by
  classical
  unfold zeroCount
  rw [positiveZeroSum_sampled_ordinates hf hzero _
    (fun z hz => ite_eq_right (not_lt_of_ge (hT.trans hz)))]
  have him (i : Fin 79) : ((1 / 2 : ℂ) + f i * I).im = f i := by norm_num
  simp only [him, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Page 6 display 2.32. At the sampled endpoints the Riemann von Mangoldt
main term is within one half of the sample index. -/
private theorem count_main_at_sample (i : Fin 80) :
    (i.val : ℝ) - 1 / 2 ≤ countMain (sampleHeight i) ∧
      countMain (sampleHeight i) ≤ (i.val : ℝ) + 1 / 2 := by
  have hc : ∀ i : Fin 80,
      (2 * piGuess) * ((i.val : ℚ) - 1 / 2 - 7 / 8) + 1 / 10000 ≤
        sampleHeight i * (ratioLog i - 1 - 1 / 1000000) ∧
      sampleHeight i * (ratioLog i - 1 + 1 / 1000000) + 1 / 10000 ≤
        (2 * piGuess) * ((i.val : ℚ) + 1 / 2 - 7 / 8) := by decide +kernel
  have ht : 0 ≤ (sampleHeight i : ℝ) := by linarith [(sample_height_bounds i).1]
  have hlog := abs_le.mp (sample_ratio_log i)
  have hL := mul_le_mul_of_nonneg_left (show (ratioLog i : ℝ) - 1 - 1 / 1000000 ≤
    Real.log (sampleHeight i / (2 * π)) - 1 by linarith [hlog.1]) ht
  have hU := mul_le_mul_of_nonneg_left (show Real.log (sampleHeight i / (2 * π)) - 1 ≤
    (ratioLog i : ℝ) - 1 + 1 / 1000000 by linarith [hlog.2]) ht
  have hpi (x : ℝ) (hx : |x| ≤ 80) : |2 * (π - (piGuess : ℝ)) * x| ≤ 1 / 10000 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hp := mul_le_mul_of_nonneg_left pi_error (by norm_num : (0 : ℝ) ≤ 2)
    exact (mul_le_mul hp hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hi : (i.val : ℝ) < 80 := by exact_mod_cast i.isLt
  have hpiL := (abs_le.mp (hpi ((i.val : ℝ) - 1 / 2 - 7 / 8) (by rw [abs_le]; constructor <;> linarith))).2
  have hpiU := (abs_le.mp (hpi ((i.val : ℝ) + 1 / 2 - 7 / 8) (by rw [abs_le]; constructor <;> linarith))).1
  have hL' := (Rat.cast_le (K := ℝ)).mpr (hc i).1
  have hU' := (Rat.cast_le (K := ℝ)).mpr (hc i).2
  push_cast at hL' hU'
  have hs : ((sampleHeight i : ℚ) : ℝ) = sampleHeight i := by
    simp [sampleHeight]
  rw [hs] at hL' hU'
  have hπ : 0 < 2 * π := by positivity
  have heq : countMain (sampleHeight i) =
      sampleHeight i * (Real.log (sampleHeight i / (2 * π)) - 1) / (2 * π) + 7 / 8 := by
    unfold countMain
    ring
  rw [heq]
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hπ]
    nlinarith only [hL', hL, hpiL]
  · rw [← le_sub_iff_add_le, div_le_iff₀ hπ]
    nlinarith only [hU', hU, hpiU]

/-- Page 6 display 2.32. The main term increases above two pi. -/
private theorem count_main_mono_above : MonotoneOn countMain (Set.Ici (2 * π)) := by
  have haux : MonotoneOn (fun x : ℝ => x * Real.log x - x) (Set.Ici 1) := by
    have hd (x : ℝ) (hx : 0 < x) :
        HasDerivAt (fun y : ℝ => y * Real.log y - y) (Real.log x) x := by
      have h := (Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)
      change HasDerivAt (fun y : ℝ => y * Real.log y - y) (Real.log x + 1 - 1) x at h
      simpa only [add_sub_cancel_right] using h
    refine monotoneOn_of_deriv_nonneg (f := fun x : ℝ => x * Real.log x - x)
      (convex_Ici _) (Real.continuous_mul_log.sub continuous_id).continuousOn ?_ ?_
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      exact (hd x (by linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hd x (by linarith)).deriv]
      exact Real.log_nonneg hx.le
  intro s hs t ht hst
  have hπ : 0 < 2 * π := by positivity
  have h1s : (1 : ℝ) ≤ s / (2 * π) := by rwa [le_div_iff₀ hπ, one_mul]
  have h1t : (1 : ℝ) ≤ t / (2 * π) := by rwa [le_div_iff₀ hπ, one_mul]
  exact add_le_add (haux h1s h1t (div_le_div_of_nonneg_right hst hπ.le)) le_rfl

/-- Page 11 Theorem 3.2 part d. Beyond 14.134 a count error of two
fits Rosser's bound. -/
private theorem rosser_bound_of_error_le_two {T : ℝ} (hT : 14.134 ≤ T)
    (herr : |zeroCount T - countMain T| ≤ 2) :
    |zeroCount T - countMain T| ≤ countRemainder T := by
  have hTpos : 0 < T := by linarith
  have hexp : Real.exp 2 ≤ T := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2).trans (by linarith)
  have hlog := (Real.le_log_iff_exp_le hTpos).mpr hexp
  have hloglog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hlog
  unfold countRemainder
  linarith [Real.log_two_gt_d9]

/-- Rosser page 223 Theorem 18 in the strict count convention of P0059.
The error is less than two from 14 to 200. -/
theorem count_error_lt_two_through_200 {T : ℝ} (hT : 14 ≤ T) (hTop : T ≤ 200) :
    |zeroCount T - countMain T| < 2 := by
  classical
  obtain ⟨f, hf, hzero⟩ := sampled_ordinates
  have hcnt := zeroCount_sampled_ordinates hf hzero hTop
  have htπ : T ∈ Set.Ici (2 * π) := by
    change 2 * π ≤ T
    linarith [Real.pi_lt_four]
  have hsπ (i : Fin 80) : (sampleHeight i : ℝ) ∈ Set.Ici (2 * π) := by
    change 2 * π ≤ (sampleHeight i : ℝ)
    linarith [Real.pi_lt_four, (sample_height_bounds i).1]
  by_cases hend : (sampleHeight (Fin.last 79) : ℝ) ≤ T
  · have hfT (i : Fin 79) : f i < T := (hzero i).1.2.trans_le
      ((sample_heights_mono.monotone (Fin.le_last _)).trans hend)
    have hN : zeroCount T = 79 := by simpa [hfT] using hcnt
    have hML := (count_main_at_sample (Fin.last 79)).1.trans
      (count_main_mono_above (hsπ _) htπ hend)
    have hMU : countMain T ≤ 80 := by
      apply (count_main_mono_above htπ (show (200 : ℝ) ∈ Set.Ici (2 * π) by
        change 2 * π ≤ 200; linarith [Real.pi_lt_four]) hTop).trans
      have hx : (200 : ℝ) / (2 * π) ≤ 31.832 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [Real.pi_gt_d6]
      have h := Real.log_nonneg (show (1 : ℝ) ≤ 200 / (2 * π) by
        rw [le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four])
      unfold countMain
      nlinarith only [mul_le_mul (sub_le_sub_right LeanLab.HelfgottMajor.Backlund755.log_height_ratio_lt.le 1)
        hx (by positivity : 0 ≤ (200 : ℝ) / (2 * π)) (by norm_num : (0 : ℝ) ≤ 3.465 - 1)]
    rw [hN, abs_lt]
    norm_num [Fin.last] at hML
    constructor <;> linarith
  · let s : Finset (Fin 80) := Finset.univ.filter fun j => (sampleHeight j : ℝ) ≤ T
    have hzero_mem : (0 : Fin 80) ∈ s := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      norm_num [sampleHeight, sampleQuarter]
      linarith
    have hs : s.Nonempty := ⟨0, hzero_mem⟩
    let j := s.max' hs
    have hjm : j ∈ s := Finset.max'_mem s hs
    have hjs : (sampleHeight j : ℝ) ≤ T := (Finset.mem_filter.mp hjm).2
    have hj : j.val < 79 := by
      by_contra! hj
      have he : j = Fin.last 79 := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
      exact hend (he ▸ hjs)
    let i : Fin 79 := ⟨j.val, hj⟩
    have hjs' : (sampleHeight i.castSucc : ℝ) ≤ T := hjs
    have hnext : T < (sampleHeight i.succ : ℝ) := by
      by_contra! hn
      have hmem : i.succ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      have hle := Finset.le_max' s i.succ hmem
      change j.val + 1 ≤ j.val at hle
      omega
    have hNlo : (i.val : ℝ) ≤ zeroCount T := by
      rw [hcnt, ← Fin.card_Iio i]
      exact_mod_cast (Finset.card_le_card (s := Finset.Iio i) (t := Finset.univ.filter fun k => f k < T)
        (fun k hk => by
          have hk' := Finset.mem_Iio.mp hk
          have hki : k.succ ≤ i.castSucc := Nat.succ_le_of_lt hk'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hzero k).1.2.trans_le
            ((sample_heights_mono.monotone hki).trans hjs')⟩))
    have hNhi : zeroCount T ≤ (i.val : ℝ) + 1 := by
      rw [hcnt, ← Nat.cast_one, ← Nat.cast_add, ← Fin.card_Iic i]
      exact_mod_cast (Finset.card_le_card (s := Finset.univ.filter fun k => f k < T) (t := Finset.Iic i)
        (fun k hk => by
          rw [Finset.mem_Iic]
          by_contra! hki
          have hsep : i.succ ≤ k.castSucc := Nat.succ_le_of_lt hki
          exact (not_lt_of_ge (hnext.le.trans
            ((sample_heights_mono.monotone hsep).trans (hzero k).1.1.le))) (Finset.mem_filter.mp hk).2))
    have hML := (count_main_at_sample i.castSucc).1.trans
      (count_main_mono_above (hsπ _) htπ hjs')
    have hMU := (count_main_mono_above htπ (hsπ _) hnext.le).trans
      (count_main_at_sample i.succ).2
    change (i.val : ℝ) - 1 / 2 ≤ countMain T at hML
    change countMain T ≤ ((i.val + 1 : ℕ) : ℝ) + 1 / 2 at hMU
    push_cast at hMU
    rw [abs_lt]
    constructor <;> linarith

/-- Page 6 display 2.32. The Rosser bound holds through ordinate 200,
including every jump of the strict count in that range. -/
theorem rosser_bound_through_200 {T : ℝ} (hT : 2 ≤ T) (hTop : T ≤ 200) :
    |zeroCount T - countMain T| ≤ countRemainder T := by
  by_cases hlow : T ≤ 14.134
  · exact Task807.rosser_bound_through_14_134 hT hlow
  exact rosser_bound_of_error_le_two (le_of_not_ge hlow)
    (count_error_lt_two_through_200 (by linarith) hTop).le

/-- Page 6 display 2.32. CONDITIONAL ON the Rosser count estimate for
heights strictly above 200. The checked finite range supplies the other heights. -/
theorem rosserCountBound_of_above_200
    (hUpper : ∀ T : ℝ, 200 < T → |zeroCount T - countMain T| ≤ countRemainder T) :
    RosserCountBound := by
  intro T hT
  rcases le_or_gt T 200 with h | h
  · exact rosser_bound_through_200 hT h
  · exact hUpper T h

/-- Page 5 Theorem 2.4 part a. The top edge of the Backlund certificate
contains no strip zero. -/
private theorem no_strip_zero_at_200 {z : ℂ} (hre : 0 < z.re) (hre' : z.re < 1)
    (him : z.im = 200) : riemannZeta z ≠ 0 := by
  have hright (w : ℂ) (hhalf : 1 / 2 ≤ w.re) (hmax : w.re ≤ 2) (hi : w.im = 200) :
      riemannZeta w ≠ 0 := by
    have hw : (w.re : ℂ) + (200 : ℂ) * I = w := Complex.ext (by simp) (by simp [hi])
    have herror := (Complex.abs_re_le_norm _).trans
      (LeanLab.HelfgottMajor.Backlund755.zeta_sum64_error w.re 200 hhalf hmax (by norm_num))
    have hsmall : LeanLab.HelfgottMajor.Backlund755.sumError (200 : ℝ) < 1 / 2 := by
      norm_num [LeanLab.HelfgottMajor.Backlund755.sumError]
    have hsum := LeanLab.HelfgottMajor.Backlund755.horizontal_sum_gt_half w.re hhalf hmax
    simp only [Complex.ofReal_ofNat, Complex.sub_re] at herror
    have hpositive : 0 < (riemannZeta ((w.re : ℂ) + (200 : ℂ) * I)).re := by
      linarith [(abs_le.mp herror).1]
    intro hwzero
    rw [hw, hwzero, Complex.zero_re] at hpositive
    exact (lt_irrefl 0) hpositive
  intro hz
  rcases le_or_gt (1 / 2 : ℝ) z.re with h | h
  · exact hright z h (by linarith) him hz
  · exact hright (1 - starRingEnd ℂ z)
      (by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith)
      (by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith)
      (by simp [him])
      (LeanLab.HelfgottMajor.ZeroCount1623.riemannZeta_reflect_zero hz hre hre')

/-- Rosser page 223 Theorem 19, in the inclusive count convention.
The nonstrict bound from display 2.32 holds from 2 through 200. -/
theorem inclusive_rosser_bound_through_200 {T : ℝ} (hT : 2 ≤ T) (hTop : T ≤ 200) :
    |inclusiveCount T - countMain T| ≤ countRemainder T := by
  have hstrict := abs_le.mp (rosser_bound_through_200 hT hTop)
  have hmono := zeroCount_le_inclusive T
  refine abs_le.mpr ⟨by linarith, ?_⟩
  suffices hUpper : inclusiveCount T ≤ countMain T + countRemainder T by linarith
  rcases lt_or_eq_of_le hTop with hlt | rfl
  · have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    have hcont : ContinuousAt (fun U => countMain U + countRemainder U) T := by
      unfold countMain countRemainder
      fun_prop (disch := positivity)
    apply ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Filter.Tendsto (fun U => countMain U + countRemainder U) (𝓝[>] T) (𝓝 _))
    filter_upwards [Ioo_mem_nhdsGT hlt] with U hU
    have hle := inclusiveCount_le_zeroCount hU.1
    have herr := (abs_le.mp (rosser_bound_through_200 (hT.trans hU.1.le) hU.2.le)).2
    linarith
  · have heq : inclusiveCount 200 = zeroCount 200 := by
      unfold inclusiveCount zeroCount positiveZeroSum
      apply tsum_congr
      intro z
      have hne : (z : ℂ).im ≠ 200 :=
        fun he => no_strip_zero_at_200 z.2.2.1 z.2.2.2 he z.2.1
      have he : (z : ℂ).im ≤ 200 ↔ (z : ℂ).im < 200 :=
        ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
      simp only [he]
    rw [heq]
    linarith

/-- Page 6 display 2.32 and Rosser page 223 Theorem 19. The nonstrict inclusive
bound is CONDITIONAL ON its range strictly above 200. -/
theorem inclusive_rosser_bound_of_above_200
    (hUpper : ∀ T : ℝ, 200 < T → |inclusiveCount T - countMain T| ≤ countRemainder T)
    {T : ℝ} (hT : 2 ≤ T) : |inclusiveCount T - countMain T| ≤ countRemainder T := by
  rcases le_or_gt T 200 with h | h
  · exact inclusive_rosser_bound_through_200 hT h
  · exact hUpper T h

/-- Page 5 Theorem 2.4 part a. The Backlund zeros verify the critical
line through height 200, including the top edge. -/
theorem verified_height_through_200 : VerifiedHeight 200 := by
  apply TableTwoInclusive796.verified_height_iff_open_strip.mpr
  intro z hz hre hre' him htop
  rcases lt_or_eq_of_le htop with hlt | he
  · exact backlund_strip_count_and_line.2 z ⟨hz, hre, hre', him, hlt⟩
  · exact (no_strip_zero_at_200 hre hre' he hz).elim

/-- Page 6 displays 2.29 and 2.30. At cutoff 200 there are 79 positive
critical line zeros, with reciprocal ordinate sum at most 0.958. -/
theorem low_zero_data_through_200 : LowZeroData 200 79 0.958 := by
  classical
  obtain ⟨f, hf, hzero⟩ := sampled_ordinates
  have hf200 (i : Fin 79) : f i < 200 :=
    (hzero i).1.2.trans_le (sample_height_bounds i.succ).2
  have hcut (z : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hz : 200 ≤ (z : ℂ).im) : ¬ (z : ℂ).im ≤ 200 :=
    fun h => no_strip_zero_at_200 z.2.2.1 z.2.2.2 (le_antisymm h hz) z.2.1
  have hform (i : Fin 79) : ((1 / 2 : ℂ) + f i * I).re = 1 / 2 ∧
      ((1 / 2 : ℂ) + f i * I).im = f i := by
    constructor <;> norm_num
  have hN := zeroCount_sampled_ordinates hf hzero (le_refl (200 : ℝ))
  refine ⟨?_, by simpa [hf200] using hN, ?_⟩
  · rw [positiveZeroSum_sampled_ordinates hf hzero _ (fun z hz => ite_eq_right
      (fun h : (z : ℂ).re = 1 / 2 ∧ (z : ℂ).im ≤ 200 => hcut z hz h.2))]
    simp [(hf200 _).le]
  · rw [positiveZeroSum_sampled_ordinates hf hzero _ (fun z hz => ite_eq_right
      (fun h : (z : ℂ).re = 1 / 2 ∧ (z : ℂ).im ≤ 200 => hcut z hz h.2))]
    simp only [(hform _).1, (hform _).2, (hf200 _).le, true_and, ite_true]
    have hsum : (∑ i : Fin 79, 1 / (sampleHeight i.castSucc : ℚ)) ≤ 0.958 := by
      decide +kernel
    have hsum' := (Rat.cast_le (K := ℝ)).mpr hsum
    push_cast [sampleHeight] at hsum'
    refine (Finset.sum_le_sum (fun i _ => one_div_le_one_div_of_le ?_ (hzero i).1.1.le)).trans ?_
    · linarith [(sample_height_bounds i.castSucc).1]
    · simpa only [sampleHeight] using hsum'

/-- Page 6 display 2.31 and page 11 Theorem 3.2 part c, restricted to heights
through 200. The critical-line certificate excludes the zero-free region. -/
theorem zero_free_region_through_200 (z : ℂ) (hlo : 2 ≤ |z.im|) (hhi : |z.im| ≤ 200)
    (hre : 1 - 1 / (5.69693 * Real.log |z.im|) ≤ z.re) : riemannZeta z ≠ 0 := by
  have hlog : (1 / 2 : ℝ) < Real.log |z.im| :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) hlo)
  have hden : 2 < 5.69693 * Real.log |z.im| := by linarith
  have hfrac : 1 / (5.69693 * Real.log |z.im|) < (1 / 2 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hhalf : (1 / 2 : ℝ) < z.re := by linarith
  intro hz
  have htop : z.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  by_cases him : 0 ≤ z.im
  · rw [abs_of_nonneg him] at hhi
    linarith [verified_height_through_200 z hz (by linarith) htop.le him hhi]
  · have hneg : z.im < 0 := lt_of_not_ge him
    rw [abs_of_neg hneg] at hhi
    have hconj : riemannZeta (starRingEnd ℂ z) = 0 := by
      rw [riemannZeta_conj, hz, map_zero]
    have h := verified_height_through_200 (starRingEnd ℂ z) hconj
      (by simp only [Complex.conj_re]; linarith) (by simpa using htop.le)
      (by simp only [Complex.conj_im]; linarith) (by simpa using hhi)
    simp only [Complex.conj_re] at h
    linarith

end LeanLab.KadiriLumley2014.Task834
