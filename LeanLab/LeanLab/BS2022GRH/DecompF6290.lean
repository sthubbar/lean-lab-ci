/-
SPLIT of the open leaf `li_gt_pi` in LeanLab.BS2022GRH.BrentRangeS63, FREE-nv-6 task6290.

The target `∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 → primeCount x < liPV x`
is split into prime-endpoint range leaves. The proved reduction
`BrentRangeS63.li_gt_pi_of_primes` (primeCount only jumps at primes and liPV is
monotone on `[2, ∞)`) turns positivity at every prime `p ≤ 49·10⁸` into the full
real-interval statement; `li_gt_pi_F6290` below is exactly that application, with
no sorry. Each LEAF is one strict inequality on one subrange of primes, strictly
easier than the target because each range is a proper subrange of `p ≤ 49·10⁸`.

AI wrote this Lean code, Mistral Large 4, FREE-nv-6 task6290, 2026-12-05.
Binary Goldbach is OPEN.
-/
import LeanLab.BS2022GRH.BrentRangeS63
import LeanLab.BS2022GRH.LiTwo
import LeanLab.Common.U1391RS33
set_option Elab.async false

namespace LeanLab.BS2022GRH.DecompF6290
open Real
open LeanLab.BS2022GRH.PaperInputs148
open MeasureTheory intervalIntegral Set
open LeanLab.Verifications.Top50
open LeanLab.Verifications.Top50.Bits
open LeanLab.Common.U1391

noncomputable section

private lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun t ht => by
      rw [Set.mem_uIcc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)
  · intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩
    · exact (log_pos (by linarith)).ne'
    · exact (log_pos (by linarith)).ne'

/-- `∫₀ᵘ dt/(1+t) = log (1+u)`. -/
private lemma integral_one_div_one_add {u : ℝ} (hu : 0 ≤ u) :
    (∫ t in (0 : ℝ)..u, 1 / (1 + t)) = log (1 + u) := by
  have hii : IntervalIntegrable (fun t : ℝ => 1 / (1 + t)) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      rw [mem_uIcc] at ht
      have ht0 : 0 ≤ t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have : (0:ℝ) < 1 + t := by linarith
      positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := u) (f := fun t : ℝ => log (1 + t))
    (f' := fun t : ℝ => 1 / (1 + t))
    (fun x hx => by
      rw [mem_uIcc] at hx
      have hx0 : 0 ≤ x := by rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have hne : (1 + x : ℝ) ≠ 0 := by positivity
      have := ((hasDerivAt_id x).const_add 1).log hne
      simpa using this)
    hii
  simpa using h

/-- `log (1 + u) ≥ u - u²/2` for `u ≥ 0`. -/
private lemma log_one_add_ge_quadratic {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ log (1 + u) := by
  have hlog := integral_one_div_one_add hu
  have hlin : IntervalIntegrable (fun t : ℝ => 1 - t) volume 0 u :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 u
  have hii : IntervalIntegrable (fun t : ℝ => 1 / (1 + t)) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      rw [mem_uIcc] at ht
      have ht0 : 0 ≤ t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have : (0:ℝ) < 1 + t := by linarith
      positivity
  have hmono : (∫ t in (0 : ℝ)..u, (1 - t)) ≤ ∫ t in (0 : ℝ)..u, 1 / (1 + t) := by
    apply intervalIntegral.integral_mono_on hu hlin hii
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hp : (0:ℝ) < 1 + t := by linarith
    rw [le_div_iff₀ hp]
    nlinarith
  have hval : (∫ t in (0 : ℝ)..u, (1 - t)) = u - u ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    try ring
  exact le_of_eq_of_le hval.symm (le_of_le_of_eq hmono hlog)

/-- `log (1 + u) ≤ u - u²/2 + u³/3` for `u ≥ 0`. -/
private lemma log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hlog := integral_one_div_one_add hu
  have hii : IntervalIntegrable (fun t : ℝ => 1 / (1 + t)) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.add continuousOn_id
    · intro t ht
      rw [mem_uIcc] at ht
      have ht0 : 0 ≤ t := by rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have : (0:ℝ) < 1 + t := by linarith
      positivity
  have hquad : IntervalIntegrable (fun t : ℝ => 1 - t + t ^ 2) volume 0 u :=
    (by fun_prop : Continuous fun t : ℝ => 1 - t + t ^ 2).intervalIntegrable 0 u
  have hmono : (∫ t in (0 : ℝ)..u, 1 / (1 + t)) ≤ ∫ t in (0 : ℝ)..u, (1 - t + t ^ 2) := by
    apply intervalIntegral.integral_mono_on hu hii hquad
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hp : (0:ℝ) < 1 + t := by linarith
    rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg t]
  have hval : (∫ t in (0 : ℝ)..u, (1 - t + t ^ 2)) = u - u ^ 2 / 2 + u ^ 3 / 3 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub intervalIntegrable_id)
        ((by fun_prop : Continuous fun t : ℝ => t ^ 2).intervalIntegrable (0:ℝ) u),
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, integral_pow (n := 2)]
    try ring
  exact le_of_eq_of_le hlog.symm (le_of_le_of_eq hmono hval)


private lemma intervalIntegrable_affine {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / (log a + (t - a) / a)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · exact continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const a)
  · intro t ht
    have hla : 0 < log a := log_pos ha
    have ha0 : 0 < a := by linarith
    have ht0 : a ≤ t := by
      rw [mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · linarith
    have : log a + (t - a) / a = log a - 1 + t * (1 / a) := by
      field_simp
      ring
    rw [this]
    have h1 : 0 ≤ t * (1 / a) := mul_nonneg (by linarith) (by positivity)
    have h2 : 0 < log a - 1 + t * (1 / a) := by
      have h3 : 1 ≤ t * (1 / a) := by
        rw [mul_one_div, le_div_iff₀ ha0]
        linarith
      linarith
    positivity

/-- **Tangent minorant**: for `2 ≤ a ≤ b`,
`∫ₐᵇ dt / log t ≥ a · log (1 + (b-a)/(a log a))`. -/
private lemma integral_inv_log_ge {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    a * log (1 + (b - a) / (a * log a)) ≤ ∫ t in a..b, 1 / log t := by
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := by linarith
  have hla : 0 < log a := log_pos ha1
  have ha0 : 0 < a := by linarith
  have hii1 := intervalIntegrable_inv_log ha1 hb1
  have hii2 := intervalIntegrable_affine (a := a) (b := b) ha1 hab
  have hmono : (∫ t in a..b, 1 / (log a + (t - a) / a)) ≤ ∫ t in a..b, 1 / log t := by
    apply intervalIntegral.integral_mono_on hab hii2 hii1
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hlt : log t ≤ log a + (t - a) / a := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < t / a by positivity)
      rw [Real.log_div ht0.ne' ha0.ne'] at h
      have e : t / a - 1 = (t - a) / a := by field_simp
      linarith
    have hpos : 0 < log a + (t - a) / a := by
      have h1 : 0 ≤ (t - a) / a := by
        apply div_nonneg _ (by linarith)
        linarith [ht.1]
      linarith
    exact one_div_le_one_div_of_le (log_pos ht1) hlt
  have hval : (∫ t in a..b, 1 / (log a + (t - a) / a))
      = a * log (1 + (b - a) / (a * log a)) := by
    have hd : ∀ x ∈ uIcc a b,
        HasDerivAt (fun t : ℝ => a * log (log a + (t - a) / a)) (1 / (log a + (x - a) / a)) x := by
      intro x hx
      rw [mem_uIcc] at hx
      have hx1 : a ≤ x := by rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have hg : HasDerivAt (fun t : ℝ => log a + (t - a) / a) (1 / a) x := by
        have h1 : HasDerivAt (fun t : ℝ => (t - a) / a) (1 / a) x := by
          simpa using ((hasDerivAt_id x).sub_const a).div_const a
        simpa using h1.const_add (log a)
      have hne : (log a + (x - a) / a : ℝ) ≠ 0 := by
        have h1 : 0 ≤ (x - a) / a := by
          apply div_nonneg _ (by linarith)
          linarith
        linarith
      have h2 := (hg.log hne).const_mul a
      convert h2 using 1
      field_simp
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii2
    have hb' : log a + (b - a) / a = (1 + (b - a) / (a * log a)) * log a := by
      field_simp
      try ring
    have h1 : (0:ℝ) < 1 + (b - a) / (a * log a) := by
      have : 0 ≤ (b - a) / (a * log a) := by
        apply div_nonneg _ (by positivity)
        linarith
      linarith
    rw [this, hb', Real.log_mul h1.ne' hla.ne']
    have h0 : log a + ((a : ℝ) - a) / a = log a := by ring
    rw [h0]
    try ring
  linarith [hmono, hval ▸ hmono]

/-- **Rational form**: if `C ≥ log a` and `2 ≤ a ≤ b` then
`(b-a)/C - (b-a)²/(2 a C²) ≤ ∫ₐᵇ dt / log t`. -/
private lemma integral_inv_log_ge_rat {a b C : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hC : log a ≤ C) (hC1 : 0 < C) :
    (b - a) / C - (b - a) ^ 2 / (2 * a * C ^ 2) ≤ ∫ t in a..b, 1 / log t := by
  have ha1 : 1 < a := by linarith
  have hla : 0 < log a := log_pos ha1
  have ha0 : 0 < a := by linarith
  have h0 : 0 ≤ b - a := by linarith
  set v : ℝ := (b - a) / (a * log a) with hv
  set u : ℝ := (b - a) / (a * C) with hu
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huv : u ≤ v := by
    rw [hu, hv]
    gcongr <;> nlinarith
  have hlog : a * log (1 + u) ≤ a * log (1 + v) := by
    have h1 : log (1 + u) ≤ log (1 + v) := log_le_log (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hquad := log_one_add_ge_quadratic hu0
  have key : (b - a) / C - (b - a) ^ 2 / (2 * a * C ^ 2) ≤ a * log (1 + u) := by
    have e : a * (u - u ^ 2 / 2) = (b - a) / C - (b - a) ^ 2 / (2 * a * C ^ 2) := by
      rw [hu]
      field_simp
      try ring
    have h2 : a * (u - u ^ 2 / 2) ≤ a * log (1 + u) := mul_le_mul_of_nonneg_left hquad (by linarith)
    linarith
  have hmain := integral_inv_log_ge ha hab
  rw [← hv] at hmain
  linarith


private lemma liPV_add_int {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    liPV b = liPV a + ∫ t in a..b, 1 / log t := by
  have h1 := liPV_eq_add ha
  have h2 := liPV_eq_add (le_trans ha hab)
  have hsplit : (∫ t in (2:ℝ)..a, 1 / log t) + (∫ t in a..b, 1 / log t)
      = ∫ t in (2:ℝ)..b, 1 / log t :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log (by linarith) (by linarith))
      (intervalIntegrable_inv_log (by linarith) (by linarith))
  linarith

private lemma primeCount_mono {x y : ℝ} (hxy : x ≤ y) : primeCount x ≤ primeCount y := by
  unfold primeCount
  have h1 : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have h2 : ((Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime)).card
      ≤ ((Finset.range (⌊y⌋₊ + 1)).filter (fun p => p.Prime)).card := by
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    exact Finset.range_subset_range.mpr (by omega)
  exact_mod_cast h2

private lemma primeCount_nat_pred {b : ℕ} (hb : 1 ≤ b) :
    primeCount ((b : ℝ) - 1) = (((Finset.range b).filter (fun n => n.Prime)).card : ℝ) := by
  have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub hb, Nat.cast_one]
  have hfloor : ⌊(b : ℝ) - 1⌋₊ = b - 1 := by
    rw [← hcast, Nat.floor_natCast]
  unfold primeCount
  rw [hfloor]
  have hb' : b - 1 + 1 = b := Nat.sub_add_cancel hb
  rw [hb']

/-- `log (2^k (1+u)) ≤ k log 2 + u - u²/2 + u³/3`, for `u ≥ 0`. -/
private lemma log_bound_dyadic {k : ℕ} {u : ℝ} (hu0 : 0 ≤ u) :
    log ((2:ℝ)^k * (1 + u)) ≤ (k:ℝ) * 0.6931471808 + (u - u ^ 2 / 2 + u ^ 3 / 3) := by
  have h2 : log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have hk : (0:ℝ) ≤ (k:ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h2 hk
  have h1 : log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := log_one_add_le_cubic hu0
  have hpos : (0:ℝ) < (2:ℝ)^k := by positivity
  have hne : (1 + u : ℝ) ≠ 0 := by linarith
  rw [Real.log_mul hpos.ne' hne, Real.log_pow]
  linarith

/-- `log (2^k (3/2) (1+u)) ≤ k log 2 + log (3/2) + u - u²/2 + u³/3`, for `u ≥ 0`. -/
private lemma log_bound_half {k : ℕ} {u : ℝ} (hu0 : 0 ≤ u) :
    log ((2:ℝ)^k * (3/2) * (1 + u))
      ≤ (k:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3)
        + (u - u ^ 2 / 2 + u ^ 3 / 3) := by
  have h2 : log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have hk : (0:ℝ) ≤ (k:ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h2 hk
  have h1 : log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := log_one_add_le_cubic hu0
  have h3 : log ((3:ℝ)/2) ≤ 1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3 := by
    have h := log_one_add_le_cubic (u := (1/2:ℝ)) (by norm_num)
    have he : (1:ℝ) + 1/2 = 3/2 := by norm_num
    rw [he] at h
    exact h
  have hpos : (0:ℝ) < (2:ℝ)^k := by positivity
  have hne1 : (1 + u : ℝ) ≠ 0 := by linarith
  have hne2 : ((3:ℝ)/2) ≠ 0 := by norm_num
  rw [Real.log_mul (by positivity) hne1, Real.log_mul hpos.ne' hne2, Real.log_pow]
  linarith

/-- Primality by trial division, for kernel `decide +kernel` up to `57² = 3249`. -/
private lemma trial_iff {n : ℕ} (hn : n < 3249) :
    (decide (2 ≤ n) && (List.range 57).all (fun d => d < 2 || n < d * d || n % d != 0)) = true
      ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    have hm57 : m < 57 := by
      by_contra hc
      have : 57 * 57 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    have := h m hm57
    rcases this with (h1 | h1) | h1
    · omega
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d _ => ?_⟩
    by_cases hd : d < 2
    · left; left; exact hd
    by_cases hdn : n < d * d
    · left; right; exact hdn
    right
    intro hmod
    exact h d (by omega) (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hmod)

private lemma card_primes_eq {N : ℕ} (hN : N ≤ 3249) [DecidablePred Nat.Prime] :
    ((Finset.range N).filter (fun n => n.Prime)).card =
      ((Finset.range N).filter (fun n => (decide (2 ≤ n) && (List.range 57).all
        (fun d => d < 2 || n < d * d || n % d != 0)) = true)).card := by
  rw [Finset.filter_congr (fun n hn => (trial_iff (by simp at hn; omega)).symm)]

private lemma log_le_two_S114 {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    log t ≤ 2 * (t - 1) / (t + 1) := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => log y - 2 * (y - 1) / (y + 1))
        ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hden : x + 1 ≠ 0 := by linarith
    have hn : HasDerivAt (fun y : ℝ => 2 * (y - 1)) (2 * 1) x :=
      ((hasDerivAt_id x).sub_const 1).const_mul 2
    have hd : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
    refine ((Real.hasDerivAt_log hx0.ne').sub (hn.div hd hden)).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn (fun y : ℝ => log y - 2 * (y - 1) / (y + 1)) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : 0 < x := hx
      rw [(hderiv x hx0).deriv]
      positivity
  have h := hmono (show t ∈ Ioi (0 : ℝ) from ht)
    (show (1 : ℝ) ∈ Ioi 0 from Set.mem_Ioi.mpr one_pos) ht1
  have h1 : (fun y : ℝ => log y - 2 * (y - 1) / (y + 1)) 1 = 0 := by norm_num
  rw [h1] at h
  simp only at h
  linarith

/-- On `(0, 1)`: `1/2 ≤ gli t`. -/
private lemma gli_ge_half_S114 {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 1 / 2 ≤ gli t := by
  have hL := log_le_two_S114 ht ht1.le
  have hc : 2 * (t - 1) / (t + 1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have h1 : 1 / (2 * (t - 1) / (t + 1)) ≤ 1 / log t := one_div_le_one_div_of_neg_of_le hc hL
  have hs : t - 1 ≠ 0 := by linarith
  have hs1 : t + 1 ≠ 0 := by linarith
  have e : 1 / (2 * (t - 1) / (t + 1)) - 1 / (t - 1) = 1 / 2 := by
    field_simp
    ring
  unfold gli
  linarith


/-- On `(0, 1)`: the geometric decomposition of `gli` with the tail bounded below by `1/2`. -/
private lemma gli_ge_decomp_S114 {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (∑ k ∈ Finset.range 63, t ^ k) + LiTwo.mfun t + t ^ 63 * (1 / 2) ≤ gli t := by
  have hg := gli_ge_half_S114 ht ht1
  have hgeom : (∑ k ∈ Finset.range 63, t ^ k) = (t ^ 63 - 1) / (t - 1) :=
    geom_sum_eq (by linarith : t ≠ 1) 63
  have hlog : log t ≠ 0 := (log_neg ht ht1).ne
  have hs : t - 1 ≠ 0 := by linarith
  have hid : gli t = (∑ k ∈ Finset.range 63, t ^ k) + LiTwo.mfun t + t ^ 63 * gli t := by
    rw [hgeom]; unfold LiTwo.mfun gli; field_simp; ring
  have hp : 0 ≤ t ^ 63 := by positivity
  have hm := mul_le_mul_of_nonneg_left hg hp
  linarith


/-- `H_63 - log 64 + 1/128 ≤ ∫₀¹ g`. -/
private lemma integral_left_ge_S114 :
    (∑ k ∈ Finset.range 63, (1 : ℝ) / (k + 1)) - log 64 + 1 / 128
      ≤ ∫ t in (0 : ℝ)..1, gli t := by
  have hP : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range 63, t ^ k) volume 0 1 :=
    (continuous_finsetSum _ (fun k _ => continuous_pow k)).intervalIntegrable 0 1
  have hT : IntervalIntegrable (fun t : ℝ => t ^ 63 * (1 / 2)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => t ^ 63 * (1 / 2))).intervalIntegrable 0 1
  have hR : IntervalIntegrable
      (fun t : ℝ => (∑ k ∈ Finset.range 63, t ^ k) + LiTwo.mfun t + t ^ 63 * (1 / 2))
      volume 0 1 := (hP.add LiTwo.mfun_ii).add hT
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hR
    (gli_ii le_rfl zero_le_one) (fun t ht => gli_ge_decomp_S114 ht.1 ht.2)
  have htail : ∫ t in (0 : ℝ)..1, t ^ 63 * (1 / 2) = 1 / 128 := by
    rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num
  rw [intervalIntegral.integral_add (hP.add LiTwo.mfun_ii) hT,
    intervalIntegral.integral_add hP LiTwo.mfun_ii, LiTwo.integral_geom, LiTwo.integral_mfun,
    htail] at hmono
  linarith


/-- `H_63 ≥ 4.7282659`, true `4.72826590...`. -/
private lemma harmonic63_ge_S114 : 4.7282659 ≤ ∑ k ∈ Finset.range 63, (1 : ℝ) / (k + 1) := by
  norm_num [Finset.sum_range_succ]



/-- The degree-8 polynomial minorant of `exp s * gli (exp s)` for `s > 0`. The polynomial is
written out here because a new `def` is not permitted; it is the `Pmin` of `SchoenfeldLiS76`. -/
private lemma Pmin_le_S114 {s : ℝ} (hs : 0 < s) :
    (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12 ≤ exp s * gli (exp s) := by
  have hE := Real.sum_le_exp_of_nonneg hs.le 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hE
  push_cast at hE
  set Q : ℝ := s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 720
    + s ^ 7 / 5040 + s ^ 8 / 40320 with hQ
  set E : ℝ := exp s - 1 with hEdef
  have hQE : Q ≤ E := by rw [hQ, hEdef]; nlinarith [hE]
  have hQpos : 0 < Q := by positivity
  have hEpos : 0 < E := lt_of_lt_of_le hQpos hQE
  have hd : 0 < 12 - 6 * s + s ^ 2 := by nlinarith [sq_nonneg (s - 3)]
  have hpoly : 12 * s ≤ (12 - 6 * s + s ^ 2) * Q := by
    have h : (12 - 6 * s + s ^ 2) * Q - 12 * s = s ^ 4 * (s / 60 + s ^ 2 / 120 + s ^ 3 / 420
      + s ^ 4 / 2016 + s ^ 5 / 20160 + s ^ 6 / 40320) := by rw [hQ]; ring
    have : 0 ≤ s ^ 4 * (s / 60 + s ^ 2 / 120 + s ^ 3 / 420
      + s ^ 4 / 2016 + s ^ 5 / 20160 + s ^ 6 / 40320) := by positivity
    linarith
  have h2 : 1 / E ≤ (12 - 6 * s + s ^ 2) / (12 * s) := by
    rw [div_le_div_iff₀ hEpos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQE hd.le]
  have h1 : Q / s ≤ E / s := div_le_div_of_nonneg_right hQE hs.le
  have e1 : Q / s = ∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    rw [hQ]; field_simp; ring
  have e2 : (12 - 6 * s + s ^ 2) / (12 * s) = 1 / s - 1 / 2 + s / 12 := by
    field_simp; ring
  have e3 : exp s * gli (exp s) = E / s + 1 / s - 1 - 1 / E := by
    unfold gli
    rw [Real.log_exp, ← hEdef]
    have : exp s = E + 1 := by rw [hEdef]; ring
    rw [this]
    field_simp
    ring
  rw [e3]
  linarith


/-- The integral of the polynomial minorant over `[0, L]`. -/
private lemma integral_Pmin_S114 (L : ℝ) :
    ∫ s in (0 : ℝ)..L, ((∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12)
    = L / 2 + 5 * L ^ 2 / 24 + L ^ 3 / 18 + L ^ 4 / 96 + L ^ 5 / 600 + L ^ 6 / 4320
      + L ^ 7 / 35280 + L ^ 8 / 322560 := by
  have hc : ∀ s, ((∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12) = 1 / 2 + 5 / 12 * s + 1 / 6 * s ^ 2 + 1 / 24 * s ^ 3
      + 1 / 120 * s ^ 4 + 1 / 720 * s ^ 5 + 1 / 5040 * s ^ 6 + 1 / 40320 * s ^ 7 := by
    intro s
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  simp only [hc]
  rw [intervalIntegral.integral_deriv_eq_sub' (fun x : ℝ => (1/2 : ℝ) * x ^ 1 + (5/24 : ℝ) * x ^ 2 + (1/18 : ℝ) * x ^ 3 + (1/96 : ℝ) * x ^ 4 + (1/600 : ℝ) * x ^ 5 + (1/4320 : ℝ) * x ^ 6 + (1/35280 : ℝ) * x ^ 7 + (1/322560 : ℝ) * x ^ 8)]
  · ring
  · funext x
    have h := (((((((((hasDerivAt_pow 1 x).const_mul (1/2 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul (5/24 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (1/18 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (1/96 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (1/600 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (1/4320 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (1/35280 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (1/322560 : ℝ)))
    exact h.deriv.trans (by push_cast; ring)
  · intro x _
    fun_prop
  · exact (by fun_prop : Continuous (fun s : ℝ => 1 / 2 + 5 / 12 * s + 1 / 6 * s ^ 2
      + 1 / 24 * s ^ 3 + 1 / 120 * s ^ 4 + 1 / 720 * s ^ 5 + 1 / 5040 * s ^ 6
      + 1 / 40320 * s ^ 7)).continuousOn


/-- Change of variables `t = exp s`. -/
private lemma integral_right_eq_S114 :
    ∫ t in (1 : ℝ)..2, gli t = ∫ s in Ioc 0 (log 2), exp s * gli (exp s) := by
  have himg : exp '' Ioc 0 (log 2) = Ioc 1 2 := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      refine ⟨by simpa using Real.exp_lt_exp.mpr hx0, ?_⟩
      calc exp x ≤ exp (log 2) := Real.exp_le_exp.mpr hx1
        _ = 2 := Real.exp_log (by norm_num)
    · rintro ⟨hy1, hy2⟩
      have hy0 : 0 < y := by linarith
      refine ⟨log y, ⟨Real.log_pos hy1, Real.log_le_log hy0 hy2⟩, Real.exp_log hy0⟩
  rw [intervalIntegral.integral_of_le (by norm_num), ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioc (fun x _ => ?_)
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos x)]


/-- Integrability of the substituted integrand on `(0, log 2]`. -/
private lemma integrableOn_right_S114 :
    IntegrableOn (fun s => exp s * gli (exp s)) (Ioc 0 (log 2)) := by
  have himg : exp '' Ioc 0 (log 2) ⊆ Icc 0 2 := by
    rintro _ ⟨x, ⟨_, hx1⟩, rfl⟩
    refine ⟨(Real.exp_pos x).le, ?_⟩
    calc exp x ≤ exp (log 2) := Real.exp_le_exp.mpr hx1
      _ = 2 := Real.exp_log (by norm_num)
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn gli).mp
    (gli_integrableOn.mono_set himg)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioc
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos x)]


/-- Lower bound for `∫₁² g`, true `0.4679481`; the bound is `0.4678686`. -/
private lemma integral_right_ge_S114 :
    log 2 / 2 + 5 * log 2 ^ 2 / 24 + log 2 ^ 3 / 18 + log 2 ^ 4 / 96 + log 2 ^ 5 / 600
      + log 2 ^ 6 / 4320 + log 2 ^ 7 / 35280 + log 2 ^ 8 / 322560
      ≤ ∫ t in (1 : ℝ)..2, gli t := by
  rw [integral_right_eq_S114, ← integral_Pmin_S114,
    intervalIntegral.integral_of_le (Real.log_nonneg (by norm_num))]
  refine setIntegral_mono_on ?_ integrableOn_right_S114 measurableSet_Ioc
    (fun s hs => Pmin_le_S114 hs.1)
  exact (by fun_prop : Continuous (fun s : ℝ => (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12)).integrableOn_Ioc


/-- PROVED in S114, was a LEAF: Schoenfeld 1976 p. 340, the constant `li 2` inside `li 2657 ≅ 399.5968`, lower
bound. EASY. True value `li 2 = 1.0451637801`; the matching upper bound `1.046` is
`LiTwo.liPV_two_le_1046`. -/
private theorem liPV_two_ge : 1.045 ≤ liPV 2 := by
  rw [liPV_two, ← intervalIntegral.integral_add_adjacent_intervals
    (gli_ii (a := 0) (b := 1) le_rfl zero_le_one) (gli_ii (a := 1) (b := 2) zero_le_one
    (by norm_num))]
  have hL := integral_left_ge_S114
  have hR := integral_right_ge_S114
  have h64 : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hH := harmonic63_ge_S114
  rw [h64] at hL
  have l0 : (0 : ℝ) ≤ 0.6931471803 := by norm_num
  have p2 := pow_le_pow_left₀ l0 hl.le 2
  have p3 := pow_le_pow_left₀ l0 hl.le 3
  have p4 := pow_le_pow_left₀ l0 hl.le 4
  have p5 := pow_le_pow_left₀ l0 hl.le 5
  have p6 := pow_le_pow_left₀ l0 hl.le 6
  have p7 := pow_le_pow_left₀ l0 hl.le 7
  have p8 := pow_le_pow_left₀ l0 hl.le 8
  norm_num at p2 p3 p4 p5 p6 p7 p8 hu hl
  linarith

/-- Step 0: `li 2 ≥ 1.468082`. -/
private lemma li_step_0 : (1.468082 : ℝ) ≤ liPV (7/3 : ℝ) := by
  have hC : log (2 : ℝ) ≤ (0.693148 : ℝ) := by
    have hx : (2 : ℝ) = (2:ℝ)^1 * (1 + (0 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 1) (u := (0 : ℝ)) (by norm_num)
    have hval : (1:ℝ) * 0.6931471808 + ((0 : ℝ) - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 3) ≤ (0.693148 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2 : ℝ)) (b := (7/3 : ℝ)) (C := (0.693148 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (0.423082 : ℝ) ≤ ((7/3 : ℝ) - (2 : ℝ)) / (0.693148 : ℝ) - ((7/3 : ℝ) - (2 : ℝ)) ^ 2 / (2 * (2 : ℝ) * (0.693148 : ℝ) ^ 2) := by
    norm_num
  have hprev : (1.045000 : ℝ) ≤ liPV (2 : ℝ) := by
    have h := liPV_two_ge
    linarith
  have hsplit := liPV_add_int (a := (2 : ℝ)) (b := (7/3 : ℝ)) (by norm_num) (by norm_num)
  have harith : (1.468082 : ℝ) ≤ (1.045000 : ℝ) + (0.423082 : ℝ) := by norm_num
  linarith

/-- Step 1: `li 7/3 ≥ 1.828258`. -/
private lemma li_step_1 : (1.828258 : ℝ) ≤ liPV (8/3 : ℝ) := by
  have hC : log (7/3 : ℝ) ≤ (0.847469 : ℝ) := by
    have hx : (7/3 : ℝ) = (2:ℝ)^1 * (1 + (1/6 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 1) (u := (1/6 : ℝ)) (by norm_num)
    have hval : (1:ℝ) * 0.6931471808 + ((1/6 : ℝ) - (1/6 : ℝ) ^ 2 / 2 + (1/6 : ℝ) ^ 3 / 3) ≤ (0.847469 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (7/3 : ℝ)) (b := (8/3 : ℝ)) (C := (0.847469 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (0.360176 : ℝ) ≤ ((8/3 : ℝ) - (7/3 : ℝ)) / (0.847469 : ℝ) - ((8/3 : ℝ) - (7/3 : ℝ)) ^ 2 / (2 * (7/3 : ℝ) * (0.847469 : ℝ) ^ 2) := by
    norm_num
  have hprev : (1.468082 : ℝ) ≤ liPV (7/3 : ℝ) := li_step_0
  have hsplit := liPV_add_int (a := (7/3 : ℝ)) (b := (8/3 : ℝ)) (by norm_num) (by norm_num)
  have harith : (1.828258 : ℝ) ≤ (1.468082 : ℝ) + (0.360176 : ℝ) := by norm_num
  linarith

/-- Step 2: `li 8/3 ≥ 2.145714`. -/
private lemma li_step_2 : (2.145714 : ℝ) ≤ liPV (3 : ℝ) := by
  have hC : log (8/3 : ℝ) ≤ (0.983271 : ℝ) := by
    have hx : (8/3 : ℝ) = (2:ℝ)^1 * (1 + (1/3 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 1) (u := (1/3 : ℝ)) (by norm_num)
    have hval : (1:ℝ) * 0.6931471808 + ((1/3 : ℝ) - (1/3 : ℝ) ^ 2 / 2 + (1/3 : ℝ) ^ 3 / 3) ≤ (0.983271 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (8/3 : ℝ)) (b := (3 : ℝ)) (C := (0.983271 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (0.317456 : ℝ) ≤ ((3 : ℝ) - (8/3 : ℝ)) / (0.983271 : ℝ) - ((3 : ℝ) - (8/3 : ℝ)) ^ 2 / (2 * (8/3 : ℝ) * (0.983271 : ℝ) ^ 2) := by
    norm_num
  have hprev : (1.828258 : ℝ) ≤ liPV (8/3 : ℝ) := li_step_1
  have hsplit := liPV_add_int (a := (8/3 : ℝ)) (b := (3 : ℝ)) (by norm_num) (by norm_num)
  have harith : (2.145714 : ℝ) ≤ (1.828258 : ℝ) + (0.317456 : ℝ) := by norm_num
  linarith

/-- Step 3: `li 3 ≥ 2.911450`. -/
private lemma li_step_3 : (2.911450 : ℝ) ≤ liPV (4 : ℝ) := by
  have hC : log (3 : ℝ) ≤ (1.109814 : ℝ) := by
    have hx : (3 : ℝ) = (2:ℝ)^1 * (3/2) * (1 + (0 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 1) (u := (0 : ℝ)) (by norm_num)
    have hval : (1:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((0 : ℝ) - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 3) ≤ (1.109814 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (3 : ℝ)) (b := (4 : ℝ)) (C := (1.109814 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (0.765736 : ℝ) ≤ ((4 : ℝ) - (3 : ℝ)) / (1.109814 : ℝ) - ((4 : ℝ) - (3 : ℝ)) ^ 2 / (2 * (3 : ℝ) * (1.109814 : ℝ) ^ 2) := by
    norm_num
  have hprev : (2.145714 : ℝ) ≤ liPV (3 : ℝ) := li_step_2
  have hsplit := liPV_add_int (a := (3 : ℝ)) (b := (4 : ℝ)) (by norm_num) (by norm_num)
  have harith : (2.911450 : ℝ) ≤ (2.145714 : ℝ) + (0.765736 : ℝ) := by norm_num
  linarith

/-- Step 4: `li 4 ≥ 3.567754`. -/
private lemma li_step_4 : (3.567754 : ℝ) ≤ liPV (5 : ℝ) := by
  have hC : log (4 : ℝ) ≤ (1.386295 : ℝ) := by
    have hx : (4 : ℝ) = (2:ℝ)^2 * (1 + (0 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 2) (u := (0 : ℝ)) (by norm_num)
    have hval : (2:ℝ) * 0.6931471808 + ((0 : ℝ) - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 3) ≤ (1.386295 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (4 : ℝ)) (b := (5 : ℝ)) (C := (1.386295 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (0.656304 : ℝ) ≤ ((5 : ℝ) - (4 : ℝ)) / (1.386295 : ℝ) - ((5 : ℝ) - (4 : ℝ)) ^ 2 / (2 * (4 : ℝ) * (1.386295 : ℝ) ^ 2) := by
    norm_num
  have hprev : (2.911450 : ℝ) ≤ liPV (4 : ℝ) := li_step_3
  have hsplit := liPV_add_int (a := (4 : ℝ)) (b := (5 : ℝ)) (by norm_num) (by norm_num)
  have harith : (3.567754 : ℝ) ≤ (2.911450 : ℝ) + (0.656304 : ℝ) := by norm_num
  linarith

/-- Step 5: `li 5 ≥ 4.655528`. -/
private lemma li_step_5 : (4.655528 : ℝ) ≤ liPV (7 : ℝ) := by
  have hC : log (5 : ℝ) ≤ (1.610253 : ℝ) := by
    have hx : (5 : ℝ) = (2:ℝ)^2 * (1 + (1/4 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 2) (u := (1/4 : ℝ)) (by norm_num)
    have hval : (2:ℝ) * 0.6931471808 + ((1/4 : ℝ) - (1/4 : ℝ) ^ 2 / 2 + (1/4 : ℝ) ^ 3 / 3) ≤ (1.610253 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (5 : ℝ)) (b := (7 : ℝ)) (C := (1.610253 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (1.087774 : ℝ) ≤ ((7 : ℝ) - (5 : ℝ)) / (1.610253 : ℝ) - ((7 : ℝ) - (5 : ℝ)) ^ 2 / (2 * (5 : ℝ) * (1.610253 : ℝ) ^ 2) := by
    norm_num
  have hprev : (3.567754 : ℝ) ≤ liPV (5 : ℝ) := li_step_4
  have hsplit := liPV_add_int (a := (5 : ℝ)) (b := (7 : ℝ)) (by norm_num) (by norm_num)
  have harith : (4.655528 : ℝ) ≤ (3.567754 : ℝ) + (1.087774 : ℝ) := by norm_num
  linarith

/-- Step 6: `li 7 ≥ 6.400855`. -/
private lemma li_step_6 : (6.400855 : ℝ) ≤ liPV (11 : ℝ) := by
  have hC : log (7 : ℝ) ≤ (1.957283 : ℝ) := by
    have hx : (7 : ℝ) = (2:ℝ)^2 * (3/2) * (1 + (1/6 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 2) (u := (1/6 : ℝ)) (by norm_num)
    have hval : (2:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((1/6 : ℝ) - (1/6 : ℝ) ^ 2 / 2 + (1/6 : ℝ) ^ 3 / 3) ≤ (1.957283 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (7 : ℝ)) (b := (11 : ℝ)) (C := (1.957283 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (1.745327 : ℝ) ≤ ((11 : ℝ) - (7 : ℝ)) / (1.957283 : ℝ) - ((11 : ℝ) - (7 : ℝ)) ^ 2 / (2 * (7 : ℝ) * (1.957283 : ℝ) ^ 2) := by
    norm_num
  have hprev : (4.655528 : ℝ) ≤ liPV (7 : ℝ) := li_step_5
  have hsplit := liPV_add_int (a := (7 : ℝ)) (b := (11 : ℝ)) (by norm_num) (by norm_num)
  have harith : (6.400855 : ℝ) ≤ (4.655528 : ℝ) + (1.745327 : ℝ) := by norm_num
  linarith

/-- Step 7: `li 11 ≥ 8.615390`. -/
private lemma li_step_7 : (8.615390 : ℝ) ≤ liPV (17 : ℝ) := by
  have hC : log (11 : ℝ) ≤ (2.401708 : ℝ) := by
    have hx : (11 : ℝ) = (2:ℝ)^3 * (1 + (3/8 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 3) (u := (3/8 : ℝ)) (by norm_num)
    have hval : (3:ℝ) * 0.6931471808 + ((3/8 : ℝ) - (3/8 : ℝ) ^ 2 / 2 + (3/8 : ℝ) ^ 3 / 3) ≤ (2.401708 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (11 : ℝ)) (b := (17 : ℝ)) (C := (2.401708 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (2.214535 : ℝ) ≤ ((17 : ℝ) - (11 : ℝ)) / (2.401708 : ℝ) - ((17 : ℝ) - (11 : ℝ)) ^ 2 / (2 * (11 : ℝ) * (2.401708 : ℝ) ^ 2) := by
    norm_num
  have hprev : (6.400855 : ℝ) ≤ liPV (11 : ℝ) := li_step_6
  have hsplit := liPV_add_int (a := (11 : ℝ)) (b := (17 : ℝ)) (by norm_num) (by norm_num)
  have harith : (8.615390 : ℝ) ≤ (6.400855 : ℝ) + (2.214535 : ℝ) := by norm_num
  linarith

/-- Step 8: `li 17 ≥ 10.601218`. -/
private lemma li_step_8 : (10.601218 : ℝ) ≤ liPV (23 : ℝ) := by
  have hC : log (17 : ℝ) ≤ (2.833217 : ℝ) := by
    have hx : (17 : ℝ) = (2:ℝ)^4 * (1 + (1/16 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 4) (u := (1/16 : ℝ)) (by norm_num)
    have hval : (4:ℝ) * 0.6931471808 + ((1/16 : ℝ) - (1/16 : ℝ) ^ 2 / 2 + (1/16 : ℝ) ^ 3 / 3) ≤ (2.833217 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (17 : ℝ)) (b := (23 : ℝ)) (C := (2.833217 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (1.985828 : ℝ) ≤ ((23 : ℝ) - (17 : ℝ)) / (2.833217 : ℝ) - ((23 : ℝ) - (17 : ℝ)) ^ 2 / (2 * (17 : ℝ) * (2.833217 : ℝ) ^ 2) := by
    norm_num
  have hprev : (8.615390 : ℝ) ≤ liPV (17 : ℝ) := li_step_7
  have hsplit := liPV_add_int (a := (17 : ℝ)) (b := (23 : ℝ)) (by norm_num) (by norm_num)
  have harith : (10.601218 : ℝ) ≤ (8.615390 : ℝ) + (1.985828 : ℝ) := by norm_num
  linarith

/-- Step 9: `li 23 ≥ 13.006218`. -/
private lemma li_step_9 : (13.006218 : ℝ) ≤ liPV (31 : ℝ) := by
  have hC : log (23 : ℝ) ≤ (3.142300 : ℝ) := by
    have hx : (23 : ℝ) = (2:ℝ)^4 * (1 + (7/16 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 4) (u := (7/16 : ℝ)) (by norm_num)
    have hval : (4:ℝ) * 0.6931471808 + ((7/16 : ℝ) - (7/16 : ℝ) ^ 2 / 2 + (7/16 : ℝ) ^ 3 / 3) ≤ (3.142300 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (23 : ℝ)) (b := (31 : ℝ)) (C := (3.142300 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (2.405000 : ℝ) ≤ ((31 : ℝ) - (23 : ℝ)) / (3.142300 : ℝ) - ((31 : ℝ) - (23 : ℝ)) ^ 2 / (2 * (23 : ℝ) * (3.142300 : ℝ) ^ 2) := by
    norm_num
  have hprev : (10.601218 : ℝ) ≤ liPV (23 : ℝ) := li_step_8
  have hsplit := liPV_add_int (a := (23 : ℝ)) (b := (31 : ℝ)) (by norm_num) (by norm_num)
  have harith : (13.006218 : ℝ) ≤ (10.601218 : ℝ) + (2.405000 : ℝ) := by norm_num
  linarith

/-- Step 10: `li 31 ≥ 15.771806`. -/
private lemma li_step_10 : (15.771806 : ℝ) ≤ liPV (41 : ℝ) := by
  have hC : log (31 : ℝ) ≤ (3.446658 : ℝ) := by
    have hx : (31 : ℝ) = (2:ℝ)^4 * (3/2) * (1 + (7/24 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 4) (u := (7/24 : ℝ)) (by norm_num)
    have hval : (4:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((7/24 : ℝ) - (7/24 : ℝ) ^ 2 / 2 + (7/24 : ℝ) ^ 3 / 3) ≤ (3.446658 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (31 : ℝ)) (b := (41 : ℝ)) (C := (3.446658 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (2.765588 : ℝ) ≤ ((41 : ℝ) - (31 : ℝ)) / (3.446658 : ℝ) - ((41 : ℝ) - (31 : ℝ)) ^ 2 / (2 * (31 : ℝ) * (3.446658 : ℝ) ^ 2) := by
    norm_num
  have hprev : (13.006218 : ℝ) ≤ liPV (31 : ℝ) := li_step_9
  have hsplit := liPV_add_int (a := (31 : ℝ)) (b := (41 : ℝ)) (by norm_num) (by norm_num)
  have harith : (15.771806 : ℝ) ≤ (13.006218 : ℝ) + (2.765588 : ℝ) := by norm_num
  linarith

/-- Step 11: `li 41 ≥ 18.874831`. -/
private lemma li_step_11 : (18.874831 : ℝ) ≤ liPV (53 : ℝ) := by
  have hC : log (41 : ℝ) ≤ (3.714851 : ℝ) := by
    have hx : (41 : ℝ) = (2:ℝ)^5 * (1 + (9/32 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 5) (u := (9/32 : ℝ)) (by norm_num)
    have hval : (5:ℝ) * 0.6931471808 + ((9/32 : ℝ) - (9/32 : ℝ) ^ 2 / 2 + (9/32 : ℝ) ^ 3 / 3) ≤ (3.714851 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (41 : ℝ)) (b := (53 : ℝ)) (C := (3.714851 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (3.103025 : ℝ) ≤ ((53 : ℝ) - (41 : ℝ)) / (3.714851 : ℝ) - ((53 : ℝ) - (41 : ℝ)) ^ 2 / (2 * (41 : ℝ) * (3.714851 : ℝ) ^ 2) := by
    norm_num
  have hprev : (15.771806 : ℝ) ≤ liPV (41 : ℝ) := li_step_10
  have hsplit := liPV_add_int (a := (41 : ℝ)) (b := (53 : ℝ)) (by norm_num) (by norm_num)
  have harith : (18.874831 : ℝ) ≤ (15.771806 : ℝ) + (3.103025 : ℝ) := by norm_num
  linarith

/-- Step 12: `li 53 ≥ 22.274433`. -/
private lemma li_step_12 : (22.274433 : ℝ) ≤ liPV (67 : ℝ) := by
  have hC : log (53 : ℝ) ≤ (3.981521 : ℝ) := by
    have hx : (53 : ℝ) = (2:ℝ)^5 * (3/2) * (1 + (5/48 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 5) (u := (5/48 : ℝ)) (by norm_num)
    have hval : (5:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((5/48 : ℝ) - (5/48 : ℝ) ^ 2 / 2 + (5/48 : ℝ) ^ 3 / 3) ≤ (3.981521 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (53 : ℝ)) (b := (67 : ℝ)) (C := (3.981521 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (3.399602 : ℝ) ≤ ((67 : ℝ) - (53 : ℝ)) / (3.981521 : ℝ) - ((67 : ℝ) - (53 : ℝ)) ^ 2 / (2 * (53 : ℝ) * (3.981521 : ℝ) ^ 2) := by
    norm_num
  have hprev : (18.874831 : ℝ) ≤ liPV (53 : ℝ) := li_step_11
  have hsplit := liPV_add_int (a := (53 : ℝ)) (b := (67 : ℝ)) (by norm_num) (by norm_num)
  have harith : (22.274433 : ℝ) ≤ (18.874831 : ℝ) + (3.399602 : ℝ) := by norm_num
  linarith

/-- Step 13: `li 67 ≥ 25.971643`. -/
private lemma li_step_13 : (25.971643 : ℝ) ≤ liPV (83 : ℝ) := by
  have hC : log (67 : ℝ) ≤ (4.204694 : ℝ) := by
    have hx : (67 : ℝ) = (2:ℝ)^6 * (1 + (3/64 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 6) (u := (3/64 : ℝ)) (by norm_num)
    have hval : (6:ℝ) * 0.6931471808 + ((3/64 : ℝ) - (3/64 : ℝ) ^ 2 / 2 + (3/64 : ℝ) ^ 3 / 3) ≤ (4.204694 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (67 : ℝ)) (b := (83 : ℝ)) (C := (4.204694 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (3.697210 : ℝ) ≤ ((83 : ℝ) - (67 : ℝ)) / (4.204694 : ℝ) - ((83 : ℝ) - (67 : ℝ)) ^ 2 / (2 * (67 : ℝ) * (4.204694 : ℝ) ^ 2) := by
    norm_num
  have hprev : (22.274433 : ℝ) ≤ liPV (67 : ℝ) := li_step_12
  have hsplit := liPV_add_int (a := (67 : ℝ)) (b := (83 : ℝ)) (by norm_num) (by norm_num)
  have harith : (25.971643 : ℝ) ≤ (22.274433 : ℝ) + (3.697210 : ℝ) := by norm_num
  linarith

/-- Step 14: `li 83 ≥ 29.943773`. -/
private lemma li_step_14 : (29.943773 : ℝ) ≤ liPV (101 : ℝ) := by
  have hC : log (83 : ℝ) ≤ (4.420413 : ℝ) := by
    have hx : (83 : ℝ) = (2:ℝ)^6 * (1 + (19/64 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 6) (u := (19/64 : ℝ)) (by norm_num)
    have hval : (6:ℝ) * 0.6931471808 + ((19/64 : ℝ) - (19/64 : ℝ) ^ 2 / 2 + (19/64 : ℝ) ^ 3 / 3) ≤ (4.420413 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (83 : ℝ)) (b := (101 : ℝ)) (C := (4.420413 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (3.972130 : ℝ) ≤ ((101 : ℝ) - (83 : ℝ)) / (4.420413 : ℝ) - ((101 : ℝ) - (83 : ℝ)) ^ 2 / (2 * (83 : ℝ) * (4.420413 : ℝ) ^ 2) := by
    norm_num
  have hprev : (25.971643 : ℝ) ≤ liPV (83 : ℝ) := li_step_13
  have hsplit := liPV_add_int (a := (83 : ℝ)) (b := (101 : ℝ)) (by norm_num) (by norm_num)
  have harith : (29.943773 : ℝ) ≤ (25.971643 : ℝ) + (3.972130 : ℝ) := by norm_num
  linarith

/-- Step 15: `li 101 ≥ 32.504317`. -/
private lemma li_step_15 : (32.504317 : ℝ) ≤ liPV (113 : ℝ) := by
  have hC : log (101 : ℝ) ≤ (4.626324 : ℝ) := by
    have hx : (101 : ℝ) = (2:ℝ)^6 * (3/2) * (1 + (5/96 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 6) (u := (5/96 : ℝ)) (by norm_num)
    have hval : (6:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((5/96 : ℝ) - (5/96 : ℝ) ^ 2 / 2 + (5/96 : ℝ) ^ 3 / 3) ≤ (4.626324 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (101 : ℝ)) (b := (113 : ℝ)) (C := (4.626324 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (2.560544 : ℝ) ≤ ((113 : ℝ) - (101 : ℝ)) / (4.626324 : ℝ) - ((113 : ℝ) - (101 : ℝ)) ^ 2 / (2 * (101 : ℝ) * (4.626324 : ℝ) ^ 2) := by
    norm_num
  have hprev : (29.943773 : ℝ) ≤ liPV (101 : ℝ) := li_step_14
  have hsplit := liPV_add_int (a := (101 : ℝ)) (b := (113 : ℝ)) (by norm_num) (by norm_num)
  have harith : (32.504317 : ℝ) ≤ (29.943773 : ℝ) + (2.560544 : ℝ) := by norm_num
  linarith

/-- Step 16: `li 113 ≥ 37.455390`. -/
private lemma li_step_16 : (37.455390 : ℝ) ≤ liPV (137 : ℝ) := by
  have hC : log (113 : ℝ) ≤ (4.738805 : ℝ) := by
    have hx : (113 : ℝ) = (2:ℝ)^6 * (3/2) * (1 + (17/96 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 6) (u := (17/96 : ℝ)) (by norm_num)
    have hval : (6:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((17/96 : ℝ) - (17/96 : ℝ) ^ 2 / 2 + (17/96 : ℝ) ^ 3 / 3) ≤ (4.738805 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (113 : ℝ)) (b := (137 : ℝ)) (C := (4.738805 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (4.951073 : ℝ) ≤ ((137 : ℝ) - (113 : ℝ)) / (4.738805 : ℝ) - ((137 : ℝ) - (113 : ℝ)) ^ 2 / (2 * (113 : ℝ) * (4.738805 : ℝ) ^ 2) := by
    norm_num
  have hprev : (32.504317 : ℝ) ≤ liPV (113 : ℝ) := li_step_15
  have hsplit := liPV_add_int (a := (113 : ℝ)) (b := (137 : ℝ)) (by norm_num) (by norm_num)
  have harith : (37.455390 : ℝ) ≤ (32.504317 : ℝ) + (4.951073 : ℝ) := by norm_num
  linarith

/-- Step 17: `li 137 ≥ 42.638034`. -/
private lemma li_step_17 : (42.638034 : ℝ) ≤ liPV (163 : ℝ) := by
  have hC : log (137 : ℝ) ≤ (4.919987 : ℝ) := by
    have hx : (137 : ℝ) = (2:ℝ)^7 * (1 + (9/128 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 7) (u := (9/128 : ℝ)) (by norm_num)
    have hval : (7:ℝ) * 0.6931471808 + ((9/128 : ℝ) - (9/128 : ℝ) ^ 2 / 2 + (9/128 : ℝ) ^ 3 / 3) ≤ (4.919987 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (137 : ℝ)) (b := (163 : ℝ)) (C := (4.919987 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (5.182644 : ℝ) ≤ ((163 : ℝ) - (137 : ℝ)) / (4.919987 : ℝ) - ((163 : ℝ) - (137 : ℝ)) ^ 2 / (2 * (137 : ℝ) * (4.919987 : ℝ) ^ 2) := by
    norm_num
  have hprev : (37.455390 : ℝ) ≤ liPV (137 : ℝ) := li_step_16
  have hsplit := liPV_add_int (a := (137 : ℝ)) (b := (163 : ℝ)) (by norm_num) (by norm_num)
  have harith : (42.638034 : ℝ) ≤ (37.455390 : ℝ) + (5.182644 : ℝ) := by norm_num
  linarith

/-- Step 18: `li 163 ≥ 48.041080`. -/
private lemma li_step_18 : (48.041080 : ℝ) ≤ liPV (191 : ℝ) := by
  have hC : log (163 : ℝ) ≤ (5.094899 : ℝ) := by
    have hx : (163 : ℝ) = (2:ℝ)^7 * (1 + (35/128 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 7) (u := (35/128 : ℝ)) (by norm_num)
    have hval : (7:ℝ) * 0.6931471808 + ((35/128 : ℝ) - (35/128 : ℝ) ^ 2 / 2 + (35/128 : ℝ) ^ 3 / 3) ≤ (5.094899 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (163 : ℝ)) (b := (191 : ℝ)) (C := (5.094899 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (5.403046 : ℝ) ≤ ((191 : ℝ) - (163 : ℝ)) / (5.094899 : ℝ) - ((191 : ℝ) - (163 : ℝ)) ^ 2 / (2 * (163 : ℝ) * (5.094899 : ℝ) ^ 2) := by
    norm_num
  have hprev : (42.638034 : ℝ) ≤ liPV (163 : ℝ) := li_step_17
  have hsplit := liPV_add_int (a := (163 : ℝ)) (b := (191 : ℝ)) (by norm_num) (by norm_num)
  have harith : (48.041080 : ℝ) ≤ (42.638034 : ℝ) + (5.403046 : ℝ) := by norm_num
  linarith

/-- Step 19: `li 191 ≥ 54.759005`. -/
private lemma li_step_19 : (54.759005 : ℝ) ≤ liPV (227 : ℝ) := by
  have hC : log (191 : ℝ) ≤ (5.262838 : ℝ) := by
    have hx : (191 : ℝ) = (2:ℝ)^7 * (1 + (63/128 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 7) (u := (63/128 : ℝ)) (by norm_num)
    have hval : (7:ℝ) * 0.6931471808 + ((63/128 : ℝ) - (63/128 : ℝ) ^ 2 / 2 + (63/128 : ℝ) ^ 3 / 3) ≤ (5.262838 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (191 : ℝ)) (b := (227 : ℝ)) (C := (5.262838 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (6.717925 : ℝ) ≤ ((227 : ℝ) - (191 : ℝ)) / (5.262838 : ℝ) - ((227 : ℝ) - (191 : ℝ)) ^ 2 / (2 * (191 : ℝ) * (5.262838 : ℝ) ^ 2) := by
    norm_num
  have hprev : (48.041080 : ℝ) ≤ liPV (191 : ℝ) := li_step_18
  have hsplit := liPV_add_int (a := (191 : ℝ)) (b := (227 : ℝ)) (by norm_num) (by norm_num)
  have harith : (54.759005 : ℝ) ≤ (48.041080 : ℝ) + (6.717925 : ℝ) := by norm_num
  linarith

/-- Step 20: `li 227 ≥ 60.210294`. -/
private lemma li_step_20 : (60.210294 : ℝ) ≤ liPV (257 : ℝ) := by
  have hC : log (227 : ℝ) ≤ (5.436393 : ℝ) := by
    have hx : (227 : ℝ) = (2:ℝ)^7 * (3/2) * (1 + (35/192 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 7) (u := (35/192 : ℝ)) (by norm_num)
    have hval : (7:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((35/192 : ℝ) - (35/192 : ℝ) ^ 2 / 2 + (35/192 : ℝ) ^ 3 / 3) ≤ (5.436393 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (227 : ℝ)) (b := (257 : ℝ)) (C := (5.436393 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (5.451289 : ℝ) ≤ ((257 : ℝ) - (227 : ℝ)) / (5.436393 : ℝ) - ((257 : ℝ) - (227 : ℝ)) ^ 2 / (2 * (227 : ℝ) * (5.436393 : ℝ) ^ 2) := by
    norm_num
  have hprev : (54.759005 : ℝ) ≤ liPV (227 : ℝ) := li_step_19
  have hsplit := liPV_add_int (a := (227 : ℝ)) (b := (257 : ℝ)) (by norm_num) (by norm_num)
  have harith : (60.210294 : ℝ) ≤ (54.759005 : ℝ) + (5.451289 : ℝ) := by norm_num
  linarith

/-- Step 21: `li 257 ≥ 64.853046`. -/
private lemma li_step_21 : (64.853046 : ℝ) ≤ liPV (283 : ℝ) := by
  have hC : log (257 : ℝ) ≤ (5.549077 : ℝ) := by
    have hx : (257 : ℝ) = (2:ℝ)^8 * (1 + (1/256 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 8) (u := (1/256 : ℝ)) (by norm_num)
    have hval : (8:ℝ) * 0.6931471808 + ((1/256 : ℝ) - (1/256 : ℝ) ^ 2 / 2 + (1/256 : ℝ) ^ 3 / 3) ≤ (5.549077 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (257 : ℝ)) (b := (283 : ℝ)) (C := (5.549077 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (4.642752 : ℝ) ≤ ((283 : ℝ) - (257 : ℝ)) / (5.549077 : ℝ) - ((283 : ℝ) - (257 : ℝ)) ^ 2 / (2 * (257 : ℝ) * (5.549077 : ℝ) ^ 2) := by
    norm_num
  have hprev : (60.210294 : ℝ) ≤ liPV (257 : ℝ) := li_step_20
  have hsplit := liPV_add_int (a := (257 : ℝ)) (b := (283 : ℝ)) (by norm_num) (by norm_num)
  have harith : (64.853046 : ℝ) ≤ (60.210294 : ℝ) + (4.642752 : ℝ) := by norm_num
  linarith

/-- Step 22: `li 283 ≥ 70.117144`. -/
private lemma li_step_22 : (70.117144 : ℝ) ≤ liPV (313 : ℝ) := by
  have hC : log (283 : ℝ) ≤ (5.645476 : ℝ) := by
    have hx : (283 : ℝ) = (2:ℝ)^8 * (1 + (27/256 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 8) (u := (27/256 : ℝ)) (by norm_num)
    have hval : (8:ℝ) * 0.6931471808 + ((27/256 : ℝ) - (27/256 : ℝ) ^ 2 / 2 + (27/256 : ℝ) ^ 3 / 3) ≤ (5.645476 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (283 : ℝ)) (b := (313 : ℝ)) (C := (5.645476 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (5.264098 : ℝ) ≤ ((313 : ℝ) - (283 : ℝ)) / (5.645476 : ℝ) - ((313 : ℝ) - (283 : ℝ)) ^ 2 / (2 * (283 : ℝ) * (5.645476 : ℝ) ^ 2) := by
    norm_num
  have hprev : (64.853046 : ℝ) ≤ liPV (283 : ℝ) := li_step_21
  have hsplit := liPV_add_int (a := (283 : ℝ)) (b := (313 : ℝ)) (by norm_num) (by norm_num)
  have harith : (70.117144 : ℝ) ≤ (64.853046 : ℝ) + (5.264098 : ℝ) := by norm_num
  linarith

/-- Step 23: `li 313 ≥ 77.000235`. -/
private lemma li_step_23 : (77.000235 : ℝ) ≤ liPV (353 : ℝ) := by
  have hC : log (313 : ℝ) ≤ (5.746726 : ℝ) := by
    have hx : (313 : ℝ) = (2:ℝ)^8 * (1 + (57/256 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 8) (u := (57/256 : ℝ)) (by norm_num)
    have hval : (8:ℝ) * 0.6931471808 + ((57/256 : ℝ) - (57/256 : ℝ) ^ 2 / 2 + (57/256 : ℝ) ^ 3 / 3) ≤ (5.746726 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (313 : ℝ)) (b := (353 : ℝ)) (C := (5.746726 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (6.883091 : ℝ) ≤ ((353 : ℝ) - (313 : ℝ)) / (5.746726 : ℝ) - ((353 : ℝ) - (313 : ℝ)) ^ 2 / (2 * (313 : ℝ) * (5.746726 : ℝ) ^ 2) := by
    norm_num
  have hprev : (70.117144 : ℝ) ≤ liPV (313 : ℝ) := li_step_22
  have hsplit := liPV_add_int (a := (313 : ℝ)) (b := (353 : ℝ)) (by norm_num) (by norm_num)
  have harith : (77.000235 : ℝ) ≤ (70.117144 : ℝ) + (6.883091 : ℝ) := by norm_num
  linarith

/-- Step 24: `li 353 ≥ 83.079395`. -/
private lemma li_step_24 : (83.079395 : ℝ) ≤ liPV (389 : ℝ) := by
  have hC : log (353 : ℝ) ≤ (5.870432 : ℝ) := by
    have hx : (353 : ℝ) = (2:ℝ)^8 * (1 + (97/256 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 8) (u := (97/256 : ℝ)) (by norm_num)
    have hval : (8:ℝ) * 0.6931471808 + ((97/256 : ℝ) - (97/256 : ℝ) ^ 2 / 2 + (97/256 : ℝ) ^ 3 / 3) ≤ (5.870432 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (353 : ℝ)) (b := (389 : ℝ)) (C := (5.870432 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (6.079160 : ℝ) ≤ ((389 : ℝ) - (353 : ℝ)) / (5.870432 : ℝ) - ((389 : ℝ) - (353 : ℝ)) ^ 2 / (2 * (353 : ℝ) * (5.870432 : ℝ) ^ 2) := by
    norm_num
  have hprev : (77.000235 : ℝ) ≤ liPV (353 : ℝ) := li_step_23
  have hsplit := liPV_add_int (a := (353 : ℝ)) (b := (389 : ℝ)) (by norm_num) (by norm_num)
  have harith : (83.079395 : ℝ) ≤ (77.000235 : ℝ) + (6.079160 : ℝ) := by norm_num
  linarith

/-- Step 25: `li 389 ≥ 90.373973`. -/
private lemma li_step_25 : (90.373973 : ℝ) ≤ liPV (433 : ℝ) := by
  have hC : log (389 : ℝ) ≤ (5.974781 : ℝ) := by
    have hx : (389 : ℝ) = (2:ℝ)^8 * (3/2) * (1 + (5/384 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 8) (u := (5/384 : ℝ)) (by norm_num)
    have hval : (8:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((5/384 : ℝ) - (5/384 : ℝ) ^ 2 / 2 + (5/384 : ℝ) ^ 3 / 3) ≤ (5.974781 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (389 : ℝ)) (b := (433 : ℝ)) (C := (5.974781 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (7.294578 : ℝ) ≤ ((433 : ℝ) - (389 : ℝ)) / (5.974781 : ℝ) - ((433 : ℝ) - (389 : ℝ)) ^ 2 / (2 * (389 : ℝ) * (5.974781 : ℝ) ^ 2) := by
    norm_num
  have hprev : (83.079395 : ℝ) ≤ liPV (389 : ℝ) := li_step_24
  have hsplit := liPV_add_int (a := (389 : ℝ)) (b := (433 : ℝ)) (by norm_num) (by norm_num)
  have harith : (90.373973 : ℝ) ≤ (83.079395 : ℝ) + (7.294578 : ℝ) := by norm_num
  linarith

/-- Step 26: `li 433 ≥ 95.928152`. -/
private lemma li_step_26 : (95.928152 : ℝ) ≤ liPV (467 : ℝ) := by
  have hC : log (433 : ℝ) ≤ (6.082000 : ℝ) := by
    have hx : (433 : ℝ) = (2:ℝ)^8 * (3/2) * (1 + (49/384 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 8) (u := (49/384 : ℝ)) (by norm_num)
    have hval : (8:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((49/384 : ℝ) - (49/384 : ℝ) ^ 2 / 2 + (49/384 : ℝ) ^ 3 / 3) ≤ (6.082000 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (433 : ℝ)) (b := (467 : ℝ)) (C := (6.082000 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (5.554179 : ℝ) ≤ ((467 : ℝ) - (433 : ℝ)) / (6.082000 : ℝ) - ((467 : ℝ) - (433 : ℝ)) ^ 2 / (2 * (433 : ℝ) * (6.082000 : ℝ) ^ 2) := by
    norm_num
  have hprev : (90.373973 : ℝ) ≤ liPV (433 : ℝ) := li_step_25
  have hsplit := liPV_add_int (a := (433 : ℝ)) (b := (467 : ℝ)) (by norm_num) (by norm_num)
  have harith : (95.928152 : ℝ) ≤ (90.373973 : ℝ) + (5.554179 : ℝ) := by norm_num
  linarith

/-- Step 27: `li 467 ≥ 101.737617`. -/
private lemma li_step_27 : (101.737617 : ℝ) ≤ liPV (503 : ℝ) := by
  have hC : log (467 : ℝ) ≤ (6.157997 : ℝ) := by
    have hx : (467 : ℝ) = (2:ℝ)^8 * (3/2) * (1 + (83/384 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 8) (u := (83/384 : ℝ)) (by norm_num)
    have hval : (8:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((83/384 : ℝ) - (83/384 : ℝ) ^ 2 / 2 + (83/384 : ℝ) ^ 3 / 3) ≤ (6.157997 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (467 : ℝ)) (b := (503 : ℝ)) (C := (6.157997 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (5.809465 : ℝ) ≤ ((503 : ℝ) - (467 : ℝ)) / (6.157997 : ℝ) - ((503 : ℝ) - (467 : ℝ)) ^ 2 / (2 * (467 : ℝ) * (6.157997 : ℝ) ^ 2) := by
    norm_num
  have hprev : (95.928152 : ℝ) ≤ liPV (467 : ℝ) := li_step_26
  have hsplit := liPV_add_int (a := (467 : ℝ)) (b := (503 : ℝ)) (by norm_num) (by norm_num)
  have harith : (101.737617 : ℝ) ≤ (95.928152 : ℝ) + (5.809465 : ℝ) := by norm_num
  linarith

/-- Step 28: `li 503 ≥ 110.325693`. -/
private lemma li_step_28 : (110.325693 : ℝ) ≤ liPV (557 : ℝ) := by
  have hC : log (503 : ℝ) ≤ (6.233643 : ℝ) := by
    have hx : (503 : ℝ) = (2:ℝ)^8 * (3/2) * (1 + (119/384 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 8) (u := (119/384 : ℝ)) (by norm_num)
    have hval : (8:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((119/384 : ℝ) - (119/384 : ℝ) ^ 2 / 2 + (119/384 : ℝ) ^ 3 / 3) ≤ (6.233643 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (503 : ℝ)) (b := (557 : ℝ)) (C := (6.233643 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (8.588076 : ℝ) ≤ ((557 : ℝ) - (503 : ℝ)) / (6.233643 : ℝ) - ((557 : ℝ) - (503 : ℝ)) ^ 2 / (2 * (503 : ℝ) * (6.233643 : ℝ) ^ 2) := by
    norm_num
  have hprev : (101.737617 : ℝ) ≤ liPV (503 : ℝ) := li_step_27
  have hsplit := liPV_add_int (a := (503 : ℝ)) (b := (557 : ℝ)) (by norm_num) (by norm_num)
  have harith : (110.325693 : ℝ) ≤ (101.737617 : ℝ) + (8.588076 : ℝ) := by norm_num
  linarith

/-- Step 29: `li 557 ≥ 118.177717`. -/
private lemma li_step_29 : (118.177717 : ℝ) ≤ liPV (607 : ℝ) := by
  have hC : log (557 : ℝ) ≤ (6.322580 : ℝ) := by
    have hx : (557 : ℝ) = (2:ℝ)^9 * (1 + (45/512 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 9) (u := (45/512 : ℝ)) (by norm_num)
    have hval : (9:ℝ) * 0.6931471808 + ((45/512 : ℝ) - (45/512 : ℝ) ^ 2 / 2 + (45/512 : ℝ) ^ 3 / 3) ≤ (6.322580 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (557 : ℝ)) (b := (607 : ℝ)) (C := (6.322580 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (7.852024 : ℝ) ≤ ((607 : ℝ) - (557 : ℝ)) / (6.322580 : ℝ) - ((607 : ℝ) - (557 : ℝ)) ^ 2 / (2 * (557 : ℝ) * (6.322580 : ℝ) ^ 2) := by
    norm_num
  have hprev : (110.325693 : ℝ) ≤ liPV (557 : ℝ) := li_step_28
  have hsplit := liPV_add_int (a := (557 : ℝ)) (b := (607 : ℝ)) (by norm_num) (by norm_num)
  have harith : (118.177717 : ℝ) ≤ (110.325693 : ℝ) + (7.852024 : ℝ) := by norm_num
  linarith

/-- Step 30: `li 607 ≥ 125.312925`. -/
private lemma li_step_30 : (125.312925 : ℝ) ≤ liPV (653 : ℝ) := by
  have hC : log (607 : ℝ) ≤ (6.408787 : ℝ) := by
    have hx : (607 : ℝ) = (2:ℝ)^9 * (1 + (95/512 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 9) (u := (95/512 : ℝ)) (by norm_num)
    have hval : (9:ℝ) * 0.6931471808 + ((95/512 : ℝ) - (95/512 : ℝ) ^ 2 / 2 + (95/512 : ℝ) ^ 3 / 3) ≤ (6.408787 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (607 : ℝ)) (b := (653 : ℝ)) (C := (6.408787 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (7.135208 : ℝ) ≤ ((653 : ℝ) - (607 : ℝ)) / (6.408787 : ℝ) - ((653 : ℝ) - (607 : ℝ)) ^ 2 / (2 * (607 : ℝ) * (6.408787 : ℝ) ^ 2) := by
    norm_num
  have hprev : (118.177717 : ℝ) ≤ liPV (607 : ℝ) := li_step_29
  have hsplit := liPV_add_int (a := (607 : ℝ)) (b := (653 : ℝ)) (by norm_num) (by norm_num)
  have harith : (125.312925 : ℝ) ≤ (118.177717 : ℝ) + (7.135208 : ℝ) := by norm_num
  linarith

/-- Step 31: `li 653 ≥ 132.675203`. -/
private lemma li_step_31 : (132.675203 : ℝ) ≤ liPV (701 : ℝ) := by
  have hC : log (653 : ℝ) ≤ (6.482758 : ℝ) := by
    have hx : (653 : ℝ) = (2:ℝ)^9 * (1 + (141/512 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 9) (u := (141/512 : ℝ)) (by norm_num)
    have hval : (9:ℝ) * 0.6931471808 + ((141/512 : ℝ) - (141/512 : ℝ) ^ 2 / 2 + (141/512 : ℝ) ^ 3 / 3) ≤ (6.482758 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (653 : ℝ)) (b := (701 : ℝ)) (C := (6.482758 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (7.362278 : ℝ) ≤ ((701 : ℝ) - (653 : ℝ)) / (6.482758 : ℝ) - ((701 : ℝ) - (653 : ℝ)) ^ 2 / (2 * (653 : ℝ) * (6.482758 : ℝ) ^ 2) := by
    norm_num
  have hprev : (125.312925 : ℝ) ≤ liPV (653 : ℝ) := li_step_30
  have hsplit := liPV_add_int (a := (653 : ℝ)) (b := (701 : ℝ)) (by norm_num) (by norm_num)
  have harith : (132.675203 : ℝ) ≤ (125.312925 : ℝ) + (7.362278 : ℝ) := by norm_num
  linarith

/-- Step 32: `li 701 ≥ 140.260202`. -/
private lemma li_step_32 : (140.260202 : ℝ) ≤ liPV (751 : ℝ) := by
  have hC : log (701 : ℝ) ≤ (6.556100 : ℝ) := by
    have hx : (701 : ℝ) = (2:ℝ)^9 * (1 + (189/512 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 9) (u := (189/512 : ℝ)) (by norm_num)
    have hval : (9:ℝ) * 0.6931471808 + ((189/512 : ℝ) - (189/512 : ℝ) ^ 2 / 2 + (189/512 : ℝ) ^ 3 / 3) ≤ (6.556100 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (701 : ℝ)) (b := (751 : ℝ)) (C := (6.556100 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (7.584999 : ℝ) ≤ ((751 : ℝ) - (701 : ℝ)) / (6.556100 : ℝ) - ((751 : ℝ) - (701 : ℝ)) ^ 2 / (2 * (701 : ℝ) * (6.556100 : ℝ) ^ 2) := by
    norm_num
  have hprev : (132.675203 : ℝ) ≤ liPV (701 : ℝ) := li_step_31
  have hsplit := liPV_add_int (a := (701 : ℝ)) (b := (751 : ℝ)) (by norm_num) (by norm_num)
  have harith : (140.260202 : ℝ) ≤ (132.675203 : ℝ) + (7.584999 : ℝ) := by norm_num
  linarith

/-- Step 33: `li 751 ≥ 149.255345`. -/
private lemma li_step_33 : (149.255345 : ℝ) ≤ liPV (811 : ℝ) := by
  have hC : log (751 : ℝ) ≤ (6.630077 : ℝ) := by
    have hx : (751 : ℝ) = (2:ℝ)^9 * (1 + (239/512 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 9) (u := (239/512 : ℝ)) (by norm_num)
    have hval : (9:ℝ) * 0.6931471808 + ((239/512 : ℝ) - (239/512 : ℝ) ^ 2 / 2 + (239/512 : ℝ) ^ 3 / 3) ≤ (6.630077 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (751 : ℝ)) (b := (811 : ℝ)) (C := (6.630077 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (8.995143 : ℝ) ≤ ((811 : ℝ) - (751 : ℝ)) / (6.630077 : ℝ) - ((811 : ℝ) - (751 : ℝ)) ^ 2 / (2 * (751 : ℝ) * (6.630077 : ℝ) ^ 2) := by
    norm_num
  have hprev : (140.260202 : ℝ) ≤ liPV (751 : ℝ) := li_step_32
  have hsplit := liPV_add_int (a := (751 : ℝ)) (b := (811 : ℝ)) (by norm_num) (by norm_num)
  have harith : (149.255345 : ℝ) ≤ (140.260202 : ℝ) + (8.995143 : ℝ) := by norm_num
  linarith

/-- Step 34: `li 811 ≥ 156.968550`. -/
private lemma li_step_34 : (156.968550 : ℝ) ≤ liPV (863 : ℝ) := by
  have hC : log (811 : ℝ) ≤ (6.709472 : ℝ) := by
    have hx : (811 : ℝ) = (2:ℝ)^9 * (3/2) * (1 + (43/768 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 9) (u := (43/768 : ℝ)) (by norm_num)
    have hval : (9:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((43/768 : ℝ) - (43/768 : ℝ) ^ 2 / 2 + (43/768 : ℝ) ^ 3 / 3) ≤ (6.709472 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (811 : ℝ)) (b := (863 : ℝ)) (C := (6.709472 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (7.713205 : ℝ) ≤ ((863 : ℝ) - (811 : ℝ)) / (6.709472 : ℝ) - ((863 : ℝ) - (811 : ℝ)) ^ 2 / (2 * (811 : ℝ) * (6.709472 : ℝ) ^ 2) := by
    norm_num
  have hprev : (149.255345 : ℝ) ≤ liPV (811 : ℝ) := li_step_33
  have hsplit := liPV_add_int (a := (811 : ℝ)) (b := (863 : ℝ)) (by norm_num) (by norm_num)
  have harith : (156.968550 : ℝ) ≤ (149.255345 : ℝ) + (7.713205 : ℝ) := by norm_num
  linarith

/-- Step 35: `li 863 ≥ 165.198674`. -/
private lemma li_step_35 : (165.198674 : ℝ) ≤ liPV (919 : ℝ) := by
  have hC : log (863 : ℝ) ≤ (6.771670 : ℝ) := by
    have hx : (863 : ℝ) = (2:ℝ)^9 * (3/2) * (1 + (95/768 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 9) (u := (95/768 : ℝ)) (by norm_num)
    have hval : (9:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((95/768 : ℝ) - (95/768 : ℝ) ^ 2 / 2 + (95/768 : ℝ) ^ 3 / 3) ≤ (6.771670 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (863 : ℝ)) (b := (919 : ℝ)) (C := (6.771670 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (8.230124 : ℝ) ≤ ((919 : ℝ) - (863 : ℝ)) / (6.771670 : ℝ) - ((919 : ℝ) - (863 : ℝ)) ^ 2 / (2 * (863 : ℝ) * (6.771670 : ℝ) ^ 2) := by
    norm_num
  have hprev : (156.968550 : ℝ) ≤ liPV (863 : ℝ) := li_step_34
  have hsplit := liPV_add_int (a := (863 : ℝ)) (b := (919 : ℝ)) (by norm_num) (by norm_num)
  have harith : (165.198674 : ℝ) ≤ (156.968550 : ℝ) + (8.230124 : ℝ) := by norm_num
  linarith

/-- Step 36: `li 919 ≥ 174.514798`. -/
private lemma li_step_36 : (174.514798 : ℝ) ≤ liPV (983 : ℝ) := by
  have hC : log (919 : ℝ) ≤ (6.834811 : ℝ) := by
    have hx : (919 : ℝ) = (2:ℝ)^9 * (3/2) * (1 + (151/768 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 9) (u := (151/768 : ℝ)) (by norm_num)
    have hval : (9:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((151/768 : ℝ) - (151/768 : ℝ) ^ 2 / 2 + (151/768 : ℝ) ^ 3 / 3) ≤ (6.834811 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (919 : ℝ)) (b := (983 : ℝ)) (C := (6.834811 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (9.316124 : ℝ) ≤ ((983 : ℝ) - (919 : ℝ)) / (6.834811 : ℝ) - ((983 : ℝ) - (919 : ℝ)) ^ 2 / (2 * (919 : ℝ) * (6.834811 : ℝ) ^ 2) := by
    norm_num
  have hprev : (165.198674 : ℝ) ≤ liPV (919 : ℝ) := li_step_35
  have hsplit := liPV_add_int (a := (919 : ℝ)) (b := (983 : ℝ)) (by norm_num) (by norm_num)
  have harith : (174.514798 : ℝ) ≤ (165.198674 : ℝ) + (9.316124 : ℝ) := by norm_num
  linarith

/-- Step 37: `li 983 ≥ 182.593658`. -/
private lemma li_step_37 : (182.593658 : ℝ) ≤ liPV (1039 : ℝ) := by
  have hC : log (983 : ℝ) ≤ (6.903068 : ℝ) := by
    have hx : (983 : ℝ) = (2:ℝ)^9 * (3/2) * (1 + (215/768 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 9) (u := (215/768 : ℝ)) (by norm_num)
    have hval : (9:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((215/768 : ℝ) - (215/768 : ℝ) ^ 2 / 2 + (215/768 : ℝ) ^ 3 / 3) ≤ (6.903068 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (983 : ℝ)) (b := (1039 : ℝ)) (C := (6.903068 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (8.078860 : ℝ) ≤ ((1039 : ℝ) - (983 : ℝ)) / (6.903068 : ℝ) - ((1039 : ℝ) - (983 : ℝ)) ^ 2 / (2 * (983 : ℝ) * (6.903068 : ℝ) ^ 2) := by
    norm_num
  have hprev : (174.514798 : ℝ) ≤ liPV (983 : ℝ) := li_step_36
  have hsplit := liPV_add_int (a := (983 : ℝ)) (b := (1039 : ℝ)) (by norm_num) (by norm_num)
  have harith : (182.593658 : ℝ) ≤ (174.514798 : ℝ) + (8.078860 : ℝ) := by norm_num
  linarith

/-- Step 38: `li 1039 ≥ 190.338814`. -/
private lemma li_step_38 : (190.338814 : ℝ) ≤ liPV (1093 : ℝ) := by
  have hC : log (1039 : ℝ) ≤ (6.946015 : ℝ) := by
    have hx : (1039 : ℝ) = (2:ℝ)^10 * (1 + (15/1024 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 10) (u := (15/1024 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + ((15/1024 : ℝ) - (15/1024 : ℝ) ^ 2 / 2 + (15/1024 : ℝ) ^ 3 / 3) ≤ (6.946015 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1039 : ℝ)) (b := (1093 : ℝ)) (C := (6.946015 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (7.745156 : ℝ) ≤ ((1093 : ℝ) - (1039 : ℝ)) / (6.946015 : ℝ) - ((1093 : ℝ) - (1039 : ℝ)) ^ 2 / (2 * (1039 : ℝ) * (6.946015 : ℝ) ^ 2) := by
    norm_num
  have hprev : (182.593658 : ℝ) ≤ liPV (1039 : ℝ) := li_step_37
  have hsplit := liPV_add_int (a := (1039 : ℝ)) (b := (1093 : ℝ)) (by norm_num) (by norm_num)
  have harith : (190.338814 : ℝ) ≤ (182.593658 : ℝ) + (7.745156 : ℝ) := by norm_num
  linarith

/-- Step 39: `li 1093 ≥ 198.880660`. -/
private lemma li_step_39 : (198.880660 : ℝ) ≤ liPV (1153 : ℝ) := by
  have hC : log (1093 : ℝ) ≤ (6.996687 : ℝ) := by
    have hx : (1093 : ℝ) = (2:ℝ)^10 * (1 + (69/1024 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 10) (u := (69/1024 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + ((69/1024 : ℝ) - (69/1024 : ℝ) ^ 2 / 2 + (69/1024 : ℝ) ^ 3 / 3) ≤ (6.996687 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1093 : ℝ)) (b := (1153 : ℝ)) (C := (6.996687 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (8.541846 : ℝ) ≤ ((1153 : ℝ) - (1093 : ℝ)) / (6.996687 : ℝ) - ((1153 : ℝ) - (1093 : ℝ)) ^ 2 / (2 * (1093 : ℝ) * (6.996687 : ℝ) ^ 2) := by
    norm_num
  have hprev : (190.338814 : ℝ) ≤ liPV (1093 : ℝ) := li_step_38
  have hsplit := liPV_add_int (a := (1093 : ℝ)) (b := (1153 : ℝ)) (by norm_num) (by norm_num)
  have harith : (198.880660 : ℝ) ≤ (190.338814 : ℝ) + (8.541846 : ℝ) := by norm_num
  linarith

/-- Step 40: `li 1153 ≥ 207.922706`. -/
private lemma li_step_40 : (207.922706 : ℝ) ≤ liPV (1217 : ℝ) := by
  have hC : log (1153 : ℝ) ≤ (7.050180 : ℝ) := by
    have hx : (1153 : ℝ) = (2:ℝ)^10 * (1 + (129/1024 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 10) (u := (129/1024 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + ((129/1024 : ℝ) - (129/1024 : ℝ) ^ 2 / 2 + (129/1024 : ℝ) ^ 3 / 3) ≤ (7.050180 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1153 : ℝ)) (b := (1217 : ℝ)) (C := (7.050180 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (9.042046 : ℝ) ≤ ((1217 : ℝ) - (1153 : ℝ)) / (7.050180 : ℝ) - ((1217 : ℝ) - (1153 : ℝ)) ^ 2 / (2 * (1153 : ℝ) * (7.050180 : ℝ) ^ 2) := by
    norm_num
  have hprev : (198.880660 : ℝ) ≤ liPV (1153 : ℝ) := li_step_39
  have hsplit := liPV_add_int (a := (1153 : ℝ)) (b := (1217 : ℝ)) (by norm_num) (by norm_num)
  have harith : (207.922706 : ℝ) ≤ (198.880660 : ℝ) + (9.042046 : ℝ) := by norm_num
  linarith

/-- Step 41: `li 1217 ≥ 217.177240`. -/
private lemma li_step_41 : (217.177240 : ℝ) ≤ liPV (1283 : ℝ) := by
  have hC : log (1217 : ℝ) ≤ (7.104419 : ℝ) := by
    have hx : (1217 : ℝ) = (2:ℝ)^10 * (1 + (193/1024 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 10) (u := (193/1024 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + ((193/1024 : ℝ) - (193/1024 : ℝ) ^ 2 / 2 + (193/1024 : ℝ) ^ 3 / 3) ≤ (7.104419 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1217 : ℝ)) (b := (1283 : ℝ)) (C := (7.104419 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (9.254534 : ℝ) ≤ ((1283 : ℝ) - (1217 : ℝ)) / (7.104419 : ℝ) - ((1283 : ℝ) - (1217 : ℝ)) ^ 2 / (2 * (1217 : ℝ) * (7.104419 : ℝ) ^ 2) := by
    norm_num
  have hprev : (207.922706 : ℝ) ≤ liPV (1217 : ℝ) := li_step_40
  have hsplit := liPV_add_int (a := (1217 : ℝ)) (b := (1283 : ℝ)) (by norm_num) (by norm_num)
  have harith : (217.177240 : ℝ) ≤ (207.922706 : ℝ) + (9.254534 : ℝ) := by norm_num
  linarith

/-- Step 42: `li 1283 ≥ 228.028151`. -/
private lemma li_step_42 : (228.028151 : ℝ) ≤ liPV (1361 : ℝ) := by
  have hC : log (1283 : ℝ) ≤ (7.157809 : ℝ) := by
    have hx : (1283 : ℝ) = (2:ℝ)^10 * (1 + (259/1024 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 10) (u := (259/1024 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + ((259/1024 : ℝ) - (259/1024 : ℝ) ^ 2 / 2 + (259/1024 : ℝ) ^ 3 / 3) ≤ (7.157809 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1283 : ℝ)) (b := (1361 : ℝ)) (C := (7.157809 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (10.850911 : ℝ) ≤ ((1361 : ℝ) - (1283 : ℝ)) / (7.157809 : ℝ) - ((1361 : ℝ) - (1283 : ℝ)) ^ 2 / (2 * (1283 : ℝ) * (7.157809 : ℝ) ^ 2) := by
    norm_num
  have hprev : (217.177240 : ℝ) ≤ liPV (1283 : ℝ) := li_step_41
  have hsplit := liPV_add_int (a := (1283 : ℝ)) (b := (1361 : ℝ)) (by norm_num) (by norm_num)
  have harith : (228.028151 : ℝ) ≤ (217.177240 : ℝ) + (10.850911 : ℝ) := by norm_num
  linarith

/-- Step 43: `li 1361 ≥ 239.890163`. -/
private lemma li_step_43 : (239.890163 : ℝ) ≤ liPV (1447 : ℝ) := by
  have hC : log (1361 : ℝ) ≤ (7.218301 : ℝ) := by
    have hx : (1361 : ℝ) = (2:ℝ)^10 * (1 + (337/1024 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 10) (u := (337/1024 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + ((337/1024 : ℝ) - (337/1024 : ℝ) ^ 2 / 2 + (337/1024 : ℝ) ^ 3 / 3) ≤ (7.218301 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1361 : ℝ)) (b := (1447 : ℝ)) (C := (7.218301 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (11.862012 : ℝ) ≤ ((1447 : ℝ) - (1361 : ℝ)) / (7.218301 : ℝ) - ((1447 : ℝ) - (1361 : ℝ)) ^ 2 / (2 * (1361 : ℝ) * (7.218301 : ℝ) ^ 2) := by
    norm_num
  have hprev : (228.028151 : ℝ) ≤ liPV (1361 : ℝ) := li_step_42
  have hsplit := liPV_add_int (a := (1361 : ℝ)) (b := (1447 : ℝ)) (by norm_num) (by norm_num)
  have harith : (239.890163 : ℝ) ≤ (228.028151 : ℝ) + (11.862012 : ℝ) := by norm_num
  linarith

/-- Step 44: `li 1447 ≥ 248.651384`. -/
private lemma li_step_44 : (248.651384 : ℝ) ≤ liPV (1511 : ℝ) := by
  have hC : log (1447 : ℝ) ≤ (7.282735 : ℝ) := by
    have hx : (1447 : ℝ) = (2:ℝ)^10 * (1 + (423/1024 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 10) (u := (423/1024 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + ((423/1024 : ℝ) - (423/1024 : ℝ) ^ 2 / 2 + (423/1024 : ℝ) ^ 3 / 3) ≤ (7.282735 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1447 : ℝ)) (b := (1511 : ℝ)) (C := (7.282735 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (8.761221 : ℝ) ≤ ((1511 : ℝ) - (1447 : ℝ)) / (7.282735 : ℝ) - ((1511 : ℝ) - (1447 : ℝ)) ^ 2 / (2 * (1447 : ℝ) * (7.282735 : ℝ) ^ 2) := by
    norm_num
  have hprev : (239.890163 : ℝ) ≤ liPV (1447 : ℝ) := li_step_43
  have hsplit := liPV_add_int (a := (1447 : ℝ)) (b := (1511 : ℝ)) (by norm_num) (by norm_num)
  have harith : (248.651384 : ℝ) ≤ (239.890163 : ℝ) + (8.761221 : ℝ) := by norm_num
  linarith

/-- Step 45: `li 1511 ≥ 257.900071`. -/
private lemma li_step_45 : (257.900071 : ℝ) ≤ liPV (1579 : ℝ) := by
  have hC : log (1511 : ℝ) ≤ (7.329824 : ℝ) := by
    have hx : (1511 : ℝ) = (2:ℝ)^10 * (1 + (487/1024 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 10) (u := (487/1024 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + ((487/1024 : ℝ) - (487/1024 : ℝ) ^ 2 / 2 + (487/1024 : ℝ) ^ 3 / 3) ≤ (7.329824 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1511 : ℝ)) (b := (1579 : ℝ)) (C := (7.329824 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (9.248687 : ℝ) ≤ ((1579 : ℝ) - (1511 : ℝ)) / (7.329824 : ℝ) - ((1579 : ℝ) - (1511 : ℝ)) ^ 2 / (2 * (1511 : ℝ) * (7.329824 : ℝ) ^ 2) := by
    norm_num
  have hprev : (248.651384 : ℝ) ≤ liPV (1511 : ℝ) := li_step_44
  have hsplit := liPV_add_int (a := (1511 : ℝ)) (b := (1579 : ℝ)) (by norm_num) (by norm_num)
  have harith : (257.900071 : ℝ) ≤ (248.651384 : ℝ) + (9.248687 : ℝ) := by norm_num
  linarith

/-- Step 46: `li 1579 ≥ 264.394473`. -/
private lemma li_step_46 : (264.394473 : ℝ) ≤ liPV (1627 : ℝ) := by
  have hC : log (1579 : ℝ) ≤ (7.375749 : ℝ) := by
    have hx : (1579 : ℝ) = (2:ℝ)^10 * (3/2) * (1 + (43/1536 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 10) (u := (43/1536 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((43/1536 : ℝ) - (43/1536 : ℝ) ^ 2 / 2 + (43/1536 : ℝ) ^ 3 / 3) ≤ (7.375749 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1579 : ℝ)) (b := (1627 : ℝ)) (C := (7.375749 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (6.494402 : ℝ) ≤ ((1627 : ℝ) - (1579 : ℝ)) / (7.375749 : ℝ) - ((1627 : ℝ) - (1579 : ℝ)) ^ 2 / (2 * (1579 : ℝ) * (7.375749 : ℝ) ^ 2) := by
    norm_num
  have hprev : (257.900071 : ℝ) ≤ liPV (1579 : ℝ) := li_step_45
  have hsplit := liPV_add_int (a := (1579 : ℝ)) (b := (1627 : ℝ)) (by norm_num) (by norm_num)
  have harith : (264.394473 : ℝ) ≤ (257.900071 : ℝ) + (6.494402 : ℝ) := by norm_num
  linarith

/-- Step 47: `li 1627 ≥ 273.819197`. -/
private lemma li_step_47 : (273.819197 : ℝ) ≤ liPV (1697 : ℝ) := by
  have hC : log (1627 : ℝ) ≤ (7.405698 : ℝ) := by
    have hx : (1627 : ℝ) = (2:ℝ)^10 * (3/2) * (1 + (91/1536 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 10) (u := (91/1536 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((91/1536 : ℝ) - (91/1536 : ℝ) ^ 2 / 2 + (91/1536 : ℝ) ^ 3 / 3) ≤ (7.405698 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1627 : ℝ)) (b := (1697 : ℝ)) (C := (7.405698 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (9.424724 : ℝ) ≤ ((1697 : ℝ) - (1627 : ℝ)) / (7.405698 : ℝ) - ((1697 : ℝ) - (1627 : ℝ)) ^ 2 / (2 * (1627 : ℝ) * (7.405698 : ℝ) ^ 2) := by
    norm_num
  have hprev : (264.394473 : ℝ) ≤ liPV (1627 : ℝ) := li_step_46
  have hsplit := liPV_add_int (a := (1627 : ℝ)) (b := (1697 : ℝ)) (by norm_num) (by norm_num)
  have harith : (273.819197 : ℝ) ≤ (264.394473 : ℝ) + (9.424724 : ℝ) := by norm_num
  linarith

/-- Step 48: `li 1697 ≥ 282.123332`. -/
private lemma li_step_48 : (282.123332 : ℝ) ≤ liPV (1759 : ℝ) := by
  have hC : log (1697 : ℝ) ≤ (7.447847 : ℝ) := by
    have hx : (1697 : ℝ) = (2:ℝ)^10 * (3/2) * (1 + (161/1536 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 10) (u := (161/1536 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((161/1536 : ℝ) - (161/1536 : ℝ) ^ 2 / 2 + (161/1536 : ℝ) ^ 3 / 3) ≤ (7.447847 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1697 : ℝ)) (b := (1759 : ℝ)) (C := (7.447847 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (8.304135 : ℝ) ≤ ((1759 : ℝ) - (1697 : ℝ)) / (7.447847 : ℝ) - ((1759 : ℝ) - (1697 : ℝ)) ^ 2 / (2 * (1697 : ℝ) * (7.447847 : ℝ) ^ 2) := by
    norm_num
  have hprev : (273.819197 : ℝ) ≤ liPV (1697 : ℝ) := li_step_47
  have hsplit := liPV_add_int (a := (1697 : ℝ)) (b := (1759 : ℝ)) (by norm_num) (by norm_num)
  have harith : (282.123332 : ℝ) ≤ (273.819197 : ℝ) + (8.304135 : ℝ) := by norm_num
  linarith

/-- Step 49: `li 1759 ≥ 293.842758`. -/
private lemma li_step_49 : (293.842758 : ℝ) ≤ liPV (1847 : ℝ) := by
  have hC : log (1759 : ℝ) ≤ (7.483802 : ℝ) := by
    have hx : (1759 : ℝ) = (2:ℝ)^10 * (3/2) * (1 + (223/1536 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 10) (u := (223/1536 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((223/1536 : ℝ) - (223/1536 : ℝ) ^ 2 / 2 + (223/1536 : ℝ) ^ 3 / 3) ≤ (7.483802 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1759 : ℝ)) (b := (1847 : ℝ)) (C := (7.483802 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (11.719426 : ℝ) ≤ ((1847 : ℝ) - (1759 : ℝ)) / (7.483802 : ℝ) - ((1847 : ℝ) - (1759 : ℝ)) ^ 2 / (2 * (1759 : ℝ) * (7.483802 : ℝ) ^ 2) := by
    norm_num
  have hprev : (282.123332 : ℝ) ≤ liPV (1759 : ℝ) := li_step_48
  have hsplit := liPV_add_int (a := (1759 : ℝ)) (b := (1847 : ℝ)) (by norm_num) (by norm_num)
  have harith : (293.842758 : ℝ) ≤ (282.123332 : ℝ) + (11.719426 : ℝ) := by norm_num
  linarith

/-- Step 50: `li 1847 ≥ 304.960206`. -/
private lemma li_step_50 : (304.960206 : ℝ) ≤ liPV (1931 : ℝ) := by
  have hC : log (1847 : ℝ) ≤ (7.532882 : ℝ) := by
    have hx : (1847 : ℝ) = (2:ℝ)^10 * (3/2) * (1 + (311/1536 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 10) (u := (311/1536 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((311/1536 : ℝ) - (311/1536 : ℝ) ^ 2 / 2 + (311/1536 : ℝ) ^ 3 / 3) ≤ (7.532882 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1847 : ℝ)) (b := (1931 : ℝ)) (C := (7.532882 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (11.117448 : ℝ) ≤ ((1931 : ℝ) - (1847 : ℝ)) / (7.532882 : ℝ) - ((1931 : ℝ) - (1847 : ℝ)) ^ 2 / (2 * (1847 : ℝ) * (7.532882 : ℝ) ^ 2) := by
    norm_num
  have hprev : (293.842758 : ℝ) ≤ liPV (1847 : ℝ) := li_step_49
  have hsplit := liPV_add_int (a := (1847 : ℝ)) (b := (1931 : ℝ)) (by norm_num) (by norm_num)
  have harith : (304.960206 : ℝ) ≤ (293.842758 : ℝ) + (11.117448 : ℝ) := by norm_num
  linarith

/-- Step 51: `li 1931 ≥ 315.488358`. -/
private lemma li_step_51 : (315.488358 : ℝ) ≤ liPV (2011 : ℝ) := by
  have hC : log (1931 : ℝ) ≤ (7.577903 : ℝ) := by
    have hx : (1931 : ℝ) = (2:ℝ)^10 * (3/2) * (1 + (395/1536 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 10) (u := (395/1536 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((395/1536 : ℝ) - (395/1536 : ℝ) ^ 2 / 2 + (395/1536 : ℝ) ^ 3 / 3) ≤ (7.577903 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (1931 : ℝ)) (b := (2011 : ℝ)) (C := (7.577903 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (10.528152 : ℝ) ≤ ((2011 : ℝ) - (1931 : ℝ)) / (7.577903 : ℝ) - ((2011 : ℝ) - (1931 : ℝ)) ^ 2 / (2 * (1931 : ℝ) * (7.577903 : ℝ) ^ 2) := by
    norm_num
  have hprev : (304.960206 : ℝ) ≤ liPV (1931 : ℝ) := li_step_50
  have hsplit := liPV_add_int (a := (1931 : ℝ)) (b := (2011 : ℝ)) (by norm_num) (by norm_num)
  have harith : (315.488358 : ℝ) ≤ (304.960206 : ℝ) + (10.528152 : ℝ) := by norm_num
  linarith

/-- Step 52: `li 2011 ≥ 325.699293`. -/
private lemma li_step_52 : (325.699293 : ℝ) ≤ liPV (2089 : ℝ) := by
  have hC : log (2011 : ℝ) ≤ (7.619426 : ℝ) := by
    have hx : (2011 : ℝ) = (2:ℝ)^10 * (3/2) * (1 + (475/1536 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_half (k := 10) (u := (475/1536 : ℝ)) (by norm_num)
    have hval : (10:ℝ) * 0.6931471808 + (1/2 - ((1:ℝ)/2) ^ 2 / 2 + ((1:ℝ)/2) ^ 3 / 3) + ((475/1536 : ℝ) - (475/1536 : ℝ) ^ 2 / 2 + (475/1536 : ℝ) ^ 3 / 3) ≤ (7.619426 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2011 : ℝ)) (b := (2089 : ℝ)) (C := (7.619426 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (10.210935 : ℝ) ≤ ((2089 : ℝ) - (2011 : ℝ)) / (7.619426 : ℝ) - ((2089 : ℝ) - (2011 : ℝ)) ^ 2 / (2 * (2011 : ℝ) * (7.619426 : ℝ) ^ 2) := by
    norm_num
  have hprev : (315.488358 : ℝ) ≤ liPV (2011 : ℝ) := li_step_51
  have hsplit := liPV_add_int (a := (2011 : ℝ)) (b := (2089 : ℝ)) (by norm_num) (by norm_num)
  have harith : (325.699293 : ℝ) ≤ (315.488358 : ℝ) + (10.210935 : ℝ) := by norm_num
  linarith

/-- Step 53: `li 2089 ≥ 335.096669`. -/
private lemma li_step_53 : (335.096669 : ℝ) ≤ liPV (2161 : ℝ) := by
  have hC : log (2089 : ℝ) ≤ (7.644441 : ℝ) := by
    have hx : (2089 : ℝ) = (2:ℝ)^11 * (1 + (41/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (41/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((41/2048 : ℝ) - (41/2048 : ℝ) ^ 2 / 2 + (41/2048 : ℝ) ^ 3 / 3) ≤ (7.644441 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2089 : ℝ)) (b := (2161 : ℝ)) (C := (7.644441 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (9.397376 : ℝ) ≤ ((2161 : ℝ) - (2089 : ℝ)) / (7.644441 : ℝ) - ((2161 : ℝ) - (2089 : ℝ)) ^ 2 / (2 * (2089 : ℝ) * (7.644441 : ℝ) ^ 2) := by
    norm_num
  have hprev : (325.699293 : ℝ) ≤ liPV (2089 : ℝ) := li_step_52
  have hsplit := liPV_add_int (a := (2089 : ℝ)) (b := (2161 : ℝ)) (by norm_num) (by norm_num)
  have harith : (335.096669 : ℝ) ≤ (325.699293 : ℝ) + (9.397376 : ℝ) := by norm_num
  linarith

/-- Step 54: `li 2161 ≥ 348.857660`. -/
private lemma li_step_54 : (348.857660 : ℝ) ≤ liPV (2267 : ℝ) := by
  have hC : log (2161 : ℝ) ≤ (7.678329 : ℝ) := by
    have hx : (2161 : ℝ) = (2:ℝ)^11 * (1 + (113/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (113/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((113/2048 : ℝ) - (113/2048 : ℝ) ^ 2 / 2 + (113/2048 : ℝ) ^ 3 / 3) ≤ (7.678329 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2161 : ℝ)) (b := (2267 : ℝ)) (C := (7.678329 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (13.760991 : ℝ) ≤ ((2267 : ℝ) - (2161 : ℝ)) / (7.678329 : ℝ) - ((2267 : ℝ) - (2161 : ℝ)) ^ 2 / (2 * (2161 : ℝ) * (7.678329 : ℝ) ^ 2) := by
    norm_num
  have hprev : (335.096669 : ℝ) ≤ liPV (2161 : ℝ) := li_step_53
  have hsplit := liPV_add_int (a := (2161 : ℝ)) (b := (2267 : ℝ)) (by norm_num) (by norm_num)
  have harith : (348.857660 : ℝ) ≤ (335.096669 : ℝ) + (13.760991 : ℝ) := by norm_num
  linarith

/-- Step 55: `li 2267 ≥ 359.703627`. -/
private lemma li_step_55 : (359.703627 : ℝ) ≤ liPV (2351 : ℝ) := by
  have hC : log (2267 : ℝ) ≤ (7.726243 : ℝ) := by
    have hx : (2267 : ℝ) = (2:ℝ)^11 * (1 + (219/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (219/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((219/2048 : ℝ) - (219/2048 : ℝ) ^ 2 / 2 + (219/2048 : ℝ) ^ 3 / 3) ≤ (7.726243 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2267 : ℝ)) (b := (2351 : ℝ)) (C := (7.726243 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (10.845967 : ℝ) ≤ ((2351 : ℝ) - (2267 : ℝ)) / (7.726243 : ℝ) - ((2351 : ℝ) - (2267 : ℝ)) ^ 2 / (2 * (2267 : ℝ) * (7.726243 : ℝ) ^ 2) := by
    norm_num
  have hprev : (348.857660 : ℝ) ≤ liPV (2267 : ℝ) := li_step_54
  have hsplit := liPV_add_int (a := (2267 : ℝ)) (b := (2351 : ℝ)) (by norm_num) (by norm_num)
  have harith : (359.703627 : ℝ) ≤ (348.857660 : ℝ) + (10.845967 : ℝ) := by norm_num
  linarith

/-- Step 56: `li 2351 ≥ 368.960449`. -/
private lemma li_step_56 : (368.960449 : ℝ) ≤ liPV (2423 : ℝ) := by
  have hC : log (2351 : ℝ) ≤ (7.762704 : ℝ) := by
    have hx : (2351 : ℝ) = (2:ℝ)^11 * (1 + (303/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (303/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((303/2048 : ℝ) - (303/2048 : ℝ) ^ 2 / 2 + (303/2048 : ℝ) ^ 3 / 3) ≤ (7.762704 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2351 : ℝ)) (b := (2423 : ℝ)) (C := (7.762704 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (9.256822 : ℝ) ≤ ((2423 : ℝ) - (2351 : ℝ)) / (7.762704 : ℝ) - ((2423 : ℝ) - (2351 : ℝ)) ^ 2 / (2 * (2351 : ℝ) * (7.762704 : ℝ) ^ 2) := by
    norm_num
  have hprev : (359.703627 : ℝ) ≤ liPV (2351 : ℝ) := li_step_55
  have hsplit := liPV_add_int (a := (2351 : ℝ)) (b := (2423 : ℝ)) (by norm_num) (by norm_num)
  have harith : (368.960449 : ℝ) ≤ (359.703627 : ℝ) + (9.256822 : ℝ) := by norm_num
  linarith

/-- Step 57: `li 2423 ≥ 381.503191`. -/
private lemma li_step_57 : (381.503191 : ℝ) ≤ liPV (2521 : ℝ) := by
  have hC : log (2423 : ℝ) ≤ (7.793008 : ℝ) := by
    have hx : (2423 : ℝ) = (2:ℝ)^11 * (1 + (375/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (375/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((375/2048 : ℝ) - (375/2048 : ℝ) ^ 2 / 2 + (375/2048 : ℝ) ^ 3 / 3) ≤ (7.793008 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2423 : ℝ)) (b := (2521 : ℝ)) (C := (7.793008 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (12.542742 : ℝ) ≤ ((2521 : ℝ) - (2423 : ℝ)) / (7.793008 : ℝ) - ((2521 : ℝ) - (2423 : ℝ)) ^ 2 / (2 * (2423 : ℝ) * (7.793008 : ℝ) ^ 2) := by
    norm_num
  have hprev : (368.960449 : ℝ) ≤ liPV (2423 : ℝ) := li_step_56
  have hsplit := liPV_add_int (a := (2423 : ℝ)) (b := (2521 : ℝ)) (by norm_num) (by norm_num)
  have harith : (381.503191 : ℝ) ≤ (368.960449 : ℝ) + (12.542742 : ℝ) := by norm_num
  linarith

/-- Step 58: `li 2521 ≥ 395.761101`. -/
private lemma li_step_58 : (395.761101 : ℝ) ≤ liPV (2633 : ℝ) := by
  have hC : log (2521 : ℝ) ≤ (7.833012 : ℝ) := by
    have hx : (2521 : ℝ) = (2:ℝ)^11 * (1 + (473/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (473/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((473/2048 : ℝ) - (473/2048 : ℝ) ^ 2 / 2 + (473/2048 : ℝ) ^ 3 / 3) ≤ (7.833012 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2521 : ℝ)) (b := (2633 : ℝ)) (C := (7.833012 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (14.257910 : ℝ) ≤ ((2633 : ℝ) - (2521 : ℝ)) / (7.833012 : ℝ) - ((2633 : ℝ) - (2521 : ℝ)) ^ 2 / (2 * (2521 : ℝ) * (7.833012 : ℝ) ^ 2) := by
    norm_num
  have hprev : (381.503191 : ℝ) ≤ liPV (2521 : ℝ) := li_step_57
  have hsplit := liPV_add_int (a := (2521 : ℝ)) (b := (2633 : ℝ)) (by norm_num) (by norm_num)
  have harith : (395.761101 : ℝ) ≤ (381.503191 : ℝ) + (14.257910 : ℝ) := by norm_num
  linarith

/-- Step 59: `li 2633 ≥ 405.897361`. -/
private lemma li_step_59 : (405.897361 : ℝ) ≤ liPV (2713 : ℝ) := by
  have hC : log (2633 : ℝ) ≤ (7.877236 : ℝ) := by
    have hx : (2633 : ℝ) = (2:ℝ)^11 * (1 + (585/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (585/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((585/2048 : ℝ) - (585/2048 : ℝ) ^ 2 / 2 + (585/2048 : ℝ) ^ 3 / 3) ≤ (7.877236 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2633 : ℝ)) (b := (2713 : ℝ)) (C := (7.877236 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (10.136260 : ℝ) ≤ ((2713 : ℝ) - (2633 : ℝ)) / (7.877236 : ℝ) - ((2713 : ℝ) - (2633 : ℝ)) ^ 2 / (2 * (2633 : ℝ) * (7.877236 : ℝ) ^ 2) := by
    norm_num
  have hprev : (395.761101 : ℝ) ≤ liPV (2633 : ℝ) := li_step_58
  have hsplit := liPV_add_int (a := (2633 : ℝ)) (b := (2713 : ℝ)) (by norm_num) (by norm_num)
  have harith : (405.897361 : ℝ) ≤ (395.761101 : ℝ) + (10.136260 : ℝ) := by norm_num
  linarith

/-- Step 60: `li 2713 ≥ 415.742834`. -/
private lemma li_step_60 : (415.742834 : ℝ) ≤ liPV (2791 : ℝ) := by
  have hC : log (2713 : ℝ) ≤ (7.908021 : ℝ) := by
    have hx : (2713 : ℝ) = (2:ℝ)^11 * (1 + (665/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (665/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((665/2048 : ℝ) - (665/2048 : ℝ) ^ 2 / 2 + (665/2048 : ℝ) ^ 3 / 3) ≤ (7.908021 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2713 : ℝ)) (b := (2791 : ℝ)) (C := (7.908021 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (9.845473 : ℝ) ≤ ((2791 : ℝ) - (2713 : ℝ)) / (7.908021 : ℝ) - ((2791 : ℝ) - (2713 : ℝ)) ^ 2 / (2 * (2713 : ℝ) * (7.908021 : ℝ) ^ 2) := by
    norm_num
  have hprev : (405.897361 : ℝ) ≤ liPV (2713 : ℝ) := li_step_59
  have hsplit := liPV_add_int (a := (2713 : ℝ)) (b := (2791 : ℝ)) (by norm_num) (by norm_num)
  have harith : (415.742834 : ℝ) ≤ (405.897361 : ℝ) + (9.845473 : ℝ) := by norm_num
  linarith

/-- Step 61: `li 2791 ≥ 424.547776`. -/
private lemma li_step_61 : (424.547776 : ℝ) ≤ liPV (2861 : ℝ) := by
  have hC : log (2791 : ℝ) ≤ (7.937520 : ℝ) := by
    have hx : (2791 : ℝ) = (2:ℝ)^11 * (1 + (743/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (743/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((743/2048 : ℝ) - (743/2048 : ℝ) ^ 2 / 2 + (743/2048 : ℝ) ^ 3 / 3) ≤ (7.937520 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2791 : ℝ)) (b := (2861 : ℝ)) (C := (7.937520 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (8.804942 : ℝ) ≤ ((2861 : ℝ) - (2791 : ℝ)) / (7.937520 : ℝ) - ((2861 : ℝ) - (2791 : ℝ)) ^ 2 / (2 * (2791 : ℝ) * (7.937520 : ℝ) ^ 2) := by
    norm_num
  have hprev : (415.742834 : ℝ) ≤ liPV (2791 : ℝ) := li_step_60
  have hsplit := liPV_add_int (a := (2791 : ℝ)) (b := (2861 : ℝ)) (by norm_num) (by norm_num)
  have harith : (424.547776 : ℝ) ≤ (415.742834 : ℝ) + (8.804942 : ℝ) := by norm_num
  linarith

/-- Step 62: `li 2861 ≥ 436.076942`. -/
private lemma li_step_62 : (436.076942 : ℝ) ≤ liPV (2953 : ℝ) := by
  have hC : log (2861 : ℝ) ≤ (7.963651 : ℝ) := by
    have hx : (2861 : ℝ) = (2:ℝ)^11 * (1 + (813/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (813/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((813/2048 : ℝ) - (813/2048 : ℝ) ^ 2 / 2 + (813/2048 : ℝ) ^ 3 / 3) ≤ (7.963651 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2861 : ℝ)) (b := (2953 : ℝ)) (C := (7.963651 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (11.529166 : ℝ) ≤ ((2953 : ℝ) - (2861 : ℝ)) / (7.963651 : ℝ) - ((2953 : ℝ) - (2861 : ℝ)) ^ 2 / (2 * (2861 : ℝ) * (7.963651 : ℝ) ^ 2) := by
    norm_num
  have hprev : (424.547776 : ℝ) ≤ liPV (2861 : ℝ) := li_step_61
  have hsplit := liPV_add_int (a := (2861 : ℝ)) (b := (2953 : ℝ)) (by norm_num) (by norm_num)
  have harith : (436.076942 : ℝ) ≤ (424.547776 : ℝ) + (11.529166 : ℝ) := by norm_num
  linarith

/-- Step 63: `li 2953 ≥ 441.947826`. -/
private lemma li_step_63 : (441.947826 : ℝ) ≤ liPV (3000 : ℝ) := by
  have hC : log (2953 : ℝ) ≤ (7.997642 : ℝ) := by
    have hx : (2953 : ℝ) = (2:ℝ)^11 * (1 + (905/2048 : ℝ)) := by norm_num
    rw [hx]
    have h := log_bound_dyadic (k := 11) (u := (905/2048 : ℝ)) (by norm_num)
    have hval : (11:ℝ) * 0.6931471808 + ((905/2048 : ℝ) - (905/2048 : ℝ) ^ 2 / 2 + (905/2048 : ℝ) ^ 3 / 3) ≤ (7.997642 : ℝ) := by norm_num
    linarith
  have hint := integral_inv_log_ge_rat (a := (2953 : ℝ)) (b := (3000 : ℝ)) (C := (7.997642 : ℝ))
    (by norm_num) (by norm_num) hC (by norm_num)
  have hQ : (5.870884 : ℝ) ≤ ((3000 : ℝ) - (2953 : ℝ)) / (7.997642 : ℝ) - ((3000 : ℝ) - (2953 : ℝ)) ^ 2 / (2 * (2953 : ℝ) * (7.997642 : ℝ) ^ 2) := by
    norm_num
  have hprev : (436.076942 : ℝ) ≤ liPV (2953 : ℝ) := li_step_62
  have hsplit := liPV_add_int (a := (2953 : ℝ)) (b := (3000 : ℝ)) (by norm_num) (by norm_num)
  have harith : (441.947826 : ℝ) ≤ (436.076942 : ℝ) + (5.870884 : ℝ) := by norm_num
  linarith

/-! ### Kernel prime counts at the block ends -/

private lemma pc_3 [DecidablePred Nat.Prime] :
    ((Finset.range 3).filter (fun n => n.Prime)).card = 1 := by
  simp only [card_primes_eq (by norm_num : (3 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_5 [DecidablePred Nat.Prime] :
    ((Finset.range 5).filter (fun n => n.Prime)).card = 2 := by
  simp only [card_primes_eq (by norm_num : (5 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_7 [DecidablePred Nat.Prime] :
    ((Finset.range 7).filter (fun n => n.Prime)).card = 3 := by
  simp only [card_primes_eq (by norm_num : (7 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_11 [DecidablePred Nat.Prime] :
    ((Finset.range 11).filter (fun n => n.Prime)).card = 4 := by
  simp only [card_primes_eq (by norm_num : (11 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_17 [DecidablePred Nat.Prime] :
    ((Finset.range 17).filter (fun n => n.Prime)).card = 6 := by
  simp only [card_primes_eq (by norm_num : (17 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_23 [DecidablePred Nat.Prime] :
    ((Finset.range 23).filter (fun n => n.Prime)).card = 8 := by
  simp only [card_primes_eq (by norm_num : (23 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_31 [DecidablePred Nat.Prime] :
    ((Finset.range 31).filter (fun n => n.Prime)).card = 10 := by
  simp only [card_primes_eq (by norm_num : (31 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_41 [DecidablePred Nat.Prime] :
    ((Finset.range 41).filter (fun n => n.Prime)).card = 12 := by
  simp only [card_primes_eq (by norm_num : (41 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_53 [DecidablePred Nat.Prime] :
    ((Finset.range 53).filter (fun n => n.Prime)).card = 15 := by
  simp only [card_primes_eq (by norm_num : (53 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_67 [DecidablePred Nat.Prime] :
    ((Finset.range 67).filter (fun n => n.Prime)).card = 18 := by
  simp only [card_primes_eq (by norm_num : (67 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_83 [DecidablePred Nat.Prime] :
    ((Finset.range 83).filter (fun n => n.Prime)).card = 22 := by
  simp only [card_primes_eq (by norm_num : (83 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_101 [DecidablePred Nat.Prime] :
    ((Finset.range 101).filter (fun n => n.Prime)).card = 25 := by
  simp only [card_primes_eq (by norm_num : (101 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_113 [DecidablePred Nat.Prime] :
    ((Finset.range 113).filter (fun n => n.Prime)).card = 29 := by
  simp only [card_primes_eq (by norm_num : (113 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_137 [DecidablePred Nat.Prime] :
    ((Finset.range 137).filter (fun n => n.Prime)).card = 32 := by
  simp only [card_primes_eq (by norm_num : (137 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_163 [DecidablePred Nat.Prime] :
    ((Finset.range 163).filter (fun n => n.Prime)).card = 37 := by
  simp only [card_primes_eq (by norm_num : (163 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_191 [DecidablePred Nat.Prime] :
    ((Finset.range 191).filter (fun n => n.Prime)).card = 42 := by
  simp only [card_primes_eq (by norm_num : (191 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_227 [DecidablePred Nat.Prime] :
    ((Finset.range 227).filter (fun n => n.Prime)).card = 48 := by
  simp only [card_primes_eq (by norm_num : (227 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_257 [DecidablePred Nat.Prime] :
    ((Finset.range 257).filter (fun n => n.Prime)).card = 54 := by
  simp only [card_primes_eq (by norm_num : (257 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_283 [DecidablePred Nat.Prime] :
    ((Finset.range 283).filter (fun n => n.Prime)).card = 60 := by
  simp only [card_primes_eq (by norm_num : (283 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_313 [DecidablePred Nat.Prime] :
    ((Finset.range 313).filter (fun n => n.Prime)).card = 64 := by
  simp only [card_primes_eq (by norm_num : (313 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_353 [DecidablePred Nat.Prime] :
    ((Finset.range 353).filter (fun n => n.Prime)).card = 70 := by
  simp only [card_primes_eq (by norm_num : (353 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_389 [DecidablePred Nat.Prime] :
    ((Finset.range 389).filter (fun n => n.Prime)).card = 76 := by
  simp only [card_primes_eq (by norm_num : (389 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_433 [DecidablePred Nat.Prime] :
    ((Finset.range 433).filter (fun n => n.Prime)).card = 83 := by
  simp only [card_primes_eq (by norm_num : (433 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_467 [DecidablePred Nat.Prime] :
    ((Finset.range 467).filter (fun n => n.Prime)).card = 90 := by
  simp only [card_primes_eq (by norm_num : (467 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_503 [DecidablePred Nat.Prime] :
    ((Finset.range 503).filter (fun n => n.Prime)).card = 95 := by
  simp only [card_primes_eq (by norm_num : (503 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_557 [DecidablePred Nat.Prime] :
    ((Finset.range 557).filter (fun n => n.Prime)).card = 101 := by
  simp only [card_primes_eq (by norm_num : (557 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_607 [DecidablePred Nat.Prime] :
    ((Finset.range 607).filter (fun n => n.Prime)).card = 110 := by
  simp only [card_primes_eq (by norm_num : (607 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_653 [DecidablePred Nat.Prime] :
    ((Finset.range 653).filter (fun n => n.Prime)).card = 118 := by
  simp only [card_primes_eq (by norm_num : (653 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_701 [DecidablePred Nat.Prime] :
    ((Finset.range 701).filter (fun n => n.Prime)).card = 125 := by
  simp only [card_primes_eq (by norm_num : (701 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_751 [DecidablePred Nat.Prime] :
    ((Finset.range 751).filter (fun n => n.Prime)).card = 132 := by
  simp only [card_primes_eq (by norm_num : (751 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_811 [DecidablePred Nat.Prime] :
    ((Finset.range 811).filter (fun n => n.Prime)).card = 140 := by
  simp only [card_primes_eq (by norm_num : (811 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_863 [DecidablePred Nat.Prime] :
    ((Finset.range 863).filter (fun n => n.Prime)).card = 149 := by
  simp only [card_primes_eq (by norm_num : (863 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_919 [DecidablePred Nat.Prime] :
    ((Finset.range 919).filter (fun n => n.Prime)).card = 156 := by
  simp only [card_primes_eq (by norm_num : (919 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_983 [DecidablePred Nat.Prime] :
    ((Finset.range 983).filter (fun n => n.Prime)).card = 165 := by
  simp only [card_primes_eq (by norm_num : (983 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1039 [DecidablePred Nat.Prime] :
    ((Finset.range 1039).filter (fun n => n.Prime)).card = 174 := by
  simp only [card_primes_eq (by norm_num : (1039 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1093 [DecidablePred Nat.Prime] :
    ((Finset.range 1093).filter (fun n => n.Prime)).card = 182 := by
  simp only [card_primes_eq (by norm_num : (1093 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1153 [DecidablePred Nat.Prime] :
    ((Finset.range 1153).filter (fun n => n.Prime)).card = 190 := by
  simp only [card_primes_eq (by norm_num : (1153 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1217 [DecidablePred Nat.Prime] :
    ((Finset.range 1217).filter (fun n => n.Prime)).card = 198 := by
  simp only [card_primes_eq (by norm_num : (1217 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1283 [DecidablePred Nat.Prime] :
    ((Finset.range 1283).filter (fun n => n.Prime)).card = 207 := by
  simp only [card_primes_eq (by norm_num : (1283 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1361 [DecidablePred Nat.Prime] :
    ((Finset.range 1361).filter (fun n => n.Prime)).card = 217 := by
  simp only [card_primes_eq (by norm_num : (1361 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1447 [DecidablePred Nat.Prime] :
    ((Finset.range 1447).filter (fun n => n.Prime)).card = 228 := by
  simp only [card_primes_eq (by norm_num : (1447 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1511 [DecidablePred Nat.Prime] :
    ((Finset.range 1511).filter (fun n => n.Prime)).card = 239 := by
  simp only [card_primes_eq (by norm_num : (1511 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1579 [DecidablePred Nat.Prime] :
    ((Finset.range 1579).filter (fun n => n.Prime)).card = 248 := by
  simp only [card_primes_eq (by norm_num : (1579 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1627 [DecidablePred Nat.Prime] :
    ((Finset.range 1627).filter (fun n => n.Prime)).card = 257 := by
  simp only [card_primes_eq (by norm_num : (1627 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1697 [DecidablePred Nat.Prime] :
    ((Finset.range 1697).filter (fun n => n.Prime)).card = 264 := by
  simp only [card_primes_eq (by norm_num : (1697 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1759 [DecidablePred Nat.Prime] :
    ((Finset.range 1759).filter (fun n => n.Prime)).card = 273 := by
  simp only [card_primes_eq (by norm_num : (1759 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1847 [DecidablePred Nat.Prime] :
    ((Finset.range 1847).filter (fun n => n.Prime)).card = 282 := by
  simp only [card_primes_eq (by norm_num : (1847 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_1931 [DecidablePred Nat.Prime] :
    ((Finset.range 1931).filter (fun n => n.Prime)).card = 293 := by
  simp only [card_primes_eq (by norm_num : (1931 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2011 [DecidablePred Nat.Prime] :
    ((Finset.range 2011).filter (fun n => n.Prime)).card = 304 := by
  simp only [card_primes_eq (by norm_num : (2011 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2089 [DecidablePred Nat.Prime] :
    ((Finset.range 2089).filter (fun n => n.Prime)).card = 315 := by
  simp only [card_primes_eq (by norm_num : (2089 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2161 [DecidablePred Nat.Prime] :
    ((Finset.range 2161).filter (fun n => n.Prime)).card = 325 := by
  simp only [card_primes_eq (by norm_num : (2161 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2267 [DecidablePred Nat.Prime] :
    ((Finset.range 2267).filter (fun n => n.Prime)).card = 335 := by
  simp only [card_primes_eq (by norm_num : (2267 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2351 [DecidablePred Nat.Prime] :
    ((Finset.range 2351).filter (fun n => n.Prime)).card = 348 := by
  simp only [card_primes_eq (by norm_num : (2351 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2423 [DecidablePred Nat.Prime] :
    ((Finset.range 2423).filter (fun n => n.Prime)).card = 359 := by
  simp only [card_primes_eq (by norm_num : (2423 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2521 [DecidablePred Nat.Prime] :
    ((Finset.range 2521).filter (fun n => n.Prime)).card = 368 := by
  simp only [card_primes_eq (by norm_num : (2521 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2633 [DecidablePred Nat.Prime] :
    ((Finset.range 2633).filter (fun n => n.Prime)).card = 381 := by
  simp only [card_primes_eq (by norm_num : (2633 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2713 [DecidablePred Nat.Prime] :
    ((Finset.range 2713).filter (fun n => n.Prime)).card = 395 := by
  simp only [card_primes_eq (by norm_num : (2713 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2791 [DecidablePred Nat.Prime] :
    ((Finset.range 2791).filter (fun n => n.Prime)).card = 405 := by
  simp only [card_primes_eq (by norm_num : (2791 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2861 [DecidablePred Nat.Prime] :
    ((Finset.range 2861).filter (fun n => n.Prime)).card = 415 := by
  simp only [card_primes_eq (by norm_num : (2861 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_2953 [DecidablePred Nat.Prime] :
    ((Finset.range 2953).filter (fun n => n.Prime)).card = 424 := by
  simp only [card_primes_eq (by norm_num : (2953 : ℕ) ≤ 3249)]
  decide +kernel

private lemma pc_3001 [DecidablePred Nat.Prime] :
    ((Finset.range 3001).filter (fun n => n.Prime)).card = 430 := by
  simp only [card_primes_eq (by norm_num : (3001 : ℕ) ≤ 3249)]
  decide +kernel

/-! ### The blocks: `π (b-1) < li a` on each -/

private lemma blk_0 {p : ℕ} (hp : p.Prime) (h1 : 2 ≤ p) (h2 : p < 3) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (1 : ℝ) := by
    have hb : 1 ≤ 3 := by norm_num
    have hle : (p:ℝ) ≤ (((3 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 3 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((3 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((3 - 1 : ℕ) : ℝ) = (((3 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 3) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 3).filter (fun n => n.Prime)).card : ℝ) = (1 : ℝ) := by
      rw [pc_3]
      norm_num
    linarith
  have hli : (1.045000 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (1.045000 : ℝ) ≤ liPV (2:ℝ) := by
      have h := liPV_two_ge
      linarith
    exact le_trans h0 (BrentRangeS63.liPV_mono (2:ℝ) (p:ℝ) le_rfl hp2)
  have hc : (1 : ℝ) < (1.045000 : ℝ) := by norm_num
  linarith

private lemma blk_1 {p : ℕ} (hp : p.Prime) (h1 : 3 ≤ p) (h2 : p < 5) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (2 : ℝ) := by
    have hb : 1 ≤ 5 := by norm_num
    have hle : (p:ℝ) ≤ (((5 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 5 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((5 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((5 - 1 : ℕ) : ℝ) = (((5 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 5) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 5).filter (fun n => n.Prime)).card : ℝ) = (2 : ℝ) := by
      rw [pc_5]
      norm_num
    linarith
  have hli : (2.145714 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (2.145714 : ℝ) ≤ liPV (3 : ℝ) := li_step_2
    have ha2 : (2:ℝ) ≤ (3 : ℝ) := by norm_num
    have h1' : (3 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (3:ℝ) (p:ℝ) ha2 h1')
  have hc : (2 : ℝ) < (2.145714 : ℝ) := by norm_num
  linarith

private lemma blk_2 {p : ℕ} (hp : p.Prime) (h1 : 5 ≤ p) (h2 : p < 7) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (3 : ℝ) := by
    have hb : 1 ≤ 7 := by norm_num
    have hle : (p:ℝ) ≤ (((7 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 7 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((7 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((7 - 1 : ℕ) : ℝ) = (((7 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 7) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 7).filter (fun n => n.Prime)).card : ℝ) = (3 : ℝ) := by
      rw [pc_7]
      norm_num
    linarith
  have hli : (3.567754 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (3.567754 : ℝ) ≤ liPV (5 : ℝ) := li_step_4
    have ha2 : (2:ℝ) ≤ (5 : ℝ) := by norm_num
    have h1' : (5 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (5:ℝ) (p:ℝ) ha2 h1')
  have hc : (3 : ℝ) < (3.567754 : ℝ) := by norm_num
  linarith

private lemma blk_3 {p : ℕ} (hp : p.Prime) (h1 : 7 ≤ p) (h2 : p < 11) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (4 : ℝ) := by
    have hb : 1 ≤ 11 := by norm_num
    have hle : (p:ℝ) ≤ (((11 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 11 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((11 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((11 - 1 : ℕ) : ℝ) = (((11 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 11) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 11).filter (fun n => n.Prime)).card : ℝ) = (4 : ℝ) := by
      rw [pc_11]
      norm_num
    linarith
  have hli : (4.655528 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (4.655528 : ℝ) ≤ liPV (7 : ℝ) := li_step_5
    have ha2 : (2:ℝ) ≤ (7 : ℝ) := by norm_num
    have h1' : (7 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (7:ℝ) (p:ℝ) ha2 h1')
  have hc : (4 : ℝ) < (4.655528 : ℝ) := by norm_num
  linarith

private lemma blk_4 {p : ℕ} (hp : p.Prime) (h1 : 11 ≤ p) (h2 : p < 17) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (6 : ℝ) := by
    have hb : 1 ≤ 17 := by norm_num
    have hle : (p:ℝ) ≤ (((17 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 17 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((17 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((17 - 1 : ℕ) : ℝ) = (((17 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 17) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 17).filter (fun n => n.Prime)).card : ℝ) = (6 : ℝ) := by
      rw [pc_17]
      norm_num
    linarith
  have hli : (6.400855 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (6.400855 : ℝ) ≤ liPV (11 : ℝ) := li_step_6
    have ha2 : (2:ℝ) ≤ (11 : ℝ) := by norm_num
    have h1' : (11 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (11:ℝ) (p:ℝ) ha2 h1')
  have hc : (6 : ℝ) < (6.400855 : ℝ) := by norm_num
  linarith

private lemma blk_5 {p : ℕ} (hp : p.Prime) (h1 : 17 ≤ p) (h2 : p < 23) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (8 : ℝ) := by
    have hb : 1 ≤ 23 := by norm_num
    have hle : (p:ℝ) ≤ (((23 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 23 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((23 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((23 - 1 : ℕ) : ℝ) = (((23 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 23) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 23).filter (fun n => n.Prime)).card : ℝ) = (8 : ℝ) := by
      rw [pc_23]
      norm_num
    linarith
  have hli : (8.615390 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (8.615390 : ℝ) ≤ liPV (17 : ℝ) := li_step_7
    have ha2 : (2:ℝ) ≤ (17 : ℝ) := by norm_num
    have h1' : (17 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (17:ℝ) (p:ℝ) ha2 h1')
  have hc : (8 : ℝ) < (8.615390 : ℝ) := by norm_num
  linarith

private lemma blk_6 {p : ℕ} (hp : p.Prime) (h1 : 23 ≤ p) (h2 : p < 31) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (10 : ℝ) := by
    have hb : 1 ≤ 31 := by norm_num
    have hle : (p:ℝ) ≤ (((31 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 31 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((31 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((31 - 1 : ℕ) : ℝ) = (((31 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 31) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 31).filter (fun n => n.Prime)).card : ℝ) = (10 : ℝ) := by
      rw [pc_31]
      norm_num
    linarith
  have hli : (10.601218 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (10.601218 : ℝ) ≤ liPV (23 : ℝ) := li_step_8
    have ha2 : (2:ℝ) ≤ (23 : ℝ) := by norm_num
    have h1' : (23 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (23:ℝ) (p:ℝ) ha2 h1')
  have hc : (10 : ℝ) < (10.601218 : ℝ) := by norm_num
  linarith

private lemma blk_7 {p : ℕ} (hp : p.Prime) (h1 : 31 ≤ p) (h2 : p < 41) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (12 : ℝ) := by
    have hb : 1 ≤ 41 := by norm_num
    have hle : (p:ℝ) ≤ (((41 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 41 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((41 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((41 - 1 : ℕ) : ℝ) = (((41 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 41) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 41).filter (fun n => n.Prime)).card : ℝ) = (12 : ℝ) := by
      rw [pc_41]
      norm_num
    linarith
  have hli : (13.006218 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (13.006218 : ℝ) ≤ liPV (31 : ℝ) := li_step_9
    have ha2 : (2:ℝ) ≤ (31 : ℝ) := by norm_num
    have h1' : (31 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (31:ℝ) (p:ℝ) ha2 h1')
  have hc : (12 : ℝ) < (13.006218 : ℝ) := by norm_num
  linarith

private lemma blk_8 {p : ℕ} (hp : p.Prime) (h1 : 41 ≤ p) (h2 : p < 53) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (15 : ℝ) := by
    have hb : 1 ≤ 53 := by norm_num
    have hle : (p:ℝ) ≤ (((53 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 53 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((53 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((53 - 1 : ℕ) : ℝ) = (((53 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 53) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 53).filter (fun n => n.Prime)).card : ℝ) = (15 : ℝ) := by
      rw [pc_53]
      norm_num
    linarith
  have hli : (15.771806 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (15.771806 : ℝ) ≤ liPV (41 : ℝ) := li_step_10
    have ha2 : (2:ℝ) ≤ (41 : ℝ) := by norm_num
    have h1' : (41 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (41:ℝ) (p:ℝ) ha2 h1')
  have hc : (15 : ℝ) < (15.771806 : ℝ) := by norm_num
  linarith

private lemma blk_9 {p : ℕ} (hp : p.Prime) (h1 : 53 ≤ p) (h2 : p < 67) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (18 : ℝ) := by
    have hb : 1 ≤ 67 := by norm_num
    have hle : (p:ℝ) ≤ (((67 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 67 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((67 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((67 - 1 : ℕ) : ℝ) = (((67 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 67) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 67).filter (fun n => n.Prime)).card : ℝ) = (18 : ℝ) := by
      rw [pc_67]
      norm_num
    linarith
  have hli : (18.874831 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (18.874831 : ℝ) ≤ liPV (53 : ℝ) := li_step_11
    have ha2 : (2:ℝ) ≤ (53 : ℝ) := by norm_num
    have h1' : (53 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (53:ℝ) (p:ℝ) ha2 h1')
  have hc : (18 : ℝ) < (18.874831 : ℝ) := by norm_num
  linarith

private lemma blk_10 {p : ℕ} (hp : p.Prime) (h1 : 67 ≤ p) (h2 : p < 83) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (22 : ℝ) := by
    have hb : 1 ≤ 83 := by norm_num
    have hle : (p:ℝ) ≤ (((83 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 83 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((83 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((83 - 1 : ℕ) : ℝ) = (((83 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 83) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 83).filter (fun n => n.Prime)).card : ℝ) = (22 : ℝ) := by
      rw [pc_83]
      norm_num
    linarith
  have hli : (22.274433 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (22.274433 : ℝ) ≤ liPV (67 : ℝ) := li_step_12
    have ha2 : (2:ℝ) ≤ (67 : ℝ) := by norm_num
    have h1' : (67 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (67:ℝ) (p:ℝ) ha2 h1')
  have hc : (22 : ℝ) < (22.274433 : ℝ) := by norm_num
  linarith

private lemma blk_11 {p : ℕ} (hp : p.Prime) (h1 : 83 ≤ p) (h2 : p < 101) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (25 : ℝ) := by
    have hb : 1 ≤ 101 := by norm_num
    have hle : (p:ℝ) ≤ (((101 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 101 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((101 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((101 - 1 : ℕ) : ℝ) = (((101 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 101) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 101).filter (fun n => n.Prime)).card : ℝ) = (25 : ℝ) := by
      rw [pc_101]
      norm_num
    linarith
  have hli : (25.971643 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (25.971643 : ℝ) ≤ liPV (83 : ℝ) := li_step_13
    have ha2 : (2:ℝ) ≤ (83 : ℝ) := by norm_num
    have h1' : (83 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (83:ℝ) (p:ℝ) ha2 h1')
  have hc : (25 : ℝ) < (25.971643 : ℝ) := by norm_num
  linarith

private lemma blk_12 {p : ℕ} (hp : p.Prime) (h1 : 101 ≤ p) (h2 : p < 113) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (29 : ℝ) := by
    have hb : 1 ≤ 113 := by norm_num
    have hle : (p:ℝ) ≤ (((113 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 113 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((113 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((113 - 1 : ℕ) : ℝ) = (((113 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 113) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 113).filter (fun n => n.Prime)).card : ℝ) = (29 : ℝ) := by
      rw [pc_113]
      norm_num
    linarith
  have hli : (29.943773 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (29.943773 : ℝ) ≤ liPV (101 : ℝ) := li_step_14
    have ha2 : (2:ℝ) ≤ (101 : ℝ) := by norm_num
    have h1' : (101 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (101:ℝ) (p:ℝ) ha2 h1')
  have hc : (29 : ℝ) < (29.943773 : ℝ) := by norm_num
  linarith

private lemma blk_13 {p : ℕ} (hp : p.Prime) (h1 : 113 ≤ p) (h2 : p < 137) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (32 : ℝ) := by
    have hb : 1 ≤ 137 := by norm_num
    have hle : (p:ℝ) ≤ (((137 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 137 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((137 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((137 - 1 : ℕ) : ℝ) = (((137 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 137) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 137).filter (fun n => n.Prime)).card : ℝ) = (32 : ℝ) := by
      rw [pc_137]
      norm_num
    linarith
  have hli : (32.504317 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (32.504317 : ℝ) ≤ liPV (113 : ℝ) := li_step_15
    have ha2 : (2:ℝ) ≤ (113 : ℝ) := by norm_num
    have h1' : (113 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (113:ℝ) (p:ℝ) ha2 h1')
  have hc : (32 : ℝ) < (32.504317 : ℝ) := by norm_num
  linarith

private lemma blk_14 {p : ℕ} (hp : p.Prime) (h1 : 137 ≤ p) (h2 : p < 163) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (37 : ℝ) := by
    have hb : 1 ≤ 163 := by norm_num
    have hle : (p:ℝ) ≤ (((163 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 163 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((163 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((163 - 1 : ℕ) : ℝ) = (((163 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 163) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 163).filter (fun n => n.Prime)).card : ℝ) = (37 : ℝ) := by
      rw [pc_163]
      norm_num
    linarith
  have hli : (37.455390 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (37.455390 : ℝ) ≤ liPV (137 : ℝ) := li_step_16
    have ha2 : (2:ℝ) ≤ (137 : ℝ) := by norm_num
    have h1' : (137 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (137:ℝ) (p:ℝ) ha2 h1')
  have hc : (37 : ℝ) < (37.455390 : ℝ) := by norm_num
  linarith

private lemma blk_15 {p : ℕ} (hp : p.Prime) (h1 : 163 ≤ p) (h2 : p < 191) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (42 : ℝ) := by
    have hb : 1 ≤ 191 := by norm_num
    have hle : (p:ℝ) ≤ (((191 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 191 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((191 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((191 - 1 : ℕ) : ℝ) = (((191 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 191) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 191).filter (fun n => n.Prime)).card : ℝ) = (42 : ℝ) := by
      rw [pc_191]
      norm_num
    linarith
  have hli : (42.638034 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (42.638034 : ℝ) ≤ liPV (163 : ℝ) := li_step_17
    have ha2 : (2:ℝ) ≤ (163 : ℝ) := by norm_num
    have h1' : (163 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (163:ℝ) (p:ℝ) ha2 h1')
  have hc : (42 : ℝ) < (42.638034 : ℝ) := by norm_num
  linarith

private lemma blk_16 {p : ℕ} (hp : p.Prime) (h1 : 191 ≤ p) (h2 : p < 227) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (48 : ℝ) := by
    have hb : 1 ≤ 227 := by norm_num
    have hle : (p:ℝ) ≤ (((227 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 227 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((227 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((227 - 1 : ℕ) : ℝ) = (((227 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 227) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 227).filter (fun n => n.Prime)).card : ℝ) = (48 : ℝ) := by
      rw [pc_227]
      norm_num
    linarith
  have hli : (48.041080 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (48.041080 : ℝ) ≤ liPV (191 : ℝ) := li_step_18
    have ha2 : (2:ℝ) ≤ (191 : ℝ) := by norm_num
    have h1' : (191 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (191:ℝ) (p:ℝ) ha2 h1')
  have hc : (48 : ℝ) < (48.041080 : ℝ) := by norm_num
  linarith

private lemma blk_17 {p : ℕ} (hp : p.Prime) (h1 : 227 ≤ p) (h2 : p < 257) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (54 : ℝ) := by
    have hb : 1 ≤ 257 := by norm_num
    have hle : (p:ℝ) ≤ (((257 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 257 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((257 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((257 - 1 : ℕ) : ℝ) = (((257 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 257) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 257).filter (fun n => n.Prime)).card : ℝ) = (54 : ℝ) := by
      rw [pc_257]
      norm_num
    linarith
  have hli : (54.759005 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (54.759005 : ℝ) ≤ liPV (227 : ℝ) := li_step_19
    have ha2 : (2:ℝ) ≤ (227 : ℝ) := by norm_num
    have h1' : (227 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (227:ℝ) (p:ℝ) ha2 h1')
  have hc : (54 : ℝ) < (54.759005 : ℝ) := by norm_num
  linarith

private lemma blk_18 {p : ℕ} (hp : p.Prime) (h1 : 257 ≤ p) (h2 : p < 283) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (60 : ℝ) := by
    have hb : 1 ≤ 283 := by norm_num
    have hle : (p:ℝ) ≤ (((283 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 283 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((283 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((283 - 1 : ℕ) : ℝ) = (((283 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 283) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 283).filter (fun n => n.Prime)).card : ℝ) = (60 : ℝ) := by
      rw [pc_283]
      norm_num
    linarith
  have hli : (60.210294 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (60.210294 : ℝ) ≤ liPV (257 : ℝ) := li_step_20
    have ha2 : (2:ℝ) ≤ (257 : ℝ) := by norm_num
    have h1' : (257 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (257:ℝ) (p:ℝ) ha2 h1')
  have hc : (60 : ℝ) < (60.210294 : ℝ) := by norm_num
  linarith

private lemma blk_19 {p : ℕ} (hp : p.Prime) (h1 : 283 ≤ p) (h2 : p < 313) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (64 : ℝ) := by
    have hb : 1 ≤ 313 := by norm_num
    have hle : (p:ℝ) ≤ (((313 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 313 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((313 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((313 - 1 : ℕ) : ℝ) = (((313 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 313) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 313).filter (fun n => n.Prime)).card : ℝ) = (64 : ℝ) := by
      rw [pc_313]
      norm_num
    linarith
  have hli : (64.853046 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (64.853046 : ℝ) ≤ liPV (283 : ℝ) := li_step_21
    have ha2 : (2:ℝ) ≤ (283 : ℝ) := by norm_num
    have h1' : (283 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (283:ℝ) (p:ℝ) ha2 h1')
  have hc : (64 : ℝ) < (64.853046 : ℝ) := by norm_num
  linarith

private lemma blk_20 {p : ℕ} (hp : p.Prime) (h1 : 313 ≤ p) (h2 : p < 353) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (70 : ℝ) := by
    have hb : 1 ≤ 353 := by norm_num
    have hle : (p:ℝ) ≤ (((353 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 353 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((353 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((353 - 1 : ℕ) : ℝ) = (((353 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 353) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 353).filter (fun n => n.Prime)).card : ℝ) = (70 : ℝ) := by
      rw [pc_353]
      norm_num
    linarith
  have hli : (70.117144 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (70.117144 : ℝ) ≤ liPV (313 : ℝ) := li_step_22
    have ha2 : (2:ℝ) ≤ (313 : ℝ) := by norm_num
    have h1' : (313 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (313:ℝ) (p:ℝ) ha2 h1')
  have hc : (70 : ℝ) < (70.117144 : ℝ) := by norm_num
  linarith

private lemma blk_21 {p : ℕ} (hp : p.Prime) (h1 : 353 ≤ p) (h2 : p < 389) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (76 : ℝ) := by
    have hb : 1 ≤ 389 := by norm_num
    have hle : (p:ℝ) ≤ (((389 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 389 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((389 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((389 - 1 : ℕ) : ℝ) = (((389 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 389) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 389).filter (fun n => n.Prime)).card : ℝ) = (76 : ℝ) := by
      rw [pc_389]
      norm_num
    linarith
  have hli : (77.000235 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (77.000235 : ℝ) ≤ liPV (353 : ℝ) := li_step_23
    have ha2 : (2:ℝ) ≤ (353 : ℝ) := by norm_num
    have h1' : (353 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (353:ℝ) (p:ℝ) ha2 h1')
  have hc : (76 : ℝ) < (77.000235 : ℝ) := by norm_num
  linarith

private lemma blk_22 {p : ℕ} (hp : p.Prime) (h1 : 389 ≤ p) (h2 : p < 433) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (83 : ℝ) := by
    have hb : 1 ≤ 433 := by norm_num
    have hle : (p:ℝ) ≤ (((433 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 433 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((433 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((433 - 1 : ℕ) : ℝ) = (((433 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 433) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 433).filter (fun n => n.Prime)).card : ℝ) = (83 : ℝ) := by
      rw [pc_433]
      norm_num
    linarith
  have hli : (83.079395 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (83.079395 : ℝ) ≤ liPV (389 : ℝ) := li_step_24
    have ha2 : (2:ℝ) ≤ (389 : ℝ) := by norm_num
    have h1' : (389 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (389:ℝ) (p:ℝ) ha2 h1')
  have hc : (83 : ℝ) < (83.079395 : ℝ) := by norm_num
  linarith

private lemma blk_23 {p : ℕ} (hp : p.Prime) (h1 : 433 ≤ p) (h2 : p < 467) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (90 : ℝ) := by
    have hb : 1 ≤ 467 := by norm_num
    have hle : (p:ℝ) ≤ (((467 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 467 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((467 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((467 - 1 : ℕ) : ℝ) = (((467 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 467) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 467).filter (fun n => n.Prime)).card : ℝ) = (90 : ℝ) := by
      rw [pc_467]
      norm_num
    linarith
  have hli : (90.373973 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (90.373973 : ℝ) ≤ liPV (433 : ℝ) := li_step_25
    have ha2 : (2:ℝ) ≤ (433 : ℝ) := by norm_num
    have h1' : (433 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (433:ℝ) (p:ℝ) ha2 h1')
  have hc : (90 : ℝ) < (90.373973 : ℝ) := by norm_num
  linarith

private lemma blk_24 {p : ℕ} (hp : p.Prime) (h1 : 467 ≤ p) (h2 : p < 503) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (95 : ℝ) := by
    have hb : 1 ≤ 503 := by norm_num
    have hle : (p:ℝ) ≤ (((503 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 503 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((503 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((503 - 1 : ℕ) : ℝ) = (((503 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 503) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 503).filter (fun n => n.Prime)).card : ℝ) = (95 : ℝ) := by
      rw [pc_503]
      norm_num
    linarith
  have hli : (95.928152 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (95.928152 : ℝ) ≤ liPV (467 : ℝ) := li_step_26
    have ha2 : (2:ℝ) ≤ (467 : ℝ) := by norm_num
    have h1' : (467 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (467:ℝ) (p:ℝ) ha2 h1')
  have hc : (95 : ℝ) < (95.928152 : ℝ) := by norm_num
  linarith

private lemma blk_25 {p : ℕ} (hp : p.Prime) (h1 : 503 ≤ p) (h2 : p < 557) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (101 : ℝ) := by
    have hb : 1 ≤ 557 := by norm_num
    have hle : (p:ℝ) ≤ (((557 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 557 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((557 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((557 - 1 : ℕ) : ℝ) = (((557 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 557) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 557).filter (fun n => n.Prime)).card : ℝ) = (101 : ℝ) := by
      rw [pc_557]
      norm_num
    linarith
  have hli : (101.737617 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (101.737617 : ℝ) ≤ liPV (503 : ℝ) := li_step_27
    have ha2 : (2:ℝ) ≤ (503 : ℝ) := by norm_num
    have h1' : (503 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (503:ℝ) (p:ℝ) ha2 h1')
  have hc : (101 : ℝ) < (101.737617 : ℝ) := by norm_num
  linarith

private lemma blk_26 {p : ℕ} (hp : p.Prime) (h1 : 557 ≤ p) (h2 : p < 607) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (110 : ℝ) := by
    have hb : 1 ≤ 607 := by norm_num
    have hle : (p:ℝ) ≤ (((607 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 607 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((607 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((607 - 1 : ℕ) : ℝ) = (((607 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 607) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 607).filter (fun n => n.Prime)).card : ℝ) = (110 : ℝ) := by
      rw [pc_607]
      norm_num
    linarith
  have hli : (110.325693 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (110.325693 : ℝ) ≤ liPV (557 : ℝ) := li_step_28
    have ha2 : (2:ℝ) ≤ (557 : ℝ) := by norm_num
    have h1' : (557 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (557:ℝ) (p:ℝ) ha2 h1')
  have hc : (110 : ℝ) < (110.325693 : ℝ) := by norm_num
  linarith

private lemma blk_27 {p : ℕ} (hp : p.Prime) (h1 : 607 ≤ p) (h2 : p < 653) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (118 : ℝ) := by
    have hb : 1 ≤ 653 := by norm_num
    have hle : (p:ℝ) ≤ (((653 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 653 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((653 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((653 - 1 : ℕ) : ℝ) = (((653 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 653) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 653).filter (fun n => n.Prime)).card : ℝ) = (118 : ℝ) := by
      rw [pc_653]
      norm_num
    linarith
  have hli : (118.177717 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (118.177717 : ℝ) ≤ liPV (607 : ℝ) := li_step_29
    have ha2 : (2:ℝ) ≤ (607 : ℝ) := by norm_num
    have h1' : (607 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (607:ℝ) (p:ℝ) ha2 h1')
  have hc : (118 : ℝ) < (118.177717 : ℝ) := by norm_num
  linarith

private lemma blk_28 {p : ℕ} (hp : p.Prime) (h1 : 653 ≤ p) (h2 : p < 701) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (125 : ℝ) := by
    have hb : 1 ≤ 701 := by norm_num
    have hle : (p:ℝ) ≤ (((701 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 701 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((701 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((701 - 1 : ℕ) : ℝ) = (((701 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 701) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 701).filter (fun n => n.Prime)).card : ℝ) = (125 : ℝ) := by
      rw [pc_701]
      norm_num
    linarith
  have hli : (125.312925 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (125.312925 : ℝ) ≤ liPV (653 : ℝ) := li_step_30
    have ha2 : (2:ℝ) ≤ (653 : ℝ) := by norm_num
    have h1' : (653 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (653:ℝ) (p:ℝ) ha2 h1')
  have hc : (125 : ℝ) < (125.312925 : ℝ) := by norm_num
  linarith

private lemma blk_29 {p : ℕ} (hp : p.Prime) (h1 : 701 ≤ p) (h2 : p < 751) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (132 : ℝ) := by
    have hb : 1 ≤ 751 := by norm_num
    have hle : (p:ℝ) ≤ (((751 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 751 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((751 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((751 - 1 : ℕ) : ℝ) = (((751 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 751) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 751).filter (fun n => n.Prime)).card : ℝ) = (132 : ℝ) := by
      rw [pc_751]
      norm_num
    linarith
  have hli : (132.675203 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (132.675203 : ℝ) ≤ liPV (701 : ℝ) := li_step_31
    have ha2 : (2:ℝ) ≤ (701 : ℝ) := by norm_num
    have h1' : (701 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (701:ℝ) (p:ℝ) ha2 h1')
  have hc : (132 : ℝ) < (132.675203 : ℝ) := by norm_num
  linarith

private lemma blk_30 {p : ℕ} (hp : p.Prime) (h1 : 751 ≤ p) (h2 : p < 811) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (140 : ℝ) := by
    have hb : 1 ≤ 811 := by norm_num
    have hle : (p:ℝ) ≤ (((811 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 811 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((811 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((811 - 1 : ℕ) : ℝ) = (((811 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 811) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 811).filter (fun n => n.Prime)).card : ℝ) = (140 : ℝ) := by
      rw [pc_811]
      norm_num
    linarith
  have hli : (140.260202 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (140.260202 : ℝ) ≤ liPV (751 : ℝ) := li_step_32
    have ha2 : (2:ℝ) ≤ (751 : ℝ) := by norm_num
    have h1' : (751 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (751:ℝ) (p:ℝ) ha2 h1')
  have hc : (140 : ℝ) < (140.260202 : ℝ) := by norm_num
  linarith

private lemma blk_31 {p : ℕ} (hp : p.Prime) (h1 : 811 ≤ p) (h2 : p < 863) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (149 : ℝ) := by
    have hb : 1 ≤ 863 := by norm_num
    have hle : (p:ℝ) ≤ (((863 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 863 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((863 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((863 - 1 : ℕ) : ℝ) = (((863 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 863) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 863).filter (fun n => n.Prime)).card : ℝ) = (149 : ℝ) := by
      rw [pc_863]
      norm_num
    linarith
  have hli : (149.255345 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (149.255345 : ℝ) ≤ liPV (811 : ℝ) := li_step_33
    have ha2 : (2:ℝ) ≤ (811 : ℝ) := by norm_num
    have h1' : (811 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (811:ℝ) (p:ℝ) ha2 h1')
  have hc : (149 : ℝ) < (149.255345 : ℝ) := by norm_num
  linarith

private lemma blk_32 {p : ℕ} (hp : p.Prime) (h1 : 863 ≤ p) (h2 : p < 919) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (156 : ℝ) := by
    have hb : 1 ≤ 919 := by norm_num
    have hle : (p:ℝ) ≤ (((919 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 919 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((919 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((919 - 1 : ℕ) : ℝ) = (((919 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 919) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 919).filter (fun n => n.Prime)).card : ℝ) = (156 : ℝ) := by
      rw [pc_919]
      norm_num
    linarith
  have hli : (156.968550 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (156.968550 : ℝ) ≤ liPV (863 : ℝ) := li_step_34
    have ha2 : (2:ℝ) ≤ (863 : ℝ) := by norm_num
    have h1' : (863 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (863:ℝ) (p:ℝ) ha2 h1')
  have hc : (156 : ℝ) < (156.968550 : ℝ) := by norm_num
  linarith

private lemma blk_33 {p : ℕ} (hp : p.Prime) (h1 : 919 ≤ p) (h2 : p < 983) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (165 : ℝ) := by
    have hb : 1 ≤ 983 := by norm_num
    have hle : (p:ℝ) ≤ (((983 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 983 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((983 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((983 - 1 : ℕ) : ℝ) = (((983 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 983) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 983).filter (fun n => n.Prime)).card : ℝ) = (165 : ℝ) := by
      rw [pc_983]
      norm_num
    linarith
  have hli : (165.198674 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (165.198674 : ℝ) ≤ liPV (919 : ℝ) := li_step_35
    have ha2 : (2:ℝ) ≤ (919 : ℝ) := by norm_num
    have h1' : (919 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (919:ℝ) (p:ℝ) ha2 h1')
  have hc : (165 : ℝ) < (165.198674 : ℝ) := by norm_num
  linarith

private lemma blk_34 {p : ℕ} (hp : p.Prime) (h1 : 983 ≤ p) (h2 : p < 1039) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (174 : ℝ) := by
    have hb : 1 ≤ 1039 := by norm_num
    have hle : (p:ℝ) ≤ (((1039 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1039 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1039 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1039 - 1 : ℕ) : ℝ) = (((1039 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1039) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1039).filter (fun n => n.Prime)).card : ℝ) = (174 : ℝ) := by
      rw [pc_1039]
      norm_num
    linarith
  have hli : (174.514798 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (174.514798 : ℝ) ≤ liPV (983 : ℝ) := li_step_36
    have ha2 : (2:ℝ) ≤ (983 : ℝ) := by norm_num
    have h1' : (983 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (983:ℝ) (p:ℝ) ha2 h1')
  have hc : (174 : ℝ) < (174.514798 : ℝ) := by norm_num
  linarith

private lemma blk_35 {p : ℕ} (hp : p.Prime) (h1 : 1039 ≤ p) (h2 : p < 1093) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (182 : ℝ) := by
    have hb : 1 ≤ 1093 := by norm_num
    have hle : (p:ℝ) ≤ (((1093 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1093 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1093 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1093 - 1 : ℕ) : ℝ) = (((1093 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1093) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1093).filter (fun n => n.Prime)).card : ℝ) = (182 : ℝ) := by
      rw [pc_1093]
      norm_num
    linarith
  have hli : (182.593658 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (182.593658 : ℝ) ≤ liPV (1039 : ℝ) := li_step_37
    have ha2 : (2:ℝ) ≤ (1039 : ℝ) := by norm_num
    have h1' : (1039 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1039:ℝ) (p:ℝ) ha2 h1')
  have hc : (182 : ℝ) < (182.593658 : ℝ) := by norm_num
  linarith

private lemma blk_36 {p : ℕ} (hp : p.Prime) (h1 : 1093 ≤ p) (h2 : p < 1153) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (190 : ℝ) := by
    have hb : 1 ≤ 1153 := by norm_num
    have hle : (p:ℝ) ≤ (((1153 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1153 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1153 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1153 - 1 : ℕ) : ℝ) = (((1153 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1153) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1153).filter (fun n => n.Prime)).card : ℝ) = (190 : ℝ) := by
      rw [pc_1153]
      norm_num
    linarith
  have hli : (190.338814 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (190.338814 : ℝ) ≤ liPV (1093 : ℝ) := li_step_38
    have ha2 : (2:ℝ) ≤ (1093 : ℝ) := by norm_num
    have h1' : (1093 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1093:ℝ) (p:ℝ) ha2 h1')
  have hc : (190 : ℝ) < (190.338814 : ℝ) := by norm_num
  linarith

private lemma blk_37 {p : ℕ} (hp : p.Prime) (h1 : 1153 ≤ p) (h2 : p < 1217) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (198 : ℝ) := by
    have hb : 1 ≤ 1217 := by norm_num
    have hle : (p:ℝ) ≤ (((1217 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1217 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1217 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1217 - 1 : ℕ) : ℝ) = (((1217 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1217) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1217).filter (fun n => n.Prime)).card : ℝ) = (198 : ℝ) := by
      rw [pc_1217]
      norm_num
    linarith
  have hli : (198.880660 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (198.880660 : ℝ) ≤ liPV (1153 : ℝ) := li_step_39
    have ha2 : (2:ℝ) ≤ (1153 : ℝ) := by norm_num
    have h1' : (1153 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1153:ℝ) (p:ℝ) ha2 h1')
  have hc : (198 : ℝ) < (198.880660 : ℝ) := by norm_num
  linarith

private lemma blk_38 {p : ℕ} (hp : p.Prime) (h1 : 1217 ≤ p) (h2 : p < 1283) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (207 : ℝ) := by
    have hb : 1 ≤ 1283 := by norm_num
    have hle : (p:ℝ) ≤ (((1283 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1283 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1283 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1283 - 1 : ℕ) : ℝ) = (((1283 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1283) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1283).filter (fun n => n.Prime)).card : ℝ) = (207 : ℝ) := by
      rw [pc_1283]
      norm_num
    linarith
  have hli : (207.922706 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (207.922706 : ℝ) ≤ liPV (1217 : ℝ) := li_step_40
    have ha2 : (2:ℝ) ≤ (1217 : ℝ) := by norm_num
    have h1' : (1217 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1217:ℝ) (p:ℝ) ha2 h1')
  have hc : (207 : ℝ) < (207.922706 : ℝ) := by norm_num
  linarith

private lemma blk_39 {p : ℕ} (hp : p.Prime) (h1 : 1283 ≤ p) (h2 : p < 1361) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (217 : ℝ) := by
    have hb : 1 ≤ 1361 := by norm_num
    have hle : (p:ℝ) ≤ (((1361 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1361 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1361 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1361 - 1 : ℕ) : ℝ) = (((1361 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1361) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1361).filter (fun n => n.Prime)).card : ℝ) = (217 : ℝ) := by
      rw [pc_1361]
      norm_num
    linarith
  have hli : (217.177240 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (217.177240 : ℝ) ≤ liPV (1283 : ℝ) := li_step_41
    have ha2 : (2:ℝ) ≤ (1283 : ℝ) := by norm_num
    have h1' : (1283 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1283:ℝ) (p:ℝ) ha2 h1')
  have hc : (217 : ℝ) < (217.177240 : ℝ) := by norm_num
  linarith

private lemma blk_40 {p : ℕ} (hp : p.Prime) (h1 : 1361 ≤ p) (h2 : p < 1447) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (228 : ℝ) := by
    have hb : 1 ≤ 1447 := by norm_num
    have hle : (p:ℝ) ≤ (((1447 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1447 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1447 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1447 - 1 : ℕ) : ℝ) = (((1447 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1447) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1447).filter (fun n => n.Prime)).card : ℝ) = (228 : ℝ) := by
      rw [pc_1447]
      norm_num
    linarith
  have hli : (228.028151 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (228.028151 : ℝ) ≤ liPV (1361 : ℝ) := li_step_42
    have ha2 : (2:ℝ) ≤ (1361 : ℝ) := by norm_num
    have h1' : (1361 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1361:ℝ) (p:ℝ) ha2 h1')
  have hc : (228 : ℝ) < (228.028151 : ℝ) := by norm_num
  linarith

private lemma blk_41 {p : ℕ} (hp : p.Prime) (h1 : 1447 ≤ p) (h2 : p < 1511) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (239 : ℝ) := by
    have hb : 1 ≤ 1511 := by norm_num
    have hle : (p:ℝ) ≤ (((1511 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1511 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1511 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1511 - 1 : ℕ) : ℝ) = (((1511 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1511) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1511).filter (fun n => n.Prime)).card : ℝ) = (239 : ℝ) := by
      rw [pc_1511]
      norm_num
    linarith
  have hli : (239.890163 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (239.890163 : ℝ) ≤ liPV (1447 : ℝ) := li_step_43
    have ha2 : (2:ℝ) ≤ (1447 : ℝ) := by norm_num
    have h1' : (1447 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1447:ℝ) (p:ℝ) ha2 h1')
  have hc : (239 : ℝ) < (239.890163 : ℝ) := by norm_num
  linarith

private lemma blk_42 {p : ℕ} (hp : p.Prime) (h1 : 1511 ≤ p) (h2 : p < 1579) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (248 : ℝ) := by
    have hb : 1 ≤ 1579 := by norm_num
    have hle : (p:ℝ) ≤ (((1579 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1579 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1579 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1579 - 1 : ℕ) : ℝ) = (((1579 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1579) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1579).filter (fun n => n.Prime)).card : ℝ) = (248 : ℝ) := by
      rw [pc_1579]
      norm_num
    linarith
  have hli : (248.651384 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (248.651384 : ℝ) ≤ liPV (1511 : ℝ) := li_step_44
    have ha2 : (2:ℝ) ≤ (1511 : ℝ) := by norm_num
    have h1' : (1511 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1511:ℝ) (p:ℝ) ha2 h1')
  have hc : (248 : ℝ) < (248.651384 : ℝ) := by norm_num
  linarith

private lemma blk_43 {p : ℕ} (hp : p.Prime) (h1 : 1579 ≤ p) (h2 : p < 1627) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (257 : ℝ) := by
    have hb : 1 ≤ 1627 := by norm_num
    have hle : (p:ℝ) ≤ (((1627 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1627 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1627 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1627 - 1 : ℕ) : ℝ) = (((1627 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1627) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1627).filter (fun n => n.Prime)).card : ℝ) = (257 : ℝ) := by
      rw [pc_1627]
      norm_num
    linarith
  have hli : (257.900071 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (257.900071 : ℝ) ≤ liPV (1579 : ℝ) := li_step_45
    have ha2 : (2:ℝ) ≤ (1579 : ℝ) := by norm_num
    have h1' : (1579 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1579:ℝ) (p:ℝ) ha2 h1')
  have hc : (257 : ℝ) < (257.900071 : ℝ) := by norm_num
  linarith

private lemma blk_44 {p : ℕ} (hp : p.Prime) (h1 : 1627 ≤ p) (h2 : p < 1697) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (264 : ℝ) := by
    have hb : 1 ≤ 1697 := by norm_num
    have hle : (p:ℝ) ≤ (((1697 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1697 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1697 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1697 - 1 : ℕ) : ℝ) = (((1697 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1697) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1697).filter (fun n => n.Prime)).card : ℝ) = (264 : ℝ) := by
      rw [pc_1697]
      norm_num
    linarith
  have hli : (264.394473 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (264.394473 : ℝ) ≤ liPV (1627 : ℝ) := li_step_46
    have ha2 : (2:ℝ) ≤ (1627 : ℝ) := by norm_num
    have h1' : (1627 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1627:ℝ) (p:ℝ) ha2 h1')
  have hc : (264 : ℝ) < (264.394473 : ℝ) := by norm_num
  linarith

private lemma blk_45 {p : ℕ} (hp : p.Prime) (h1 : 1697 ≤ p) (h2 : p < 1759) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (273 : ℝ) := by
    have hb : 1 ≤ 1759 := by norm_num
    have hle : (p:ℝ) ≤ (((1759 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1759 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1759 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1759 - 1 : ℕ) : ℝ) = (((1759 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1759) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1759).filter (fun n => n.Prime)).card : ℝ) = (273 : ℝ) := by
      rw [pc_1759]
      norm_num
    linarith
  have hli : (273.819197 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (273.819197 : ℝ) ≤ liPV (1697 : ℝ) := li_step_47
    have ha2 : (2:ℝ) ≤ (1697 : ℝ) := by norm_num
    have h1' : (1697 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1697:ℝ) (p:ℝ) ha2 h1')
  have hc : (273 : ℝ) < (273.819197 : ℝ) := by norm_num
  linarith

private lemma blk_46 {p : ℕ} (hp : p.Prime) (h1 : 1759 ≤ p) (h2 : p < 1847) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (282 : ℝ) := by
    have hb : 1 ≤ 1847 := by norm_num
    have hle : (p:ℝ) ≤ (((1847 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1847 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1847 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1847 - 1 : ℕ) : ℝ) = (((1847 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1847) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1847).filter (fun n => n.Prime)).card : ℝ) = (282 : ℝ) := by
      rw [pc_1847]
      norm_num
    linarith
  have hli : (282.123332 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (282.123332 : ℝ) ≤ liPV (1759 : ℝ) := li_step_48
    have ha2 : (2:ℝ) ≤ (1759 : ℝ) := by norm_num
    have h1' : (1759 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1759:ℝ) (p:ℝ) ha2 h1')
  have hc : (282 : ℝ) < (282.123332 : ℝ) := by norm_num
  linarith

private lemma blk_47 {p : ℕ} (hp : p.Prime) (h1 : 1847 ≤ p) (h2 : p < 1931) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (293 : ℝ) := by
    have hb : 1 ≤ 1931 := by norm_num
    have hle : (p:ℝ) ≤ (((1931 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 1931 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((1931 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((1931 - 1 : ℕ) : ℝ) = (((1931 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 1931) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 1931).filter (fun n => n.Prime)).card : ℝ) = (293 : ℝ) := by
      rw [pc_1931]
      norm_num
    linarith
  have hli : (293.842758 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (293.842758 : ℝ) ≤ liPV (1847 : ℝ) := li_step_49
    have ha2 : (2:ℝ) ≤ (1847 : ℝ) := by norm_num
    have h1' : (1847 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1847:ℝ) (p:ℝ) ha2 h1')
  have hc : (293 : ℝ) < (293.842758 : ℝ) := by norm_num
  linarith

private lemma blk_48 {p : ℕ} (hp : p.Prime) (h1 : 1931 ≤ p) (h2 : p < 2011) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (304 : ℝ) := by
    have hb : 1 ≤ 2011 := by norm_num
    have hle : (p:ℝ) ≤ (((2011 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2011 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2011 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2011 - 1 : ℕ) : ℝ) = (((2011 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2011) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2011).filter (fun n => n.Prime)).card : ℝ) = (304 : ℝ) := by
      rw [pc_2011]
      norm_num
    linarith
  have hli : (304.960206 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (304.960206 : ℝ) ≤ liPV (1931 : ℝ) := li_step_50
    have ha2 : (2:ℝ) ≤ (1931 : ℝ) := by norm_num
    have h1' : (1931 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (1931:ℝ) (p:ℝ) ha2 h1')
  have hc : (304 : ℝ) < (304.960206 : ℝ) := by norm_num
  linarith

private lemma blk_49 {p : ℕ} (hp : p.Prime) (h1 : 2011 ≤ p) (h2 : p < 2089) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (315 : ℝ) := by
    have hb : 1 ≤ 2089 := by norm_num
    have hle : (p:ℝ) ≤ (((2089 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2089 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2089 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2089 - 1 : ℕ) : ℝ) = (((2089 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2089) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2089).filter (fun n => n.Prime)).card : ℝ) = (315 : ℝ) := by
      rw [pc_2089]
      norm_num
    linarith
  have hli : (315.488358 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (315.488358 : ℝ) ≤ liPV (2011 : ℝ) := li_step_51
    have ha2 : (2:ℝ) ≤ (2011 : ℝ) := by norm_num
    have h1' : (2011 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2011:ℝ) (p:ℝ) ha2 h1')
  have hc : (315 : ℝ) < (315.488358 : ℝ) := by norm_num
  linarith

private lemma blk_50 {p : ℕ} (hp : p.Prime) (h1 : 2089 ≤ p) (h2 : p < 2161) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (325 : ℝ) := by
    have hb : 1 ≤ 2161 := by norm_num
    have hle : (p:ℝ) ≤ (((2161 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2161 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2161 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2161 - 1 : ℕ) : ℝ) = (((2161 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2161) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2161).filter (fun n => n.Prime)).card : ℝ) = (325 : ℝ) := by
      rw [pc_2161]
      norm_num
    linarith
  have hli : (325.699293 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (325.699293 : ℝ) ≤ liPV (2089 : ℝ) := li_step_52
    have ha2 : (2:ℝ) ≤ (2089 : ℝ) := by norm_num
    have h1' : (2089 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2089:ℝ) (p:ℝ) ha2 h1')
  have hc : (325 : ℝ) < (325.699293 : ℝ) := by norm_num
  linarith

private lemma blk_51 {p : ℕ} (hp : p.Prime) (h1 : 2161 ≤ p) (h2 : p < 2267) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (335 : ℝ) := by
    have hb : 1 ≤ 2267 := by norm_num
    have hle : (p:ℝ) ≤ (((2267 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2267 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2267 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2267 - 1 : ℕ) : ℝ) = (((2267 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2267) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2267).filter (fun n => n.Prime)).card : ℝ) = (335 : ℝ) := by
      rw [pc_2267]
      norm_num
    linarith
  have hli : (335.096669 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (335.096669 : ℝ) ≤ liPV (2161 : ℝ) := li_step_53
    have ha2 : (2:ℝ) ≤ (2161 : ℝ) := by norm_num
    have h1' : (2161 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2161:ℝ) (p:ℝ) ha2 h1')
  have hc : (335 : ℝ) < (335.096669 : ℝ) := by norm_num
  linarith

private lemma blk_52 {p : ℕ} (hp : p.Prime) (h1 : 2267 ≤ p) (h2 : p < 2351) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (348 : ℝ) := by
    have hb : 1 ≤ 2351 := by norm_num
    have hle : (p:ℝ) ≤ (((2351 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2351 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2351 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2351 - 1 : ℕ) : ℝ) = (((2351 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2351) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2351).filter (fun n => n.Prime)).card : ℝ) = (348 : ℝ) := by
      rw [pc_2351]
      norm_num
    linarith
  have hli : (348.857660 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (348.857660 : ℝ) ≤ liPV (2267 : ℝ) := li_step_54
    have ha2 : (2:ℝ) ≤ (2267 : ℝ) := by norm_num
    have h1' : (2267 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2267:ℝ) (p:ℝ) ha2 h1')
  have hc : (348 : ℝ) < (348.857660 : ℝ) := by norm_num
  linarith

private lemma blk_53 {p : ℕ} (hp : p.Prime) (h1 : 2351 ≤ p) (h2 : p < 2423) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (359 : ℝ) := by
    have hb : 1 ≤ 2423 := by norm_num
    have hle : (p:ℝ) ≤ (((2423 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2423 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2423 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2423 - 1 : ℕ) : ℝ) = (((2423 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2423) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2423).filter (fun n => n.Prime)).card : ℝ) = (359 : ℝ) := by
      rw [pc_2423]
      norm_num
    linarith
  have hli : (359.703627 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (359.703627 : ℝ) ≤ liPV (2351 : ℝ) := li_step_55
    have ha2 : (2:ℝ) ≤ (2351 : ℝ) := by norm_num
    have h1' : (2351 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2351:ℝ) (p:ℝ) ha2 h1')
  have hc : (359 : ℝ) < (359.703627 : ℝ) := by norm_num
  linarith

private lemma blk_54 {p : ℕ} (hp : p.Prime) (h1 : 2423 ≤ p) (h2 : p < 2521) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (368 : ℝ) := by
    have hb : 1 ≤ 2521 := by norm_num
    have hle : (p:ℝ) ≤ (((2521 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2521 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2521 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2521 - 1 : ℕ) : ℝ) = (((2521 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2521) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2521).filter (fun n => n.Prime)).card : ℝ) = (368 : ℝ) := by
      rw [pc_2521]
      norm_num
    linarith
  have hli : (368.960449 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (368.960449 : ℝ) ≤ liPV (2423 : ℝ) := li_step_56
    have ha2 : (2:ℝ) ≤ (2423 : ℝ) := by norm_num
    have h1' : (2423 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2423:ℝ) (p:ℝ) ha2 h1')
  have hc : (368 : ℝ) < (368.960449 : ℝ) := by norm_num
  linarith

private lemma blk_55 {p : ℕ} (hp : p.Prime) (h1 : 2521 ≤ p) (h2 : p < 2633) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (381 : ℝ) := by
    have hb : 1 ≤ 2633 := by norm_num
    have hle : (p:ℝ) ≤ (((2633 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2633 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2633 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2633 - 1 : ℕ) : ℝ) = (((2633 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2633) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2633).filter (fun n => n.Prime)).card : ℝ) = (381 : ℝ) := by
      rw [pc_2633]
      norm_num
    linarith
  have hli : (381.503191 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (381.503191 : ℝ) ≤ liPV (2521 : ℝ) := li_step_57
    have ha2 : (2:ℝ) ≤ (2521 : ℝ) := by norm_num
    have h1' : (2521 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2521:ℝ) (p:ℝ) ha2 h1')
  have hc : (381 : ℝ) < (381.503191 : ℝ) := by norm_num
  linarith

private lemma blk_56 {p : ℕ} (hp : p.Prime) (h1 : 2633 ≤ p) (h2 : p < 2713) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (395 : ℝ) := by
    have hb : 1 ≤ 2713 := by norm_num
    have hle : (p:ℝ) ≤ (((2713 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2713 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2713 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2713 - 1 : ℕ) : ℝ) = (((2713 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2713) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2713).filter (fun n => n.Prime)).card : ℝ) = (395 : ℝ) := by
      rw [pc_2713]
      norm_num
    linarith
  have hli : (395.761101 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (395.761101 : ℝ) ≤ liPV (2633 : ℝ) := li_step_58
    have ha2 : (2:ℝ) ≤ (2633 : ℝ) := by norm_num
    have h1' : (2633 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2633:ℝ) (p:ℝ) ha2 h1')
  have hc : (395 : ℝ) < (395.761101 : ℝ) := by norm_num
  linarith

private lemma blk_57 {p : ℕ} (hp : p.Prime) (h1 : 2713 ≤ p) (h2 : p < 2791) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (405 : ℝ) := by
    have hb : 1 ≤ 2791 := by norm_num
    have hle : (p:ℝ) ≤ (((2791 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2791 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2791 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2791 - 1 : ℕ) : ℝ) = (((2791 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2791) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2791).filter (fun n => n.Prime)).card : ℝ) = (405 : ℝ) := by
      rw [pc_2791]
      norm_num
    linarith
  have hli : (405.897361 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (405.897361 : ℝ) ≤ liPV (2713 : ℝ) := li_step_59
    have ha2 : (2:ℝ) ≤ (2713 : ℝ) := by norm_num
    have h1' : (2713 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2713:ℝ) (p:ℝ) ha2 h1')
  have hc : (405 : ℝ) < (405.897361 : ℝ) := by norm_num
  linarith

private lemma blk_58 {p : ℕ} (hp : p.Prime) (h1 : 2791 ≤ p) (h2 : p < 2861) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (415 : ℝ) := by
    have hb : 1 ≤ 2861 := by norm_num
    have hle : (p:ℝ) ≤ (((2861 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2861 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2861 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2861 - 1 : ℕ) : ℝ) = (((2861 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2861) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2861).filter (fun n => n.Prime)).card : ℝ) = (415 : ℝ) := by
      rw [pc_2861]
      norm_num
    linarith
  have hli : (415.742834 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (415.742834 : ℝ) ≤ liPV (2791 : ℝ) := li_step_60
    have ha2 : (2:ℝ) ≤ (2791 : ℝ) := by norm_num
    have h1' : (2791 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2791:ℝ) (p:ℝ) ha2 h1')
  have hc : (415 : ℝ) < (415.742834 : ℝ) := by norm_num
  linarith

private lemma blk_59 {p : ℕ} (hp : p.Prime) (h1 : 2861 ≤ p) (h2 : p < 2953) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (424 : ℝ) := by
    have hb : 1 ≤ 2953 := by norm_num
    have hle : (p:ℝ) ≤ (((2953 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 2953 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((2953 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((2953 - 1 : ℕ) : ℝ) = (((2953 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 2953) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 2953).filter (fun n => n.Prime)).card : ℝ) = (424 : ℝ) := by
      rw [pc_2953]
      norm_num
    linarith
  have hli : (424.547776 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (424.547776 : ℝ) ≤ liPV (2861 : ℝ) := li_step_61
    have ha2 : (2:ℝ) ≤ (2861 : ℝ) := by norm_num
    have h1' : (2861 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2861:ℝ) (p:ℝ) ha2 h1')
  have hc : (424 : ℝ) < (424.547776 : ℝ) := by norm_num
  linarith

private lemma blk_60 {p : ℕ} (hp : p.Prime) (h1 : 2953 ≤ p) (h2 : p < 3001) :
    primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by
    have h2n : 2 ≤ p := by omega
    exact_mod_cast h2n
  have hpc : primeCount (p : ℝ) ≤ (430 : ℝ) := by
    have hb : 1 ≤ 3001 := by norm_num
    have hle : (p:ℝ) ≤ (((3001 : ℕ) : ℝ)) - 1 := by
      have hnat : p ≤ 3001 - 1 := by omega
      have h2' : (p:ℝ) ≤ ((3001 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((3001 - 1 : ℕ) : ℝ) = (((3001 : ℕ) : ℝ)) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := 3001) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range 3001).filter (fun n => n.Prime)).card : ℝ) = (430 : ℝ) := by
      rw [pc_3001]
      norm_num
    linarith
  have hli : (436.076942 : ℝ) ≤ liPV (p:ℝ) := by
    have h0 : (436.076942 : ℝ) ≤ liPV (2953 : ℝ) := li_step_62
    have ha2 : (2:ℝ) ≤ (2953 : ℝ) := by norm_num
    have h1' : (2953 : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans h0 (BrentRangeS63.liPV_mono (2953:ℝ) (p:ℝ) ha2 h1')
  have hc : (430 : ℝ) < (436.076942 : ℝ) := by norm_num
  linarith

/-- LEAF: Step 1 of the split. Positivity of the logarithmic integral over the
prime count on the small finite range: for every prime `p` at most 3000,
`primeCount p < liPV p`. One strict inequality on a bounded finite set of primes. -/
theorem leaf_pi_pos_small : ∀ p : ℕ, p.Prime → p ≤ 3000 →
    primeCount p < liPV p := by
  intro p hp hp3000
  rcases Nat.lt_or_ge p 3 with h1 | h1
  · exact blk_0 hp hp.two_le h1
  rcases Nat.lt_or_ge p 5 with h2 | h2
  · exact blk_1 hp h1 h2
  rcases Nat.lt_or_ge p 7 with h3 | h3
  · exact blk_2 hp h2 h3
  rcases Nat.lt_or_ge p 11 with h4 | h4
  · exact blk_3 hp h3 h4
  rcases Nat.lt_or_ge p 17 with h5 | h5
  · exact blk_4 hp h4 h5
  rcases Nat.lt_or_ge p 23 with h6 | h6
  · exact blk_5 hp h5 h6
  rcases Nat.lt_or_ge p 31 with h7 | h7
  · exact blk_6 hp h6 h7
  rcases Nat.lt_or_ge p 41 with h8 | h8
  · exact blk_7 hp h7 h8
  rcases Nat.lt_or_ge p 53 with h9 | h9
  · exact blk_8 hp h8 h9
  rcases Nat.lt_or_ge p 67 with h10 | h10
  · exact blk_9 hp h9 h10
  rcases Nat.lt_or_ge p 83 with h11 | h11
  · exact blk_10 hp h10 h11
  rcases Nat.lt_or_ge p 101 with h12 | h12
  · exact blk_11 hp h11 h12
  rcases Nat.lt_or_ge p 113 with h13 | h13
  · exact blk_12 hp h12 h13
  rcases Nat.lt_or_ge p 137 with h14 | h14
  · exact blk_13 hp h13 h14
  rcases Nat.lt_or_ge p 163 with h15 | h15
  · exact blk_14 hp h14 h15
  rcases Nat.lt_or_ge p 191 with h16 | h16
  · exact blk_15 hp h15 h16
  rcases Nat.lt_or_ge p 227 with h17 | h17
  · exact blk_16 hp h16 h17
  rcases Nat.lt_or_ge p 257 with h18 | h18
  · exact blk_17 hp h17 h18
  rcases Nat.lt_or_ge p 283 with h19 | h19
  · exact blk_18 hp h18 h19
  rcases Nat.lt_or_ge p 313 with h20 | h20
  · exact blk_19 hp h19 h20
  rcases Nat.lt_or_ge p 353 with h21 | h21
  · exact blk_20 hp h20 h21
  rcases Nat.lt_or_ge p 389 with h22 | h22
  · exact blk_21 hp h21 h22
  rcases Nat.lt_or_ge p 433 with h23 | h23
  · exact blk_22 hp h22 h23
  rcases Nat.lt_or_ge p 467 with h24 | h24
  · exact blk_23 hp h23 h24
  rcases Nat.lt_or_ge p 503 with h25 | h25
  · exact blk_24 hp h24 h25
  rcases Nat.lt_or_ge p 557 with h26 | h26
  · exact blk_25 hp h25 h26
  rcases Nat.lt_or_ge p 607 with h27 | h27
  · exact blk_26 hp h26 h27
  rcases Nat.lt_or_ge p 653 with h28 | h28
  · exact blk_27 hp h27 h28
  rcases Nat.lt_or_ge p 701 with h29 | h29
  · exact blk_28 hp h28 h29
  rcases Nat.lt_or_ge p 751 with h30 | h30
  · exact blk_29 hp h29 h30
  rcases Nat.lt_or_ge p 811 with h31 | h31
  · exact blk_30 hp h30 h31
  rcases Nat.lt_or_ge p 863 with h32 | h32
  · exact blk_31 hp h31 h32
  rcases Nat.lt_or_ge p 919 with h33 | h33
  · exact blk_32 hp h32 h33
  rcases Nat.lt_or_ge p 983 with h34 | h34
  · exact blk_33 hp h33 h34
  rcases Nat.lt_or_ge p 1039 with h35 | h35
  · exact blk_34 hp h34 h35
  rcases Nat.lt_or_ge p 1093 with h36 | h36
  · exact blk_35 hp h35 h36
  rcases Nat.lt_or_ge p 1153 with h37 | h37
  · exact blk_36 hp h36 h37
  rcases Nat.lt_or_ge p 1217 with h38 | h38
  · exact blk_37 hp h37 h38
  rcases Nat.lt_or_ge p 1283 with h39 | h39
  · exact blk_38 hp h38 h39
  rcases Nat.lt_or_ge p 1361 with h40 | h40
  · exact blk_39 hp h39 h40
  rcases Nat.lt_or_ge p 1447 with h41 | h41
  · exact blk_40 hp h40 h41
  rcases Nat.lt_or_ge p 1511 with h42 | h42
  · exact blk_41 hp h41 h42
  rcases Nat.lt_or_ge p 1579 with h43 | h43
  · exact blk_42 hp h42 h43
  rcases Nat.lt_or_ge p 1627 with h44 | h44
  · exact blk_43 hp h43 h44
  rcases Nat.lt_or_ge p 1697 with h45 | h45
  · exact blk_44 hp h44 h45
  rcases Nat.lt_or_ge p 1759 with h46 | h46
  · exact blk_45 hp h45 h46
  rcases Nat.lt_or_ge p 1847 with h47 | h47
  · exact blk_46 hp h46 h47
  rcases Nat.lt_or_ge p 1931 with h48 | h48
  · exact blk_47 hp h47 h48
  rcases Nat.lt_or_ge p 2011 with h49 | h49
  · exact blk_48 hp h48 h49
  rcases Nat.lt_or_ge p 2089 with h50 | h50
  · exact blk_49 hp h49 h50
  rcases Nat.lt_or_ge p 2161 with h51 | h51
  · exact blk_50 hp h50 h51
  rcases Nat.lt_or_ge p 2267 with h52 | h52
  · exact blk_51 hp h51 h52
  rcases Nat.lt_or_ge p 2351 with h53 | h53
  · exact blk_52 hp h52 h53
  rcases Nat.lt_or_ge p 2423 with h54 | h54
  · exact blk_53 hp h53 h54
  rcases Nat.lt_or_ge p 2521 with h55 | h55
  · exact blk_54 hp h54 h55
  rcases Nat.lt_or_ge p 2633 with h56 | h56
  · exact blk_55 hp h55 h56
  rcases Nat.lt_or_ge p 2713 with h57 | h57
  · exact blk_56 hp h56 h57
  rcases Nat.lt_or_ge p 2791 with h58 | h58
  · exact blk_57 hp h57 h58
  rcases Nat.lt_or_ge p 2861 with h59 | h59
  · exact blk_58 hp h58 h59
  rcases Nat.lt_or_ge p 2953 with h60 | h60
  · exact blk_59 hp h59 h60
  · exact blk_60 hp h60 (by omega)

/-! ### Extension past 3000: generic step, interval counts, series log bound -/

/-- Primality by trial division with divisors below `M`, valid for `n < M * M`. -/
private lemma trial_iff_gen {n M : ℕ} (hn : n < M * M) :
    (decide (2 ≤ n) && (List.range M).all (fun d => d < 2 || n < d * d || n % d != 0)) = true
      ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    have hmM : m < M := by
      by_contra hc
      have : M * M ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    have := h m hmM
    rcases this with (h1 | h1) | h1
    · omega
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d _ => ?_⟩
    by_cases hd : d < 2
    · left; left; exact hd
    by_cases hdn : n < d * d
    · left; right; exact hdn
    right
    intro hmod
    exact h d (by omega) (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hmod)

private lemma card_Ico_trial {A B : ℕ} (hB : B ≤ 10201) [DecidablePred Nat.Prime] :
    ((Finset.Ico A B).filter (fun n => n.Prime)).card =
      ((Finset.Ico A B).filter (fun n => (decide (2 ≤ n) && (List.range 101).all
        (fun d => d < 2 || n < d * d || n % d != 0)) = true)).card := by
  rw [Finset.filter_congr (fun n hn => (trial_iff_gen (M := 101)
    (by simp only [Finset.mem_Ico] at hn; omega)).symm)]

private lemma card_range_split {A B : ℕ} (h : A ≤ B) [DecidablePred Nat.Prime] :
    ((Finset.range B).filter (fun n => n.Prime)).card =
      ((Finset.range A).filter (fun n => n.Prime)).card +
        ((Finset.Ico A B).filter (fun n => n.Prime)).card := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le A) h, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 A B))]

/-- `log (2^k (1-x)) ≤ k log 2 - Σ_{i<12} x^{i+1}/(i+1) + 2 x^13` for `0 ≤ x ≤ 1/2`. -/
private lemma log_le_ser {A : ℝ} (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hA : A = (2:ℝ) ^ k * (1 - x)) :
    log A ≤ (k:ℝ) * 0.6931471808 - (∑ i ∈ Finset.range 12, x ^ (i + 1) / (i + 1))
      + 2 * x ^ 13 := by
  have hax : |x| = x := abs_of_nonneg hx0
  have hb := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [hax]; linarith) 12
  rw [hax] at hb
  have hr : x ^ (12 + 1) / (1 - x) ≤ 2 * x ^ 13 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ x ^ 13 := by positivity
    norm_num
    nlinarith
  have hlog := (abs_le.mp hb).2
  have h2 : log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have hk : (0:ℝ) ≤ (k:ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h2 hk
  rw [hA, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  linarith

private lemma li_step_gen {a b C L0 L1 : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hC : log a ≤ C)
    (hC1 : 0 < C) (h0 : L0 ≤ liPV a)
    (hq : L1 ≤ L0 + ((b - a) / C - (b - a) ^ 2 / (2 * a * C ^ 2))) : L1 ≤ liPV b := by
  have hint := integral_inv_log_ge_rat ha hab hC hC1
  have hsplit := liPV_add_int ha hab
  linarith

private lemma blk_gen {p A B k : ℕ} {L : ℝ} (hA2 : 2 ≤ A) (h1 : A ≤ p) (h2 : p < B)
    (hc : ((Finset.range B).filter (fun n => n.Prime)).card = k) (hL : L ≤ liPV (A : ℝ))
    (hk : (k : ℝ) < L) : primeCount (p : ℝ) < liPV (p : ℝ) := by
  have hb : 1 ≤ B := by omega
  have hpc : primeCount (p : ℝ) ≤ (k : ℝ) := by
    have hle : (p:ℝ) ≤ ((B : ℕ) : ℝ) - 1 := by
      have hnat : p ≤ B - 1 := by omega
      have h2' : (p:ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast : ((B - 1 : ℕ) : ℝ) = ((B : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      linarith
    have hmono := primeCount_mono hle
    have hpred := primeCount_nat_pred (b := B) hb
    rw [hpred] at hmono
    have hcount : (((Finset.range B).filter (fun n => n.Prime)).card : ℝ) = (k : ℝ) := by
      exact_mod_cast hc
    linarith
  have hli : L ≤ liPV (p:ℝ) := by
    have ha2 : (2:ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    have h1' : (A : ℝ) ≤ (p:ℝ) := by exact_mod_cast h1
    exact le_trans hL (BrentRangeS63.liPV_mono (A:ℝ) (p:ℝ) ha2 h1')
  linarith

private lemma lis_3089 : (453.043382 : ℝ) ≤ liPV (3089 : ℝ) :=
  li_step_gen (a := 3000) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (137/512 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.006368 : ℝ)))
    (by norm_num) li_step_63 (by norm_num)

private lemma lis_3209 : (467.940824 : ℝ) ≤ liPV (3209 : ℝ) :=
  li_step_gen (a := 3089) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (1007/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.035603 : ℝ)))
    (by norm_num) lis_3089 (by norm_num)

private lemma lis_3323 : (482.029653 : ℝ) ≤ liPV (3323 : ℝ) :=
  li_step_gen (a := 3209) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (887/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.073715 : ℝ)))
    (by norm_num) lis_3209 (by norm_num)

private lemma lis_3457 : (498.514176 : ℝ) ≤ liPV (3457 : ℝ) :=
  li_step_gen (a := 3323) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (773/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.108624 : ℝ)))
    (by norm_num) lis_3323 (by norm_num)

private lemma lis_3559 : (511.009679 : ℝ) ≤ liPV (3559 : ℝ) :=
  li_step_gen (a := 3457) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (639/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.148157 : ℝ)))
    (by norm_num) lis_3457 (by norm_num)

private lemma lis_3671 : (524.679885 : ℝ) ≤ liPV (3671 : ℝ) :=
  li_step_gen (a := 3559) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (537/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.177235 : ℝ)))
    (by norm_num) lis_3559 (by norm_num)

private lemma lis_3769 : (536.599721 : ℝ) ≤ liPV (3769 : ℝ) :=
  li_step_gen (a := 3671) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (425/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.208220 : ℝ)))
    (by norm_num) lis_3671 (by norm_num)

private lemma lis_3877 : (549.692348 : ℝ) ≤ liPV (3877 : ℝ) :=
  li_step_gen (a := 3769) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (327/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.234565 : ℝ)))
    (by norm_num) lis_3769 (by norm_num)

private lemma lis_3989 : (563.223352 : ℝ) ≤ liPV (3989 : ℝ) :=
  li_step_gen (a := 3877) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (219/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.262817 : ℝ)))
    (by norm_num) lis_3877 (by norm_num)

private lemma lis_4093 : (575.746905 : ℝ) ≤ liPV (4093 : ℝ) :=
  li_step_gen (a := 3989) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (107/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.291296 : ℝ)))
    (by norm_num) lis_3989 (by norm_num)

private lemma lis_4211 : (589.910065 : ℝ) ≤ liPV (4211 : ℝ) :=
  li_step_gen (a := 4093) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 12 (3/4096 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.317034 : ℝ)))
    (by norm_num) lis_4093 (by norm_num)

private lemma lis_4297 : (600.202243 : ℝ) ≤ liPV (4297 : ℝ) :=
  li_step_gen (a := 4211) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (3981/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.345636 : ℝ)))
    (by norm_num) lis_4211 (by norm_num)

private lemma lis_4421 : (614.998915 : ℝ) ≤ liPV (4421 : ℝ) :=
  li_step_gen (a := 4297) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (3895/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.365809 : ℝ)))
    (by norm_num) lis_4297 (by norm_num)

private lemma lis_4523 : (627.133447 : ℝ) ≤ liPV (4523 : ℝ) :=
  li_step_gen (a := 4421) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (3771/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.394211 : ℝ)))
    (by norm_num) lis_4421 (by norm_num)

private lemma lis_4649 : (642.078391 : ℝ) ≤ liPV (4649 : ℝ) :=
  li_step_gen (a := 4523) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (3669/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.416993 : ℝ)))
    (by norm_num) lis_4523 (by norm_num)

private lemma lis_4787 : (658.391768 : ℝ) ≤ liPV (4787 : ℝ) :=
  li_step_gen (a := 4649) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (3543/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.444447 : ℝ)))
    (by norm_num) lis_4649 (by norm_num)

private lemma lis_4933 : (675.590576 : ℝ) ≤ liPV (4933 : ℝ) :=
  li_step_gen (a := 4787) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (3405/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.473683 : ℝ)))
    (by norm_num) lis_4787 (by norm_num)

private lemma lis_5051 : (689.447345 : ℝ) ≤ liPV (5051 : ℝ) :=
  li_step_gen (a := 4933) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (3259/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.503716 : ℝ)))
    (by norm_num) lis_4933 (by norm_num)

private lemma lis_5179 : (704.435565 : ℝ) ≤ liPV (5179 : ℝ) :=
  li_step_gen (a := 5051) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (3141/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.527350 : ℝ)))
    (by norm_num) lis_5051 (by norm_num)

private lemma lis_5323 : (721.245627 : ℝ) ≤ liPV (5323 : ℝ) :=
  li_step_gen (a := 5179) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (3013/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.552373 : ℝ)))
    (by norm_num) lis_5179 (by norm_num)

private lemma lis_5471 : (738.467506 : ℝ) ≤ liPV (5471 : ℝ) :=
  li_step_gen (a := 5323) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (2869/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.579795 : ℝ)))
    (by norm_num) lis_5323 (by norm_num)

private lemma lis_5623 : (756.098601 : ℝ) ≤ liPV (5623 : ℝ) :=
  li_step_gen (a := 5471) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (2721/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.607218 : ℝ)))
    (by norm_num) lis_5471 (by norm_num)

private lemma lis_5749 : (770.672082 : ℝ) ≤ liPV (5749 : ℝ) :=
  li_step_gen (a := 5623) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (2569/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.634622 : ℝ)))
    (by norm_num) lis_5623 (by norm_num)

private lemma lis_5861 : (783.595357 : ℝ) ≤ liPV (5861 : ℝ) :=
  li_step_gen (a := 5749) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (2443/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.656782 : ℝ)))
    (by norm_num) lis_5749 (by norm_num)

private lemma lis_6007 : (800.399083 : ℝ) ≤ liPV (6007 : ℝ) :=
  li_step_gen (a := 5861) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (2331/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.676076 : ℝ)))
    (by norm_num) lis_5861 (by norm_num)

private lemma lis_6143 : (816.009706 : ℝ) ≤ liPV (6143 : ℝ) :=
  li_step_gen (a := 6007) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (2185/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.700681 : ℝ)))
    (by norm_num) lis_6007 (by norm_num)

private lemma lis_6277 : (831.352064 : ℝ) ≤ liPV (6277 : ℝ) :=
  li_step_gen (a := 6143) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (2049/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.723069 : ℝ)))
    (by norm_num) lis_6143 (by norm_num)

private lemma lis_6379 : (843.005503 : ℝ) ≤ liPV (6379 : ℝ) :=
  li_step_gen (a := 6277) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (1915/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.744648 : ℝ)))
    (by norm_num) lis_6277 (by norm_num)

private lemma lis_6529 : (860.104313 : ℝ) ≤ liPV (6529 : ℝ) :=
  li_step_gen (a := 6379) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (1813/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.760767 : ℝ)))
    (by norm_num) lis_6379 (by norm_num)

private lemma lis_6679 : (877.158464 : ℝ) ≤ liPV (6679 : ℝ) :=
  li_step_gen (a := 6529) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (1663/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.784010 : ℝ)))
    (by norm_num) lis_6529 (by norm_num)

private lemma lis_6827 : (893.942662 : ℝ) ≤ liPV (6827 : ℝ) :=
  li_step_gen (a := 6679) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (1513/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.806724 : ℝ)))
    (by norm_num) lis_6679 (by norm_num)

private lemma lis_6961 : (909.103664 : ℝ) ≤ liPV (6961 : ℝ) :=
  li_step_gen (a := 6827) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (1365/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.828641 : ℝ)))
    (by norm_num) lis_6827 (by norm_num)

private lemma lis_7103 : (925.133845 : ℝ) ≤ liPV (7103 : ℝ) :=
  li_step_gen (a := 6961) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (1231/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.848079 : ℝ)))
    (by norm_num) lis_6961 (by norm_num)

private lemma lis_7243 : (940.902915 : ℝ) ≤ liPV (7243 : ℝ) :=
  li_step_gen (a := 7103) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (1089/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.868273 : ℝ)))
    (by norm_num) lis_7103 (by norm_num)

private lemma lis_7417 : (960.453874 : ℝ) ≤ liPV (7417 : ℝ) :=
  li_step_gen (a := 7243) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (949/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.887791 : ℝ)))
    (by norm_num) lis_7243 (by norm_num)

private lemma lis_7573 : (977.938627 : ℝ) ≤ liPV (7573 : ℝ) :=
  li_step_gen (a := 7417) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (775/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.911530 : ℝ)))
    (by norm_num) lis_7417 (by norm_num)

private lemma lis_7703 : (992.478491 : ℝ) ≤ liPV (7703 : ℝ) :=
  li_step_gen (a := 7573) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (619/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.932345 : ℝ)))
    (by norm_num) lis_7573 (by norm_num)

private lemma lis_7867 : (1010.782013 : ℝ) ≤ liPV (7867 : ℝ) :=
  li_step_gen (a := 7703) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (489/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.949366 : ℝ)))
    (by norm_num) lis_7703 (by norm_num)

private lemma lis_8039 : (1029.932748 : ℝ) ≤ liPV (8039 : ℝ) :=
  li_step_gen (a := 7867) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (325/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.970433 : ℝ)))
    (by norm_num) lis_7867 (by norm_num)

private lemma lis_8219 : (1049.925485 : ℝ) ≤ liPV (8219 : ℝ) :=
  li_step_gen (a := 8039) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 13 (153/8192 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (8.992060 : ℝ)))
    (by norm_num) lis_8039 (by norm_num)

private lemma lis_8387 : (1068.541089 : ℝ) ≤ liPV (8387 : ℝ) :=
  li_step_gen (a := 8219) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (8165/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.014455 : ℝ)))
    (by norm_num) lis_8219 (by norm_num)

private lemma lis_8581 : (1089.986533 : ℝ) ≤ liPV (8581 : ℝ) :=
  li_step_gen (a := 8387) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (7997/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.034630 : ℝ)))
    (by norm_num) lis_8387 (by norm_num)

private lemma lis_8741 : (1107.633376 : ℝ) ≤ liPV (8741 : ℝ) :=
  li_step_gen (a := 8581) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (7803/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.057445 : ℝ)))
    (by norm_num) lis_8581 (by norm_num)

private lemma lis_8893 : (1124.365008 : ℝ) ≤ liPV (8893 : ℝ) :=
  li_step_gen (a := 8741) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (7643/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.075886 : ℝ)))
    (by norm_num) lis_8741 (by norm_num)

private lemma lis_9049 : (1141.504321 : ℝ) ≤ liPV (9049 : ℝ) :=
  li_step_gen (a := 8893) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (7491/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.093102 : ℝ)))
    (by norm_num) lis_8893 (by norm_num)

private lemma lis_9209 : (1159.049486 : ℝ) ≤ liPV (9209 : ℝ) :=
  li_step_gen (a := 9049) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (7335/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.110472 : ℝ)))
    (by norm_num) lis_9049 (by norm_num)

private lemma lis_9377 : (1177.436036 : ℝ) ≤ liPV (9377 : ℝ) :=
  li_step_gen (a := 9209) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (7175/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.127983 : ℝ)))
    (by norm_num) lis_9209 (by norm_num)

private lemma lis_9511 : (1192.075723 : ℝ) ≤ liPV (9511 : ℝ) :=
  li_step_gen (a := 9377) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (7007/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.146050 : ℝ)))
    (by norm_num) lis_9377 (by norm_num)

private lemma lis_9661 : (1208.436759 : ℝ) ≤ liPV (9661 : ℝ) :=
  li_step_gen (a := 9511) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (6873/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.160231 : ℝ)))
    (by norm_num) lis_9511 (by norm_num)

private lemma lis_9803 : (1223.899731 : ℝ) ≤ liPV (9803 : ℝ) :=
  li_step_gen (a := 9661) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (6723/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.175873 : ℝ)))
    (by norm_num) lis_9661 (by norm_num)

private lemma lis_9929 : (1237.600014 : ℝ) ≤ liPV (9929 : ℝ) :=
  li_step_gen (a := 9803) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (6581/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.190459 : ℝ)))
    (by norm_num) lis_9803 (by norm_num)

private lemma lis_10091 : (1255.186932 : ℝ) ≤ liPV (10091 : ℝ) :=
  li_step_gen (a := 9929) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (6455/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.203227 : ℝ)))
    (by norm_num) lis_9929 (by norm_num)

private lemma lis_10201 : (1267.111230 : ℝ) ≤ liPV (10201 : ℝ) :=
  li_step_gen (a := 10091) (by norm_num) (by norm_num)
    (le_trans (log_le_ser 14 (6293/16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num [Finset.sum_range_succ] : _ ≤ (9.219408 : ℝ)))
    (by norm_num) lis_10091 (by norm_num)

private lemma pcR_3001 : ((Finset.range 3001).filter (fun n => n.Prime)).card = 430 :=
  pc_3001

private lemma pcR_3089 : ((Finset.range 3089).filter (fun n => n.Prime)).card = 441 := by
  rw [card_range_split (by norm_num : 3001 ≤ 3089), pcR_3001, card_Ico_trial (by norm_num : 3089 ≤ 10201)]
  decide +kernel

private lemma pcR_3209 : ((Finset.range 3209).filter (fun n => n.Prime)).card = 453 := by
  rw [card_range_split (by norm_num : 3089 ≤ 3209), pcR_3089, card_Ico_trial (by norm_num : 3209 ≤ 10201)]
  decide +kernel

private lemma pcR_3323 : ((Finset.range 3323).filter (fun n => n.Prime)).card = 467 := by
  rw [card_range_split (by norm_num : 3209 ≤ 3323), pcR_3209, card_Ico_trial (by norm_num : 3323 ≤ 10201)]
  decide +kernel

private lemma pcR_3457 : ((Finset.range 3457).filter (fun n => n.Prime)).card = 482 := by
  rw [card_range_split (by norm_num : 3323 ≤ 3457), pcR_3323, card_Ico_trial (by norm_num : 3457 ≤ 10201)]
  decide +kernel

private lemma pcR_3559 : ((Finset.range 3559).filter (fun n => n.Prime)).card = 498 := by
  rw [card_range_split (by norm_num : 3457 ≤ 3559), pcR_3457, card_Ico_trial (by norm_num : 3559 ≤ 10201)]
  decide +kernel

private lemma pcR_3671 : ((Finset.range 3671).filter (fun n => n.Prime)).card = 511 := by
  rw [card_range_split (by norm_num : 3559 ≤ 3671), pcR_3559, card_Ico_trial (by norm_num : 3671 ≤ 10201)]
  decide +kernel

private lemma pcR_3769 : ((Finset.range 3769).filter (fun n => n.Prime)).card = 524 := by
  rw [card_range_split (by norm_num : 3671 ≤ 3769), pcR_3671, card_Ico_trial (by norm_num : 3769 ≤ 10201)]
  decide +kernel

private lemma pcR_3877 : ((Finset.range 3877).filter (fun n => n.Prime)).card = 536 := by
  rw [card_range_split (by norm_num : 3769 ≤ 3877), pcR_3769, card_Ico_trial (by norm_num : 3877 ≤ 10201)]
  decide +kernel

private lemma pcR_3989 : ((Finset.range 3989).filter (fun n => n.Prime)).card = 549 := by
  rw [card_range_split (by norm_num : 3877 ≤ 3989), pcR_3877, card_Ico_trial (by norm_num : 3989 ≤ 10201)]
  decide +kernel

private lemma pcR_4093 : ((Finset.range 4093).filter (fun n => n.Prime)).card = 563 := by
  rw [card_range_split (by norm_num : 3989 ≤ 4093), pcR_3989, card_Ico_trial (by norm_num : 4093 ≤ 10201)]
  decide +kernel

private lemma pcR_4211 : ((Finset.range 4211).filter (fun n => n.Prime)).card = 575 := by
  rw [card_range_split (by norm_num : 4093 ≤ 4211), pcR_4093, card_Ico_trial (by norm_num : 4211 ≤ 10201)]
  decide +kernel

private lemma pcR_4297 : ((Finset.range 4297).filter (fun n => n.Prime)).card = 589 := by
  rw [card_range_split (by norm_num : 4211 ≤ 4297), pcR_4211, card_Ico_trial (by norm_num : 4297 ≤ 10201)]
  decide +kernel

private lemma pcR_4421 : ((Finset.range 4421).filter (fun n => n.Prime)).card = 600 := by
  rw [card_range_split (by norm_num : 4297 ≤ 4421), pcR_4297, card_Ico_trial (by norm_num : 4421 ≤ 10201)]
  decide +kernel

private lemma pcR_4523 : ((Finset.range 4523).filter (fun n => n.Prime)).card = 614 := by
  rw [card_range_split (by norm_num : 4421 ≤ 4523), pcR_4421, card_Ico_trial (by norm_num : 4523 ≤ 10201)]
  decide +kernel

private lemma pcR_4649 : ((Finset.range 4649).filter (fun n => n.Prime)).card = 627 := by
  rw [card_range_split (by norm_num : 4523 ≤ 4649), pcR_4523, card_Ico_trial (by norm_num : 4649 ≤ 10201)]
  decide +kernel

private lemma pcR_4787 : ((Finset.range 4787).filter (fun n => n.Prime)).card = 642 := by
  rw [card_range_split (by norm_num : 4649 ≤ 4787), pcR_4649, card_Ico_trial (by norm_num : 4787 ≤ 10201)]
  decide +kernel

private lemma pcR_4933 : ((Finset.range 4933).filter (fun n => n.Prime)).card = 658 := by
  rw [card_range_split (by norm_num : 4787 ≤ 4933), pcR_4787, card_Ico_trial (by norm_num : 4933 ≤ 10201)]
  decide +kernel

private lemma pcR_5051 : ((Finset.range 5051).filter (fun n => n.Prime)).card = 675 := by
  rw [card_range_split (by norm_num : 4933 ≤ 5051), pcR_4933, card_Ico_trial (by norm_num : 5051 ≤ 10201)]
  decide +kernel

private lemma pcR_5179 : ((Finset.range 5179).filter (fun n => n.Prime)).card = 689 := by
  rw [card_range_split (by norm_num : 5051 ≤ 5179), pcR_5051, card_Ico_trial (by norm_num : 5179 ≤ 10201)]
  decide +kernel

private lemma pcR_5323 : ((Finset.range 5323).filter (fun n => n.Prime)).card = 704 := by
  rw [card_range_split (by norm_num : 5179 ≤ 5323), pcR_5179, card_Ico_trial (by norm_num : 5323 ≤ 10201)]
  decide +kernel

private lemma pcR_5471 : ((Finset.range 5471).filter (fun n => n.Prime)).card = 721 := by
  rw [card_range_split (by norm_num : 5323 ≤ 5471), pcR_5323, card_Ico_trial (by norm_num : 5471 ≤ 10201)]
  decide +kernel

private lemma pcR_5623 : ((Finset.range 5623).filter (fun n => n.Prime)).card = 738 := by
  rw [card_range_split (by norm_num : 5471 ≤ 5623), pcR_5471, card_Ico_trial (by norm_num : 5623 ≤ 10201)]
  decide +kernel

private lemma pcR_5749 : ((Finset.range 5749).filter (fun n => n.Prime)).card = 756 := by
  rw [card_range_split (by norm_num : 5623 ≤ 5749), pcR_5623, card_Ico_trial (by norm_num : 5749 ≤ 10201)]
  decide +kernel

private lemma pcR_5861 : ((Finset.range 5861).filter (fun n => n.Prime)).card = 770 := by
  rw [card_range_split (by norm_num : 5749 ≤ 5861), pcR_5749, card_Ico_trial (by norm_num : 5861 ≤ 10201)]
  decide +kernel

private lemma pcR_6007 : ((Finset.range 6007).filter (fun n => n.Prime)).card = 783 := by
  rw [card_range_split (by norm_num : 5861 ≤ 6007), pcR_5861, card_Ico_trial (by norm_num : 6007 ≤ 10201)]
  decide +kernel

private lemma pcR_6143 : ((Finset.range 6143).filter (fun n => n.Prime)).card = 800 := by
  rw [card_range_split (by norm_num : 6007 ≤ 6143), pcR_6007, card_Ico_trial (by norm_num : 6143 ≤ 10201)]
  decide +kernel

private lemma pcR_6277 : ((Finset.range 6277).filter (fun n => n.Prime)).card = 816 := by
  rw [card_range_split (by norm_num : 6143 ≤ 6277), pcR_6143, card_Ico_trial (by norm_num : 6277 ≤ 10201)]
  decide +kernel

private lemma pcR_6379 : ((Finset.range 6379).filter (fun n => n.Prime)).card = 831 := by
  rw [card_range_split (by norm_num : 6277 ≤ 6379), pcR_6277, card_Ico_trial (by norm_num : 6379 ≤ 10201)]
  decide +kernel

private lemma pcR_6529 : ((Finset.range 6529).filter (fun n => n.Prime)).card = 843 := by
  rw [card_range_split (by norm_num : 6379 ≤ 6529), pcR_6379, card_Ico_trial (by norm_num : 6529 ≤ 10201)]
  decide +kernel

private lemma pcR_6679 : ((Finset.range 6679).filter (fun n => n.Prime)).card = 860 := by
  rw [card_range_split (by norm_num : 6529 ≤ 6679), pcR_6529, card_Ico_trial (by norm_num : 6679 ≤ 10201)]
  decide +kernel

private lemma pcR_6827 : ((Finset.range 6827).filter (fun n => n.Prime)).card = 877 := by
  rw [card_range_split (by norm_num : 6679 ≤ 6827), pcR_6679, card_Ico_trial (by norm_num : 6827 ≤ 10201)]
  decide +kernel

private lemma pcR_6961 : ((Finset.range 6961).filter (fun n => n.Prime)).card = 893 := by
  rw [card_range_split (by norm_num : 6827 ≤ 6961), pcR_6827, card_Ico_trial (by norm_num : 6961 ≤ 10201)]
  decide +kernel

private lemma pcR_7103 : ((Finset.range 7103).filter (fun n => n.Prime)).card = 909 := by
  rw [card_range_split (by norm_num : 6961 ≤ 7103), pcR_6961, card_Ico_trial (by norm_num : 7103 ≤ 10201)]
  decide +kernel

private lemma pcR_7243 : ((Finset.range 7243).filter (fun n => n.Prime)).card = 925 := by
  rw [card_range_split (by norm_num : 7103 ≤ 7243), pcR_7103, card_Ico_trial (by norm_num : 7243 ≤ 10201)]
  decide +kernel

private lemma pcR_7417 : ((Finset.range 7417).filter (fun n => n.Prime)).card = 940 := by
  rw [card_range_split (by norm_num : 7243 ≤ 7417), pcR_7243, card_Ico_trial (by norm_num : 7417 ≤ 10201)]
  decide +kernel

private lemma pcR_7573 : ((Finset.range 7573).filter (fun n => n.Prime)).card = 960 := by
  rw [card_range_split (by norm_num : 7417 ≤ 7573), pcR_7417, card_Ico_trial (by norm_num : 7573 ≤ 10201)]
  decide +kernel

private lemma pcR_7703 : ((Finset.range 7703).filter (fun n => n.Prime)).card = 977 := by
  rw [card_range_split (by norm_num : 7573 ≤ 7703), pcR_7573, card_Ico_trial (by norm_num : 7703 ≤ 10201)]
  decide +kernel

private lemma pcR_7867 : ((Finset.range 7867).filter (fun n => n.Prime)).card = 992 := by
  rw [card_range_split (by norm_num : 7703 ≤ 7867), pcR_7703, card_Ico_trial (by norm_num : 7867 ≤ 10201)]
  decide +kernel

private lemma pcR_8039 : ((Finset.range 8039).filter (fun n => n.Prime)).card = 1010 := by
  rw [card_range_split (by norm_num : 7867 ≤ 8039), pcR_7867, card_Ico_trial (by norm_num : 8039 ≤ 10201)]
  decide +kernel

private lemma pcR_8219 : ((Finset.range 8219).filter (fun n => n.Prime)).card = 1029 := by
  rw [card_range_split (by norm_num : 8039 ≤ 8219), pcR_8039, card_Ico_trial (by norm_num : 8219 ≤ 10201)]
  decide +kernel

private lemma pcR_8387 : ((Finset.range 8387).filter (fun n => n.Prime)).card = 1049 := by
  rw [card_range_split (by norm_num : 8219 ≤ 8387), pcR_8219, card_Ico_trial (by norm_num : 8387 ≤ 10201)]
  decide +kernel

private lemma pcR_8581 : ((Finset.range 8581).filter (fun n => n.Prime)).card = 1068 := by
  rw [card_range_split (by norm_num : 8387 ≤ 8581), pcR_8387, card_Ico_trial (by norm_num : 8581 ≤ 10201)]
  decide +kernel

private lemma pcR_8741 : ((Finset.range 8741).filter (fun n => n.Prime)).card = 1089 := by
  rw [card_range_split (by norm_num : 8581 ≤ 8741), pcR_8581, card_Ico_trial (by norm_num : 8741 ≤ 10201)]
  decide +kernel

private lemma pcR_8893 : ((Finset.range 8893).filter (fun n => n.Prime)).card = 1107 := by
  rw [card_range_split (by norm_num : 8741 ≤ 8893), pcR_8741, card_Ico_trial (by norm_num : 8893 ≤ 10201)]
  decide +kernel

private lemma pcR_9049 : ((Finset.range 9049).filter (fun n => n.Prime)).card = 1124 := by
  rw [card_range_split (by norm_num : 8893 ≤ 9049), pcR_8893, card_Ico_trial (by norm_num : 9049 ≤ 10201)]
  decide +kernel

private lemma pcR_9209 : ((Finset.range 9209).filter (fun n => n.Prime)).card = 1141 := by
  rw [card_range_split (by norm_num : 9049 ≤ 9209), pcR_9049, card_Ico_trial (by norm_num : 9209 ≤ 10201)]
  decide +kernel

private lemma pcR_9377 : ((Finset.range 9377).filter (fun n => n.Prime)).card = 1159 := by
  rw [card_range_split (by norm_num : 9209 ≤ 9377), pcR_9209, card_Ico_trial (by norm_num : 9377 ≤ 10201)]
  decide +kernel

private lemma pcR_9511 : ((Finset.range 9511).filter (fun n => n.Prime)).card = 1177 := by
  rw [card_range_split (by norm_num : 9377 ≤ 9511), pcR_9377, card_Ico_trial (by norm_num : 9511 ≤ 10201)]
  decide +kernel

private lemma pcR_9661 : ((Finset.range 9661).filter (fun n => n.Prime)).card = 1192 := by
  rw [card_range_split (by norm_num : 9511 ≤ 9661), pcR_9511, card_Ico_trial (by norm_num : 9661 ≤ 10201)]
  decide +kernel

private lemma pcR_9803 : ((Finset.range 9803).filter (fun n => n.Prime)).card = 1208 := by
  rw [card_range_split (by norm_num : 9661 ≤ 9803), pcR_9661, card_Ico_trial (by norm_num : 9803 ≤ 10201)]
  decide +kernel

private lemma pcR_9929 : ((Finset.range 9929).filter (fun n => n.Prime)).card = 1223 := by
  rw [card_range_split (by norm_num : 9803 ≤ 9929), pcR_9803, card_Ico_trial (by norm_num : 9929 ≤ 10201)]
  decide +kernel

private lemma pcR_10091 : ((Finset.range 10091).filter (fun n => n.Prime)).card = 1237 := by
  rw [card_range_split (by norm_num : 9929 ≤ 10091), pcR_9929, card_Ico_trial (by norm_num : 10091 ≤ 10201)]
  decide +kernel

private lemma pcR_10201 : ((Finset.range 10201).filter (fun n => n.Prime)).card = 1252 := by
  rw [card_range_split (by norm_num : 10091 ≤ 10201), pcR_10091, card_Ico_trial (by norm_num : 10201 ≤ 10201)]
  decide +kernel


/-! ### New helpers for the big range certificate -/

private lemma log_10201_le : Real.log (10201 : ℝ) ≤ (9230248 : ℝ) / 1000000 := by
  have hx0 : (0:ℝ) ≤ (6183/16384 : ℝ) := by norm_num
  have hx1 : (6183/16384 : ℝ) ≤ 1/2 := by norm_num
  have hA : (10201 : ℝ) = (2:ℝ)^14 * (1 - (6183/16384 : ℝ)) := by norm_num
  have h := log_le_ser 14 (6183/16384 : ℝ) hx0 hx1 hA
  have hval : (14:ℝ) * 0.6931471808 - (∑ i ∈ Finset.range 12, (6183/16384 : ℝ) ^ (i + 1) / (i + 1))
      + 2 * (6183/16384 : ℝ) ^ 13 ≤ (9230248 : ℝ) / 1000000 := by
    norm_num [Finset.sum_range_succ]
  linarith

private lemma log_step_cubic_int {A B C C' SC : ℕ} (hA : 0 < A) (hAB : A ≤ B)
    (hSC : 0 < SC) (hlog : Real.log (A:ℝ) ≤ (C:ℝ)/SC)
    (hineq : 6 * A^3 * C' + SC * 3 * A * (B - A)^2
      ≥ 6 * A^3 * C + SC * (6 * A^2 * (B - A) + 2 * (B - A)^3)) :
    Real.log (B:ℝ) ≤ (C':ℝ)/SC := by
  set Δ := B - A with hΔdef
  have hΔ : B = A + Δ := by omega
  have hA0 : (0:ℝ) < (A:ℝ) := by exact_mod_cast hA
  have hSC0 : (0:ℝ) < (SC:ℝ) := by exact_mod_cast hSC
  have hu0 : (0:ℝ) ≤ (Δ:ℝ) / (A:ℝ) := by positivity
  have hcub := log_one_add_le_cubic (u := (Δ:ℝ)/(A:ℝ)) hu0
  have hB_eq : (B:ℝ) = (A:ℝ) * (1 + (Δ:ℝ)/(A:ℝ)) := by
    rw [hΔ]; push_cast; field_simp
  have h1pos : (0:ℝ) < 1 + (Δ:ℝ)/(A:ℝ) := by positivity
  have hlogB : Real.log (B:ℝ)
      = Real.log (A:ℝ) + Real.log (1 + (Δ:ℝ)/(A:ℝ)) := by
    rw [hB_eq, Real.log_mul (by positivity) h1pos.ne']
  have hineqR : 6*(A:ℝ)^3*C + (SC:ℝ) * (6*(A:ℝ)^2*Δ + 2*(Δ:ℝ)^3)
      ≤ 6*(A:ℝ)^3*C' + (SC:ℝ) * 3 * A * Δ^2 := by
    exact_mod_cast hineq
  have key : (0:ℝ) ≤ (C':ℝ)/SC - ((C:ℝ)/SC + ((Δ:ℝ)/(A:ℝ) - ((Δ:ℝ)/(A:ℝ))^2/2 + ((Δ:ℝ)/(A:ℝ))^3/3)) := by
    have e : (C':ℝ)/SC - ((C:ℝ)/SC + ((Δ:ℝ)/(A:ℝ) - ((Δ:ℝ)/(A:ℝ))^2/2 + ((Δ:ℝ)/(A:ℝ))^3/3))
        = (6*(A:ℝ)^3*C' + (SC:ℝ)*3*A*Δ^2 - (6*(A:ℝ)^3*C + (SC:ℝ)*(6*A^2*Δ + 2*Δ^3)))
            / (6*(A:ℝ)^3*SC) := by
      have hAne : (A:ℝ) ≠ 0 := hA0.ne'
      have hSCne : (SC:ℝ) ≠ 0 := hSC0.ne'
      field_simp
      ring
    rw [e]
    apply div_nonneg _ (by positivity)
    linarith
  have hcub' : Real.log (1 + (Δ:ℝ)/(A:ℝ)) ≤ (Δ:ℝ)/(A:ℝ) - ((Δ:ℝ)/(A:ℝ))^2/2 + ((Δ:ℝ)/(A:ℝ))^3/3 := hcub
  linarith

private lemma li_step_int {A B C L L' SC SL : ℕ} (hA2 : 2 ≤ A) (hAB : A ≤ B)
    (hSC : 0 < SC) (hSL : 0 < SL) (hCpos : 0 < C)
    (hlog : Real.log (A:ℝ) ≤ (C:ℝ)/SC)
    (hL : (L:ℝ)/SL ≤ liPV (A:ℝ))
    (hineq : 2 * A * C^2 * L' + (B - A)^2 * SL * SC^2
      ≤ 2 * A * C^2 * L + 2 * A * C * (B - A) * SL * SC) :
    (L':ℝ)/SL ≤ liPV (B:ℝ) := by
  set Δ := B - A with hΔdef
  have hA2R : (2:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA2
  have hABR : (A:ℝ) ≤ (B:ℝ) := by exact_mod_cast hAB
  have hCposR : (0:ℝ) < (C:ℝ) := by exact_mod_cast hCpos
  have hSC0 : (0:ℝ) < (SC:ℝ) := by exact_mod_cast hSC
  have hSL0 : (0:ℝ) < (SL:ℝ) := by exact_mod_cast hSL
  have hCreal : (0:ℝ) < (C:ℝ)/SC := by positivity
  have hABcast : (B:ℝ) - (A:ℝ) = (Δ:ℝ) := by
    rw [hΔdef]; exact (Nat.cast_sub hAB).symm
  have hineqR : 2*(A:ℝ)*(C:ℝ)^2*L' + (Δ:ℝ)^2*(SL:ℝ)*(SC:ℝ)^2
      ≤ 2*(A:ℝ)*(C:ℝ)^2*L + 2*(A:ℝ)*(C:ℝ)*Δ*(SL:ℝ)*(SC:ℝ) := by
    exact_mod_cast hineq
  have hq : (L':ℝ)/SL ≤ (L:ℝ)/SL + (((B:ℝ)-(A:ℝ))/((C:ℝ)/SC)
      - ((B:ℝ)-(A:ℝ))^2/(2*(A:ℝ)*((C:ℝ)/SC)^2)) := by
    have e : (L:ℝ)/SL + (((B:ℝ)-(A:ℝ))/((C:ℝ)/SC)
        - ((B:ℝ)-(A:ℝ))^2/(2*(A:ℝ)*((C:ℝ)/SC)^2)) - (L':ℝ)/SL
        = (2*(A:ℝ)*(C:ℝ)^2*L + 2*(A:ℝ)*(C:ℝ)*Δ*(SL:ℝ)*(SC:ℝ)
            - (2*(A:ℝ)*(C:ℝ)^2*L' + (Δ:ℝ)^2*(SL:ℝ)*(SC:ℝ)^2))
          / (2*(A:ℝ)*(C:ℝ)^2*(SL:ℝ)) := by
      rw [hABcast]
      have hAne : (A:ℝ) ≠ 0 := by linarith
      have hCne : (C:ℝ) ≠ 0 := hCposR.ne'
      have hSLne : (SL:ℝ) ≠ 0 := hSL0.ne'
      have hSCne : (SC:ℝ) ≠ 0 := hSC0.ne'
      field_simp
      ring
    have nn : 0 ≤ (2*(A:ℝ)*(C:ℝ)^2*L + 2*(A:ℝ)*(C:ℝ)*Δ*(SL:ℝ)*(SC:ℝ)
            - (2*(A:ℝ)*(C:ℝ)^2*L' + (Δ:ℝ)^2*(SL:ℝ)*(SC:ℝ)^2))
          / (2*(A:ℝ)*(C:ℝ)^2*(SL:ℝ)) := by
      apply div_nonneg _ (by positivity)
      linarith
    linarith
  exact li_step_gen (a := (A:ℝ)) (b := (B:ℝ)) (C := (C:ℝ)/SC) (L0 := (L:ℝ)/SL) (L1 := (L':ℝ)/SL)
    hA2R hABR hlog hCreal hL hq

private theorem wsieve_bit_divisor_fast (lo W i : ℕ) (ds : List ℕ)
    (hds : ∀ d ∈ ds, 2 ≤ d) (h : (wsieve lo W ds).testBit i = true) :
    ∃ d, 2 ≤ d ∧ d * d ≤ lo + i ∧ d ∣ lo + i := by
  induction ds with
  | nil => simp [wsieve] at h
  | cons d ds ih =>
    simp only [wsieve, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hd | ht
    · have hd2 := hds d List.mem_cons_self
      set first := firstMul d (max lo (d*d)) with hf
      have hge : max lo (d*d) ≤ first := le_firstMul _ _ (by omega)
      change ((rep d (jOf d W)) <<< (first-lo)).testBit i = true at hd
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hd
      have hdiv := ((testBit_rep d (by omega) (jOf d W) _).mp hd.2).2
      have he : i - (first - lo) + first = lo + i := by omega
      exact ⟨d, hd2, by omega, he ▸ Nat.dvd_add hdiv (dvd_firstMul _ _)⟩
    · exact ih (fun p hp => hds p (List.mem_cons_of_mem d hp)) ht

set_option maxRecDepth 100000 in
private theorem wpm_bit_iff_fast {lo W i : ℕ} (hlo : 2 ≤ lo) (hW : lo + W ≤ 10 ^ 8) :
    (wpm lo W).testBit i = true ↔ i < W ∧ (lo + i).Prime := by
  by_cases hi : i < W
  · simp only [hi, true_and]
    constructor
    · exact prime_of_wpm hlo hW
    · intro hp
      simp only [wpm, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
        hi, decide_true, Bool.true_and]
      have hc : (wsieve lo W (D (lo + W))).testBit i = false := by
        cases hb : (wsieve lo W (D (lo + W))).testBit i
        · rfl
        · have hall : P10k.all (fun d => decide (2 ≤ d)) = true := by decide +kernel
          have hbound : ∀ d ∈ D (lo + W), 2 ≤ d := fun d hd =>
            of_decide_eq_true (List.all_eq_true.mp hall d (List.mem_of_mem_filter hd))
          obtain ⟨d, hd2, hs, hdvd⟩ := wsieve_bit_divisor_fast lo W i _ hbound hb
          rcases (Nat.dvd_prime hp).mp hdvd with rfl | he
          · omega
          · rw [← he] at hs
            nlinarith
      simp [hc]
  · simp [wpm, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi]

private lemma fast_window_count_correct {A W c : ℕ} (hA : 2 ≤ A) (hB : A + W ≤ 10 ^ 8)
    (hW : W ≤ 2 ^ 14)
    (h : popc 14 (wpm A W) = c) :
    c = ((Finset.Ico A (A + W)).filter Nat.Prime).card := by
  rw [← h, popc_eq]
  apply Finset.card_bij (fun i _ => A + i)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hir, hbit⟩ := hi
    have hi14 : i < 2 ^ 14 := Finset.mem_range.mp hir
    have hiff := (wpm_bit_iff_fast hA hB).mp hbit
    exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hiff.2⟩
  · intro a _ b _ hab
    omega
  · intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnIco, hnp⟩ := hn
    rw [Finset.mem_Ico] at hnIco
    obtain ⟨hnA, hnW⟩ := hnIco
    refine ⟨n - A, ?_, by omega⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [wpm_bit_iff_fast hA hB]
    exact ⟨by omega, by rwa [Nat.add_sub_of_le hnA]⟩

private lemma card_range_step {A B Kp c : ℕ} (hAB : A ≤ B)
    (hwc : popc 14 (wpm A (B - A)) = c)
    (hA : 2 ≤ A) (hB : B ≤ 10^8) (hw : B - A ≤ 2^14)
    (hKp : Kp = ((Finset.range A).filter Nat.Prime).card) :
    Kp + c = ((Finset.range B).filter Nat.Prime).card := by
  have hsum : A + (B - A) = B := by omega
  have hinc : c = ((Finset.Ico A B).filter Nat.Prime).card := by
    have h := fast_window_count_correct (A := A) (W := B - A) (c := c) hA
      (by rwa [hsum]) hw hwc
    rwa [hsum] at h
  calc Kp + c = ((Finset.range A).filter Nat.Prime).card + c := by rw [hKp]
    _ = ((Finset.range A).filter Nat.Prime).card + ((Finset.Ico A B).filter Nat.Prime).card := by rw [hinc]
    _ = ((Finset.range B).filter Nat.Prime).card := by rw [← card_range_split hAB]

private lemma blk_from_K {p A B K : ℕ} {L : ℝ} (hA2 : 2 ≤ A) (hpA : A ≤ p) (hpB : p < B)
    (hc : K = ((Finset.range B).filter Nat.Prime).card) (hL : L ≤ liPV (A:ℝ))
    (hk : (K:ℝ) < L) : primeCount (p:ℝ) < liPV (p:ℝ) := by
  exact blk_gen (p := p) (A := A) (B := B) (k := K) (L := L) hA2 hpA hpB hc.symm hL hk

private lemma row_check_sound {pA pB pK pC pL A B c C L : ℕ}
    (h : (decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
          decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
          decide ((pK + c) * 1000000 + 1 ≤ L) &&
          decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
            6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
          decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
            2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
          decide (popc 14 (wpm A (B - A)) = c)) = true) :
    A = pB ∧ 2 ≤ A ∧ A < B ∧ B ≤ 100000000 ∧ B - A ≤ 16384 ∧ 0 < C ∧
      (pK + c) * 1000000 + 1 ≤ L ∧
      (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
        6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) ∧
      (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
        2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) ∧
      popc 14 (wpm A (B - A)) = c := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

private lemma link_foldl_false (rows : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ))) (s : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) :
    ((rows.foldl ((fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false))) (s, false)).2 = false) := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih =>
      rcases r with ⟨p, q⟩
      rw [List.foldl]
      dsimp only
      exact ih s

private lemma fold_sound_gen (rows : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ))) :
    ∀ (Ap Bp Kp Cp Lp : ℕ),
      2 ≤ Ap → 0 < Cp → Ap ≤ Bp →
      Kp = ((Finset.range Bp).filter Nat.Prime).card →
      Real.log (Ap:ℝ) ≤ (Cp:ℝ)/1000000000000 →
      (Lp:ℝ)/1000000 ≤ liPV (Ap:ℝ) →
      Kp * 1000000 + 1 ≤ Lp →
      rows.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true →
      ((rows.foldl ((fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false))) (((((Ap,Bp),Kp),Cp),Lp), true)).2 = true) →
      (let F := (rows.foldl ((fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false))) (((((Ap,Bp),Kp),Cp),Lp), true)).1
       2 ≤ F.1.1.1.1 ∧ 0 < F.1.2 ∧ F.1.1.1.1 ≤ F.1.1.1.2 ∧
       F.1.1.2 = ((Finset.range F.1.1.1.2).filter Nat.Prime).card ∧
       Real.log (F.1.1.1.1:ℝ) ≤ (F.1.2:ℝ)/1000000000000 ∧
       (F.2:ℝ)/1000000 ≤ liPV (F.1.1.1.1:ℝ) ∧
       F.1.1.2 * 1000000 + 1 ≤ F.2 ∧
       (∀ p : ℕ, Bp ≤ p → p < F.1.1.1.2 → primeCount (p:ℝ) < liPV (p:ℝ))) := by
  induction rows with
  | nil =>
      intro Ap Bp Kp Cp Lp hA2 hCp hABp hKp hlog hL hKL hrow hfold
      simp only [List.foldl] at hfold ⊢
      refine ⟨hA2, hCp, hABp, hKp, hlog, hL, hKL, ?_⟩
      intro p hpge hplt
      omega
  | cons r rs ih =>
      intro Ap Bp Kp Cp Lp hA2 hCp hABp hKp hlog hL hKL hrow hfold
      rcases r with ⟨p, q⟩
      rw [List.all_eq_true] at hrow
      have hrchk := hrow (p, q) (by simp)
      dsimp only at hrchk
      rcases p with ⟨⟨⟨⟨pA,pB⟩,pK⟩,pC⟩,pL⟩
      rcases q with ⟨⟨⟨⟨A,B⟩,c⟩,C⟩,L⟩
      dsimp only at hrchk
      rw [List.foldl] at hfold
      dsimp only at hfold
      by_cases hpeq : ((((pA,pB),pK),pC),pL) = ((((Ap,Bp),Kp),Cp),Lp)
      · rw [if_pos hpeq] at hfold
        have hpA : pA = Ap := congrArg (fun x => x.1.1.1.1) hpeq
        have hpB : pB = Bp := congrArg (fun x => x.1.1.1.2) hpeq
        have hpK : pK = Kp := congrArg (fun x => x.1.1.2) hpeq
        have hpC : pC = Cp := congrArg (fun x => x.1.2) hpeq
        have hpL : pL = Lp := congrArg (fun x => x.2) hpeq
        rw [hpA, hpB, hpK, hpC, hpL] at hrchk
        obtain ⟨hAeq, hA2', hAlt, hBle, hwle, hCpos, hKL', hCrec, hLrec, hwc⟩ :=
          row_check_sound hrchk
        have hAB : A ≤ B := le_of_lt hAlt
        have hKpA : Kp = ((Finset.range A).filter Nat.Prime).card := by
          rw [hAeq]; exact hKp
        have hKnew : Kp + c = ((Finset.range B).filter Nat.Prime).card :=
          card_range_step hAB hwc hA2' hBle hwle hKpA
        have hlogA : Real.log (A:ℝ) ≤ (C:ℝ)/1000000000000 := by
          have h1 := log_step_cubic_int (A := Ap) (B := Bp) (C := Cp) (C' := C) (SC := 1000000000000)
            (by omega) hABp (by norm_num) hlog hCrec
          rwa [← hAeq] at h1
        have hLA : (L:ℝ)/1000000 ≤ liPV (A:ℝ) := by
          have h1 := li_step_int (A := Ap) (B := Bp) (C := Cp) (L := Lp) (L' := L)
            (SC := 1000000000000) (SL := 1000000) (by omega) hABp (by norm_num) (by norm_num) hCp hlog hL hLrec
          rwa [← hAeq] at h1
        have hrow' : rs.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
          match r with
          | (p, q) =>
            match p, q with
            | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
              decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
              decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
              decide ((pK + c) * 1000000 + 1 ≤ L) &&
              decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
                6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
              decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
                2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
              decide (popc 14 (wpm A (B - A)) = c)) = true := by
          rw [List.all_eq_true]
          intro x hx
          exact hrow x (by simp [hx])
        have hfold' : ((rs.foldl ((fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false))) (((((A,B),(Kp + c)),C),L), true)).2 = true) := by
          simpa [hpK] using hfold
        have hih := ih A B (Kp + c) C L hA2' hCpos hAB hKnew hlogA hLA hKL' hrow' hfold'
        have hpeq' : ((((pA,pB),Kp),pC),pL) = ((((Ap,Bp),Kp),Cp),Lp) := by
          simpa [hpK] using hpeq
        simp only [List.foldl, hpeq', if_true, hpK] at ⊢
        refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, ?_⟩
        intro p hpge hplt
        by_cases hpB : p < B
        · have hpA' : A ≤ p := by omega
          have hkreal : (((Kp + c : ℕ) : ℝ) < (L:ℝ)/1000000) := by
            rw [lt_div_iff₀ (by norm_num)]
            exact_mod_cast (show (Kp + c) * 1000000 < L by omega)
          exact blk_from_K (p := p) (A := A) (B := B) (K := Kp + c) (L := (L:ℝ)/1000000)
            hA2' hpA' hpB hKnew hLA hkreal
        · have hpgeB : B ≤ p := by omega
          exact hih.2.2.2.2.2.2.2 p hpgeB hplt
      · exfalso
        rw [if_neg hpeq] at hfold
        have hcontra : ((rs.foldl ((fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false))) (((((Ap,Bp),Kp),Cp),Lp), false)).2 = true) := by
          simpa [List.foldl, hpeq] using hfold
        rw [link_foldl_false rs ((((Ap,Bp),Kp),Cp),Lp)] at hcontra
        exact Bool.noConfusion hcontra


private theorem lowchunk0 :
    (2 ≤ 10201 ∧ 0 < 9230248000000 ∧ 10201 ≤ 10201 ∧ 1252 = ((Finset.range 10201).filter Nat.Prime).card ∧ Real.log (10201:ℝ) ≤ (9230248000000:ℝ)/1000000000000 ∧ (1267111230:ℝ)/1000000 ≤ liPV (10201:ℝ) ∧ 1252 * 1000000 + 1 ≤ 1267111230) →
    (∀ p : ℕ, 10201 ≤ p → p < 10201 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 33161 ∧ 0 < 10409137403280 ∧ 33161 ≤ 33461 ∧ 3581 = ((Finset.range 33461).filter Nat.Prime).card ∧ Real.log (33161:ℝ) ≤ (10409137403280:ℝ)/1000000000000 ∧ (3581186373:ℝ)/1000000 ≤ liPV (33161:ℝ) ∧ 3581 * 1000000 + 1 ≤ 3581186373)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 33461 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((10201,10201),1252),9230248000000),1267111230), ((((10201,10333),15),9230248000000),1267111230)), (((((10201,10333),1267),9230248000000),1267111230), ((((10333,10477),14),9243104909471),1281402012)), (((((10333,10477),1281),9243104909471),1281402012), ((((10477,10631),15),9256944639937),1296969447)), (((((10477,10631),1296),9256944639937),1296969447), ((((10631,10789),17),9271536534409),1313592396)),
    (((((10631,10789),1313),9271536534409),1313592396), ((((10789,10957),17),9286289381728),1330620140)), (((((10789,10957),1330),9286289381728),1330620140), ((((10957,11131),18),9301740821101),1348696158)), (((((10957,11131),1348),9301740821101),1348696158), ((((11131,11317),19),9317496323890),1367386364)), (((((11131,11317),1367),9317496323890),1367386364), ((((11317,11503),20),9334068354599),1387330906)),
    (((((11317,11503),1387),9334068354599),1387330906), ((((11503,11731),20),9350370223536),1407240363)), (((((11503,11731),1407),9350370223536),1407240363), ((((11731,11941),24),9369997301132),1431598578)), (((((11731,11941),1431),9369997301132),1431598578), ((((11941,12149),22),9387740272472),1453989127)), (((((11941,12149),1453),9387740272472),1453989127), ((((12149,12377),23),9405009300495),1476125126)),
    (((((12149,12377),1476),9405009300495),1476125126), ((((12377,12569),24),9423602380734),1500343338)), (((((12377,12569),1500),9423602380734),1500343338), ((((12569,12743),20),9438995948420),1520700941)), (((((12569,12743),1520),9438995948420),1520700941), ((((12743,12923),19),9452744593790),1539121585)), (((((12743,12923),1539),9452744593790),1539121585), ((((12923,13103),19),9466771171946),1558149445)),
    (((((12923,13103),1558),9466771171946),1558149445), ((((13103,13291),19),9480603723333),1577149330)), (((((13103,13291),1577),9480603723333),1577149330), ((((13291,13469),19),9494849636626),1596964284)), (((((13291,13469),1596),9494849636626),1596964284), ((((13469,13681),19),9508153278762),1615698067)), (((((13469,13681),1615),9508153278762),1615698067), ((((13681,13873),22),9523770554238),1637976264)),
    (((((13681,13873),1637),9523770554238),1637976264), ((((13873,14071),21),9537707059990),1658121491)), (((((13873,14071),1658),9537707059990),1658121491), ((((14071,14321),20),9551878506955),1678865664)), (((((14071,14321),1678),9551878506955),1678865664), ((((14321,14557),27),9569489581210),1705014183)), (((((14321,14557),1705),9569489581210),1705014183), ((((14557,14767),24),9585834585495),1729654659)),
    (((((14557,14767),1729),9585834585495),1729654659), ((((14767,14957),22),9600157580110),1751545499)), (((((14767,14957),1751),9600157580110),1751545499), ((((14957,15173),20),9612942043079),1771323577)), (((((14957,15173),1771),9612942043079),1771323577), ((((15173,15359),22),9627280168696),1793776405)), (((((15173,15359),1793),9627280168696),1793776405), ((((15359,15551),20),9639464263179),1813084202)),
    (((((15359,15551),1813),9639464263179),1813084202), ((((15551,15731),19),9651887593031),1832989405)), (((((15551,15731),1832),9651887593031),1832989405), ((((15731,15889),19),9663395940080),1851627423)), (((((15731,15889),1851),9663395940080),1851627423), ((((15889,16063),16),9673389700671),1867969284)), (((((15889,16063),1867),9673389700671),1867969284), ((((16063,16229),18),9684281148906),1885946591)),
    (((((16063,16229),1885),9684281148906),1885946591), ((((16229,16427),18),9694562426494),1903078623)), (((((16229,16427),1903),9694562426494),1903078623), ((((16427,16633),20),9706688989206),1923489590)), (((((16427,16633),1923),9706688989206),1923489590), ((((16633,16871),21),9719151346578),1944698358)), (((((16633,16871),1944),9719151346578),1944698358), ((((16871,17093),25),9733358854756),1969168065)),
    (((((16871,17093),1969),9733358854756),1969168065), ((((17093,17327),22),9746431713525),1991960806)), (((((17093,17327),1991),9746431713525),1991960806), ((((17327,17519),24),9760028677767),2015952730)), (((((17327,17519),2015),9760028677767),2015952730), ((((17519,17737),20),9771048709230),2035613635)), (((((17519,17737),2035),9771048709230),2035613635), ((((17737,17957),22),9783415562136),2057910236)),
    (((((17737,17957),2057),9783415562136),2057910236), ((((17957,18149),23),9795742725833),2080383014)), (((((17957,18149),2080),9795742725833),2080383014), ((((18149,18313),19),9806378180789),2099972667)), (((((18149,18313),2099),9806378180789),2099972667), ((((18313,18481),17),9815373909830),2116688770)), (((((18313,18481),2116),9815373909830),2116688770), ((((18481,18691),17),9824505898734),2133796776)),
    (((((18481,18691),2133),9824505898734),2133796776), ((((18691,18959),22),9835804850146),2155159534)), (((((18691,18959),2155),9835804850146),2155159534), ((((18959,19249),27),9850041488831),2182387061)), (((((18959,19249),2182),9850041488831),2182387061), ((((19249,19489),29),9865221860866),2211805700)), (((((19249,19489),2211),9865221860866),2211805700), ((((19489,19759),25),9877612959357),2236118212)),
    (((((19489,19759),2236),9877612959357),2236118212), ((((19759,20021),27),9891371848379),2263433581)), (((((19759,20021),2263),9891371848379),2263433581), ((((20021,20261),26),9904544494966),2289903557)), (((((20021,20261),2289),9904544494966),2289903557), ((((20261,20509),25),9916460633335),2314120193)), (((((20261,20509),2314),9916460633335),2314120193), ((((20509,20771),25),9928626597141),2339113680)),
    (((((20509,20771),2339),9928626597141),2339113680), ((((20771,21023),26),9941320572636),2365485045)), (((((20771,21023),2365),9941320572636),2365485045), ((((21023,21283),25),9953379871391),2390818321)), (((((21023,21283),2390),9953379871391),2390818321), ((((21283,21529),26),9965671432682),2416923871)), (((((21283,21529),2416),9965671432682),2416923871), ((((21529,21767),25),9977163668603),2441594294)),
    (((((21529,21767),2441),9977163668603),2441594294), ((((21767,22013),24),9988157870259),2465435552)), (((((21767,22013),2465),9988157870259),2465435552), ((((22013,22247),25),9999396000801),2490050783)), (((((22013,22247),2490),9999396000801),2490050783), ((((22247,22481),23),10009969984098),2513439756)), (((((22247,22481),2513),10009969984098),2513439756), ((((22481,22709),23),10020433327095),2536804166)),
    (((((22481,22709),2536),10020433327095),2536804166), ((((22709,22943),23),10030524143381),2559546157)), (((((22709,22943),2559),10030524143381),2559546157), ((((22943,23143),23),10040775703583),2582862964)), (((((22943,23143),2582),10040775703583),2582862964), ((((23143,23339),20),10049455184928),2602773096)), (((((23143,23339),2602),10049455184928),2602773096), ((((23339,23581),20),10057888608249),2622268421)),
    (((((23339,23581),2622),10057888608249),2622268421), ((((23581,23801),24),10068204133109),2646316733)), (((((23581,23801),2646),10068204133109),2646316733), ((((23801,24001),22),10077490428561),2668157575)), (((((23801,24001),2668),10077490428561),2668157575), ((((24001,24137),19),10085858329346),2687995510)), (((((24001,24137),2687),10085858329346),2687995510), ((((24137,24329),14),10091508766342),2701475947)),
    (((((24137,24329),2701),10091508766342),2701475947), ((((24329,24527),19),10099431888884),2720494343)), (((((24329,24527),2720),10099431888884),2720494343), ((((24527,24781),20),10107537387111),2740091505)), (((((24527,24781),2740),10107537387111),2740091505), ((((24781,25037),25),10117840068910),2765208391)), (((((24781,25037),2765),10117840068910),2765208391), ((((25037,25307),25),10128117571971),2790497316)),
    (((((25037,25307),2790),10128117571971),2790497316), ((((25307,25589),27),10138843881884),2817141580)), (((((25307,25589),2817),10138843881884),2817141580), ((((25589,25849),27),10149925420043),2844940116)), (((((25589,25849),2844),10149925420043),2844940116), ((((25849,26113),26),10160034766531),2870543245)), (((((25849,26113),2870),10160034766531),2870543245), ((((26113,26371),26),10170196128361),2896514347)),
    (((((26113,26371),2896),10170196128361),2896514347), ((((26371,26647),25),10180027777636),2921870265)), (((((26371,26647),2921),10180027777636),2921870265), ((((26647,26881),27),10190439433004),2948968237)), (((((26647,26881),2948),10190439433004),2948968237), ((((26881,27103),23),10199182577907),2971921041)), (((((26881,27103),2971),10199182577907),2971921041), ((((27103,27397),22),10207407284586),2993678677)),
    (((((27103,27397),2993),10207407284586),2993678677), ((((27397,27733),29),10218196383502),3022465984)), (((((27397,27733),3022),10218196383502),3022465984), ((((27733,28001),33),10230385910612),3055328765)), (((((27733,28001),3055),10230385910612),3055328765), ((((28001,28297),26),10240003096744),3081512861)), (((((28001,28297),3081),10240003096744),3081512861), ((((28297,28591),29),10250518667981),3110404180)),
    (((((28297,28591),3110),10250518667981),3110404180), ((((28591,28837),29),10260854861896),3139071118)), (((((28591,28837),3139),10260854861896),3139071118), ((((28837,29123),24),10269422165086),3163035675)), (((((28837,29123),3163),10269422165086),3163035675), ((((29123,29383),27),10279291122673),3190871894)), (((((29123,29383),3190),10279291122673),3190871894), ((((29383,29641),26),10288179160063),3216154482)),
    (((((29383,29641),3216),10288179160063),3216154482), ((((29641,29947),25),10296921423779),3241221103)), (((((29641,29947),3241),10296921423779),3241221103), ((((29947,30253),29),10307192041146),3270923824)), (((((29947,30253),3270),10307192041146),3270923824), ((((30253,30577),30),10317358244364),3300597115)), (((((30253,30577),3300),10317358244364),3300597115), ((((30577,30893),31),10328010986866),3331984202)),
    (((((30577,30893),3331),10328010986866),3331984202), ((((30893,31219),31),10338292518366),3362565297)), (((((30893,31219),3362),10338292518366),3362565297), ((((31219,31543),32),10348789784243),3394082456)), (((((31219,31543),3394),10348789784243),3394082456), ((((31543,31891),31),10359114597619),3425374765)), (((((31543,31891),3425),10359114597619),3425374765), ((((31891,32251),33),10370086745292),3458950479)),
    (((((31891,32251),3458),10370086745292),3458950479), ((((32251,32563),35),10381311961507),3493646818)), (((((32251,32563),3493),10381311961507),3493646818), ((((32563,32869),30),10390939587650),3523686818)), (((((32563,32869),3523),10390939587650),3523686818), ((((32869,33161),30),10400292879440),3553122233)), (((((32869,33161),3553),10400292879440),3553122233), ((((33161,33461),28),10409137403280),3581186373))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((10201,10201),1252),9230248000000),1267111230), true)) = (((((33161,33461),3581),10409137403280),3581186373), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 10201 10201 1252 9230248000000 1267111230 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 10201 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk1 :
    (2 ≤ 33161 ∧ 0 < 10409137403280 ∧ 33161 ≤ 33461 ∧ 3581 = ((Finset.range 33461).filter Nat.Prime).card ∧ Real.log (33161:ℝ) ≤ (10409137403280:ℝ)/1000000000000 ∧ (3581186373:ℝ)/1000000 ≤ liPV (33161:ℝ) ∧ 3581 * 1000000 + 1 ≤ 3581186373) →
    (∀ p : ℕ, 10201 ≤ p → p < 33461 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 66089 ∧ 0 < 11098765304423 ∧ 66089 ≤ 66529 ∧ 6632 = ((Finset.range 66529).filter Nat.Prime).card ∧ Real.log (66089:ℝ) ≤ (11098765304423:ℝ)/1000000000000 ∧ (6632991237:ℝ)/1000000 ≤ liPV (66089:ℝ) ∧ 6632 * 1000000 + 1 ≤ 6632991237)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 66529 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((33161,33461),3581),10409137403280),3581186373), ((((33461,33713),28),10418143499860),3609994679)), (((((33461,33713),3609),10418143499860),3609994679), ((((33713,33941),25),10425646438767),3634174505)), (((((33713,33941),3634),10425646438767),3634174505), ((((33941,34231),22),10432386642770),3656036558)), (((((33941,34231),3656),10432386642770),3656036558), ((((34231,34487),27),10440894587218),3683823223)),
    (((((34231,34487),3683),10440894587218),3683823223), ((((34487,34729),25),10448345363174),3708333412)), (((((34487,34729),3708),10448345363174),3708333412), ((((34729,34981),23),10455337995138),3731487195)), (((((34729,34981),3731),10455337995138),3731487195), ((((34981,35257),24),10462567979984),3755581350)), (((((34981,35257),3755),10462567979984),3755581350), ((((35257,35527),26),10470427015106),3781951159)),
    (((((35257,35527),3781),10470427015106),3781951159), ((((35527,35839),26),10478055895638),3807728641)), (((((35527,35839),3807),10478055895638),3807728641), ((((35839,36137),30),10486799612268),3837492677)), (((((35839,36137),3837),10486799612268),3837492677), ((((36137,36469),28),10495080198729),3865898087)), (((((36137,36469),3865),10495080198729),3865898087), ((((36469,36767),32),10504225513942),3897518109)),
    (((((36469,36767),3897),10504225513942),3897518109), ((((36767,37019),28),10512363634137),3925876609)), (((((36767,37019),3925),10512363634137),3925876609), ((((37019,37309),24),10519194225309),3949840566)), (((((37019,37309),3949),10519194225309),3949840566), ((((37309,37567),28),10526997516299),3977398951)), (((((37309,37567),3977),10526997516299),3977398951), ((((37567,37847),24),10533888937914),4001899312)),
    (((((37567,37847),4001),10533888937914),4001899312), ((((37847,38177),27),10541314649734),4028470783)), (((((37847,38177),4028),10541314649734),4028470783), ((((38177,38543),31),10549996174706),4059763227)), (((((38177,38543),4059),10549996174706),4059763227), ((((38543,38867),35),10559537437924),4094439419)), (((((38543,38867),4094),10559537437924),4094439419), ((((38867,39191),31),10567908499546),4125110367)),
    (((((38867,39191),4125),10567908499546),4125110367), ((((39191,39503),30),10576210067805),4155757131)), (((((39191,39503),4155),10576210067805),4155757131), ((((39503,39829),30),10584139558595),4185246197)), (((((39503,39829),4185),10584139558595),4185246197), ((((39829,40151),31),10592358231533),4216034991)), (((((39829,40151),4216),10592358231533),4216034991), ((((40151,40507),30),10600410289104),4246422662)),
    (((((40151,40507),4246),10600410289104),4246422662), ((((40507,40867),33),10609237742640),4279992221)), (((((40507,40867),4279),10609237742640),4279992221), ((((40867,41213),34),10618085836914),4313910699)), (((((40867,41213),4313),10618085836914),4313910699), ((((41213,41579),33),10626516687350),4346483617)), (((((41213,41579),4346),10626516687350),4346483617), ((((41579,41903),34),10635358180446),4380911366)),
    (((((41579,41903),4380),10635358180446),4380911366), ((((41903,42197),31),10643120372657),4411364622)), (((((41903,42197),4411),10643120372657),4411364622), ((((42197,42451),27),10650112078318),4438978993)), (((((42197,42451),4438),10650112078318),4438978993), ((((42451,42697),24),10656113419785),4462821766)), (((((42451,42697),4462),10656113419785),4462821766), ((((42697,42923),23),10661891610616),4485900827)),
    (((((42697,42923),4485),10661891610616),4485900827), ((((42923,43159),22),10667170763461),4507092553)), (((((42923,43159),4507),10667170763461),4507092553), ((((43159,43451),22),10672653921407),4529210804)), (((((43159,43451),4529),10672653921407),4529210804), ((((43451,43759),27),10679396817816),4556561773)), (((((43451,43759),4556),10679396817816),4556561773), ((((43759,44059),29),10686460257972),4585392780)),
    (((((43759,44059),4585),10686460257972),4585392780), ((((44059,44357),28),10693292597383),4613456680)), (((((44059,44357),4613),10693292597383),4613456680), ((((44357,44651),28),10700033484813),4641315802)), (((((44357,44651),4641),10700033484813),4641315802), ((((44651,44939),27),10706639657082),4668783840)), (((((44651,44939),4668),10706639657082),4668783840), ((((44939,45263),27),10713068968644),4695674932)),
    (((((44939,45263),4695),10713068968644),4695674932), ((((45263,45589),30),10720252876402),4725908188)), (((((45263,45589),4725),10720252876402),4725908188), ((((45589,45953),31),10727429414719),4756307702)), (((((45589,45953),4756),10727429414719),4756307702), ((((45953,46327),34),10735382091407),4790226781)), (((((45953,46327),4790),10735382091407),4790226781), ((((46327,46691),35),10743487901943),4825051644)),
    (((((46327,46691),4825),10743487901943),4825051644), ((((46691,47111),33),10751314385035),4858920243)), (((((46691,47111),4858),10751314385035),4858920243), ((((47111,47513),39),10760269479448),4897968890)), (((((47111,47513),4897),10760269479448),4897968890), ((((47513,47903),38),10768766319170),4935313734)), (((((47513,47903),4935),10768766319170),4935313734), ((((47903,48313),36),10776941095428),4971515778)),
    (((((47903,48313),4971),10776941095428),4971515778), ((((48313,48733),38),10785463639409),5009544860)), (((((48313,48733),5009),10785463639409),5009544860), ((((48733,49121),39),10794119383925),5048470467)), (((((48733,49121),5048),10794119383925),5048470467), ((((49121,49481),36),10802049608184),5084402707)), (((((49121,49481),5084),10802049608184),5084402707), ((((49481,49831),33),10809351724471),5117718408)),
    (((((49481,49831),5117),10809351724471),5117718408), ((((49831,50153),33),10816400247913),5150087182)), (((((49831,50153),5150),10816400247913),5150087182), ((((50153,50503),29),10822841301181),5179847897)), (((((50153,50503),5179),10822841301181),5179847897), ((((50503,50893),33),10829795709072),5212176482)), (((((50503,50893),5212),10829795709072),5212176482), ((((50893,51307),36),10837488359041),5248175401)),
    (((((50893,51307),5248),10837488359041),5248175401), ((((51307,51659),38),10845590165699),5286361796)), (((((51307,51659),5286),10845590165699),5286361796), ((((51659,51991),32),10852427401286),5318807117)), (((((51659,51991),5318),10852427401286),5318807117), ((((51991,52361),31),10858833598247),5349390291)), (((((51991,52361),5349),10858833598247),5349390291), ((((52361,52733),34),10865925011615),5383452765)),
    (((((52361,52733),5383),10865925011615),5383452765), ((((52733,53101),34),10873004418375),5417677037)), (((((52733,53101),5417),10873004418375),5417677037), ((((53101,53479),34),10879958733895),5451511465)), (((((53101,53479),5451),10879958733895),5451511465), ((((53479,53861),35),10887052027553),5486242877)), (((((53479,53861),5486),10887052027553),5486242877), ((((53861,54287),35),10894169628587),5521318917)),
    (((((53861,54287),5521),10894169628587),5521318917), ((((54287,54631),39),10902047763290),5560408206)), (((((54287,54631),5560),10902047763290),5560408206), ((((54631,55009),31),10908364463298),5591952739)), (((((54631,55009),5591),10908364463298),5591952739), ((((55009,55411),35),10915259784878),5626594055)), (((((55009,55411),5626),10915259784878),5626594055), ((((55411,55817),37),10922541107380),5663410899)),
    (((((55411,55817),5663),10922541107380),5663410899), ((((55817,56197),37),10929841460584),5700569267)), (((((55817,56197),5700),10929841460584),5700569267), ((((56197,56543),35),10936626353325),5735325639)), (((((56197,56543),5735),10936626353325),5735325639), ((((56543,56891),31),10942764389631),5766953545)), (((((56543,56891),5766),10942764389631),5766953545), ((((56891,57179),32),10948900135741),5798746436)),
    (((((56891,57179),5798),10948900135741),5798746436), ((((57179,57487),27),10953949677625),5825044366)), (((((57179,57487),5825),10953949677625),5825044366), ((((57487,57787),28),10959321815012),5853155163)), (((((57487,57787),5853),10959321815012),5853155163), ((((57787,58067),27),10964526816800),5880522601)), (((((57787,58067),5880),10964526816800),5880522601), ((((58067,58363),26),10969360496314),5906053855)),
    (((((58067,58363),5906),10969360496314),5906053855), ((((58363,58657),27),10974445107627),5933031837)), (((((58363,58657),5933),10974445107627),5933031837), ((((58657,58967),26),10979469900450),5959815196)), (((((58657,58967),5959),10979469900450),5959815196), ((((58967,59221),29),10984740945972),5988042913)), (((((58967,59221),5988),10984740945972),5988042913), ((((59221,59453),23),10989039189384),6011161363)),
    (((((59221,59453),6011),10989039189384),6011161363), ((((59453,59671),21),10992949065163),6032269544)), (((((59453,59671),6032),10992949065163),6032269544), ((((59671,59951),20),10996609121006),6052097128)), (((((59671,59951),6052),10996609121006),6052097128), ((((59951,60217),25),11001290542796),6077554088)), (((((59951,60217),6077),11001290542796),6077554088), ((((60217,60521),24),11005717685469),6101728192)),
    (((((60217,60521),6101),11005717685469),6101728192), ((((60521,60811),28),11010753393403),6129343861)), (((((60521,60811),6129),11010753393403),6129343861), ((((60811,61129),26),11015533674949),6155676017)), (((((60811,61129),6155),11015533674949),6155676017), ((((61129,61487),29),11020749366803),6184537488)), (((((61129,61487),6184),11020749366803),6184537488), ((((61487,61837),33),11026588752125),6217013035)),
    (((((61487,61837),6217),11026588752125),6217013035), ((((61837,62171),31),11032264872846),6248746298)), (((((61837,62171),6248),11032264872846),6248746298), ((((62171,62549),31),11037651635327),6279013720)), (((((62171,62549),6279),11037651635327),6279013720), ((((62549,62939),34),11043713232163),6313250701)), (((((62549,62939),6313),11043713232163),6313250701), ((((62939,63361),35),11049928986328),6348554940)),
    (((((62939,63361),6348),11049928986328),6348554940), ((((63361,63697),38),11056611513679),6386733643)), (((((63361,63697),6386),11056611513679),6386733643), ((((63697,64037),31),11061900449375),6417115411)), (((((63697,64037),6417),11061900449375),6417115411), ((((64037,64439),30),11067224025181),6447844123)), (((((64037,64439),6447),11067224025181),6447844123), ((((64439,64891),37),11073482024136),6484157292)),
    (((((64439,64891),6484),11073482024136),6484157292), ((((64891,65323),40),11080471924072),6524962598)), (((((64891,65323),6524),11080471924072),6524962598), ((((65323,65707),39),11087107180141),6563938393)), (((((65323,65707),6563),11087107180141),6563938393), ((((65707,66089),35),11092968450368),6598564033)), (((((65707,66089),6598),11092968450368),6598564033), ((((66089,66529),34),11098765304423),6632991237))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((33161,33461),3581),10409137403280),3581186373), true)) = (((((66089,66529),6632),11098765304423),6632991237), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 33161 33461 3581 10409137403280 3581186373 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 33461 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk2 :
    (2 ≤ 66089 ∧ 0 < 11098765304423 ∧ 66089 ≤ 66529 ∧ 6632 = ((Finset.range 66529).filter Nat.Prime).card ∧ Real.log (66089:ℝ) ≤ (11098765304423:ℝ)/1000000000000 ∧ (6632991237:ℝ)/1000000 ≤ liPV (66089:ℝ) ∧ 6632 * 1000000 + 1 ≤ 6632991237) →
    (∀ p : ℕ, 10201 ≤ p → p < 66529 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 110479 ∧ 0 < 11612588464337 ∧ 110479 ≤ 110989 ∧ 10535 = ((Finset.range 110989).filter Nat.Prime).card ∧ Real.log (110479:ℝ) ≤ (11612588464337:ℝ)/1000000000000 ∧ (10535177393:ℝ)/1000000 ≤ liPV (110479:ℝ) ∧ 10535 * 1000000 + 1 ≤ 10535177393)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 110989 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((66089,66529),6632),11098765304423),6632991237), ((((66529,66959),40),11105400929255),6672623394)), (((((66529,66959),6672),11105400929255),6672623394), ((((66959,67399),39),11111843478643),6711332024)), (((((66959,67399),6711),11111843478643),6711332024), ((((67399,67777),39),11118393168341),6750917704)), (((((67399,67777),6750),11118393168341),6750917704), ((((67777,68147),34),11123985891931),6784906846)),
    (((((67777,68147),6784),11123985891931),6784906846), ((((68147,68581),34),11129430124429),6818160142)), (((((68147,68581),6818),11129430124429),6818160142), ((((68581,69029),39),11135778516648),6857144691)), (((((68581,69029),6857),11135778516648),6857144691), ((((69029,69481),40),11142289694819),6897363575)), (((((69029,69481),6897),11142289694819),6897363575), ((((69481,70009),40),11148816323023),6937917822)),
    (((((69481,70009),6937),11148816323023),6937917822), ((((70009,70501),48),11156386795166),6985260968)), (((((70009,70501),6985),11156386795166),6985260968), ((((70501,70981),44),11163389884675),7029347376)), (((((70501,70981),7029),11163389884675),7029347376), ((((70981,71413),43),11170175226691),7072331955)), (((((70981,71413),7072),11170175226691),7072331955), ((((71413,71849),38),11176242917041),7110995833)),
    (((((71413,71849),7110),11176242917041),7110995833), ((((71849,72229),39),11182329686330),7149996497)), (((((71849,72229),7149),11182329686330),7149996497), ((((72229,72649),34),11187604619287),7183970645)), (((((72229,72649),7183),11187604619287),7183970645), ((((72649,73037),38),11193402617566),7221502436)), (((((72649,73037),7221),11193402617566),7221502436), ((((73037,73483),35),11198729154532),7256157441)),
    (((((73037,73483),7256),11198729154532),7256157441), ((((73483,73939),39),11204817079770),7295972529)), (((((73483,73939),7295),11204817079770),7295972529), ((((73939,74377),41),11211003422129),7336658040)), (((((73939,74377),7336),11211003422129),7336658040), ((((74377,74797),39),11216909747760),7375716477)), (((((74377,74797),7375),11216909747760),7375716477), ((((74797,75227),38),11222540770978),7413150518)),
    (((((74797,75227),7413),11222540770978),7413150518), ((((75227,75641),38),11228273203096),7451456447)), (((((75227,75641),7451),11228273203096),7451456447), ((((75641,76079),37),11233761458478),7488318618)), (((((75641,76079),7488),11233761458478),7488318618), ((((76079,76519),39),11239535268630),7527298180)), (((((76079,76519),7527),11239535268630),7527298180), ((((76519,76991),39),11245302070826),7566435633)),
    (((((76519,76991),7566),11245302070826),7566435633), ((((76991,77471),42),11251451527085),7608397203)), (((((76991,77471),7608),11251451527085),7608397203), ((((77471,77863),43),11257666668340),7651046544)), (((((77471,77863),7651),11257666668340),7651046544), ((((77863,78277),34),11262713867858),7685859432)), (((((77863,78277),7685),11262713867858),7685859432), ((((78277,78721),37),11268016813751),7722609212)),
    (((((78277,78721),7722),11268016813751),7722609212), ((((78721,79201),40),11273672952097),7762002855)), (((((78721,79201),7762),11273672952097),7762002855), ((((79201,79669),42),11279751921530),7804568413)), (((((79201,79669),7804),11279751921530),7804568413), ((((79669,80149),42),11285643548369),7846047818)), (((((79669,80149),7846),11285643548369),7846047818), ((((80149,80627),42),11291650399532),7888568376)),
    (((((80149,80627),7888),11291650399532),7888568376), ((((80627,81031),42),11297596578487),7930889360)), (((((80627,81031),7930),11297596578487),7930889360), ((((81031,81421),36),11302594795140),7966641247)), (((((81031,81421),7966),11302594795140),7966641247), ((((81421,81839),35),11307396222764),8001139250)), (((((81421,81839),8001),11307396222764),8001139250), ((((81839,82217),37),11312516900549),8038097811)),
    (((((81839,82217),8038),11312516900549),8038097811), ((((82217,82567),33),11317125091390),8071505303)), (((((82217,82567),8071),11317125091390),8071505303), ((((82567,82939),31),11321373083103),8102426067)), (((((82567,82939),8102),11321373083103),8102426067), ((((82939,83341),33),11325868396083),8135277733)), (((((82939,83341),8135),11325868396083),8135277733), ((((83341,83737),35),11330703623347),8170764104)),
    (((((83341,83737),8170),11330703623347),8170764104), ((((83737,84181),35),11335443933289),8205706060)), (((((83737,84181),8205),11335443933289),8205706060), ((((84181,84589),39),11340732241289),8244866074)), (((((84181,84589),8244),11340732241289),8244866074), ((((84589,85037),36),11345567233368),8280834898)), (((((84589,85037),8280),11345567233368),8280834898), ((((85037,85487),40),11350849454943),8320312467)),
    (((((85037,85487),8320),11350849454943),8320312467), ((((85487,85933),39),11356127316844),8359947834)), (((((85487,85933),8359),11356127316844),8359947834), ((((85933,86371),40),11361330922285),8399212763)), (((((85933,86371),8399),11361330922285),8399212763), ((((86371,86851),38),11366414970920),8437755935)), (((((86371,86851),8437),11366414970920),8437755935), ((((86851,87323),42),11371957006565),8479975284)),
    (((((86851,87323),8479),11371957006565),8479975284), ((((87323,87743),42),11377376887540),8521470974)), (((((87323,87743),8521),11377376887540),8521470974), ((((87743,88241),37),11382175087277),8558378533)), (((((87743,88241),8558),11382175087277),8558378533), ((((88241,88813),44),11387834708062),8602120245)), (((((88241,88813),8602),11387834708062),8602120245), ((((88813,89371),50),11394296036572),8652334987)),
    (((((88813,89371),8652),11394296036572),8652334987), ((((89371,89891),49),11400559246049),8701293355)), (((((89371,89891),8701),11400559246049),8701293355), ((((89891,90353),45),11406360826799),8746893512)), (((((89891,90353),8746),11406360826799),8746893512), ((((90353,90833),41),11411487222436),8787388101)), (((((90353,90833),8787),11411487222436),8787388101), ((((90833,91303),42),11416785657647),8829441187)),
    (((((90833,91303),8829),11416785657647),8829441187), ((((91303,91811),41),11421946647892),8870599311)), (((((91303,91811),8870),11421946647892),8870599311), ((((91811,92333),45),11427495118519),8915064258)), (((((91811,92333),8915),11427495118519),8915064258), ((((92333,92761),45),11433164610029),8960732195)), (((((92333,92761),8960),11433164610029),8960732195), ((((92761,93169),38),11437789295579),8998159560)),
    (((((92761,93169),8998),11437789295579),8998159560), ((((93169,93553),35),11442178051172),9033823929)), (((((93169,93553),9033),11442178051172),9033823929), ((((93553,93979),34),11446291123528),9067377927)), (((((93553,93979),9067),11446291123528),9067377927), ((((93979,94421),37),11450834356074),9104587818)), (((((93979,94421),9104),11450834356074),9104587818), ((((94421,94837),39),11455526509180),9143179697)),
    (((((94421,94837),9143),11455526509180),9143179697), ((((94837,95231),36),11459922631711),9179487062)), (((((94837,95231),9179),11459922631711),9179487062), ((((95231,95581),34),11464068522356),9213861514)), (((((95231,95581),9213),11464068522356),9213861514), ((((95581,95923),31),11467737058895),9244386792)), (((((95581,95923),9244),11467737058895),9244386792), ((((95923,96281),30),11471308789696),9274204935)),
    (((((95923,96281),9274),11471308789696),9274204935), ((((96281,96667),31),11475034002686),9305408153)), (((((96281,96667),9305),11475034002686),9305408153), ((((96667,97021),34),11479035086100),9339040520)), (((((96667,97021),9339),11479035086100),9339040520), ((((97021,97429),30),11482690453481),9369874428)), (((((97021,97429),9369),11482690453481),9369874428), ((((97429,97859),36),11486886911249),9405399663)),
    (((((97429,97859),9405),11486886911249),9405399663), ((((97859,98327),37),11491290670869),9442826459)), (((((97859,98327),9442),11491290670869),9442826459), ((((98327,98807),41),11496061662690),9483544479)), (((((98327,98807),9483),11496061662690),9483544479), ((((98807,99233),42),11500931456462),9525289042)), (((((98807,99233),9525),11500931456462),9525289042), ((((99233,99679),37),11505233624365),9562322576)),
    (((((99233,99679),9562),11505233624365),9562322576), ((((99679,100151),39),11509718027093),9601079970)), (((((99679,100151),9601),11509718027093),9601079970), ((((100151,100609),41),11514442051418),9642080357)), (((((100151,100609),9642),11514442051418),9642080357), ((((100609,101111),39),11519004721329),9681848592)), (((((100609,101111),9681),11519004721329),9681848592), ((((101111,101537),44),11523981927873),9725419306)),
    (((((101111,101537),9725),11523981927873),9725419306), ((((101537,101963),37),11528186268756),9762378936)), (((((101537,101963),9762),11528186268756),9762378936), ((((101963,102317),37),11532373007137),9799325118)), (((((101963,102317),9799),11532373007137),9799325118), ((((102317,102673),31),11535838841856),9830016693)), (((((102317,102673),9830),11535838841856),9830016693), ((((102673,103087),30),11539312185549),9860872385)),
    (((((102673,103087),9860),11539312185549),9860872385), ((((103087,103573),36),11543336296801),9896743470)), (((((103087,103573),9896),11543336296801),9896743470), ((((103573,104053),42),11548039683124),9938837084)), (((((103573,104053),9938),11548039683124),9938837084), ((((104053,104549),42),11552663389859),9980394238)), (((((104053,104549),9980),11552663389859),9980394238), ((((104549,104999),43),11557418866300),10023319201)),
    (((((104549,104999),10023),11557418866300),10023319201), ((((104999,105491),39),11561713831662),10062247979)), (((((104999,105491),10062),11561713831662),10062247979), ((((105491,105983),42),11566388646701),10104793599)), (((((105491,105983),10104),11566388646701),10104793599), ((((105983,106441),43),11571041709492),10147322067)), (((((105983,106441),10147),11571041709492),10147322067), ((((106441,106871),39),11575353846718),10186896244)),
    (((((106441,106871),10186),11575353846718),10186896244), ((((106871,107339),38),11579385505412),10224037653)), (((((106871,107339),10224),11579385505412),10224037653), ((((107339,107881),40),11583755056363),10264446662)), (((((107339,107881),10264),11583755056363),10264446662), ((((107881,108413),47),11588791773800),10311226126)), (((((107881,108413),10311),11588791773800),10311226126), ((((108413,108943),46),11593711014176),10357122782)),
    (((((108413,108943),10357),11593711014176),10357122782), ((((108943,109433),45),11598587815976),10402827582)), (((((108943,109433),10402),11598587815976),10402827582), ((((109433,109897),43),11603075496249),10445065912)), (((((109433,109897),10445),11603075496249),10445065912), ((((109897,110479),40),11607306569985),10485048002)), (((((109897,110479),10485),11607306569985),10485048002), ((((110479,110989),50),11612588464337),10535177393))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((66089,66529),6632),11098765304423),6632991237), true)) = (((((110479,110989),10535),11612588464337),10535177393), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 66089 66529 6632 11098765304423 6632991237 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 66529 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk3 :
    (2 ≤ 110479 ∧ 0 < 11612588464337 ∧ 110479 ≤ 110989 ∧ 10535 = ((Finset.range 110989).filter Nat.Prime).card ∧ Real.log (110479:ℝ) ≤ (11612588464337:ℝ)/1000000000000 ∧ (10535177393:ℝ)/1000000 ≤ liPV (110479:ℝ) ∧ 10535 * 1000000 + 1 ≤ 10535177393) →
    (∀ p : ℕ, 10201 ≤ p → p < 110989 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 163613 ∧ 0 < 12005266897076 ∧ 163613 ≤ 164191 ∧ 15030 = ((Finset.range 164191).filter Nat.Prime).card ∧ Real.log (163613:ℝ) ≤ (12005266897076:ℝ)/1000000000000 ∧ (15030185643:ℝ)/1000000 ≤ liPV (163613:ℝ) ∧ 15030 * 1000000 + 1 ≤ 15030185643)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 164191 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((110479,110989),10535),11612588464337),10535177393), ((((110989,111539),44),11617194104106),10579086519)), (((((110989,111539),10579),11617194104106),10579086519), ((((111539,112097),47),11622137312483),10626420038)), (((((111539,112097),10626),11622137312483),10626420038), ((((112097,112643),48),11627127575013),10674421526)), (((((112097,112643),10674),11627127575013),10674421526), ((((112643,113153),47),11631986532832),10721370836)),
    (((((112643,113153),10721),11631986532832),10721370836), ((((113153,113731),44),11636503892566),10765206919)), (((((113153,113731),10765),11636503892566),10765206919), ((((113731,114281),49),11641599018444),10814867292)), (((((113731,114281),10814),11641599018444),10814867292), ((((114281,114859),48),11646423335431),10862101847)), (((((114281,114859),10862),11646423335431),10862101847), ((((114859,115471),49),11651468296981),10911720040)),
    (((((114859,115471),10911),11651468296981),10911720040), ((((115471,116009),53),11656782424220),10964233597)), (((((115471,116009),10964),11656782424220),10964233597), ((((116009,116579),46),11661430782458),11010377760)), (((((116009,116579),11010),11661430782458),11010377760), ((((116579,117191),49),11666332163081),11059246540)), (((((116579,117191),11059),11666332163081),11059246540), ((((117191,117773),52),11671568090877),11111693383)),
    (((((117191,117773),11111),11671568090877),11111693383), ((((117773,118369),50),11676522051554),11161547538)), (((((117773,118369),11161),11676522051554),11161547538), ((((118369,118967),51),11681569872653),11212579072)), (((((118369,118967),11212),11681569872653),11212579072), ((((118967,119627),51),11686609152702),11263759751)), (((((118967,119627),11263),11686609152702),11263759751), ((((119627,120223),57),11692141577757),11320221238)),
    (((((119627,120223),11320),11692141577757),11320221238), ((((120223,120833),51),11697111360915),11371184785)), (((((120223,120833),11371),11697111360915),11371184785), ((((120833,121369),52),11702172436533),11423323100)), (((((120833,121369),11423),11702172436533),11423323100), ((((121369,121949),46),11706598501445),11469117878)), (((((121369,121949),11469),11706598501445),11469117878), ((((121949,122471),49),11711365934307),11518652472)),
    (((((121949,122471),11518),11711365934307),11518652472), ((((122471,123001),45),11715637277111),11563216410)), (((((122471,123001),11563),11715637277111),11563216410), ((((123001,123527),45),11719955495356),11608446736)), (((((123001,123527),11608),11719955495356),11608446736), ((((123527,124067),45),11724222765675),11653319263)), (((((123527,124067),11653),11724222765675),11653319263), ((((124067,124577),46),11728584752376),11699369165)),
    (((((124067,124577),11699),11728584752376),11699369165), ((((124577,125113),43),11732687008809),11742845051)), (((((124577,125113),11742),11732687008809),11742845051), ((((125113,125651),46),11736980339212),11788521008)), (((((125113,125651),11788),11736980339212),11788521008), ((((125651,126151),46),11741271232931),11834350635)), (((((125651,126151),11834),11741271232931),11834350635), ((((126151,126683),42),11745242612548),11876928244)),
    (((((126151,126683),11876),11745242612548),11876928244), ((((126683,127277),46),11749450913609),11922215046)), (((((126683,127277),11922),11749450913609),11922215046), ((((127277,127819),50),11754128824293),11972760511)), (((((127277,127819),11972),11754128824293),11972760511), ((((127819,128389),46),11758378211396),12018863613)), (((((127819,128389),12018),11758378211396),12018863613), ((((128389,128941),49),11762827728610),12067330492)),
    (((((128389,128941),12067),11762827728610),12067330492), ((((128941,129457),47),11767117946290),12114249406)), (((((128941,129457),12114),11767117946290),12114249406), ((((129457,129971),44),11771111790626),12158092957)), (((((129457,129971),12158),11771111790626),12158092957), ((((129971,130469),43),11775074359669),12201751815)), (((((129971,130469),12201),11775074359669),12201751815), ((((130469,131009),43),11778898661728),12244037659)),
    (((((130469,131009),12244),11778898661728),12244037659), ((((131009,131561),45),11783029034283),12289874297)), (((((131009,131561),12289),11783029034283),12289874297), ((((131561,132137),47),11787233633618),12336712957)), (((((131561,132137),12336),11787233633618),12336712957), ((((132137,132689),49),11791602274475),12385570308)), (((((132137,132689),12385),11791602274475),12385570308), ((((132689,133213),47),11795771055559),12432374991)),
    (((((132689,133213),12432),11795771055559),12432374991), ((((133213,133723),44),11799712362406),12476790253)), (((((133213,133723),12476),11799712362406),12476790253), ((((133723,134287),44),11803533507758),12520004632)), (((((133723,134287),12520),11803533507758),12520004632), ((((134287,134887),47),11807742312230),12567778395)), (((((134287,134887),12567),11807742312230),12567778395), ((((134887,135463),51),11812200402590),12618582897)),
    (((((134887,135463),12618),11812200402590),12618582897), ((((135463,136033),49),11816461552085),12667337223)), (((((135463,136033),12667),11816461552085),12667337223), ((((136033,136519),48),11820660515225),12715566424)), (((((136033,136519),12715),11820660515225),12715566424), ((((136519,136979),41),11824226810984),12756674663)), (((((136519,136979),12756),11824226810984),12756674663), ((((136979,137437),39),11827590641347),12795572296)),
    (((((136979,137437),12795),11827590641347),12795572296), ((((137437,137933),39),11830928642263),12834289839)), (((((137437,137933),12834),11830928642263),12834289839), ((((137933,138407),42),11834531072030),12876207456)), (((((137933,138407),12876),11834531072030),12876207456), ((((138407,138883),40),11837961631991),12916253923)), (((((138407,138883),12916),11837961631991),12916253923), ((((138883,139393),40),11841394864149),12956457706)),
    (((((138883,139393),12956),11841394864149),12956457706), ((((139393,139901),43),11845060293992),12999520277)), (((((139393,139901),12999),11845060293992),12999520277), ((((139901,140411),43),11848698041789),13042400754)), (((((139901,140411),13042),11848698041789),13042400754), ((((140411,140863),43),11852336848327),13085436835)), (((((140411,140863),13085),11852336848327),13085436835), ((((140863,141307),38),11855550799087),13123567594)),
    (((((140863,141307),13123),11855550799087),13123567594), ((((141307,141731),38),11858697840729),13161013426)), (((((141307,141731),13161),11858697840729),13161013426), ((((141731,142151),35),11861693907125),13196763248)), (((((141731,142151),13196),11861693907125),13196763248), ((((142151,142591),36),11864652885217),13232166920)), (((((142151,142591),13232),11864652885217),13232166920), ((((142591,143107),37),11867743404731),13269247026)),
    (((((142591,143107),13269),11867743404731),13269247026), ((((143107,143617),43),11871355614599),13312719597)), (((((143107,143617),13312),11871355614599),13312719597), ((((143617,144173),43),11874913046442),13355673700)), (((((143617,144173),13355),11874913046442),13355673700), ((((144173,144757),47),11878776979866),13402487462)), (((((144173,144757),13402),11878776979866),13402487462), ((((144757,145399),49),11882819487084),13451642389)),
    (((((144757,145399),13451),11882819487084),13451642389), ((((145399,145987),54),11887244700155),13505659887)), (((((145399,145987),13505),11887244700155),13505659887), ((((145987,146563),50),11891280589375),13555116256)), (((((145987,146563),13555),11891280589375),13555116256), ((((146563,147163),48),11895218382937),13603547072)), (((((146563,147163),13603),11895218382937),13603547072), ((((147163,147727),50),11899303828863),13653978827)),
    (((((147163,147727),13653),11899303828863),13653978827), ((((147727,148367),48),11903128988725),13701368923)), (((((147727,148367),13701),11903128988725),13701368923), ((((148367,148991),54),11907451947042),13755126512)), (((((148367,148991),13755),11907451947042),13755126512), ((((148991,149519),52),11911648914521),13807521414)), (((((148991,149519),13807),11911648914521),13807521414), ((((149519,150053),44),11915186488182),13851841176)),
    (((((149519,150053),13851),11915186488182),13851841176), ((((150053,150559),45),11918751578190),13896651213)), (((((150053,150559),13896),11918751578190),13896651213), ((((150559,151057),43),11922118047146),13939099317)), (((((150559,151057),13939),11922118047146),13939099317), ((((151057,151537),41),11925420262262),13980864622)), (((((151057,151537),13980),11925420262262),13980864622), ((((151537,151967),41),11928592832813),14021109412)),
    (((((151537,151967),14021),11928592832813),14021109412), ((((151967,152417),36),11931426405289),14057152962)), (((((151967,152417),14057),11931426405289),14057152962), ((((152417,152837),37),11934383198885),14094863804)), (((((152417,152837),14094),11934383198885),14094863804), ((((152837,153287),36),11937135007330),14130052174)), (((((152837,153287),14130),11937135007330),14130052174), ((((153287,153733),37),11940074994572),14167745011)),
    (((((153287,153733),14167),11940074994572),14167745011), ((((153733,154183),38),11942980344821),14205093658)), (((((153733,154183),14205),11942980344821),14205093658), ((((154183,154643),37),11945903221992),14242768076)), (((((154183,154643),14242),11945903221992),14242768076), ((((154643,155119),39),11948882248003),14281270191)), (((((154643,155119),14281),11948882248003),14281270191), ((((155119,155581),40),11951955577710),14321101421)),
    (((((155119,155581),14321),11951955577710),14321101421), ((((155581,156019),38),11954929509759),14359751365)), (((((155581,156019),14359),11954929509759),14359751365), ((((156019,156539),37),11957740808162),14396384656)), (((((156019,156539),14396),11957740808162),14396384656), ((((156539,157057),43),11961068193702),14439865069)), (((((156539,157057),14439),11961068193702),14439865069), ((((157057,157519),44),11964371810304),14483166246)),
    (((((157057,157519),14483),11964371810304),14483166246), ((((157519,158003),38),11967309099451),14521776145)), (((((157519,158003),14521),11967309099451),14521776145), ((((158003,158551),41),11970377033753),14562214463)), (((((158003,158551),14562),11970377033753),14562214463), ((((158551,159157),45),11973839321725),14607987507)), (((((158551,159157),14607),11973839321725),14607987507), ((((159157,159707),51),11977654150081),14658589761)),
    (((((159157,159707),14658),11977654150081),14658589761), ((((159707,160231),46),11981103900140),14704501977)), (((((159707,160231),14704),11981103900140),14704501977), ((((160231,160753),44),11984379537754),14748231523)), (((((160231,160753),14748),11984379537754),14748231523), ((((160753,161303),43),11987632039218),14791782299)), (((((160753,161303),14791),11987632039218),14791782299), ((((161303,161839),46),11991047597633),14837656371)),
    (((((161303,161839),14837),11991047597633),14837656371), ((((161839,162473),45),11994365027721),14882350190)), (((((161839,162473),14882),11994365027721),14882350190), ((((162473,163021),53),11998274848002),14935199711)), (((((162473,163021),14935),11998274848002),14935199711), ((((163021,163613),45),12001642040781),14980866523)), (((((163021,163613),14980),12001642040781),14980866523), ((((163613,164191),50),12005266897076),15030185643))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((110479,110989),10535),11612588464337),10535177393), true)) = (((((163613,164191),15030),12005266897076),15030185643), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 110479 110989 10535 11612588464337 10535177393 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 110989 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk4 :
    (2 ≤ 163613 ∧ 0 < 12005266897076 ∧ 163613 ≤ 164191 ∧ 15030 = ((Finset.range 164191).filter Nat.Prime).card ∧ Real.log (163613:ℝ) ≤ (12005266897076:ℝ)/1000000000000 ∧ (15030185643:ℝ)/1000000 ≤ liPV (163613:ℝ) ∧ 15030 * 1000000 + 1 ≤ 15030185643) →
    (∀ p : ℕ, 10201 ≤ p → p < 164191 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 229459 ∧ 0 < 12343487382256 ∧ 229459 ≤ 229963 ∧ 20434 = ((Finset.range 229963).filter Nat.Prime).card ∧ Real.log (229459:ℝ) ≤ (12343487382256:ℝ)/1000000000000 ∧ (20434878614:ℝ)/1000000 ≤ liPV (229459:ℝ) ∧ 20434 * 1000000 + 1 ≤ 20434878614)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 229963 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((163613,164191),15030),12005266897076),15030185643), ((((164191,164767),48),12008793398312),15078324093)), (((((164191,164767),15078),12008793398312),15078324093), ((((164767,165443),48),12012295368747),15126281938)), (((((164767,165443),15126),12012295368747),15126281938), ((((165443,166151),56),12016389738731),15182547999)), (((((165443,166151),15182),12016389738731),15182547999), ((((166151,166849),59),12020660027638),15241457033)),
    (((((166151,166849),15241),12020660027638),15241457033), ((((166849,167471),58),12024852226049),15299513580)), (((((166849,167471),15299),12024852226049),15299513580), ((((167471,168197),52),12028573216274),15351231768)), (((((167471,168197),15351),12028573216274),15351231768), ((((168197,169007),60),12032898925886),15411577176)), (((((168197,169007),15411),12032898925886),15411577176), ((((169007,169789),67),12037703148735),15478879154)),
    (((((169007,169789),15478),12037703148735),15478879154), ((((169789,170509),65),12042319504349),15543829226)), (((((169789,170509),15543),12042319504349),15543829226), ((((170509,171251),60),12046551096003),15603607844)), (((((170509,171251),15603),12046551096003),15603607844), ((((171251,172001),62),12050893331381),15665191110)), (((((171251,172001),15665),12050893331381),15665191110), ((((172001,172673),62),12055263305683),15727415850)),
    (((((172001,172673),15727),12055263305683),15727415850), ((((172673,173429),56),12059162647448),15783150102)), (((((172673,173429),15783),12059162647448),15783150102), ((((173429,174121),62),12063531308816),15845829640)), (((((173429,174121),15845),12063531308816),15845829640), ((((174121,174851),58),12067513474983),15903183123)), (((((174121,174851),15903),12067513474983),15903183123), ((((174851,175699),60),12071697197909),15963665606)),
    (((((174851,175699),15963),12071697197909),15963665606), ((((175699,176419),70),12076535319025),16033898451)), (((((175699,176419),16033),12076535319025),16033898451), ((((176419,177109),60),12080624862963),16093508083)), (((((176419,177109),16093),12080624862963),16093508083), ((((177109,177907),57),12084528377744),16150615087)), (((((177109,177907),16150),12084528377744),16150615087), ((((177907,178639),66),12089023957450),16216637623)),
    (((((177907,178639),16216),12089023957450),16216637623), ((((178639,179357),61),12093130025343),16277178111)), (((((178639,179357),16277),12093130025343),16277178111), ((((179357,179953),59),12097141248790),16336540796)), (((((179357,179953),16336),12097141248790),16336540796), ((((179953,180533),49),12100458721459),16385801866)), (((((179953,180533),16385),12100458721459),16385801866), ((((180533,181253),48),12103676602351),16433727548)),
    (((((180533,181253),16433),12103676602351),16433727548), ((((181253,182011),60),12107656861190),16493203803)), (((((181253,182011),16493),12107656861190),16493203803), ((((182011,182681),62),12111830140757),16555798001)), (((((182011,182681),16555),12111830140757),16555798001), ((((182681,183377),56),12115504478348),16611107410)), (((((182681,183377),16611),12115504478348),16611107410), ((((183377,184057),57),12119307159063),16668545427)),
    (((((183377,184057),16668),12119307159063),16668545427), ((((184057,184727),56),12123008508341),16724645660)), (((((184057,184727),16724),12123008508341),16724645660), ((((184727,185401),55),12126642075662),16779904170)), (((((184727,185401),16779),12126642075662),16779904170), ((((185401,185993),56),12130284063047),16835475909)), (((((185401,185993),16835),12130284063047),16835475909), ((((185993,186601),49),12133472054810),16884272958)),
    (((((185993,186601),16884),12133472054810),16884272958), ((((186601,187177),50),12136735663699),16934375524)), (((((186601,187177),16934),12136735663699),16934375524), ((((187177,187721),47),12139817709515),16981828707)), (((((187177,187721),16981),12139817709515),16981828707), ((((187721,188351),45),12142719834282),17026634558)), (((((187721,188351),17026),12142719834282),17026634558), ((((188351,188953),52),12146070259709),17078510326)),
    (((((188351,188953),17078),12146070259709),17078510326), ((((188953,189529),50),12149261323234),17128067159)), (((((188953,189529),17128),12149261323234),17128067159), ((((189529,190097),47),12152305063486),17175471499)), (((((189529,190097),17175),12152305063486),17175471499), ((((190097,190717),47),12155297484595),17222205838)), (((((190097,190717),17222),12155297484595),17222205838), ((((190717,191413),51),12158553670310),17273205561)),
    (((((190717,191413),17273),12158553670310),17273205561), ((((191413,192043),57),12162196413766),17330440619)), (((((191413,192043),17330),12162196413766),17330440619), ((((192043,192629),52),12165482321785),17382233463)), (((((192043,192629),17382),12165482321785),17382233463), ((((192629,193183),48),12168529075683),17430396493)), (((((192629,193183),17430),12168529075683),17430396493), ((((193183,193757),45),12171400942729),17475918389)),
    (((((193183,193757),17475),12171400942729),17475918389), ((((193757,194353),48),12174367813175),17523072363)), (((((193757,194353),17523),12174367813175),17523072363), ((((194353,194989),49),12177439109834),17572021491)), (((((194353,194989),17572),12177439109834),17572021491), ((((194989,195599),52),12180706163332),17624242202)), (((((194989,195599),17624),12180706163332),17624242202), ((((195599,196187),50),12183829661754),17674314968)),
    (((((195599,196187),17674),12183829661754),17674314968), ((((196187,196837),48),12186831302679),17722569701)), (((((196187,196837),17722),12186831302679),17722569701), ((((196837,197441),53),12190138991771),17775898709)), (((((196837,197441),17775),12190138991771),17775898709), ((((197441,198047),50),12193202822252),17825440717)), (((((197441,198047),17825),12193202822252),17825440717), ((((198047,198641),50),12196267393005),17875134281)),
    (((((198047,198641),17875),12196267393005),17875134281), ((((198641,199267),48),12199262192183),17923831716)), (((((198641,199267),17923),12199262192183),17923831716), ((((199267,199877),52),12202408650770),17975139665)), (((((199267,199877),17975),12202408650770),17975139665), ((((199877,200513),50),12205465194171),18025123523)), (((((199877,200513),18025),12205465194171),18025123523), ((((200513,201209),52),12208642099390),18077224534)),
    (((((200513,201209),18077),12208642099390),18077224534), ((((201209,201881),57),12212107185713),18134225225)), (((((201209,201881),18134),12212107185713),18134225225), ((((201881,202577),55),12215441431808),18189245057)), (((((201881,202577),18189),12215441431808),18189245057), ((((202577,203311),57),12218883078132),18246214080)), (((((202577,203311),18246),12218883078132),18246214080), ((((203311,204019),60),12222499843393),18306276129)),
    (((((203311,204019),18306),12222499843393),18306276129), ((((204019,204791),58),12225976143792),18364193833)), (((((204019,204791),18364),12225976143792),18364193833), ((((204791,205519),63),12229752963970),18427328302)), (((((204791,205519),18427),12229752963970),18427328302), ((((205519,206237),59),12233301504207),18486846608)), (((((205519,206237),18486),12233301504207),18486846608), ((((206237,206953),59),12236789010088),18545530477)),
    (((((206237,206953),18545),12236789010088),18545530477), ((((206953,207629),59),12240254731545),18604034257)), (((((206953,207629),18604),12240254731545),18604034257), ((((207629,208283),55),12243515850481),18659254495)), (((((207629,208283),18659),12243515850481),18659254495), ((((208283,208931),53),12246660749135),18712663652)), (((((208283,208931),18712),12246660749135),18712663652), ((((208931,209549),53),12249767071196),18765569312)),
    (((((208931,209549),18765),12249767071196),18765569312), ((((209549,210113),51),12252720619531),18816013158)), (((((209549,210113),18816),12252720619531),18816013158), ((((210113,210631),46),12255408498551),18862038694)), (((((210113,210631),18862),12255408498551),18862038694), ((((210631,211177),42),12257870804675),18904301494)), (((((210631,211177),18904),12257870804675),18904301494), ((((211177,211681),44),12260459661727),18948839592)),
    (((((211177,211681),18948),12260459661727),18948839592), ((((211681,212203),41),12262843441817),18989943347)), (((((211681,212203),18989),12262843441817),18989943347), ((((212203,212851),43),12265306381046),19032506681)), (((((212203,212851),19032),12265306381046),19032506681), ((((212851,213461),53),12268355407791),19085332048)), (((((212851,213461),19085),12268355407791),19085332048), ((((213461,214063),50),12271217163595),19135047655)),
    (((((213461,214063),19135),12271217163595),19135047655), ((((214063,214663),49),12274033381639),19184099904)), (((((214063,214663),19184),12274033381639),19184099904), ((((214663,215309),48),12276832373981),19232978007)), (((((214663,215309),19232),12276832373981),19232978007), ((((215309,215981),53),12279837223091),19285590993)), (((((215309,215981),19285),12279837223091),19285590993), ((((215981,216743),55),12282953458335),19340307890)),
    (((((215981,216743),19340),12282953458335),19340307890), ((((216743,217429),62),12286475337391),19402336176)), (((((216743,217429),19402),12286475337391),19402336176), ((((217429,218171),56),12289635378004),19458162734)), (((((217429,218171),19458),12289635378004),19458162734), ((((218171,218923),60),12293042176559),19518530429)), (((((218171,218923),19518),12293042176559),19518530429), ((((218923,219647),61),12296483087439),19579694667)),
    (((((218923,219647),19579),12296483087439),19579694667), ((((219647,220327),59),12299784729889),19638565372)), (((((219647,220327),19638),12299784729889),19638565372), ((((220327,220933),55),12302875824121),19693843933)), (((((220327,220933),19693),12302875824121),19693843933), ((((220933,221603),50),12305622505826),19743095202)), (((((220933,221603),19743),12305622505826),19743095202), ((((221603,222247),54),12308650510404),19797535148)),
    (((((221603,222247),19797),12308650510404),19797535148), ((((222247,222931),52),12311552393726),19849849897)), (((((222247,222931),19849),12311552393726),19849849897), ((((222931,223543),56),12314625324300),19905400527)), (((((222931,223543),19905),12314625324300),19905400527), ((((223543,224209),50),12317366807060),19955091991)), (((((223543,224209),19955),12317366807060),19955091991), ((((224209,224891),54),12320341670359),20009155448)),
    (((((224209,224891),20009),12320341670359),20009155448), ((((224891,225523),55),12323378858199),20064504221)), (((((224891,225523),20064),12323378858199),20064504221), ((((225523,226141),51),12326185167144),20115783008)), (((((225523,226141),20115),12326185167144),20115783008), ((((226141,226789),50),12328921716389),20165914600)), (((((226141,226789),20165),12328921716389),20165914600), ((((226789,227471),53),12331783087666),20218467832)),
    (((((226789,227471),20218),12331783087666),20218467832), ((((227471,228199),55),12334785775631),20273765336)), (((((227471,228199),20273),12334785775631),20273765336), ((((228199,228847),59),12337981073218),20332777754)), (((((228199,228847),20332),12337981073218),20332777754), ((((228847,229459),53),12340816675929),20385292457)), (((((228847,229459),20385),12340816675929),20385292457), ((((229459,229963),49),12343487382256),20434878614))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((163613,164191),15030),12005266897076),15030185643), true)) = (((((229459,229963),20434),12343487382256),20434878614), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 163613 164191 15030 12005266897076 15030185643 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 164191 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk5 :
    (2 ≤ 229459 ∧ 0 < 12343487382256 ∧ 229459 ≤ 229963 ∧ 20434 = ((Finset.range 229963).filter Nat.Prime).card ∧ Real.log (229459:ℝ) ≤ (12343487382256:ℝ)/1000000000000 ∧ (20434878614:ℝ)/1000000 ≤ liPV (229459:ℝ) ∧ 20434 * 1000000 + 1 ≤ 20434878614) →
    (∀ p : ℕ, 10201 ≤ p → p < 229963 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 304553 ∧ 0 < 12626608147762 ∧ 304553 ≤ 305449 ∧ 26446 = ((Finset.range 305449).filter Nat.Prime).card ∧ Real.log (304553:ℝ) ≤ (12626608147762:ℝ)/1000000000000 ∧ (26446636831:ℝ)/1000000 ≤ liPV (304553:ℝ) ∧ 26446 * 1000000 + 1 ≤ 26446636831)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 305449 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((229459,229963),20434),12343487382256),20434878614), ((((229963,230393),41),12345681444377),20475706228)), (((((229963,230393),20475),12345681444377),20475706228), ((((230393,230863),35),12347549564380),20510533582)), (((((230393,230863),20510),12347549564380),20510533582), ((((230863,231367),38),12349587478961),20548594669)), (((((230863,231367),20548),12349587478961),20548594669), ((((231367,231871),41),12351768212368),20589402140)),
    (((((231367,231871),20589),12351768212368),20589402140), ((((231871,232433),41),12353944200523),20630202415)), (((((231871,232433),20630),12353944200523),20630202415), ((((232433,233021),45),12356365029449),20675689495)), (((((232433,233021),20675),12356365029449),20675689495), ((((233021,233683),48),12358891596266),20723271433)), (((((233021,233683),20723),12358891596266),20723271433), ((((233683,234331),53),12361728514090),20776829949)),
    (((((233683,234331),20776),12361728514090),20776829949), ((((234331,234967),53),12364497663807),20829243922)), (((((234331,234967),20829),12364497663807),20829243922), ((((234967,235661),51),12367208096806),20880675868)), (((((234967,235661),20880),12367208096806),20880675868), ((((235661,236429),56),12370157349753),20936785307)), (((((235661,236429),20936),12370157349753),20936785307), ((((236429,237179),62),12373410969548),20998862029)),
    (((((236429,237179),20998),12373410969548),20998862029), ((((237179,238037),61),12376578148452),21059468101)), (((((237179,238037),21059),12376578148452),21059468101), ((((238037,238841),69),12380189141949),21128782461)), (((((238037,238841),21128),12380189141949),21128782461), ((((238841,239641),65),12383561076783),21193716066)), (((((238841,239641),21193),12383561076783),21193716066), ((((239641,240473),65),12386904988376),21258309101)),
    (((((239641,240473),21258),12386904988376),21258309101), ((((240473,241303),67),12390370835412),21325467393)), (((((240473,241303),21325),12390370835412),21325467393), ((((241303,242009),67),12393816423528),21392445564)), (((((241303,242009),21392),12393816423528),21392445564), ((((242009,242731),57),12396737933885),21449402729)), (((((242009,242731),21449),12396737933885),21449402729), ((((242731,243521),58),12399716852642),21507636847)),
    (((((242731,243521),21507),12399716852642),21507636847), ((((243521,244313),64),12402966199492),21571339616)), (((((243521,244313),21571),12402966199492),21571339616), ((((244313,245033),64),12406213208528),21635186935)), (((((244313,245033),21635),12406213208528),21635186935), ((((245033,245753),58),12409155913790),21693215477)), (((((245033,245753),21693),12409155913790),21693215477), ((((245753,246511),58),12412089984939),21751230280)),
    (((((245753,246511),21751),12412089984939),21751230280), ((((246511,247249),61),12415169635716),21812292180)), (((((246511,247249),21812),12415169635716),21812292180), ((((247249,247957),59),12418158944509),21871728420)), (((((247249,247957),21871),12418158944509),21871728420), ((((247957,248597),57),12421018362557),21928735127)), (((((247957,248597),21928),12421018362557),21928735127), ((((248597,249217),52),12423596129960),21980255338)),
    (((((248597,249217),21980),12423596129960),21980255338), ((((249217,249853),50),12426087021431),22030155362)), (((((249217,249853),22030),12426087021431),22030155362), ((((249853,250643),51),12428635763480),22081332750)), (((((249853,250643),22081),12428635763480),22081332750), ((((250643,251291),63),12431792634515),22144887553)), (((((250643,251291),22144),12431792634515),22144887553), ((((251291,251939),53),12434374648737),22197006553)),
    (((((251291,251939),22197),12434374648737),22197006553), ((((251939,252607),52),12436950013327),22249114746)), (((((251939,252607),22249),12436950013327),22249114746), ((((252607,253369),53),12439597939953),22302819937)), (((((252607,253369),22302),12439597939953),22302819937), ((((253369,254027),62),12442609942821),22364068507)), (((((253369,254027),22364),12442609942821),22364068507), ((((254027,254783),52),12445203579240),22416945782)),
    (((((254027,254783),22416),12445203579240),22416945782), ((((254783,255467),61),12448175221156),22477684812)), (((((254783,255467),22477),12448175221156),22477684812), ((((255467,256093),55),12450856261483),22532626698)), (((((255467,256093),22532),12450856261483),22532626698), ((((256093,256771),50),12453303678463),22582899416)), (((((256093,256771),22582),12453303678463),22582899416), ((((256771,257497),55),12455947655808),22637337012)),
    (((((256771,257497),22637),12455947655808),22637337012), ((((257497,258253),58),12458771088286),22695615804)), (((((257497,258253),22695),12458771088286),22695615804), ((((258253,258967),61),12461702743338),22756288795)), (((((258253,258967),22756),12461702743338),22756288795), ((((258967,259691),57),12464463659226),22813577979)), (((((258967,259691),22813),12464463659226),22813577979), ((((259691,260467),58),12467255481485),22871656594)),
    (((((259691,260467),22871),12467255481485),22871656594), ((((260467,261281),62),12470239192516),22933892183)), (((((260467,261281),22933),12470239192516),22933892183), ((((261281,262139),66),12473359475361),22999159414)), (((((261281,262139),22999),12473359475361),22999159414), ((((262139,263023),68),12476637916294),23067936959)), (((((262139,263023),23067),12476637916294),23067936959), ((((263023,263869),71),12480004499725),23138779803)),
    (((((263023,263869),23138),12480004499725),23138779803), ((((263869,264757),68),12483215786799),23206559503)), (((((263869,264757),23206),12483215786799),23206559503), ((((264757,265571),71),12486575443131),23277685429)), (((((264757,265571),23277),12486575443131),23277685429), ((((265571,266369),65),12489645243879),23342867414)), (((((265571,266369),23342),12489645243879),23342867414), ((((266369,267199),64),12492645584536),23406752654)),
    (((((266369,267199),23406),12492645584536),23406752654), ((((267199,267811),67),12495756718173),23473183456)), (((((267199,267811),23473),12495756718173),23473183456), ((((267811,268531),49),12498044526884),23522155592)), (((((267811,268531),23522),12498044526884),23522155592), ((((268531,269189),57),12500729382578),23579758407)), (((((268531,269189),23579),12500729382578),23579758407), ((((269189,269879),53),12503176754189),23632390175)),
    (((((269189,269879),23632),12503176754189),23632390175), ((((269879,270547),55),12505736729480),23687570492)), (((((269879,270547),23687),12505736729480),23687570492), ((((270547,271177),53),12508208854593),23740980690)), (((((270547,271177),23740),12508208854593),23740980690), ((((271177,271849),51),12510534763308),23791342924)), (((((271177,271849),23791),12510534763308),23791342924), ((((271849,272423),54),12513009784195),23845052333)),
    (((((271849,272423),23845),12513009784195),23845052333), ((((272423,273047),45),12515119024481),23890920718)), (((((272423,273047),23890),12515119024481),23890920718), ((((273047,273787),50),12517406960663),23940775847)), (((((273047,273787),23940),12517406960663),23940775847), ((((273787,274529),59),12520113450954),23999887121)), (((((273787,274529),23999),12520113450954),23999887121), ((((274529,275269),60),12522819921154),24059145344)),
    (((((274529,275269),24059),12522819921154),24059145344), ((((275269,275981),59),12525511820546),24118231105)), (((((275269,275981),24118),12525511820546),24118231105), ((((275981,276629),57),12528095041950),24175069219)), (((((275981,276629),24175),12528095041950),24175069219), ((((276629,277279),51),12530440277467),24226788116)), (((((276629,277279),24226),12530440277467),24226788116), ((((277279,278017),52),12532787238698),24278656927)),
    (((((277279,278017),24278),12532787238698),24278656927), ((((278017,278741),59),12535445282114),24337536217)), (((((278017,278741),24337),12535445282114),24337536217), ((((278741,279541),58),12538046054484),24395286441)), (((((278741,279541),24395),12538046054484),24395286441), ((((279541,280327),64),12540911991601),24459084932)), (((((279541,280327),24459),12540911991601),24459084932), ((((280327,281053),62),12543719798160),24521752772)),
    (((((280327,281053),24521),12543719798160),24521752772), ((((281053,281761),58),12546306282924),24579624364)), (((((281053,281761),24579),12546306282924),24579624364), ((((281761,282409),57),12548822213149),24636049649)), (((((281761,282409),24636),12548822213149),24636049649), ((((282409,283093),51),12551119394096),24687683228)), (((((282409,283093),24687),12551119394096),24687683228), ((((283093,283831),55),12553538484873),24742175099)),
    (((((283093,283831),24742),12553538484873),24742175099), ((((283831,284539),58),12556142009933),24800957199)), (((((283831,284539),24800),12556142009933),24800957199), ((((284539,285179),57),12558633346103),24857338343)), (((((284539,285179),24857),12558633346103),24857338343), ((((285179,285823),51),12560880072629),24908294737)), (((((285179,285823),24908),12560880072629),24908294737), ((((285823,286547),51),12563135757461),24959560420)),
    (((((285823,286547),24959),12563135757461),24959560420), ((((286547,287291),58),12565665590924),25017183533)), (((((286547,287291),25017),12565665590924),25017183533), ((((287291,288209),59),12568258658726),25076386375)), (((((287291,288209),25076),12568258658726),25076386375), ((((288209,289103),73),12571448930790),25149418233)), (((((288209,289103),25149),12571448930790),25149418233), ((((289103,289967),71),12574546045424),25220522979)),
    (((((289103,289967),25220),12574546045424),25220522979), ((((289967,290761),69),12577530142847),25289225046)), (((((289967,290761),25289),12577530142847),25289225046), ((((290761,291547),63),12580264643334),25352346624)), (((((290761,291547),25352),12580264643334),25352346624), ((((291547,292393),62),12582964247261),25414818723)), (((((291547,292393),25414),12582964247261),25414818723), ((((292393,293261),68),12585861807276),25482044729)),
    (((((292393,293261),25482),12585861807276),25482044729), ((((293261,294227),69),12588826017003),25551002868)), (((((293261,294227),25551),12588826017003),25551002868), ((((294227,295153),76),12592114597807),25627727544)), (((((294227,295153),25627),12592114597807),25627727544), ((((295153,296137),74),12595256885532),25701256438)), (((((295153,296137),25701),12595256885532),25701256438), ((((296137,297083),78),12598585204692),25779370744)),
    (((((296137,297083),25779),12598585204692),25779370744), ((((297083,298099),75),12601774580674),25854449019)), (((((297083,298099),25854),12601774580674),25854449019), ((((298099,299197),81),12605188665769),25935061643)), (((((298099,299197),25935),12605188665769),25935061643), ((((299197,300323),87),12608865239029),26022155901)), (((((299197,300323),26022),12608865239029),26022155901), ((((300323,301381),89),12612621581901),26111444820)),
    (((((300323,301381),26111),12612621581901),26111444820), ((((301381,302551),84),12616138264863),26195317330)), (((((301381,302551),26195),12616138264863),26195317330), ((((302551,303587),93),12620012878168),26288041422)), (((((302551,303587),26288),12620012878168),26288041422), ((((303587,304553),82),12623431245007),26370122117)), (((((303587,304553),26370),12623431245007),26370122117), ((((304553,305449),76),12626608147762),26446636831))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((229459,229963),20434),12343487382256),20434878614), true)) = (((((304553,305449),26446),12626608147762),26446636831), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 229459 229963 20434 12343487382256 20434878614 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 229963 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk6 :
    (2 ≤ 304553 ∧ 0 < 12626608147762 ∧ 304553 ≤ 305449 ∧ 26446 = ((Finset.range 305449).filter Nat.Prime).card ∧ Real.log (304553:ℝ) ≤ (12626608147762:ℝ)/1000000000000 ∧ (26446636831:ℝ)/1000000 ≤ liPV (304553:ℝ) ∧ 26446 * 1000000 + 1 ≤ 26446636831) →
    (∀ p : ℕ, 10201 ≤ p → p < 305449 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 378869 ∧ 0 < 12844953519718 ∧ 378869 ≤ 379777 ∧ 32280 = ((Finset.range 379777).filter Nat.Prime).card ∧ Real.log (378869:ℝ) ≤ (12844953519718:ℝ)/1000000000000 ∧ (32280173931:ℝ)/1000000 ≤ liPV (378869:ℝ) ∧ 32280 * 1000000 + 1 ≤ 32280173931)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 379777 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((304553,305449),26446),12626608147762),26446636831), ((((305449,306367),71),12629545845181),26517589821)), (((((305449,306367),26517),12629545845181),26517589821), ((((306367,307253),73),12632546749687),26590267870)), (((((306367,307253),26590),12632546749687),26590267870), ((((307253,308219),70),12635434532424),26660396133)), (((((307253,308219),26660),12635434532424),26660396133), ((((308219,309167),76),12638573589282),26736838284)),
    (((((308219,309167),26736),12638573589282),26736838284), ((((309167,310129),75),12641644604020),26811837620)), (((((309167,310129),26811),12641644604020),26811837620), ((((310129,311137),76),12644751360019),26887925947)), (((((310129,311137),26887),12644751360019),26887925947), ((((311137,312217),80),12647996349745),26967632570)), (((((311137,312217),26967),12647996349745),26967632570), ((((312217,313267),86),12651461479005),27053009870)),
    (((((312217,313267),27053),12651461479005),27053009870), ((((313267,314219),82),12654818882222),27135993202)), (((((313267,314219),27135),12654818882222),27135993202), ((((314219,315223),76),12657853215219),27211212427)), (((((314219,315223),27211),12657853215219),27211212427), ((((315223,316213),79),12661043345080),27290520762)), (((((315223,316213),27290),12661043345080),27290520762), ((((316213,317159),78),12664179057391),27368703671)),
    (((((316213,317159),27368),12664179057391),27368703671), ((((317159,318023),75),12667166245679),27443393727)), (((((317159,318023),27443),12667166245679),27443393727), ((((318023,318841),68),12669886727486),27511594227)), (((((318023,318841),27511),12669886727486),27511594227), ((((318841,319601),65),12672455566214),27576150207)), (((((318841,319601),27576),12672455566214),27576150207), ((((319601,320293),60),12674836363098),27636117157)),
    (((((319601,320293),27636),12674836363098),27636117157), ((((320293,321037),54),12676999222172),27690708858)), (((((320293,321037),27690),12676999222172),27690708858), ((((321037,321757),59),12679319401601),27749392447)), (((((321037,321757),27749),12679319401601),27749392447), ((((321757,322501),57),12681559622585),27806172806)), (((((321757,322501),27806),12681559622585),27806172806), ((((322501,323243),58),12683869257339),27864835319)),
    (((((322501,323243),27864),12683869257339),27864835319), ((((323243,324073),59),12686167382693),27923329511)), (((((323243,324073),27923),12686167382693),27923329511), ((((324073,324809),65),12688731819410),27988748479)), (((((324073,324809),27988),12688731819410),27988748479), ((((324809,325487),58),12691000337625),28046747507)), (((((324809,325487),28046),12691000337625),28046747507), ((((325487,326141),54),12693085542663),28100166797)),
    (((((325487,326141),28100),12693085542663),28100166797), ((((326141,326867),51),12695092823570),28151686832)), (((((326141,326867),28151),12695092823570),28151686832), ((((326867,327517),57),12697316380714),28208869268)), (((((326867,327517),28208),12697316380714),28208869268), ((((327517,328121),52),12699302982512),28260057177)), (((((327517,328121),28260),12699302982512),28260057177), ((((328121,328787),47),12701145463187),28307615388)),
    (((((328121,328787),28307),12701145463187),28307615388), ((((328787,329473),53),12703173145085),28360047412)), (((((328787,329473),28360),12703173145085),28360047412), ((((329473,330131),54),12705257428652),28414045231)), (((((329473,330131),28414),12705257428652),28414045231), ((((330131,330749),51),12707252565795),28465830743)), (((((330131,330749),28465),12707252565795),28465830743), ((((330749,331367),49),12709122799973),28514460803)),
    (((((330749,331367),28514),12709122799973),28514460803), ((((331367,331973),49),12710989542903),28563083714)), (((((331367,331973),28563),12710989542903),28563083714), ((((331973,332573),47),12712816660731),28610755564)), (((((331973,332573),28610),12712816660731),28610755564), ((((332573,333253),47),12714622405298),28657948672)), (((((332573,333253),28657),12714622405298),28657948672), ((((333253,333911),54),12716664981702),28711426100)),
    (((((333253,333911),28711),12716664981702),28711426100), ((((333911,334603),52),12718637510841),28763165208)), (((((333911,334603),28763),12718637510841),28763165208), ((((334603,335221),54),12720707774887),28817569117)), (((((334603,335221),28817),12720707774887),28817569117), ((((335221,335893),49),12722553036260),28866147791)), (((((335221,335893),28866),12722553036260),28866147791), ((((335893,336577),52),12724555677321),28918963215)),
    (((((335893,336577),28918),12724555677321),28918963215), ((((336577,337219),54),12726589969521),28972713245)), (((((336577,337219),28972),12726589969521),28972713245), ((((337219,337861),51),12728495591388),29023155026)), (((((337219,337861),29023),12728495591388),29023155026), ((((337861,338411),50),12730397588767),29073589263)), (((((337861,338411),29073),12730397588767),29073589263), ((((338411,339067),43),12732024153588),29116790177)),
    (((((338411,339067),29116),12732024153588),29116790177), ((((339067,339769),52),12733960748449),29168309875)), (((((339067,339769),29168),12733960748449),29168309875), ((((339769,340541),55),12736028995426),29223433566)), (((((339769,340541),29223),12736028995426),29223433566), ((((340541,341273),61),12738298549994),29284043597)), (((((340541,341273),29284),12738298549994),29284043597), ((((341273,341983),57),12740445763995),29341503250)),
    (((((341273,341983),29341),12740445763995),29341503250), ((((341983,342673),56),12742524048731),29397226733)), (((((341983,342673),29397),12742524048731),29397226733), ((((342673,343381),54),12744539660178),29451371842)), (((((342673,343381),29451),12744539660178),29451371842), ((((343381,344117),55),12746603638388),29506920541)), (((((343381,344117),29506),12746603638388),29506920541), ((((344117,344821),58),12748744736350),29564656556)),
    (((((344117,344821),29564),12748744736350),29564656556), ((((344821,345581),55),12750788462337),29619873247)), (((((344821,345581),29619),12750788462337),29619873247), ((((345581,346309),60),12752990079104),29679472251)), (((((345581,346309),29679),12752990079104),29679472251), ((((346309,347003),57),12755094460641),29736552187)), (((((346309,347003),29736),12755094460641),29736552187), ((((347003,347707),54),12757096445992),29790957544)),
    (((((347003,347707),29790),12757096445992),29790957544), ((((347707,348401),56),12759123191664),29846138126)), (((((347707,348401),29846),12759123191664),29846138126), ((((348401,349081),54),12761117135799),29900526322)), (((((348401,349081),29900),12761117135799),29900526322), ((((349081,349759),53),12763067007530),29953809116)), (((((349081,349759),29953),12763067007530),29953809116), ((((349759,350443),53),12765007366452),30006927100)),
    (((((349759,350443),30006),12765007366452),30006927100), ((((350443,351077),54),12766961089005),30060506982)), (((((350443,351077),30060),12766961089005),30060506982), ((((351077,351733),50),12768768593208),30110162891)), (((((351077,351733),30110),12768768593208),30110162891), ((((351733,352361),51),12770635385633),30161534484)), (((((351733,352361),30161),12770635385633),30161534484), ((((352361,352949),49),12772419238834),30210706359)),
    (((((352361,352949),30210),12772419238834),30210706359), ((((352949,353603),46),12774086591168),30256740048)), (((((352949,353603),30256),12774086591168),30256740048), ((((353603,354169),51),12775937835488),30307933732)), (((((353603,354169),30307),12775937835488),30307933732), ((((354169,354703),45),12777537220945),30352232987)), (((((354169,354703),30352),12777537220945),30352232987), ((((354703,355171),42),12779043840199),30394022611)),
    (((((354703,355171),30394),12779043840199),30394022611), ((((355171,355669),36),12780362384247),30430643177)), (((((355171,355669),30430),12780362384247),30430643177), ((((355669,356197),39),12781763543671),30469607069)), (((((355669,356197),30469),12781763543671),30469607069), ((((356197,356869),41),12783246969197),30510913522)), (((((356197,356869),30510),12783246969197),30510913522), ((((356869,357569),53),12785131788276),30563478445)),
    (((((356869,357569),30563),12785131788276),30563478445), ((((357569,358229),55),12787091371125),30618225341)), (((((357569,358229),30618),12787091371125),30618225341), ((((358229,358847),51),12788935467333),30669836167)), (((((358229,358847),30669),12788935467333),30669836167), ((((358847,359407),49),12790659134432),30718155927)), (((((358847,359407),30718),12790659134432),30718155927), ((((359407,360053),43),12792218471699),30761935205)),
    (((((359407,360053),30761),12792218471699),30761935205), ((((360053,360853),51),12794014263474),30812431106)), (((((360053,360853),30812),12794014263474),30812431106), ((((360853,361649),62),12796233693833),30874954916)), (((((360853,361649),30874),12796233693833),30874954916), ((((361649,362377),63),12798437148840),30937155356)), (((((361649,362377),30937),12798437148840),30937155356), ((((362377,363179),57),12800448127030),30994032826)),
    (((((362377,363179),30994),12800448127030),30994032826), ((((363179,363917),62),12802658846339),31056681465)), (((((363179,363917),31056),12802658846339),31056681465), ((((363917,364657),58),12804688840330),31114321165)), (((((363917,364657),31114),12804688840330),31114321165), ((((364657,365413),58),12806720206414),31172107905)), (((((364657,365413),31172),12806720206414),31172107905), ((((365413,366167),59),12808791241445),31231134633)),
    (((((365413,366167),31231),12808791241445),31231134633), ((((366167,366859),58),12810852534179),31289995710)), (((((366167,366859),31289),12810852534179),31289995710), ((((366859,367541),55),12812740598742),31344008426)), (((((366859,367541),31344),12812740598742),31344008426), ((((367541,368171),53),12814597897755),31397232832)), (((((367541,368171),31397),12814597897755),31397232832), ((((368171,368857),49),12816310524857),31446392224)),
    (((((368171,368857),31446),12816310524857),31446392224), ((((368857,369709),53),12818172055762),31499913876)), (((((368857,369709),31499),12818172055762),31499913876), ((((369709,370597),67),12820479230425),31566376021)), (((((369709,370597),31566),12820479230425),31566376021), ((((370597,371513),69),12822878239563),31635633713)), (((((370597,371513),31635),12822878239563),31635633713), ((((371513,372497),72),12825346877553),31707061647)),
    (((((371513,372497),31707),12825346877553),31707061647), ((((372497,373447),76),12827992004847),31783776794)), (((((372497,373447),31783),12827992004847),31783776794), ((((373447,374443),74),12830539114330),31857826228)), (((((373447,374443),31857),12830539114330),31857826228), ((((374443,375311),78),12833202609213),31935445450)), (((((374443,375311),31935),12833202609213),31935445450), ((((375311,376171),68),12835518036383),32003076392)),
    (((((375311,376171),32003),12835518036383),32003076392), ((((376171,377021),67),12837806848034),32070071991)), (((((376171,377021),32070),12837806848034),32070071991), ((((377021,377911),66),12840063909617),32136276849)), (((((377021,377911),32136),12840063909617),32136276849), ((((377911,378869),69),12842421738973),32205584773)), (((((377911,378869),32205),12842421738973),32205584773), ((((378869,379777),75),12844953519718),32280173931))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((304553,305449),26446),12626608147762),26446636831), true)) = (((((378869,379777),32280),12844953519718),32280173931), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 304553 305449 26446 12626608147762 26446636831 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 305449 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk7 :
    (2 ≤ 378869 ∧ 0 < 12844953519718 ∧ 378869 ≤ 379777 ∧ 32280 = ((Finset.range 379777).filter Nat.Prime).card ∧ Real.log (378869:ℝ) ≤ (12844953519718:ℝ)/1000000000000 ∧ (32280173931:ℝ)/1000000 ≤ liPV (378869:ℝ) ∧ 32280 * 1000000 + 1 ≤ 32280173931) →
    (∀ p : ℕ, 10201 ≤ p → p < 379777 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 476753 ∧ 0 < 13074761558825 ∧ 476753 ≤ 477769 ∧ 39830 = ((Finset.range 477769).filter Nat.Prime).card ∧ Real.log (476753:ℝ) ≤ (13074761558825:ℝ)/1000000000000 ∧ (39830669508:ℝ)/1000000 ≤ liPV (476753:ℝ) ∧ 39830 * 1000000 + 1 ≤ 39830669508)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 477769 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((378869,379777),32280),12844953519718),32280173931), ((((379777,380713),70),12847347259189),32350856575)), (((((379777,380713),32350),12847347259189),32350856575), ((((380713,381637),73),12849808831272),32423705092)), (((((380713,381637),32423),12849808831272),32423705092), ((((381637,382663),72),12852232915895),32495605984)), (((((381637,382663),32495),12852232915895),32495605984), ((((382663,383681),80),12854917727152),32575428119)),
    (((((382663,383681),32575),12854917727152),32575428119), ((((383681,384619),79),12857574499056),32654611406)), (((((383681,384619),32654),12857574499056),32654611406), ((((384619,385573),73),12860016254803),32727557575)), (((((384619,385573),32727),12860016254803),32727557575), ((((385573,386437),74),12862493560441),32801733840)), (((((385573,386437),32801),12862493560441),32801733840), ((((386437,387403),67),12864731874359),32868900033)),
    (((((386437,387403),32868),12864731874359),32868900033), ((((387403,388477),75),12867228515799),32943981748)), (((((387403,388477),32943),12867228515799),32943981748), ((((388477,389561),84),12869996986934),33027440613)), (((((388477,389561),33027),12869996986934),33027440613), ((((389561,390493),84),12872783485043),33111658385)), (((((389561,390493),33111),12872783485043),33111658385), ((((390493,391403),73),12875173064347),33184052469)),
    (((((390493,391403),33184),12875173064347),33184052469), ((((391403,392279),70),12877500740699),33254724733)), (((((391403,392279),33254),12877500740699),33254724733), ((((392279,393097),68),12879736342302),33322744442)), (((((392279,393097),33322),12879736342302),33322744442), ((((393097,393853),64),12881819421740),33386249916)), (((((393097,393853),33386),12881819421740),33386249916), ((((393853,394633),58),12883740764226),33444932896)),
    (((((393853,394633),33444),12883740764226),33444932896), ((((394633,395377),61),12885719240081),33505469664)), (((((394633,395377),33505),12885719240081),33505469664), ((((395377,396203),58),12887602761104),33563203776)), (((((395377,396203),33563),12887602761104),33563203776), ((((396203,397063),64),12889689727178),33627291182)), (((((396203,397063),33627),12889689727178),33627291182), ((((397063,397963),67),12891857979289),33694005555)),
    (((((397063,397963),33694),12891857979289),33694005555), ((((397963,398771),69),12894122057162),33763810921)), (((((397963,398771),33763),12894122057162),33763810921), ((((398771,399583),63),12896150338318),33826470198)), (((((398771,399583),33826),12896150338318),33826470198), ((((399583,400381),63),12898184524362),33889429752)), (((((399583,400381),33889),12898184524362),33889429752), ((((400381,401309),62),12900179614808),33951294133)),
    (((((400381,401309),33951),12900179614808),33951294133), ((((401309,402307),72),12902494725182),34023224652)), (((((401309,402307),34023),12902494725182),34023224652), ((((402307,403301),77),12904978499814),34100566579)), (((((402307,403301),34100),12904978499814),34100566579), ((((403301,404309),77),12907446202490),34177583742)), (((((403301,404309),34177),12907446202490),34177583742), ((((404309,405437),78),12909942458178),34255670636)),
    (((((404309,405437),34255),12909942458178),34255670636), ((((405437,406561),88),12912728518835),34343035711)), (((((405437,406561),34343),12912728518835),34343035711), ((((406561,407741),87),12915497000345),34430072259)), (((((406561,407741),34430),12915497000345),34430072259), ((((407741,408857),91),12918395190043),34521425104)), (((((407741,408857),34521),12918395190043),34521425104), ((((408857,409943),86),12921128482804),34607804390)),
    (((((408857,409943),34607),12921128482804),34607804390), ((((409943,411031),84),12923781146806),34691844136)), (((((409943,411031),34691),12923781146806),34691844136), ((((411031,412067),85),12926431658619),34776021379)), (((((411031,412067),34776),12926431658619),34776021379), ((((412067,413143),80),12928948978675),34856159425)), (((((412067,413143),34856),12928948978675),34856159425), ((((413143,414329),83),12931556801206),34939375108)),
    (((((413143,414329),34939),12931556801206),34939375108), ((((414329,415427),92),12934423365440),35031078556)), (((((414329,415427),35031),12934423365440),35031078556), ((((415427,416473),84),12937069928156),35115959611)), (((((415427,416473),35115),12937069928156),35115959611), ((((416473,417583),81),12939584654820),35196804671)), (((((416473,417583),35196),12939584654820),35196804671), ((((417583,418667),86),12942246348186),35282579114)),
    (((((417583,418667),35282),12942246348186),35282579114), ((((418667,419651),84),12944838875809),35366327425)), (((((418667,419651),35366),12944838875809),35366327425), ((((419651,420691),76),12947186434744),35442335374)), (((((419651,420691),35442),12947186434744),35442335374), ((((420691,421717),80),12949661618742),35522654017)), (((((420691,421717),35522),12949661618742),35522654017), ((((421717,422857),79),12952097494260),35601876424)),
    (((((421717,422857),35601),12952097494260),35601876424), ((((422857,423869),88),12954797081741),35689883870)), (((((422857,423869),35689),12954797081741),35689883870), ((((423869,424849),78),12957187466555),35767994434)), (((((423869,424849),35767),12957187466555),35767994434), ((((424849,425869),76),12959496833009),35843621382)), (((((424849,425869),35843),12959496833009),35843621382), ((((425869,426973),79),12961894808585),35922320849)),
    (((((425869,426973),35922),12961894808585),35922320849), ((((426973,428041),85),12964483800736),36007485063)), (((((426973,428041),36007),12964483800736),36007485063), ((((428041,429227),82),12966982006754),36089856021)), (((((428041,429227),36089),12966982006754),36089856021), ((((429227,430319),92),12969748937897),36181309319)), (((((429227,430319),36181),12969748937897),36181309319), ((((430319,431339),84),12972289815506),36265496984)),
    (((((430319,431339),36265),12972289815506),36265496984), ((((431339,432301),79),12974657345270),36344118939)), (((((431339,432301),36344),12974657345270),36344118939), ((((432301,433207),74),12976885126293),36418257105)), (((((432301,433207),36418),12976885126293),36418257105), ((((433207,434111),70),12978978695234),36488067912)), (((((433207,434111),36488),12978978695234),36488067912), ((((434111,434927),69),12981063283194),36557713400)),
    (((((434111,434927),36557),12981063283194),36557713400), ((((434927,435649),63),12982941222345),36620569646)), (((((434927,435649),36620),12982941222345),36620569646), ((((435649,436427),56),12984599894688),36676177525)), (((((435649,436427),36676),12984599894688),36676177525), ((((436427,437219),60),12986384143327),36736090536)), (((((436427,437219),36736),12986384143327),36736090536), ((((437219,438131),61),12988197235172),36797073226)),
    (((((437219,438131),36797),12988197235172),36797073226), ((((438131,439009),70),12990280973866),36867285183)), (((((438131,439009),36867),12990280973866),36867285183), ((((439009,439919),67),12992282935459),36934868960)), (((((439009,439919),36934),12992282935459),36934868960), ((((439919,440807),70),12994353640518),37004904949)), (((((439919,440807),37004),12994353640518),37004904949), ((((440807,441713),69),12996370159398),37073237013)),
    (((((440807,441713),37073),12996370159398),37073237013), ((((441713,442579),69),12998423371384),37142943272)), (((((441713,442579),37142),12998423371384),37142943272), ((((442579,443347),67),13000382001065),37209561711)), (((((442579,443347),37209),13000382001065),37209561711), ((((443347,444043),59),13002115780622),37268632954)), (((((443347,444043),37268),13002115780622),37268632954), ((((444043,444701),54),13003684426075),37322159470)),
    (((((444043,444701),37322),13003684426075),37322159470), ((((444701,445363),50),13005165167709),37372757629)), (((((444701,445363),37372),13005165167709),37372757629), ((((445363,446129),51),13006652701467),37423657566)), (((((445363,446129),37423),13006652701467),37423657566), ((((446129,446983),59),13008371169362),37482546609)), (((((446129,446983),37482),13008371169362),37482546609), ((((446983,447883),66),13010283584070),37548191810)),
    (((((446983,447883),37548),13010283584070),37548191810), ((((447883,448879),69),13012295059097),37617362503)), (((((447883,448879),37617),13012295059097),37617362503), ((((448879,449821),76),13014516385186),37693898953)), (((((448879,449821),37693),13014516385186),37693898953), ((((449821,450677),73),13016612747371),37766273831)), (((((449821,450677),37766),13016612747371),37766273831), ((((450677,451523),66),13018513918190),37832031139)),
    (((((450677,451523),37832),13018513918190),37832031139), ((((451523,452363),65),13020389334395),37897010828)), (((((451523,452363),37897),13020389334395),37897010828), ((((452363,453317),64),13022247976400),37961520417)), (((((452363,453317),37961),13022247976400),37961520417), ((((453317,454331),73),13024354681540),38034773724)), (((((453317,454331),38034),13024354681540),38034773724), ((((454331,455381),78),13026589028832),38112621182)),
    (((((454331,455381),38112),13026589028832),38112621182), ((((455381,456451),81),13028897452751),38193218400)), (((((455381,456451),38193),13028897452751),38193218400), ((((456451,457411),82),13031244377393),38275336131)), (((((456451,457411),38275),13031244377393),38275336131), ((((457411,458531),73),13033345351842),38348999281)), (((((457411,458531),38348),13033345351842),38348999281), ((((458531,459611),86),13035790922769),38434924632)),
    (((((458531,459611),38434),13035790922769),38434924632), ((((459611,460829),83),13038143501133),38517765974)), (((((459611,460829),38517),13038143501133),38517765974), ((((460829,462109),94),13040790063032),38611174687)), (((((460829,462109),38611),13040790063032),38611174687), ((((462109,463453),98),13043563815610),38709317795)), (((((462109,463453),38709),13043563815610),38709317795), ((((463453,464747),103),13046467999130),38812345630)),
    (((((463453,464747),38812),13046467999130),38812345630), ((((464747,465947),99),13049256193153),38911518948)), (((((464747,465947),38911),13049256193153),38911518948), ((((465947,467293),92),13051834915420),39003469113)), (((((465947,467293),39003),13051834915420),39003469113), ((((467293,468499),103),13054719491611),39106584961)), (((((467293,468499),39106),13054719491611),39106584961), ((((468499,469687),92),13057296988904),39198956212)),
    (((((468499,469687),39198),13057296988904),39198956212), ((((469687,470749),91),13059829537120),39289930985)), (((((469687,470749),39289),13059829537120),39289930985), ((((470749,471791),82),13062088064984),39371242004)), (((((470749,471791),39371),13062088064984),39371242004), ((((471791,472847),80),13064299112638),39451008094)), (((((471791,472847),39451),13064299112638),39451008094), ((((472847,473929),80),13066534890668),39531832141)),
    (((((472847,473929),39531),13066534890668),39531832141), ((((473929,474941),83),13068820543188),39614631846)), (((((473929,474941),39614),13068820543188),39614631846), ((((474941,475877),78),13070953607542),39692061733)), (((((474941,475877),39692),13070953607542),39692061733), ((((475877,476753),71),13072922439232),39763665492)), (((((475877,476753),39763),13072922439232),39763665492), ((((476753,477769),67),13074761558825),39830669508))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((378869,379777),32280),12844953519718),32280173931), true)) = (((((476753,477769),39830),13074761558825),39830669508), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 378869 379777 32280 12844953519718 32280173931 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 379777 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk8 :
    (2 ≤ 476753 ∧ 0 < 13074761558825 ∧ 476753 ≤ 477769 ∧ 39830 = ((Finset.range 477769).filter Nat.Prime).card ∧ Real.log (476753:ℝ) ≤ (13074761558825:ℝ)/1000000000000 ∧ (39830669508:ℝ)/1000000 ≤ liPV (476753:ℝ) ∧ 39830 * 1000000 + 1 ≤ 39830669508) →
    (∀ p : ℕ, 10201 ≤ p → p < 477769 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 574279 ∧ 0 < 13260878363182 ∧ 574279 ≤ 575431 ∧ 47235 = ((Finset.range 575431).filter Nat.Prime).card ∧ Real.log (574279:ℝ) ≤ (13260878363182:ℝ)/1000000000000 ∧ (47235558929:ℝ)/1000000 ≤ liPV (574279:ℝ) ∧ 47235 * 1000000 + 1 ≤ 47235558929)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 575431 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((476753,477769),39830),13074761558825),39830669508), ((((477769,478741),78),13076890373848),39908370136)), (((((477769,478741),39908),13076890373848),39908370136), ((((478741,479701),74),13078922763133),39982693950)), (((((478741,479701),39982),13078922763133),39982693950), ((((479701,480583),74),13080926014918),40056088862)), (((((479701,480583),40056),13080926014918),40056088862), ((((480583,481501),67),13082762972006),40123510541)),
    (((((480583,481501),40123),13082762972006),40123510541), ((((481501,482413),70),13084671329864),40193674081)), (((((481501,482413),40193),13084671329864),40193674081), ((((482413,483323),70),13086563615430),40263368913)), (((((482413,483323),40263),13086563615430),40263368913), ((((483323,484193),69),13088448189002),40332900871)), (((((483323,484193),40332),13088448189002),40332900871), ((((484193,485209),67),13090246609362),40399367128)),
    (((((484193,485209),40399),13090246609362),40399367128), ((((485209,486389),77),13092342747755),40476975945)), (((((485209,486389),40476),13092342747755),40476975945), ((((486389,487489),91),13094771737080),40567096591)), (((((486389,487489),40567),13094771737080),40567096591), ((((487489,488539),84),13097030747904),40651092327)), (((((487489,488539),40651),13097030747904),40651092327), ((((488539,489557),80),13099182326360),40731256576)),
    (((((488539,489557),40731),13099182326360),40731256576), ((((489557,490549),77),13101263922380),40808965168)), (((((489557,490549),40808),13101263922380),40808965168), ((((490549,491531),76),13103288193921),40884677196)), (((((490549,491531),40884),13103288193921),40884677196), ((((491531,492617),75),13105288031673),40959614491)), (((((491531,492617),40959),13105288031673),40959614491), ((((492617,493657),83),13107495017705),41042474817)),
    (((((492617,493657),41042),13107495017705),41042474817), ((((493657,494671),79),13109603965905),41121812343)), (((((493657,494671),41121),13109603965905),41121812343), ((((494671,495589),78),13111655916996),41199154156)), (((((494671,495589),41199),13111655916996),41199154156), ((((495589,496481),70),13113509976062),41269163240)), (((((495589,496481),41269),13113509976062),41269163240), ((((496481,497449),68),13115308236754),41337180023)),
    (((((496481,497449),41337),13115308236754),41337180023), ((((497449,498403),73),13117256060662),41410981417)), (((((497449,498403),41410),13117256060662),41410981417), ((((498403,499321),73),13119172008603),41483704724)), (((((498403,499321),41483),13119172008603),41483704724), ((((499321,500197),70),13121012197395),41553673739)), (((((499321,500197),41553),13121012197395),41553673739), ((((500197,501029),67),13122765042719),41620432416)),
    (((((500197,501029),41620),13122765042719),41620432416), ((((501029,501889),63),13124427005539),41683829669)), (((((501029,501889),41683),13124427005539),41683829669), ((((501889,502841),66),13126142001606),41749352053)), (((((501889,502841),41749),13126142001606),41749352053), ((((502841,503857),72),13128037038655),41821873834)), (((((502841,503857),41821),13128037038655),41821873834), ((((503857,504893),78),13130055519565),41899259493)),
    (((((503857,504893),41899),13130055519565),41899259493), ((((504893,505777),79),13132109547555),41978156255)), (((((504893,505777),41978),13132109547555),41978156255), ((((505777,506699),67),13133858882605),42045467683)), (((((505777,506699),42045),13133858882605),42045467683), ((((506699,507673),70),13135680160852),42115663046)), (((((506699,507673),42115),13135680160852),42115663046), ((((507673,508637),74),13137600561458),42189806806)),
    (((((507673,508637),42189),13137600561458),42189806806), ((((508637,509659),74),13139497621000),42263178675)), (((((508637,509659),42263),13139497621000),42263178675), ((((509659,510617),77),13141504896578),42340953478)), (((((509659,510617),42340),13141504896578),42340953478), ((((510617,511573),73),13143382820363),42413847068)), (((((510617,511573),42413),13143382820363),42413847068), ((((511573,512657),73),13145253314657),42486578107)),
    (((((511573,512657),42486),13145253314657),42486578107), ((((512657,513691),83),13147370027520),42569034686)), (((((512657,513691),42569),13147370027520),42569034686), ((((513691,514681),78),13149384939329),42647675560)), (((((513691,514681),42647),13149384939329),42647675560), ((((514681,515777),75),13151310313237),42722958734)), (((((514681,515777),42722),13151310313237),42722958734), ((((515777,516811),84),13153437523500),42806289689)),
    (((((515777,516811),42806),13153437523500),42806289689), ((((516811,517639),78),13155440259051),42884894326)), (((((516811,517639),42884),13155440259051),42884894326), ((((517639,518521),63),13157041110090),42947830233)), (((((517639,518521),42947),13157041110090),42947830233), ((((518521,519391),67),13158743550282),43014862240)), (((((518521,519391),43014),13158743550282),43014862240), ((((519391,520309),66),13160419993382),43080973758)),
    (((((519391,520309),43080),13160419993382),43080973758), ((((520309,521179),70),13162185887853),43150723685)), (((((520309,521179),43150),13162185887853),43150723685), ((((521179,521999),66),13163856574801),43216817929)), (((((521179,521999),43216),13163856574801),43216817929), ((((521999,522787),63),13165428694172),43279105981)), (((((521999,522787),43279),13165428694172),43279105981), ((((522787,523639),59),13166937137338),43338956277)),
    (((((522787,523639),43338),13166937137338),43338956277), ((((523639,524507),65),13168565537607),43403659802)), (((((523639,524507),43403),13168565537607),43403659802), ((((524507,525377),66),13170221795800),43469570196)), (((((524507,525377),43469),13170221795800),43469570196), ((((525377,526189),66),13171879122135),43535624148)), (((((525377,526189),43535),13171879122135),43535624148), ((((526189,526931),62),13173423485804),43597267011)),
    (((((526189,526931),43597),13173423485804),43597267011), ((((526931,527671),56),13174832632196),43653589520)), (((((526931,527671),43653),13174832632196),43653589520), ((((527671,528469),56),13176236005455),43709754221)), (((((527671,528469),43709),13176236005455),43709754221), ((((528469,529271),61),13177747169038),43770314322)), (((((528469,529271),43770),13177747169038),43770314322), ((((529271,530087),61),13179263610045),43831170991)),
    (((((529271,530087),43831),13179263610045),43831170991), ((((530087,530843),62),13180804166048),43893082815)), (((((530087,530843),43893),13180804166048),43893082815), ((((530843,531673),57),13182229331006),43950435847)), (((((530843,531673),43950),13182229331006),43950435847), ((((531673,532523),63),13183791660741),44013395665)), (((((531673,532523),44013),13183791660741),44013395665), ((((532523,533303),64),13185389111178),44077864861)),
    (((((532523,533303),44077),13185389111178),44077864861), ((((533303,534101),60),13186852764984),44137017962)), (((((533303,534101),44137),13186852764984),44137017962), ((((534101,534971),60),13188347981697),44197529346)), (((((534101,534971),44197),13188347981697),44197529346), ((((534971,535943),66),13189975561867),44263492593)), (((((534971,535943),44263),13189975561867),44263492593), ((((535943,536791),74),13191790834184),44337179844)),
    (((((535943,536791),44337),13191790834184),44337179844), ((((536791,537679),64),13193371841551),44401458389)), (((((536791,537679),44401),13193371841551),44401458389), ((((537679,538561),67),13195024749876),44468760692)), (((((537679,538561),44468),13195024749876),44468760692), ((((538561,539447),67),13196663789866),44535599912)), (((((538561,539447),44535),13196663789866),44535599912), ((((539447,540389),67),13198307562827),44602733907)),
    (((((539447,540389),44602),13198307562827),44602733907), ((((540389,541391),72),13200052272655),44674101971)), (((((540389,541391),44674),13200052272655),44674101971), ((((541391,542293),76),13201904775546),44750005428)), (((((541391,542293),44750),13201904775546),44750005428), ((((542293,543233),68),13203569467855),44818324589)), (((((542293,543233),44818),13203569467855),44818324589), ((((543233,544109),71),13205301347583),44889512784)),
    (((((543233,544109),44889),13205301347583),44889512784), ((((544109,545089),66),13206912616514),44955845726)), (((((544109,545089),44955),13206912616514),44955845726), ((((545089,546137),75),13208712106169),45030044230)), (((((545089,546137),45030),13208712106169),45030044230), ((((546137,547273),79),13210632882113),45109380027)), (((((546137,547273),45109),13210632882113),45109380027), ((((547273,548407),86),13212710785941),45195364594)),
    (((((547273,548407),45195),13212710785941),45195364594), ((((548407,549503),86),13214780734116),45281184308)), (((((548407,549503),45281),13214780734116),45281184308), ((((549503,550577),83),13216777255447),45364115469)), (((((549503,550577),45364),13216777255447),45364115469), ((((550577,551597),81),13218729841339),45445369813)), (((((550577,551597),45445),13218729841339),45445369813), ((((551597,552677),77),13220580729300),45522527643)),
    (((((551597,552677),45522),13220580729300),45522527643), ((((552677,553699),82),13222536766202),45604212406)), (((((552677,553699),45604),13222536766202),45604212406), ((((553699,554759),77),13224384239924),45681499279)), (((((553699,554759),45681),13224384239924),45681499279), ((((554759,555931),80),13226296807339),45761648437)), (((((554759,555931),45761),13226296807339),45761648437), ((((555931,556981),89),13228407207970),45850252707)),
    (((((555931,556981),45850),13228407207970),45850252707), ((((556981,558113),79),13230294150180),45929621675)), (((((556981,558113),45929),13230294150180),45929621675), ((((558113,559277),86),13232324472991),46015176314)), (((((558113,559277),46015),13232324472991),46015176314), ((((559277,560297),88),13234407900307),46103135784)), (((((559277,560297),46103),13234407900307),46103135784), ((((560297,561343),77),13236230022444),46180202299)),
    (((((560297,561343),46180),13236230022444),46180202299), ((((561343,562519),79),13238095149055),46259222248)), (((((561343,562519),46259),13238095149055),46259222248), ((((562519,563663),89),13240187933459),46348049750)), (((((562519,563663),46348),13240187933459),46348049750), ((((563663,564881),86),13242219577362),46434446720)), (((((563663,564881),46434),13242219577362),46434446720), ((((564881,566047),92),13244378111680),46526417752)),
    (((((564881,566047),46526),13244378111680),46526417752), ((((566047,567319),88),13246440135817),46614448244)), (((((566047,567319),46614),13246440135817),46614448244), ((((567319,568609),96),13248684777951),46710465897)), (((((567319,568609),46710),13248684777951),46710465897), ((((568609,569843),97),13250956049650),46807825695)), (((((568609,569843),46807),13250956049650),46807825695), ((((569843,570959),93),13253123906507),46900943424)),
    (((((569843,570959),46900),13253123906507),46900943424), ((((570959,572093),85),13255080425445),46985143763)), (((((570959,572093),46985),13255080425445),46985143763), ((((572093,573163),85),13257064587802),47070689455)), (((((572093,573163),47070),13257064587802),47070689455), ((((573163,574279),81),13258933166205),47151395443)), (((((573163,574279),47151),13258933166205),47151395443), ((((574279,575431),84),13260878363182),47235558929))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((476753,477769),39830),13074761558825),39830669508), true)) = (((((574279,575431),47235),13260878363182),47235558929), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 476753 477769 39830 13074761558825 39830669508 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 477769 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk9 :
    (2 ≤ 574279 ∧ 0 < 13260878363182 ∧ 574279 ≤ 575431 ∧ 47235 = ((Finset.range 575431).filter Nat.Prime).card ∧ Real.log (574279:ℝ) ≤ (13260878363182:ℝ)/1000000000000 ∧ (47235558929:ℝ)/1000000 ≤ liPV (574279:ℝ) ∧ 47235 * 1000000 + 1 ≤ 47235558929) →
    (∀ p : ℕ, 10201 ≤ p → p < 575431 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 681311 ∧ 0 < 13431781905883 ∧ 681311 ≤ 682483 ∧ 55253 = ((Finset.range 682483).filter Nat.Prime).card ∧ Real.log (681311:ℝ) ≤ (13431781905883:ℝ)/1000000000000 ∧ (55253789065:ℝ)/1000000 ≤ liPV (681311:ℝ) ∧ 55253 * 1000000 + 1 ≤ 55253789065)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 682483 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((574279,575431),47235),13260878363182),47235558929), ((((575431,576533),87),13262882347471),47322424430)), (((((575431,576533),47322),13262882347471),47322424430), ((((576533,577589),83),13264795602293),47405507457)), (((((576533,577589),47405),13264795602293),47405507457), ((((577589,578659),80),13266625565325),47485111177)), (((((577589,578659),47485),13266625565325),47485111177), ((((578659,579707),80),13268476379870),47565759061)),
    (((((578659,579707),47565),13268476379870),47565759061), ((((579707,580793),79),13270285825742),47644737870)), (((((579707,580793),47644),13270285825742),47644737870), ((((580793,581821),82),13272157433359),47726569063)), (((((580793,581821),47726),13272157433359),47726569063), ((((581821,582887),78),13273925862554),47804019277)), (((((581821,582887),47804),13273925862554),47804019277), ((((582887,583903),80),13275756364792),47884321549)),
    (((((582887,583903),47884),13275756364792),47884321549), ((((583903,584981),76),13277497895417),47960847003)), (((((583903,584981),47960),13277497895417),47960847003), ((((584981,585989),82),13279342390351),48042031353)), (((((584981,585989),48042),13279342390351),48042031353), ((((585989,586939),75),13281064040353),48117933800)), (((((585989,586939),48117),13281064040353),48117933800), ((((586939,587753),72),13282683918486),48189459846)),
    (((((586939,587753),48189),13282683918486),48189459846), ((((587753,588521),61),13284069813907),48250739441)), (((((587753,588521),48250),13284069813907),48250739441), ((((588521,589349),58),13285375632297),48308550204)), (((((588521,589349),48308),13285375632297),48308550204), ((((589349,590263),62),13286781560180),48370871072)), (((((589349,590263),48370),13286781560180),48370871072), ((((590263,591271),69),13288331222585),48439657229)),
    (((((590263,591271),48439),13288331222585),48439657229), ((((591271,592351),76),13290037479445),48515508379)), (((((591271,592351),48515),13290037479445),48515508379), ((((592351,593297),81),13291862386894),48596766672)), (((((592351,593297),48596),13291862386894),48596766672), ((((593297,594287),71),13293458139095),48667933761)), (((((593297,594287),48667),13293458139095),48667933761), ((((594287,595181),75),13295125389970),48742401807)),
    (((((594287,595181),48742),13295125389970),48742401807), ((((595181,596083),67),13296628583280),48809640692)), (((((595181,596083),48809),13296628583280),48809640692), ((((596083,596977),68),13298142941431),48877473569)), (((((596083,596977),48877),13298142941431),48877473569), ((((596977,597859),67),13299641609007),48944697208)), (((((596977,597859),48944),13299641609007),48944697208), ((((597859,598853),67),13301117962518),49011011099)),
    (((((597859,598853),49011),13301117962518),49011011099), ((((598853,599843),74),13302779181309),49085736987)), (((((598853,599843),49085),13302779181309),49085736987), ((((599843,600857),75),13304430976638),49160152901)), (((((599843,600857),49160),13304430976638),49160152901), ((((600857,601849),76),13306119991784),49236363268)), (((((600857,601849),49236),13306119991784),49236363268), ((((601849,602753),74),13307769605616),49310910802)),
    (((((601849,602753),49310),13307769605616),49310910802), ((((602753,603739),68),13309270516575),49378837208)), (((((602753,603739),49378),13309270516575),49378837208), ((((603739,604697),74),13310905007681),49452916353)), (((((603739,604697),49452),13310905007681),49452916353), ((((604697,605599),72),13312490528474),49524883126)), (((((604697,605599),49524),13312490528474),49524883126), ((((605599,606569),68),13313981073215),49592635245)),
    (((((605599,606569),49592),13313981073215),49592635245), ((((606569,607423),73),13315581511783),49665486605)), (((((606569,607423),49665),13315581511783),49665486605), ((((607423,608371),64),13316988440564),49729618602)), (((((607423,608371),49729),13316988440564),49729618602), ((((608371,609253),71),13318547915597),49800801695)), (((((608371,609253),49800),13318547915597),49800801695), ((((609253,610187),67),13319996638940),49867021525)),
    (((((609253,610187),49867),13319996638940),49867021525), ((((610187,611057),70),13321528489928),49937137626)), (((((610187,611057),49937),13321528489928),49937137626), ((((611057,611977),65),13322953266875),50002441951)), (((((611057,611977),50002),13322953266875),50002441951), ((((611977,612853),69),13324457722475),50071491806)), (((((611977,612853),50071),13324457722475),50071491806), ((((612853,613673),66),13325888125308),50137232037)),
    (((((612853,613673),50137),13325888125308),50137232037), ((((613673,614611),61),13327225235363),50198763306)), (((((613673,614611),50198),13327225235363),50198763306), ((((614611,615509),71),13328752569732),50269141511)), (((((614611,615509),50269),13328752569732),50269141511), ((((615509,616361),67),13330212590155),50336510963)), (((((615509,616361),50336),13330212590155),50336510963), ((((616361,617119),64),13331595853222),50400422603)),
    (((((616361,617119),50400),13331595853222),50400422603), ((((617119,617791),57),13332824896412),50457277388)), (((((617119,617791),50457),13332824896412),50457277388), ((((617791,618547),50),13333913234943),50507677250)), (((((617791,618547),50507),13333913234943),50507677250), ((((618547,619309),57),13335136201633),50564372181)), (((((618547,619309),50564),13335136201633),50564372181), ((((619309,620171),57),13336367362766),50621511814)),
    (((((619309,620171),50621),13336367362766),50621511814), ((((620171,620957),65),13337758268856),50686143732)), (((((620171,620957),50686),13337758268856),50686143732), ((((620957,621779),59),13339024858775),50745071373)), (((((620957,621779),50745),13339024858775),50745071373), ((((621779,622607),61),13340347746534),50806692009)), (((((621779,622607),50806),13340347746534),50806692009), ((((622607,623531),62),13341678523517),50868756257)),
    (((((622607,623531),50868),13341678523517),50868756257), ((((623531,624391),70),13343161505612),50938009057)), (((((623531,624391),50938),13343161505612),50938009057), ((((624391,625231),64),13344539797104),51002458216)), (((((624391,625231),51002),13344539797104),51002458216), ((((625231,626177),63),13345884203857),51065402135)), (((((625231,626177),51065),13345884203857),51065402135), ((((626177,627139),71),13347396101147),51136281392)),
    (((((626177,627139),51136),13347396101147),51136281392), ((((627139,628189),72),13348931229065),51208351226)), (((((627139,628189),51208),13348931229065),51208351226), ((((628189,629371),79),13350604099019),51287004274)), (((((628189,629371),51287),13350604099019),51287004274), ((((629371,630559),88),13352483930361),51375533353)), (((((629371,630559),51375),13352483930361),51375533353), ((((630559,631723),89),13354369749978),51464499272)),
    (((((630559,631723),51464),13354369749978),51464499272), ((((631723,632813),87),13356214029359),51551655727)), (((((631723,632813),51551),13356214029359),51551655727), ((((632813,633961),82),13357937982291),51633260407)), (((((632813,633961),51633),13357937982291),51633260407), ((((633961,635021),86),13359750460787),51719195978)), (((((633961,635021),51719),13359750460787),51719195978), ((((635021,636043),79),13361421091653),51798533811)),
    (((((635021,636043),51798),13361421091653),51798533811), ((((636043,637129),77),13363029193562),51875018073)), (((((636043,637129),51875),13363029193562),51875018073), ((((637129,638179),81),13364735169291),51956281878)), (((((637129,638179),51956),13364735169291),51956281878), ((((638179,639491),78),13366381830708),52034842001)), (((((638179,639491),52034),13366381830708),52034842001), ((((639491,640777),98),13368435569882),52132991156)),
    (((((639491,640777),52132),13368435569882),52132991156), ((((640777,642121),97),13370444524938),52229180665)), (((((640777,642121),52229),13370444524938),52229180665), ((((642121,643583),100),13372539781920),52329692997)), (((((642121,643583),52329),13372539781920),52329692997), ((((643583,644909),110),13374814023325),52439012210)), (((((643583,644909),52439),13374814023325),52439012210), ((((644909,646237),99),13376872244054),52538146138)),
    (((((644909,646237),52538),13376872244054),52538146138), ((((646237,647551),99),13378929332055),52637414318)), (((((646237,647551),52637),13378929332055),52637414318), ((((647551,648863),98),13380960577445),52735620990)), (((((647551,648863),52735),13380960577445),52735620990), ((((648863,650059),98),13382984622930),52833663327)), (((((648863,650059),52833),13382984622930),52833663327), ((((650059,651397),90),13384826150506),52923024381)),
    (((((650059,651397),52923),13384826150506),52923024381), ((((651397,652699),99),13386882309877),53022980637)), (((((651397,652699),53022),13386882309877),53022980637), ((((652699,654001),98),13388879096059),53120232764)), (((((652699,654001),53120),13388879096059),53120232764), ((((654001,655243),97),13390871903030),53217470403)), (((((654001,655243),53217),13390871903030),53217470403), ((((655243,656597),93),13392769181728),53310213573)),
    (((((655243,656597),53310),13392769181728),53310213573), ((((656597,657983),101),13394833458598),53411305103)), (((((656597,657983),53411),13394833458598),53411305103), ((((657983,659353),103),13396942117664),53514769679)), (((((657983,659353),53514),13396942117664),53514769679), ((((659353,660619),103),13399022073724),53617023873)), (((((659353,660619),53617),13399022073724),53617023873), ((((660619,661939),94),13400940296825),53711501609)),
    (((((660619,661939),53711),13400940296825),53711501609), ((((661939,663263),98),13402936429232),53809994815)), (((((661939,663263),53809),13402936429232),53809994815), ((((663263,664561),99),13404934615839),53908771765)), (((((663263,664561),53908),13404934615839),53908771765), ((((664561,665761),97),13406889694851),54005594709)), (((((664561,665761),54005),13406889694851),54005594709), ((((665761,667013),90),13408693769847),54095094899)),
    (((((665761,667013),54095),13408693769847),54095094899), ((((667013,668303),93),13410572558556),54188460607)), (((((667013,668303),54188),13410572558556),54188460607), ((((668303,669679),96),13412504686089),54284646430)), (((((668303,669679),54284),13412504686089),54284646430), ((((669679,671039),103),13414561515686),54387229385)), (((((669679,671039),54387),13414561515686),54387229385), ((((671039,672311),101),13416590280080),54488604076)),
    (((((671039,672311),54488),13416590280080),54488604076), ((((672311,673553),95),13418484053681),54583405370)), (((((672311,673553),54583),13418484053681),54583405370), ((((673553,674851),92),13420329708748),54675957888)), (((((673553,674851),54675),13420329708748),54675957888), ((((674851,676111),97),13422254948371),54772669878)), (((((674851,676111),54772),13422254948371),54772669878), ((((676111,677461),94),13424120286357),54866537291)),
    (((((676111,677461),54866),13424120286357),54866537291), ((((677461,678829),101),13426115009137),54967095059)), (((((677461,678829),54967),13426115009137),54967095059), ((((678829,680081),101),13428132277520),55068978374)), (((((678829,680081),55068),13428132277520),55068978374), ((((680081,681311),94),13429974931349),55162209061)), (((((680081,681311),55162),13429974931349),55162209061), ((((681311,682483),91),13431781905883),55253789065))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((574279,575431),47235),13260878363182),47235558929), true)) = (((((681311,682483),55253),13431781905883),55253789065), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 574279 575431 47235 13260878363182 47235558929 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 575431 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk10 :
    (2 ≤ 681311 ∧ 0 < 13431781905883 ∧ 681311 ≤ 682483 ∧ 55253 = ((Finset.range 682483).filter Nat.Prime).card ∧ Real.log (681311:ℝ) ≤ (13431781905883:ℝ)/1000000000000 ∧ (55253789065:ℝ)/1000000 ≤ liPV (681311:ℝ) ∧ 55253 * 1000000 + 1 ≤ 55253789065) →
    (∀ p : ℕ, 10201 ≤ p → p < 682483 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 805153 ∧ 0 < 13598795344459 ∧ 805153 ≤ 806203 ∧ 64415 = ((Finset.range 806203).filter Nat.Prime).card ∧ Real.log (805153:ℝ) ≤ (13598795344459:ℝ)/1000000000000 ∧ (64415434363:ℝ)/1000000 ≤ liPV (805153:ℝ) ∧ 64415 * 1000000 + 1 ≤ 64415434363)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 806203 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((681311,682483),55253),13431781905883),55253789065), ((((682483,683807),88),13433500640957),55341039211)), (((((682483,683807),55341),13433500640957),55341039211), ((((683807,685073),98),13435438736702),55439591659)), (((((683807,685073),55439),13435438736702),55439591659), ((((685073,686333),94),13437288424569),55533813573)), (((((685073,686333),55533),13437288424569),55533813573), ((((686333,687521),94),13439125955333),55627576072)),
    (((((686333,687521),55627),13439125955333),55627576072), ((((687521,688729),88),13440855397179),55715968984)), (((((687521,688729),55715),13440855397179),55715968984), ((((688729,689903),90),13442610892638),55805838340)), (((((688729,689903),55805),13442610892638),55805838340), ((((689903,691241),88),13444314030656),55893167026)), (((((689903,691241),55893),13444314030656),55893167026), ((((691241,692453),99),13446251555522),55992681473)),
    (((((691241,692453),55992),13446251555522),55992681473), ((((692453,693701),90),13448003388388),56082812239)), (((((692453,693701),56082),13448003388388),56082812239), ((((693701,694957),93),13449804054606),56175607899)), (((((693701,694957),56175),13449804054606),56175607899), ((((694957,696181),93),13451612995822),56268985872)), (((((694957,696181),56268),13451612995822),56268985872), ((((696181,697381),91),13453372706675),56359972719)),
    (((((696181,697381),56359),13453372706675),56359972719), ((((697381,698557),90),13455094912503),56449163967)), (((((697381,698557),56449),13455094912503),56449163967), ((((698557,699863),87),13456779801489),56536560325)), (((((698557,699863),56536),13456779801489),56536560325), ((((699863,701257),97),13458647624293),56633605032)), (((((699863,701257),56633),13458647624293),56633605032), ((((701257,702557),104),13460637461657),56737173895)),
    (((((701257,702557),56737),13460637461657),56737173895), ((((702557,703897),96),13462489559406),56833745136)), (((((702557,703897),56833),13462489559406),56833745136), ((((703897,705053),100),13464395061340),56933273908)), (((((703897,705053),56933),13464395061340),56933273908), ((((705053,706253),86),13466035999999),57019124737)), (((((705053,706253),57019),13466035999999),57019124737), ((((706253,707467),89),13467736552950),57108232188)),
    (((((706253,707467),57108),13467736552950),57108232188), ((((707467,708559),90),13469454008034),57198367787)), (((((707467,708559),57198),13469454008034),57198367787), ((((708559,709703),81),13470996352904),57279435469)), (((((708559,709703),57279),13470996352904),57279435469), ((((709703,710837),85),13472609595380),57364353570)), (((((709703,710837),57364),13472609595380),57364353570), ((((710837,711877),84),13474206171672),57448519353)),
    (((((710837,711877),57448),13474206171672),57448519353), ((((711877,712927),77),13475668166405),57525699671)), (((((711877,712927),57525),13475668166405),57525699671), ((((712927,713981),78),13477142053609),57603613620)), (((((712927,713981),57603),13477142053609),57603613620), ((((713981,715153),78),13478619374072),57681815821)), (((((713981,715153),57681),13478619374072),57681815821), ((((715153,716291),87),13480259528550),57768763051)),
    (((((715153,716291),57768),13480259528550),57768763051), ((((716291,717463),85),13481849531710),57853177807)), (((((716291,717463),57853),13481849531710),57853177807), ((((717463,718759),87),13483484401100),57940104223)), (((((717463,718759),57940),13483484401100),57940104223), ((((718759,720101),96),13485289136517),58036215371)), (((((718759,720101),58036),13485289136517),58036215371), ((((720101,721283),99),13487154502699),58135724329)),
    (((((720101,721283),58135),13487154502699),58135724329), ((((721283,722479),88),13488794593428),58223357940)), (((((721283,722479),58223),13488794593428),58223357940), ((((722479,723601),89),13490451376577),58312018677)), (((((722479,723601),58312),13490451376577),58312018677), ((((723601,724723),83),13492003158259),58395183826)), (((((723601,724723),58395),13492003158259),58395183826), ((((724723,725897),83),13493552535645),58478339418)),
    (((((724723,725897),58478),13493552535645),58478339418), ((((725897,727019),87),13495171154248),58565338709)), (((((725897,727019),58565),13495171154248),58565338709), ((((727019,728191),83),13496715634762),58648474796)), (((((727019,728191),58648),13496715634762),58648474796), ((((728191,729359),87),13498326399196),58735305549)), (((((728191,729359),58735),13498326399196),58735305549), ((((729359,730571),86),13499929088987),58821829652)),
    (((((729359,730571),58821),13499929088987),58821829652), ((((730571,731737),90),13501589442950),58911602374)), (((((730571,731737),58911),13501589442950),58911602374), ((((731737,732889),86),13503184182566),58997957471)), (((((731737,732889),58997),13503184182566),58997957471), ((((732889,734047),86),13504757280735),59083265707)), (((((732889,734047),59083),13504757280735),59083265707), ((((734047,735173),86),13506336082050),59169008250)),
    (((((734047,735173),59169),13506336082050),59169008250), ((((735173,736249),83),13507868868457),59252371794)), (((((735173,736249),59252),13507868868457),59252371794), ((((736249,737411),80),13509331399524),59332024750)), (((((736249,737411),59332),13509331399524),59332024750), ((((737411,738539),86),13510908425762),59418034344)), (((((737411,738539),59418),13510908425762),59418034344), ((((738539,739579),83),13512436933126),59501517711)),
    (((((738539,739579),59501),13512436933126),59501517711), ((((739579,740671),77),13513844128185),59578479831)), (((((739579,740671),59578),13513844128185),59578479831), ((((740671,741833),81),13515319554904),59659281438)), (((((740671,741833),59659),13515319554904),59659281438), ((((741833,743027),86),13516887173258),59745252956)), (((((741833,743027),59745),13516887173258),59745252956), ((((743027,744377),88),13518495406034),59833581643)),
    (((((743027,744377),59833),13518495406034),59833581643), ((((744377,745873),100),13520310649739),59933438115)), (((((744377,745873),59933),13520310649739),59933438115), ((((745873,747421),111),13522318367245),60044078235)), (((((745873,747421),60044),13522318367245),60044078235), ((((747421,748883),114),13524391636888),60158546860)), (((((747421,748883),60158),13524391636888),60158546860), ((((748883,750419),108),13526345785870),60266640022)),
    (((((748883,750419),60266),13526345785870),60266640022), ((((750419,751871),114),13528394740039),60380187579)), (((((750419,751871),60380),13528394740039),60380187579), ((((751871,753383),107),13530327789525),60487509709)), (((((751871,753383),60487),13530327789525),60487509709), ((((753383,754781),112),13532336753478),60599250359)), (((((753383,754781),60599),13532336753478),60599250359), ((((754781,756227),103),13534190663800),60702551375)),
    (((((754781,756227),60702),13534190663800),60702551375), ((((756227,757807),107),13536104618518),60809384334)), (((((756227,757807),60809),13536104618518),60809384334), ((((757807,759371),117),13538191758672),60926100190)), (((((757807,759371),60926),13538191758672),60926100190), ((((759371,760843),115),13540253481896),61041616412)), (((((759371,760843),61041),13540253481896),61041616412), ((((760843,762241),109),13542190051963),61150321512)),
    (((((760843,762241),61150),13542190051963),61150321512), ((((762241,763627),103),13544025801529),61253547440)), (((((762241,763627),61253),13544025801529),61253547440), ((((763627,765031),102),13545842472938),61355873511)), (((((763627,765031),61355),13545842472938),61355873511), ((((765031,766301),104),13547679378771),61459514514)), (((((765031,766301),61459),13547679378771),61459514514), ((((766301,767587),94),13549338065841),61553251761)),
    (((((766301,767587),61553),13549338065841),61553251761), ((((767587,768851),95),13551014850983),61648158267)), (((((767587,768851),61648),13551014850983),61648158267), ((((768851,770101),93),13552660215505),61741429745)), (((((768851,770101),61741),13552660215505),61741429745), ((((770101,771299),92),13554284697981),61833657026)), (((((770101,771299),61833),13554284697981),61833657026), ((((771299,772537),89),13555839129334),61922037288)),
    (((((771299,772537),61922),13555839129334),61922037288), ((((772537,773803),91),13557442926975),62013357838)), (((((772537,773803),62013),13557442926975),62013357838), ((((773803,775057),93),13559080342143),62106732634)), (((((773803,775057),62106),13559080342143),62106732634), ((((775057,776429),93),13560699597952),62199211254)), (((((775057,776429),62199),13560699597952),62199211254), ((((776429,777769),101),13562468225398),62300379370)),
    (((((776429,777769),62300),13562468225398),62300379370), ((((777769,779021),99),13564192587847),62399175157)), (((((777769,779021),62399),13564192587847),62399175157), ((((779021,780379),92),13565801026072),62491471523)), (((((779021,780379),62491),13565801026072),62491471523), ((((780379,781619),100),13567542722040),62591569757)), (((((780379,781619),62591),13567542722040),62591569757), ((((781619,782921),91),13569130432476),62682958993)),
    (((((781619,782921),62682),13569130432476),62682958993), ((((782921,784213),96),13570794819840),62778906192)), (((((782921,784213),62778),13570794819840),62778906192), ((((784213,785423),96),13572443690065),62874104848)), (((((784213,785423),62874),13572443690065),62874104848), ((((785423,786703),89),13573985449100),62963251005)), (((((785423,786703),62963),13573985449100),62963251005), ((((786703,787999),94),13575613817673),63057543366)),
    (((((786703,787999),63057),13575613817673),63057543366), ((((787999,789181),96),13577259843772),63153002869)), (((((787999,789181),63153),13577259843772),63153002869), ((((789181,790451),87),13578758721799),63240055389)), (((((789181,790451),63240),13578758721799),63240055389), ((((790451,791699),93),13580366691600),63333578276)), (((((790451,791699),63333),13580366691600),63333578276), ((((791699,792871),92),13581944292031),63425470304)),
    (((((791699,792871),63425),13581944292031),63425470304), ((((792871,794033),86),13583423557972),63511756633)), (((((792871,794033),63511),13583423557972),63511756633), ((((794033,795203),86),13584888045061),63597297461)), (((((794033,795203),63597),13584888045061),63597297461), ((((795203,796361),86),13586360450938),63683417900)), (((((795203,796361),63683),13586360450938),63683417900), ((((796361,797473),85),13587815623594),63768645870)),
    (((((796361,797473),63768),13587815623594),63768645870), ((((797473,798521),82),13589211001259),63850479689)), (((((797473,798521),63850),13589211001259),63850479689), ((((798521,799661),77),13590524289595),63927595962)), (((((798521,799661),63927),13590524289595),63927595962), ((((799661,800687),84),13591950910838),64011473528)), (((((799661,800687),64011),13591950910838),64011473528), ((((800687,801709),75),13593233132133),64086955816)),
    (((((800687,801709),64086),13593233132133),64086955816), ((((801709,802829),76),13594508722112),64162136752)), (((((801709,802829),64162),13594508722112),64162136752), ((((802829,804043),82),13595904762821),64244518724)), (((((802829,804043),64244),13595904762821),64244518724), ((((804043,805153),89),13597415773322),64333805350)), (((((804043,805153),64333),13597415773322),64333805350), ((((805153,806203),82),13598795344459),64415434363))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((681311,682483),55253),13431781905883),55253789065), true)) = (((((805153,806203),64415),13598795344459),64415434363), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 681311 682483 55253 13431781905883 55253789065 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 682483 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk11 :
    (2 ≤ 805153 ∧ 0 < 13598795344459 ∧ 805153 ≤ 806203 ∧ 64415 = ((Finset.range 806203).filter Nat.Prime).card ∧ Real.log (805153:ℝ) ≤ (13598795344459:ℝ)/1000000000000 ∧ (64415434363:ℝ)/1000000 ≤ liPV (805153:ℝ) ∧ 64415 * 1000000 + 1 ≤ 64415434363) →
    (∀ p : ℕ, 10201 ≤ p → p < 806203 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 916831 ∧ 0 < 13728686181869 ∧ 916831 ≤ 917993 ∧ 72587 = ((Finset.range 917993).filter Nat.Prime).card ∧ Real.log (916831:ℝ) ≤ (13728686181869:ℝ)/1000000000000 ∧ (72587965618:ℝ)/1000000 ≤ liPV (916831:ℝ) ∧ 72587 * 1000000 + 1 ≤ 72587965618)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 917993 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((805153,806203),64415),13598795344459),64415434363), ((((806203,807383),77),13600098594828),64492643381)), (((((806203,807383),64492),13600098594828),64492643381), ((((807383,808627),87),13601561175952),64579402788)), (((((807383,808627),64579),13601561175952),64579402788), ((((808627,809827),91),13603100770692),64670857696)), (((((808627,809827),64670),13603100770692),64670857696), ((((809827,810973),89),13604583667607),64759068064)),
    (((((809827,810973),64759),13604583667607),64759068064), ((((810973,812173),84),13605997784331),64843299997)), (((((810973,812173),64843),13605997784331),64843299997), ((((812173,813343),88),13607476394660),64931491598)), (((((812173,813343),64931),13607476394660),64931491598), ((((813343,814543),86),13608915937801),65017469190)), (((((813343,814543),65017),13608915937801),65017469190), ((((814543,815729),88),13610390242782),65105641895)),
    (((((814543,815729),65105),13610390242782),65105641895), ((((815729,816941),87),13611845214972),65192776541)), (((((815729,816941),65192),13611845214972),65192776541), ((((816941,818173),89),13613329899844),65281811776)), (((((816941,818173),65281),13613329899844),65281811776), ((((818173,819463),91),13614836828701),65372306295)), (((((818173,819463),65372),13614836828701),65372306295), ((((819463,820679),95),13616412270703),65467050382)),
    (((((819463,820679),65467),13616412270703),65467050382), ((((820679,821897),89),13617895069418),65556349508)), (((((820679,821897),65556),13617895069418),65556349508), ((((821897,822973),89),13619378106094),65645785768)), (((((821897,822973),65645),13619378106094),65645785768), ((((822973,823997),79),13620686416362),65724787045)), (((((822973,823997),65724),13620686416362),65724787045), ((((823997,825029),75),13621929912156),65799963374)),
    (((((823997,825029),65799),13621929912156),65799963374), ((((825029,825991),76),13623181560264),65875720080)), (((((825029,825991),65875),13623181560264),65875720080), ((((825991,826907),71),13624346900612),65946331986)), (((((825991,826907),65946),13624346900612),65946331986), ((((826907,827867),67),13625455257081),66013561829)), (((((826907,827867),66013),13625455257081),66013561829), ((((827867,828889),71),13626615536502),66084015187)),
    (((((827867,828889),66084),13626615536502),66084015187), ((((828889,829987),75),13627849272950),66159012070)), (((((828889,829987),66159),13627849272950),66159012070), ((((829987,831037),80),13629173061060),66239578460)), (((((829987,831037),66239),13629173061060),66239578460), ((((831037,832003),77),13630437341578),66316615507)), (((((831037,832003),66316),13630437341578),66316615507), ((((832003,832889),71),13631599069631),66387483284)),
    (((((832003,832889),66387),13631599069631),66387483284), ((((832889,833821),65),13632663403035),66452476787)), (((((832889,833821),66452),13632663403035),66452476787), ((((833821,834811),68),13633781774076),66520839197)), (((((833821,834811),66520),13633781774076),66520839197), ((((834811,835859),73),13634968374978),66593449782)), (((((834811,835859),66593),13634968374978),66593449782), ((((835859,836879),77),13636222961628),66670307440)),
    (((((835859,836879),66670),13636222961628),66670307440), ((((836879,838043),75),13637442519178),66745104863)), (((((836879,838043),66745),13637442519178),66745104863), ((((838043,839207),85),13638832434875),66830453756)), (((((838043,839207),66830),13638832434875),66830453756), ((((839207,840347),85),13640220421387),66915793958)), (((((839207,840347),66915),13640220421387),66915793958), ((((840347,841459),84),13641577924840),66999366157)),
    (((((840347,841459),66999),13641577924840),66999366157), ((((841459,842531),81),13642900312992),67080877699)), (((((841459,842531),67080),13642900312992),67080877699), ((((842531,843649),79),13644173479871),67159449696)), (((((842531,843649),67159),13644173479871),67159449696), ((((843649,844733),82),13645499554389),67241385448)), (((((843649,844733),67241),13645499554389),67241385448), ((((844733,845927),79),13646783624168),67320821817)),
    (((((844733,845927),67320),13646783624168),67320821817), ((((845927,847129),88),13648196090543),67408310428)), (((((845927,847129),67408),13648196090543),67408310428), ((((847129,848387),88),13649616008377),67496376089)), (((((847129,848387),67496),13649616008377),67496376089), ((((848387,849593),92),13651099922694),67588534839)), (((((848387,849593),67588),13651099922694),67588534839), ((((849593,850823),88),13652520434367),67676874767)),
    (((((849593,850823),67676),13652520434367),67676874767), ((((850823,852031),90),13653967139428),67766963243)), (((((850823,852031),67766),13653967139428),67766963243), ((((852031,853289),89),13655385934233),67855431097)), (((((852031,853289),67855),13655385934233),67855431097), ((((853289,854587),92),13656861317423),67947550937)), (((((853289,854587),67947),13656861317423),67947550937), ((((854587,855923),95),13658381334394),68042589443)),
    (((((854587,855923),68042),13658381334394),68042589443), ((((855923,857167),98),13659943441922),68140399241)), (((((855923,857167),68140),13659943441922),68140399241), ((((857167,858433),91),13661395788525),68231463586)), (((((857167,858433),68231),13661395788525),68231463586), ((((858433,859783),93),13662871657296),68324128462)), (((((858433,859783),68324),13662871657296),68324128462), ((((859783,861031),98),13664443054932),68422930699)),
    (((((859783,861031),68422),13664443054932),68422930699), ((((861031,862241),92),13665893531533),68514257780)), (((((861031,862241),68514),13665893531533),68514257780), ((((862241,863521),88),13667297837065),68602794820)), (((((862241,863521),68602),13667297837065),68602794820), ((((863521,864707),94),13668781240034),68696443944)), (((((863521,864707),68696),13668781240034),68696443944), ((((864707,865819),87),13670153744343),68783206646)),
    (((((864707,865819),68783),13670153744343),68783206646), ((((865819,867001),81),13671438902907),68864547917)), (((((865819,867001),68864),13671438902907),68864547917), ((((867001,868121),87),13672803153303),68951001214)), (((((867001,868121),68951),13672803153303),68951001214), ((((868121,869153),81),13674094128989),69032911782)), (((((868121,869153),69032),13674094128989),69032911782), ((((869153,870161),76),13675282197334),69108379678)),
    (((((869153,870161),69108),13675282197334),69108379678), ((((870161,871163),74),13676441275125),69182086182)), (((((870161,871163),69182),13676441275125),69182086182), ((((871163,872243),73),13677592123689),69255347769)), (((((871163,872243),69255),13677592123689),69255347769), ((((872243,873419),79),13678831077943),69334305456)), (((((872243,873419),69334),13678831077943),69334305456), ((((873419,874661),86),13680178418012),69420273476)),
    (((((873419,874661),69420),13680178418012),69420273476), ((((874661,875759),91),13681599405851),69511057046)), (((((874661,875759),69511),13681599405851),69511057046), ((((875759,876797),80),13682853962067),69591307138)), (((((875759,876797),69591),13682853962067),69591307138), ((((876797,877939),76),13684038517794),69667165217)), (((((876797,877939),69667),13684038517794),69667165217), ((((877939,879023),83),13685340138281),69750616139)),
    (((((877939,879023),69750),13685340138281),69750616139), ((((879023,880057),79),13686574086584),69829821410)), (((((879023,880057),69829),13686574086584),69829821410), ((((880057,881017),76),13687749701247),69905366652)), (((((880057,881017),69905),13687749701247),69905366652), ((((881017,882031),70),13688839945151),69975499563)), (((((881017,882031),69975),13688839945151),69975499563), ((((882031,883093),74),13689990225930),70049571388)),
    (((((882031,883093),70049),13689990225930),70049571388), ((((883093,884159),78),13691193540972),70127142903)), (((((883093,884159),70127),13691193540972),70127142903), ((((884159,885251),77),13692399933870),70204999737)), (((((884159,885251),70204),13692399933870),70204999737), ((((885251,886307),80),13693634243770),70284748410)), (((((885251,886307),70284),13693634243770),70284748410), ((((886307,887377),77),13694826414872),70361861174)),
    (((((886307,887377),70361),13694826414872),70361861174), ((((887377,888397),78),13696032943354),70439989424)), (((((887377,888397),70439),13696032943354),70439989424), ((((888397,889367),75),13697181738318),70514460417)), (((((888397,889367),70514),13697181738318),70514460417), ((((889367,890467),71),13698272996885),70585275081)), (((((889367,890467),70585),13698272996885),70585275081), ((((890467,891571),80),13699509067375),70665573548)),
    (((((890467,891571),70665),13699509067375),70665573548), ((((891571,892609),81),13700748098353),70746156729)), (((((891571,892609),70746),13700748098353),70746156729), ((((892609,893657),75),13701911658217),70821915795)), (((((892609,893657),70821),13701911658217),70821915795), ((((893657,894667),77),13703085055821),70898398194)), (((((893657,894667),70898),13703085055821),70898398194), ((((894667,895681),74),13704214605175),70972101183)),
    (((((894667,895681),70972),13704214605175),70972101183), ((((895681,896717),74),13705347345972),71046089958)), (((((895681,896717),71046),13705347345972),71046089958), ((((896717,897727),75),13706503339359),71121677700)), (((((896717,897727),71121),13706503339359),71121677700), ((((897727,898727),74),13707629036353),71195362319)), (((((897727,898727),71195),13707629036353),71195362319), ((((898727,899893),73),13708742340790),71268311430)),
    (((((898727,899893),71268),13708742340790),71268311430), ((((899893,901079),85),13710038890551),71353362617)), (((((899893,901079),71353),13710038890551),71353362617), ((((901079,902299),86),13711355957305),71439864412)), (((((901079,902299),71439),13711355957305),71439864412), ((((902299,903563),89),13712708973909),71528837359)), (((((902299,903563),71528),13712708973909),71528837359), ((((903563,904847),93),13714108859624),71621009914)),
    (((((903563,904847),71621),13714108859624),71621009914), ((((904847,906121),93),13715528891827),71714631269)), (((((904847,906121),71714),13715528891827),71714631269), ((((906121,907279),93),13716935874405),71807513913)), (((((906121,907279),71807),13716935874405),71807513913), ((((907279,908417),84),13718213033509),71891931165)), (((((907279,908417),71891),13718213033509),71891931165), ((((908417,909331),83),13719466547479),71974882782)),
    (((((908417,909331),71974),13719466547479),71974882782), ((((909331,910199),67),13720472187511),72041501004)), (((((909331,910199),72041),13720472187511),72041501004), ((((910199,911171),63),13721426280125),72104761931)), (((((910199,911171),72104),13721426280125),72104761931), ((((911171,912083),71),13722493608668),72175597290)), (((((911171,912083),72175),13722493608668),72175597290), ((((912083,913037),67),13723494017912),72242055089)),
    (((((912083,913037),72242),13723494017912),72242055089), ((((913037,914321),69),13724539428722),72311568263)), (((((913037,914321),72311),13724539428722),72311568263), ((((914321,915557),94),13725944736509),72405118520)), (((((914321,915557),72405),13725944736509),72405118520), ((((915557,916831),90),13727295646450),72495162531)), (((((915557,916831),72495),13727295646450),72495162531), ((((916831,917993),92),13728686181869),72587965618))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((805153,806203),64415),13598795344459),64415434363), true)) = (((((916831,917993),72587),13728686181869),72587965618), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 805153 806203 64415 13598795344459 64415434363 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 806203 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk12 :
    (2 ≤ 916831 ∧ 0 < 13728686181869 ∧ 916831 ≤ 917993 ∧ 72587 = ((Finset.range 917993).filter Nat.Prime).card ∧ Real.log (916831:ℝ) ≤ (13728686181869:ℝ)/1000000000000 ∧ (72587965618:ℝ)/1000000 ≤ liPV (916831:ℝ) ∧ 72587 * 1000000 + 1 ≤ 72587965618) →
    (∀ p : ℕ, 10201 ≤ p → p < 917993 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 1052629 ∧ 0 < 13866809146831 ∧ 1052629 ≤ 1054321 ∧ 82428 = ((Finset.range 1054321).filter Nat.Prime).card ∧ Real.log (1052629:ℝ) ≤ (13866809146831:ℝ)/1000000000000 ∧ (82428954871:ℝ)/1000000 ≤ liPV (1052629:ℝ) ∧ 82428 * 1000000 + 1 ≤ 82428954871)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 1054321 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((916831,917993),72587),13728686181869),72587965618), ((((917993,919111),85),13729952788538),72672602001)), (((((917993,919111),72672),13729952788538),72672602001), ((((919111,920281),82),13731169921743),72754026199)), (((((919111,920281),72754),13731169921743),72754026199), ((((920281,921467),85),13732442081413),72839229845)), (((((920281,921467),72839),13732442081413),72839229845), ((((921467,922613),86),13733729988516),72925590619)),
    (((((921467,922613),72925),13733729988516),72925590619), ((((922613,923719),84),13734972884865),73009031031)), (((((922613,923719),73009),13734972884865),73009031031), ((((923719,924757),80),13736170936065),73089551883)), (((((923719,924757),73089),13736170936065),73089551883), ((((924757,925679),76),13737294023528),73165115701)), (((((924757,925679),73165),13737294023528),73165115701), ((((925679,926617),67),13738290545513),73232229830)),
    (((((925679,926617),73232),13738290545513),73232229830), ((((926617,927643),68),13739303342692),73300503636)), (((((926617,927643),73300),13739303342692),73300503636), ((((927643,928699),75),13740409983731),73375176901)), (((((927643,928699),73375),13740409983731),73375176901), ((((928699,929693),77),13741547705245),73452027318)), (((((928699,929693),73452),13741547705245),73452027318), ((((929693,930719),72),13742617447362),73524359874)),
    (((((929693,930719),73524),13742617447362),73524359874), ((((930719,931873),75),13743720428966),73599015142)), (((((930719,931873),73599),13743720428966),73599015142), ((((931873,932947),83),13744959562549),73682976972)), (((((931873,932947),73682),13744959562549),73682976972), ((((932947,934051),79),13746111416477),73761111429)), (((((932947,934051),73761),13746111416477),73761111429), ((((934051,935063),80),13747294063840),73841421593)),
    (((((934051,935063),73841),13747294063840),73841421593), ((((935063,936181),74),13748376929947),73915033178)), (((((935063,936181),73915),13748376929947),73915033178), ((((936181,937337),81),13749571857102),73996348330)), (((((936181,937337),73996),13749571857102),73996348330), ((((937337,938393),84),13750805899314),74080419898)), (((((937337,938393),74080),13750805899314),74080419898), ((((938393,939599),77),13751931861060),74157212250)),
    (((((938393,939599),74157),13751931861060),74157212250), ((((939599,940787),87),13753216211758),74244904920)), (((((939599,940787),74244),13753216211758),74244904920), ((((940787,941903),87),13754479782280),74331280743)), (((((940787,941903),74331),13754479782280),74331280743), ((((941903,943003),81),13755665320136),74412414444)), (((((941903,943003),74412),13755665320136),74412414444), ((((943003,944071),80),13756832487227),74492378100)),
    (((((943003,944071),74492),13756832487227),74492378100), ((((944071,945211),78),13757964398446),74570009053)), (((((944071,945211),74570),13757964398446),74570009053), ((((945211,946391),82),13759171206260),74652866511)), (((((945211,946391),74652),13759171206260),74652866511), ((((946391,947647),86),13760418826166),74738623598)), (((((946391,947647),74738),13760418826166),74738623598), ((((947647,948971),91),13761745093312),74829895486)),
    (((((947647,948971),74829),13761745093312),74829895486), ((((948971,950251),97),13763141262933),74926099329)), (((((948971,950251),74926),13763141262933),74926099329), ((((950251,951469),93),13764489183498),75019096795)), (((((950251,951469),75019),13764489183498),75019096795), ((((951469,952739),88),13765770129346),75107581246)), (((((951469,952739),75107),13765770129346),75107581246), ((((952739,954043),92),13767104017441),75199834596)),
    (((((952739,954043),75199),13767104017441),75199834596), ((((954043,955319),95),13768471767090),75294548427)), (((((954043,955319),75294),13768471767090),75294548427), ((((955319,956789),93),13769808339403),75387219424)), (((((955319,956789),75387),13769808339403),75387219424), ((((956789,958327),106),13771345909762),75493968756)), (((((956789,958327),75493),13771345909762),75493968756), ((((958327,959863),112),13772952079136),75605643405)),
    (((((958327,959863),75605),13772952079136),75605643405), ((((959863,961339),112),13774553589238),75717159847)), (((((959863,961339),75717),13774553589238),75717159847), ((((961339,962737),107),13776090127606),75824307972)), (((((961339,962737),75824),13776090127606),75824307972), ((((962737,964097),101),13777543292916),75925782787)), (((((962737,964097),75925),13777543292916),75925782787), ((((964097,965411),99),13778954935256),76024489082)),
    (((((964097,965411),76024),13778954935256),76024489082), ((((965411,966781),95),13780316940705),76119847184)), (((((965411,966781),76119),13780316940705),76119847184), ((((966781,968213),100),13781735019480),76219259225)), (((((966781,968213),76219),13781735019480),76219259225), ((((968213,969667),104),13783215127702),76323159280)), (((((968213,969667),76323),13783215127702),76323159280), ((((969667,971029),105),13784715736899),76428644158)),
    (((((969667,971029),76428),13784715736899),76428644158), ((((971029,972271),99),13786119357276),76527444207)), (((((971029,972271),76527),13786119357276),76527444207), ((((972271,973561),90),13787397595501),76617530643)), (((((972271,973561),76617),13787397595501),76617530643), ((((973561,974867),94),13788723506670),76711089844)), (((((973561,974867),76711),13788723506670),76711089844), ((((974867,976127),94),13790064074757),76805800312)),
    (((((974867,976127),76805),13790064074757),76805800312), ((((976127,977567),92),13791355724221),76897166162)), (((((976127,977567),76897),13791355724221),76897166162), ((((977567,978997),104),13792829855035),77001573806)), (((((977567,978997),77001),13792829855035),77001573806), ((((978997,980591),104),13794291601502),77105245363)), (((((978997,980591),77105),13794291601502),77105245363), ((((980591,982147),115),13795918474452),77220793588)),
    (((((980591,982147),77220),13795918474452),77220793588), ((((982147,983789),113),13797504014987),77333574082)), (((((982147,983789),77333),13797504014987),77333574082), ((((983789,985471),119),13799174466502),77452573902)), (((((983789,985471),77452),13799174466502),77452573902), ((((985471,987043),122),13800882722814),77574457699)), (((((985471,987043),77574),13800882722814),77574457699), ((((987043,988733),114),13802476628191),77688356872)),
    (((((987043,988733),77688),13802476628191),77688356872), ((((988733,990463),122),13804187348855),77810791070)), (((((988733,990463),77810),13804187348855),77810791070), ((((990463,992153),126),13805935533920),77936107417)), (((((990463,992153),77936),13805935533920),77936107417), ((((992153,993983),122),13807640352617),78058510969)), (((((992153,993983),78058),13807640352617),78058510969), ((((993983,995747),133),13809483127253),78191037433)),
    (((((993983,995747),78191),13809483127253),78191037433), ((((995747,997439),127),13811256232615),78318767531)), (((((995747,997439),78318),13811256232615),78318767531), ((((997439,999101),123),13812954017378),78441268762)), (((((997439,999101),78441),13812954017378),78441268762), ((((999101,1000849),120),13814618898009),78561583340)), (((((999101,1000849),78561),13814618898009),78561583340), ((((1000849,1002493),127),13816366942159),78688107952)),
    (((((1000849,1002493),78688),13816366942159),78688107952), ((((1002493,1004063),119),13818008199990),78807090190)), (((((1002493,1004063),78807),13818008199990),78807090190), ((((1004063,1005647),113),13819573070667),78920703598)), (((((1004063,1005647),78920),13819573070667),78920703598), ((((1005647,1007203),115),13821149417833),79035317093)), (((((1005647,1007203),79035),13821149417833),79035317093), ((((1007203,1008613),112),13822695484666),79147891875)),
    (((((1007203,1008613),79147),13822695484666),79147891875), ((((1008613,1009993),102),13824094422101),79249892862)), (((((1008613,1009993),79249),13824094422101),79249892862), ((((1009993,1011407),100),13825461702509),79349713628)), (((((1009993,1011407),79349),13825461702509),79349713628), ((((1011407,1012717),102),13826860733115),79451983514)), (((((1011407,1012717),79451),13826860733115),79451983514), ((((1012717,1014137),95),13828155120401),79546722200)),
    (((((1012717,1014137),79546),13828155120401),79546722200), ((((1014137,1015541),103),13829556306905),79649406034)), (((((1014137,1015541),79649),13829556306905),79649406034), ((((1015541,1016941),101),13830939777807),79750922646)), (((((1015541,1016941),79750),13830939777807),79750922646), ((((1016941,1018447),102),13832317404004),79852139934)), (((((1016941,1018447),79852),13832317404004),79852139934), ((((1018447,1019839),109),13833797220410),79961009570)),
    (((((1018447,1019839),79961),13833797220410),79961009570), ((((1019839,1021157),100),13835163074092),80061627729)), (((((1019839,1021157),80061),13835163074092),80061627729), ((((1021157,1022467),95),13836454600568),80156887786)), (((((1021157,1022467),80156),13836454600568),80156887786), ((((1022467,1023769),95),13837736636972),80251560828)), (((((1022467,1023769),80251),13837736636972),80251560828), ((((1023769,1025119),94),13839009217630),80345647029)),
    (((((1023769,1025119),80345),13839009217630),80345647029), ((((1025119,1026407),98),13840327005813),80443192716)), (((((1025119,1026407),80443),13840327005813),80443192716), ((((1026407,1027727),93),13841582656652),80536249875)), (((((1026407,1027727),80536),13841582656652),80536249875), ((((1027727,1029103),95),13842867869967),80631610260)), (((((1027727,1029103),80631),13842867869967),80631610260), ((((1029103,1030417),100),13844205851431),80731006819)),
    (((((1029103,1030417),80731),13844205851431),80731006819), ((((1030417,1031761),94),13845481877088),80825915794)), (((((1030417,1031761),80825),13845481877088),80825915794), ((((1031761,1033189),97),13846785353502),80922982598)), (((((1031761,1033189),80922),13846785353502),80922982598), ((((1033189,1034581),104),13848168438061),81026106072)), (((((1033189,1034581),81026),13848168438061),81026106072), ((((1034581,1036001),100),13849514816249),81126619889)),
    (((((1034581,1036001),81126),13849514816249),81126619889), ((((1036001,1037437),103),13850886411506),81229145475)), (((((1036001,1037437),81229),13850886411506),81229145475), ((((1037437,1038827),103),13852271550808),81332815961)), (((((1037437,1038827),81332),13852271550808),81332815961), ((((1038827,1040407),101),13853610494420),81433155660)), (((((1038827,1040407),81433),13853610494420),81433155660), ((((1040407,1041893),114),13855130285177),81547199089)),
    (((((1040407,1041893),81547),13855130285177),81547199089), ((((1041893,1043479),107),13856557553347),81654446250)), (((((1041893,1043479),81654),13856557553347),81654446250), ((((1043479,1044889),114),13858078625183),81768898404)), (((((1043479,1044889),81768),13858078625183),81768898404), ((((1044889,1046389),102),13859428962113),81870639149)), (((((1044889,1046389),81870),13859428962113),81870639149), ((((1046389,1047881),108),13860863491869),81978863110)),
    (((((1046389,1047881),81978),13860863491869),81978863110), ((((1047881,1049429),108),13862288332272),82086498774)), (((((1047881,1049429),82086),13862288332272),82086498774), ((((1049429,1051009),112),13863764509169),82198162697)), (((((1049429,1051009),82198),13863764509169),82198162697), ((((1051009,1052629),114),13865268957575),82312122667)), (((((1051009,1052629),82312),13865268957575),82312122667), ((((1052629,1054321),116),13866809146831),82428954871))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((916831,917993),72587),13728686181869),72587965618), true)) = (((((1052629,1054321),82428),13866809146831),82428954871), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 916831 917993 72587 13728686181869 72587965618 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 917993 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk13 :
    (2 ≤ 1052629 ∧ 0 < 13866809146831 ∧ 1052629 ≤ 1054321 ∧ 82428 = ((Finset.range 1054321).filter Nat.Prime).card ∧ Real.log (1052629:ℝ) ≤ (13866809146831:ℝ)/1000000000000 ∧ (82428954871:ℝ)/1000000 ≤ liPV (1052629:ℝ) ∧ 82428 * 1000000 + 1 ≤ 82428954871) →
    (∀ p : ℕ, 10201 ≤ p → p < 1054321 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 1199953 ∧ 0 < 13997800692057 ∧ 1199953 ≤ 1201001 ∧ 93002 = ((Finset.range 1201001).filter Nat.Prime).card ∧ Real.log (1199953:ℝ) ≤ (13997800692057:ℝ)/1000000000000 ∧ (93002220717:ℝ)/1000000 ≤ liPV (1199953:ℝ) ∧ 93002 * 1000000 + 1 ≤ 93002220717)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 1201001 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((1052629,1054321),82428),13866809146831),82428954871), ((((1054321,1056053),122),13868415260281),82550965775)), (((((1054321,1056053),82550),13868415260281),82550965775), ((((1056053,1057879),125),13870056675871),82675846474)), (((((1056053,1057879),82675),13870056675871),82675846474), ((((1057879,1059637),132),13871784262622),82807488774)), (((((1057879,1059637),82807),13871784262622),82807488774), ((((1059637,1061509),127),13873444699103),82934213256)),
    (((((1059637,1061509),82934),13873444699103),82934213256), ((((1061509,1063477),135),13875209783157),83069138707)), (((((1061509,1063477),83069),13875209783157),83069138707), ((((1063477,1065319),141),13877062031188),83210964923)), (((((1063477,1065319),83210),13877062031188),83210964923), ((((1065319,1067263),133),13878792587299),83343693668)), (((((1065319,1067263),83343),13878792587299),83343693668), ((((1067263,1069171),140),13880615729896),83483754280)),
    (((((1067263,1069171),83483),13880615729896),83483754280), ((((1069171,1070987),138),13882401884312),83621203306)), (((((1069171,1070987),83621),13882401884312),83621203306), ((((1070987,1072933),131),13884098955687),83752008400)), (((((1070987,1072933),83752),13884098955687),83752008400), ((((1072933,1074889),140),13885914322435),83892159565)), (((((1072933,1074889),83892),13885914322435),83892159565), ((((1074889,1076617),141),13887735702927),84033012485)),
    (((((1074889,1076617),84033),13887735702927),84033012485), ((((1076617,1078537),124),13889342019967),84157431613)), (((((1076617,1078537),84157),13889342019967),84157431613), ((((1078537,1080301),138),13891123795666),84295658227)), (((((1078537,1080301),84295),13891123795666),84295658227), ((((1080301,1081981),127),13892758008512),84422638316)), (((((1080301,1081981),84422),13892758008512),84422638316), ((((1081981,1083721),121),13894311922702),84543557859)),
    (((((1081981,1083721),84543),13894311922702),84543557859), ((((1083721,1085509),125),13895918792325),84668781713)), (((((1083721,1085509),84668),13895918792325),84668781713), ((((1085509,1087381),129),13897567303925),84797444946)), (((((1085509,1087381),84797),13897567303925),84797444946), ((((1087381,1089223),135),13899290355223),84932136420)), (((((1087381,1089223),84932),13899290355223),84932136420), ((((1089223,1091159),132),13900982900531),85064653094)),
    (((((1089223,1091159),85064),13900982900531),85064653094), ((((1091159,1092991),139),13902758736612),85203914916)), (((((1091159,1092991),85203),13902758736612),85203914916), ((((1092991,1094657),132),13904436277471),85335679366)), (((((1092991,1094657),85335),13904436277471),85335679366), ((((1094657,1096349),120),13905959374720),85455490671)), (((((1094657,1096349),85455),13905959374720),85455490671), ((((1096349,1098017),122),13907503871029),85577158360)),
    (((((1096349,1098017),85577),13907503871029),85577158360), ((((1098017,1099757),120),13909024128201),85697087052)), (((((1098017,1099757),85697),13909024128201),85697087052), ((((1099757,1101521),125),13910607548850),85822178564)), (((((1099757,1101521),85822),13910607548850),85822178564), ((((1101521,1103171),126),13912210254534),85948980954)), (((((1101521,1103171),85948),13912210254534),85948980954), ((((1103171,1104811),119),13913707062534),86067575420)),
    (((((1103171,1104811),86067),13913707062534),86067575420), ((((1104811,1106419),118),13915192582166),86185438500)), (((((1104811,1106419),86185),13915192582166),86185438500), ((((1106419,1108007),115),13916646976586),86300989605)), (((((1106419,1108007),86300),13916646976586),86300989605), ((((1108007,1109491),115),13918081208550),86415091665)), (((((1108007,1109491),86415),13918081208550),86415091665), ((((1109491,1110971),106),13919419654153),86521710426)),
    (((((1109491,1110971),86521),13919419654153),86521710426), ((((1110971,1112351),107),13920752710266),86628031602)), (((((1110971,1112351),86628),13920752710266),86628031602), ((((1112351,1113713),99),13921994096066),86727159748)), (((((1112351,1113713),86727),13921994096066),86727159748), ((((1113713,1115057),97),13923217780715),86824986257)), (((((1113713,1115057),86824),13923217780715),86824986257), ((((1115057,1116449),97),13924423827248),86921511482)),
    (((((1115057,1116449),86921),13924423827248),86921511482), ((((1116449,1117817),100),13925671415364),87021475229)), (((((1116449,1117817),87021),13925671415364),87021475229), ((((1117817,1119227),98),13926895978754),87119706744)), (((((1117817,1119227),87119),13926895978754),87119706744), ((((1119227,1120687),101),13928156571026),87220945105)), (((((1119227,1120687),87220),13928156571026),87220945105), ((((1120687,1122139),105),13929460192691),87325763830)),
    (((((1120687,1122139),87325),13929460192691),87325763830), ((((1122139,1123709),104),13930754987923),87429998483)), (((((1122139,1123709),87429),13930754987923),87429998483), ((((1123709,1125323),113),13932153123735),87542693103)), (((((1123709,1125323),87542),13932153123735),87542693103), ((((1125323,1126999),116),13933588408142),87658534263)), (((((1125323,1126999),87658),13933588408142),87658534263), ((((1126999,1128623),120),13935076650332),87778812712)),
    (((((1126999,1128623),87778),13935076650332),87778812712), ((((1128623,1130191),117),13936516608165),87895347127)), (((((1128623,1130191),87895),13936516608165),87895347127), ((((1130191,1131727),112),13937904947581),88007851698)), (((((1130191,1131727),88007),13937904947581),88007851698), ((((1131727,1133191),111),13939263087212),88118049400)), (((((1131727,1133191),88118),13939263087212),88118049400), ((((1133191,1134619),105),13940555849428),88223071598)),
    (((((1133191,1134619),88223),13940555849428),88223071598), ((((1134619,1136053),102),13941815214358),88325501907)), (((((1134619,1136053),88325),13941815214358),88325501907), ((((1136053,1137527),103),13943078276740),88428353290)), (((((1136053,1137527),88428),13943078276740),88428353290), ((((1137527,1139041),106),13944374910427),88534063906)), (((((1137527,1139041),88534),13944374910427),88534063906), ((((1139041,1140611),108),13945704982910),88642632970)),
    (((((1139041,1140611),88642),13945704982910),88642632970), ((((1140611,1142191),113),13947082386348),88755206870)), (((((1140611,1142191),88755),13947082386348),88755206870), ((((1142191,1143829),113),13948466650296),88868486585)), (((((1142191,1143829),88868),13948466650296),88868486585), ((((1143829,1145411),117),13949899708872),88985912809)), (((((1143829,1145411),88985),13949899708872),88985912809), ((((1145411,1147117),114),13951281827177),89099313019)),
    (((((1145411,1147117),89099),13951281827177),89099313019), ((((1147117,1148933),122),13952770140792),89221589161)), (((((1147117,1148933),89221),13952770140792),89221589161), ((((1148933,1150687),130),13954351988210),89351735142)), (((((1148933,1150687),89351),13954351988210),89351735142), ((((1150687,1152367),126),13955877457934),89477423819)), (((((1150687,1152367),89477),13955877457934),89477423819), ((((1152367,1154119),120),13957336390552),89597796910)),
    (((((1152367,1154119),89597),13957336390552),89597796910), ((((1154119,1155901),126),13958855584980),89723315455)), (((((1154119,1155901),89723),13958855584980),89723315455), ((((1155901,1157491),127),13960398429074),89850969288)), (((((1155901,1157491),89850),13960398429074),89850969288), ((((1157491,1159027),114),13961773034202),89964857273)), (((((1157491,1159027),89964),13961773034202),89964857273), ((((1159027,1160581),110),13963099162665),90074866724)),
    (((((1159027,1160581),90074),13963099162665),90074866724), ((((1160581,1162081),112),13964439044434),90186154723)), (((((1160581,1162081),90186),13964439044434),90186154723), ((((1162081,1163353),107),13965730666040),90293565451)), (((((1162081,1163353),90293),13965730666040),90293565451), ((((1163353,1164617),91),13966824655488),90384641970)), (((((1163353,1164617),90384),13966824655488),90384641970), ((((1164617,1165919),91),13967910580243),90475138618)),
    (((((1164617,1165919),90475),13967910580243),90475138618), ((((1165919,1167233),93),13969027919892),90568348541)), (((((1165919,1167233),90568),13969027919892),90568348541), ((((1167233,1168523),94),13970154293263),90662409988)), (((((1167233,1168523),90662),13970154293263),90662409988), ((((1168523,1169789),92),13971258860806),90754746044)), (((((1168523,1169789),90754),13971258860806),90754746044), ((((1169789,1171069),91),13972341693316),90845357127)),
    (((((1169789,1171069),90845),13972341693316),90845357127), ((((1171069,1172411),91),13973435309528),90936963093)), (((((1171069,1172411),90936),13973435309528),90936963093), ((((1172411,1173841),96),13974580614928),91032998529)), (((((1172411,1173841),91032),13974580614928),91032998529), ((((1173841,1175249),103),13975799580478),91135322714)), (((((1173841,1175249),91135),13975799580478),91135322714), ((((1175249,1176631),101),13976998342697),91236063967)),
    (((((1175249,1176631),91236),13976998342697),91236063967), ((((1176631,1177997),98),13978173572863),91334936544)), (((((1176631,1177997),91334),13978173572863),91334936544), ((((1177997,1179263),98),13979333841199),91432656267)), (((((1177997,1179263),91432),13979333841199),91432656267), ((((1179263,1180409),91),13980407969741),91523215040)), (((((1179263,1180409),91523),13980407969741),91523215040), ((((1180409,1181473),82),13981379291257),91605184046)),
    (((((1180409,1181473),91605),13981379291257),91605184046), ((((1181473,1182547),76),13982280267744),91681282810)), (((((1181473,1182547),91681),13982280267744),91681282810), ((((1182547,1183607),77),13983188889563),91758091817)), (((((1182547,1183607),91758),13983188889563),91758091817), ((((1183607,1184539),75),13984084858357),91833894698)), (((((1183607,1184539),91833),13984084858357),91833894698), ((((1184539,1185577),67),13984871972032),91900540013)),
    (((((1184539,1185577),91900),13984871972032),91900540013), ((((1185577,1186597),74),13985747878585),91974760747)), (((((1185577,1186597),91974),13985747878585),91974760747), ((((1186597,1187629),73),13986607849283),92047689890)), (((((1186597,1187629),92047),13986607849283),92047689890), ((((1187629,1188559),74),13987477185283),92121472461)), (((((1187629,1188559),92121),13987477185283),92121472461), ((((1188559,1189553),66),13988259951671),92187958642)),
    (((((1188559,1189553),92187),13988259951671),92187958642), ((((1189553,1190533),72),13989095908985),92259016105)), (((((1189553,1190533),92259),13989095908985),92259016105), ((((1190533,1191499),70),13989919408688),92329068604)), (((((1190533,1191499),92329),13989919408688),92329068604), ((((1191499,1192391),69),13990730480961),92398116319)), (((((1191499,1192391),92398),13990730480961),92398116319), ((((1192391,1193299),63),13991478837675),92461871111)),
    (((((1192391,1193299),92461),13991478837675),92461871111), ((((1193299,1194203),65),13992240043067),92526765986)), (((((1193299,1194203),92526),13992240043067),92526765986), ((((1194203,1195067),65),13992997319957),92591371475)), (((((1194203,1195067),92591),13992997319957),92591371475), ((((1195067,1196029),62),13993720553446),92653115047)), (((((1195067,1196029),92653),13993720553446),92653115047), ((((1196029,1197013),68),13994525205416),92721858188)),
    (((((1196029,1197013),92721),13994525205416),92721858188), ((((1197013,1198013),71),13995347589693),92792169330)), (((((1197013,1198013),92792),13995347589693),92792169330), ((((1198013,1198999),71),13996182653747),92863619512)), (((((1198013,1198999),92863),13996182653747),92863619512), ((((1198999,1199953),71),13997005344712),92934065219)), (((((1198999,1199953),92934),13997005344712),92934065219), ((((1199953,1201001),68),13997800692057),93002220717))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((1052629,1054321),82428),13866809146831),82428954871), true)) = (((((1199953,1201001),93002),13997800692057),93002220717), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 1052629 1054321 82428 13866809146831 82428954871 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 1054321 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk14 :
    (2 ≤ 1199953 ∧ 0 < 13997800692057 ∧ 1199953 ≤ 1201001 ∧ 93002 = ((Finset.range 1201001).filter Nat.Prime).card ∧ Real.log (1199953:ℝ) ≤ (13997800692057:ℝ)/1000000000000 ∧ (93002220717:ℝ)/1000000 ≤ liPV (1199953:ℝ) ∧ 93002 * 1000000 + 1 ≤ 93002220717) →
    (∀ p : ℕ, 10201 ≤ p → p < 1201001 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 1342969 ∧ 0 < 14110401137510 ∧ 1342969 ≤ 1344491 ∧ 103177 = ((Finset.range 1344491).filter Nat.Prime).card ∧ Real.log (1342969:ℝ) ≤ (14110401137510:ℝ)/1000000000000 ∧ (103177614503:ℝ)/1000000 ≤ liPV (1342969:ℝ) ∧ 103177 * 1000000 + 1 ≤ 103177614503)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 1344491 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((1199953,1201001),93002),13997800692057),93002220717), ((((1201001,1202063),75),13998673678435),93077087284)), (((((1201001,1202063),93077),13998673678435),93077087284), ((((1202063,1203161),75),13999557550085),93152949216)), (((((1202063,1203161),93152),13999557550085),93152949216), ((((1203161,1204271),79),14000470562826),93231377706)), (((((1203161,1204271),93231),14000470562826),93231377706), ((((1204271,1205549),79),14001392707319),93310658142)),
    (((((1204271,1205549),93310),14001392707319),93310658142), ((((1205549,1206767),91),14002453367553),93401931316)), (((((1205549,1206767),93401),14002453367553),93401931316), ((((1206767,1208131),87),14003463185591),93488912933)), (((((1206767,1208131),93488),14003463185591),93488912933), ((((1208131,1209587),98),14004592840050),93586313477)), (((((1208131,1209587),93586),14004592840050),93586313477), ((((1209587,1211027),104),14005797281741),93690274895)),
    (((((1209587,1211027),93690),14005797281741),93690274895), ((((1211027,1212401),103),14006987062658),93793085092)), (((((1211027,1212401),93793),14006987062658),93793085092), ((((1212401,1213661),98),14008120993726),93891175019)), (((((1212401,1213661),93891),14008120993726),93891175019), ((((1213661,1214891),90),14009159714184),93981119505)), (((((1213661,1214891),93981),14009159714184),93981119505), ((((1214891,1216123),87),14010172663552),94068916026)),
    (((((1214891,1216123),94068),14010172663552),94068916026), ((((1216123,1217261),88),14011186232464),94156848946)), (((((1216123,1217261),94156),14011186232464),94156848946), ((((1217261,1218449),82),14012121555524),94238067050)), (((((1217261,1218449),94238),14012121555524),94238067050), ((((1218449,1219679),84),14013097041190),94322847831)), (((((1218449,1219679),94322),14013097041190),94322847831), ((((1219679,1220903),88),14014106012094),94410619697)),
    (((((1219679,1220903),94410),14014106012094),94410619697), ((((1220903,1222187),87),14015109051619),94497957138)), (((((1220903,1222187),94497),14015109051619),94497957138), ((((1222187,1223471),92),14016160179593),94589569112)), (((((1222187,1223471),94589),14016160179593),94589569112), ((((1223471,1224869),92),14017210203857),94681174219)), (((((1223471,1224869),94681),14017210203857),94681174219), ((((1224869,1226179),99),14018352202235),94780904692)),
    (((((1224869,1226179),94780),14018352202235),94780904692), ((((1226179,1227497),94),14019421132853),94874350055)), (((((1226179,1227497),94874),14019421132853),94874350055), ((((1227497,1228883),94),14020495439427),94968358890)), (((((1227497,1228883),94968),14020495439427),94968358890), ((((1228883,1230301),99),14021623929440),95067210188)), (((((1228883,1230301),95067),14021623929440),95067210188), ((((1230301,1231589),101),14022777157632),95168335538)),
    (((((1230301,1231589),95168),14022777157632),95168335538), ((((1231589,1232983),92),14023823508297),95260182673)), (((((1231589,1232983),95260),14023823508297),95260182673), ((((1232983,1234547),99),14024954739319),95359580938)), (((((1232983,1234547),95359),14024954739319),95359580938), ((((1234547,1236239),112),14026222403916),95471091405)), (((((1234547,1236239),95471),14026222403916),95471091405), ((((1236239,1237931),120),14027592008785),95591716707)),
    (((((1236239,1237931),95591),14027592008785),95591716707), ((((1237931,1239533),121),14028959740401),95712330240)), (((((1237931,1239533),95712),14028959740401),95712330240), ((((1239533,1241243),114),14030252998528),95826517330)), (((((1239533,1241243),95826),14030252998528),95826517330), ((((1241243,1242947),122),14031631599638),95948390821)), (((((1241243,1242947),95948),14031631599638),95948390821), ((((1242947,1244567),121),14033003475598),96069824783)),
    (((((1242947,1244567),96069),14033003475598),96069824783), ((((1244567,1246307),116),14034305981016),96185261564)), (((((1244567,1246307),96185),14034305981016),96185261564), ((((1246307,1247881),124),14035703081219),96309237293)), (((((1246307,1247881),96309),14035703081219),96309237293), ((((1247881,1249361),112),14036965215598),96421374829)), (((((1247881,1249361),96421),14036965215598),96421374829), ((((1249361,1250813),105),14038150523370),96526806269)),
    (((((1249361,1250813),96526),14038150523370),96526806269), ((((1250813,1252399),104),14039312042661),96630234414)), (((((1250813,1252399),96630),14039312042661),96630234414), ((((1252399,1254079),113),14040579214770),96743197809)), (((((1252399,1254079),96743),14040579214770),96743197809), ((((1254079,1255609),119),14041919741401),96862845275)), (((((1254079,1255609),96862),14041919741401),96862845275), ((((1255609,1257131),109),14043139016619),96971800001)),
    (((((1255609,1257131),96971),14043139016619),96971800001), ((((1257131,1258601),109),14044350443339),97080175649)), (((((1257131,1258601),97080),14044350443339),97080175649), ((((1258601,1260031),104),14045519089419),97184839712)), (((((1258601,1260031),97184),14045519089419),97184839712), ((((1260031,1261489),102),14046654626612),97286647422)), (((((1260031,1261489),97286),14046654626612),97286647422), ((((1261489,1262939),104),14047811072062),97390440102)),
    (((((1261489,1262939),97390),14047811072062),97390440102), ((((1262939,1264451),103),14048959847279),97493654806)), (((((1262939,1264451),97493),14048959847279),97493654806), ((((1264451,1265899),108),14050156338666),97601273845)), (((((1264451,1265899),97601),14050156338666),97601273845), ((((1265899,1267159),103),14051300844494),97704328995)), (((((1265899,1267159),97704),14051300844494),97704328995), ((((1267159,1268461),89),14052295689544),97793997230)),
    (((((1267159,1268461),97793),14052295689544),97793997230), ((((1268461,1269757),93),14053322657399),97886647741)), (((((1268461,1269757),97886),14053322657399),97886647741), ((((1269757,1271047),92),14054343846371),97978864571)), (((((1269757,1271047),97978),14054343846371),97978864571), ((((1271047,1272233),92),14055359273073),98070647821)), (((((1271047,1272233),98070),14055359273073),98070647821), ((((1272233,1273417),85),14056291927038),98155025644)),
    (((((1272233,1273417),98155),14056291927038),98155025644), ((((1273417,1274701),84),14057222141394),98239255595)), (((((1273417,1274701),98239),14057222141394),98239255595), ((((1274701,1276049),91),14058229944102),98330593266)), (((((1274701,1276049),98330),14058229944102),98330593266), ((((1276049,1277461),96),14059286888238),98426476552)), (((((1276049,1277461),98426),14059286888238),98426476552), ((((1277461,1278881),100),14060392817055),98526904435)),
    (((((1277461,1278881),98526),14060392817055),98526904435), ((((1278881,1280291),101),14061503779632),98627893352)), (((((1278881,1280291),98627),14061503779632),98627893352), ((((1280291,1281773),101),14062605698647),98728163190)), (((((1280291,1281773),98728),14062605698647),98728163190), ((((1281773,1283099),105),14063762578544),98833544726)), (((((1281773,1283099),98833),14063762578544),98833544726), ((((1283099,1284553),94),14064796548364),98927826125)),
    (((((1283099,1284553),98927),14064796548364),98927826125), ((((1284553,1285937),104),14065929100718),99031200632)), (((((1284553,1285937),99031),14065929100718),99031200632), ((((1285937,1287323),98),14067005938314),99129590647)), (((((1285937,1287323),99129),14067005938314),99129590647), ((((1287323,1288597),99),14068083171191),99228115300)), (((((1287323,1288597),99228),14068083171191),99228115300), ((((1288597,1289789),90),14069072332427),99318671714)),
    (((((1288597,1289789),99318),14069072332427),99318671714), ((((1289789,1291111),85),14069996941921),99403393774)), (((((1289789,1291111),99403),14069996941921),99403393774), ((((1291111,1292509),94),14071021390848),99497349148)), (((((1291111,1292509),99497),14071021390848),99497349148), ((((1292509,1293931),99),14072103593447),99596698453)), (((((1292509,1293931),99596),14072103593447),99596698453), ((((1293931,1295347),101),14073203174451),99697745491)),
    (((((1293931,1295347),99697),14073203174451),99697745491), ((((1295347,1296803),101),14074296915752),99798358330)), (((((1295347,1296803),99798),14074296915752),99798358330), ((((1296803,1298191),103),14075420307651),99901805191)), (((((1296803,1298191),99901),14075420307651),99901805191), ((((1298191,1299721),99),14076490059747),100000413060)), (((((1298191,1299721),100000),14076490059747),100000413060), ((((1299721,1301233),109),14077667928881),100109100376)),
    (((((1299721,1301233),100109),14077667928881),100109100376), ((((1301233,1302737),107),14078830579334),100216500090)), (((((1301233,1302737),100216),14078830579334),100216500090), ((((1302737,1304131),107),14079985738702),100323322758)), (((((1302737,1304131),100323),14079985738702),100323322758), ((((1304131,1305653),99),14081055221419),100422324776)), (((((1304131,1305653),100422),14081055221419),100422324776), ((((1305653,1307101),108),14082221601606),100530408785)),
    (((((1305653,1307101),100530),14082221601606),100530408785), ((((1307101,1308647),103),14083330010703),100633229420)), (((((1307101,1308647),100633),14083330010703),100633229420), ((((1308647,1310137),109),14084512081898),100742999983)), (((((1308647,1310137),100742),14084512081898),100742999983), ((((1310137,1311553),106),14085650014743),100848785668)), (((((1310137,1311553),100848),14085650014743),100848785668), ((((1311553,1313041),101),14086730234098),100949309652)),
    (((((1311553,1313041),100949),14086730234098),100949309652), ((((1313041,1314571),105),14087864123882),101054936723)), (((((1313041,1314571),101054),14087864123882),101054936723), ((((1314571,1316239),109),14089028679513),101163536344)), (((((1314571,1316239),101163),14089028679513),101163536344), ((((1316239,1317787),118),14090296730209),101281921004)), (((((1316239,1317787),101281),14090296730209),101281921004), ((((1317787,1319371),110),14091472117377),101391779256)),
    (((((1317787,1319371),101391),14091472117377),101391779256), ((((1319371,1321139),113),14092673410734),101504182872)), (((((1319371,1321139),101504),14092673410734),101504182872), ((((1321139,1322593),125),14094012546179),101629632165)), (((((1321139,1322593),101629),14094012546179),101629632165), ((((1322593,1323997),103),14095112506500),101732792511)), (((((1322593,1323997),101732),14095112506500),101732792511), ((((1323997,1325483),100),14096173494514),101832397754)),
    (((((1323997,1325483),101832),14096173494514),101832397754), ((((1325483,1326887),105),14097295224180),101937812235)), (((((1325483,1326887),101937),14097295224180),101937812235), ((((1326887,1328473),100),14098353900106),102037402065)), (((((1326887,1328473),102037),14098353900106),102037402065), ((((1328473,1330031),112),14099548465205),102149892697)), (((((1328473,1330031),102149),14099548465205),102149892697), ((((1330031,1331633),111),14100720553102),102260388092)),
    (((((1330031,1331633),102260),14100720553102),102260388092), ((((1331633,1333219),113),14101924311500),102373994454)), (((((1331633,1333219),102373),14101924311500),102373994454), ((((1333219,1334819),113),14103114621649),102486456624)), (((((1333219,1334819),102486),14103114621649),102486456624), ((((1334819,1336481),113),14104314005012),102599901912)), (((((1334819,1336481),102599),14104314005012),102599901912), ((((1336481,1338229),118),14105558343137),102717732997)),
    (((((1336481,1338229),102717),14105558343137),102717732997), ((((1338229,1339859),124),14106865400913),102841650030)), (((((1338229,1339859),102841),14106865400913),102841650030), ((((1339859,1341467),116),14108082687428),102957191617)), (((((1339859,1341467),102957),14108082687428),102957191617), ((((1341467,1342969),114),14109282094136),103071163985)), (((((1341467,1342969),103071),14109282094136),103071163985), ((((1342969,1344491),106),14110401137510),103177614503))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((1199953,1201001),93002),13997800692057),93002220717), true)) = (((((1342969,1344491),103177),14110401137510),103177614503), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 1199953 1201001 93002 13997800692057 93002220717 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 1201001 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk15 :
    (2 ≤ 1342969 ∧ 0 < 14110401137510 ∧ 1342969 ≤ 1344491 ∧ 103177 = ((Finset.range 1344491).filter Nat.Prime).card ∧ Real.log (1342969:ℝ) ≤ (14110401137510:ℝ)/1000000000000 ∧ (103177614503:ℝ)/1000000 ≤ liPV (1342969:ℝ) ∧ 103177 * 1000000 + 1 ≤ 103177614503) →
    (∀ p : ℕ, 10201 ≤ p → p < 1344491 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 1502959 ∧ 0 < 14222954134701 ∧ 1502959 ≤ 1504339 ∧ 114470 = ((Finset.range 1504339).filter Nat.Prime).card ∧ Real.log (1502959:ℝ) ≤ (14222954134701:ℝ)/1000000000000 ∧ (114470235201:ℝ)/1000000 ≤ liPV (1502959:ℝ) ∧ 114470 * 1000000 + 1 ≤ 114470235201)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 1504339 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((1342969,1344491),103177),14110401137510),103177614503), ((((1344491,1346063),108),14111533805654),103285473865)), (((((1344491,1346063),103285),14111533805654),103285473865), ((((1346063,1347713),111),14112702338366),103396867486)), (((((1346063,1347713),103396),14112702338366),103396867486), ((((1347713,1349401),117),14113927384702),103513778357)), (((((1347713,1349401),103513),14113927384702),103513778357), ((((1349401,1351127),120),14115179093175),103633371227)),
    (((((1349401,1351127),103633),14115179093175),103633371227), ((((1351127,1352903),122),14116457361897),103755645395)), (((((1351127,1352903),103755),14116457361897),103755645395), ((((1352903,1354687),126),14117770956982),103881450138)), (((((1352903,1354687),103881),14117770956982),103881450138), ((((1354687,1356371),126),14119088734239),104007809793)), (((((1354687,1356371),104007),14119088734239),104007809793), ((((1356371,1358183),120),14120331053820),104127075695)),
    (((((1356371,1358183),104127),14120331053820),104127075695), ((((1358183,1359979),128),14121666079959),104255395226)), (((((1358183,1359979),104255),14121666079959),104255395226), ((((1359979,1361741),127),14122987561360),104382569731)), (((((1359979,1361741),104382),14122987561360),104382569731), ((((1361741,1363469),125),14124282331027),104507325145)), (((((1361741,1363469),104507),14124282331027),104507325145), ((((1363469,1365163),122),14125550490350),104629662147)),
    (((((1363469,1365163),104629),14125550490350),104629662147), ((((1365163,1366921),120),14126792138341),104749581401)), (((((1365163,1366921),104749),14126792138341),104749581401), ((((1366921,1368659),125),14128079068205),104874020115)), (((((1366921,1368659),104874),14128079068205),104874020115), ((((1368659,1370431),123),14129349731272),104997032010)), (((((1368659,1370431),104997),14129349731272),104997032010), ((((1370431,1372211),125),14130643591824),105122438970)),
    (((((1370431,1372211),105122),14130643591824),105122438970), ((((1372211,1374073),126),14131941610488),105248400548)), (((((1372211,1374073),105248),14131941610488),105248400548), ((((1374073,1375879),132),14133297624861),105380152478)), (((((1374073,1375879),105380),14133297624861),105380152478), ((((1375879,1377659),127),14134611102524),105507929877)), (((((1375879,1377659),105507),14134611102524),105507929877), ((((1377659,1379237),126),14135903984809),105633856123)),
    (((((1377659,1379237),105633),14135903984809),105633856123), ((((1379237,1380793),112),14137048750643),105745482238)), (((((1379237,1380793),105745),14137048750643),105745482238), ((((1380793,1382237),110),14138176274741),105855543250)), (((((1380793,1382237),105855),14138176274741),105855543250), ((((1382237,1383959),102),14139221504170),105957674285)), (((((1382237,1383959),105957),14139221504170),105957674285), ((((1383959,1385609),122),14140466535415),106079457802)),
    (((((1383959,1385609),106079),14140466535415),106079457802), ((((1385609,1387231),117),14141658057124),106196139272)), (((((1385609,1387231),106196),14141658057124),106196139272), ((((1387231,1388953),114),14142827976909),106310831116)), (((((1387231,1388953),106310),14142827976909),106310831116), ((((1388953,1390681),122),14144068528849),106432583598)), (((((1388953,1390681),106432),14144068528849),106432583598), ((((1390681,1392473),122),14145311858169),106554749577)),
    (((((1390681,1392473),106554),14145311858169),106554749577), ((((1392473,1394177),127),14146599605991),106681428888)), (((((1392473,1394177),106681),14146599605991),106681428888), ((((1394177,1395871),120),14147822579967),106801876651)), (((((1394177,1395871),106801),14147822579967),106801876651), ((((1395871,1397359),120),14149036896144),106921607247)), (((((1395871,1397359),106921),14149036896144),106921607247), ((((1397359,1398731),105),14150102329455),107026769452)),
    (((((1397359,1398731),107026),14150102329455),107026769452), ((((1398731,1399943),97),14151083699949),107123726516)), (((((1398731,1399943),107123),14151083699949),107123726516), ((((1399943,1401287),86),14151949824462),107209371043)), (((((1399943,1401287),107209),14151949824462),107209371043), ((((1401287,1402711),95),14152909403008),107304337066)), (((((1401287,1402711),107304),14152909403008),107304337066), ((((1402711,1404181),100),14153925095690),107404948807)),
    (((((1402711,1404181),107404),14153925095690),107404948807), ((((1404181,1405693),104),14154972517634),107508803077)), (((((1404181,1405693),107508),14154972517634),107508803077), ((((1405693,1407293),107),14156048722580),107615616599)), (((((1405693,1407293),107615),14156048722580),107615616599), ((((1407293,1408873),113),14157186303908),107728637943)), (((((1407293,1408873),107728),14157186303908),107728637943), ((((1408873,1410463),112),14158308396972),107840237614)),
    (((((1408873,1410463),107840),14158308396972),107840237614), ((((1410463,1412051),112),14159436322250),107952534688)), (((((1410463,1412051),107952),14159436322250),107952534688), ((((1412051,1413509),112),14160561560368),108064681585)), (((((1412051,1413509),108064),14160561560368),108064681585), ((((1413509,1415231),103),14161593568276),108167639848)), (((((1413509,1415231),108167),14161593568276),108167639848), ((((1415231,1417123),122),14162811071628),108289231101)),
    (((((1415231,1417123),108289),14162811071628),108289231101), ((((1417123,1419083),133),14164147063022),108422814093)), (((((1417123,1419083),108422),14164147063022),108422814093), ((((1419083,1421039),139),14165529191341),108561184888)), (((((1419083,1421039),108561),14165529191341),108561184888), ((((1421039,1423127),138),14166906597180),108699259844)), (((((1421039,1423127),108699),14166906597180),108699259844), ((((1423127,1425071),147),14168374866176),108846637938)),
    (((((1423127,1425071),108846),14168374866176),108846637938), ((((1425071,1426883),137),14169739940026),108983838307)), (((((1425071,1426883),108983),14169739940026),108983838307), ((((1426883,1428769),128),14171010647931),109111710709)), (((((1426883,1428769),109111),14171010647931),109111710709), ((((1428769,1430687),133),14172331537365),109244793103)), (((((1428769,1430687),109244),14172331537365),109244793103), ((((1430687,1432481),136),14173673051479),109380120811)),
    (((((1430687,1432481),109380),14173673051479),109380120811), ((((1432481,1434161),126),14174926208987),109506687906)), (((((1432481,1434161),109506),14174926208987),109506687906), ((((1434161,1435669),119),14176098312232),109625202137)), (((((1434161,1435669),109625),14176098312232),109625202137), ((((1435669,1437263),106),14177149245661),109731574428)), (((((1435669,1437263),109731),14177149245661),109731574428), ((((1437263,1438849),113),14178258913531),109844004475)),
    (((((1437263,1438849),109844),14178258913531),109844004475), ((((1438849,1440473),111),14179361791419),109955861528)), (((((1438849,1440473),109955),14179361791419),109955861528), ((((1440473,1442017),115),14180489834879),110070389626)), (((((1440473,1442017),110070),14180489834879),110070389626), ((((1442017,1443613),109),14181561130981),110179267503)), (((((1442017,1443613),110179),14181561130981),110179267503), ((((1443613,1445261),112),14182667302018),110291803611)),
    (((((1443613,1445261),110291),14182667302018),110291803611), ((((1445261,1446881),116),14183808231101),110407997104)), (((((1445261,1446881),110407),14183808231101),110407997104), ((((1446881,1448449),115),14184928508164),110522207332)), (((((1446881,1448449),110522),14184928508164),110522207332), ((((1448449,1450051),110),14186011631784),110632742967)), (((((1448449,1450051),110632),14186011631784),110632742967), ((((1450051,1451641),113),14187117031243),110745666710)),
    (((((1450051,1451641),110745),14187117031243),110745666710), ((((1451641,1453267),112),14188212943671),110857735887)), (((((1451641,1453267),110857),14188212943671),110857735887), ((((1453267,1454839),115),14189332428469),110972333532)), (((((1453267,1454839),110972),14189332428469),110972333532), ((((1454839,1456229),111),14190413544601),111083116761)), (((((1454839,1456229),111083),14190413544601),111083116761), ((((1456229,1457791),98),14191368520650),111181066914)),
    (((((1456229,1457791),111181),14191368520650),111181066914), ((((1457791,1459421),110),14192440579285),111291129657)), (((((1457791,1459421),111291),14192440579285),111291129657), ((((1459421,1461001),114),14193558084747),111405975004)), (((((1459421,1461001),111405),14193558084747),111405975004), ((((1461001,1462427),112),14194640120259),111517288863)), (((((1461001,1462427),111517),14194640120259),111517288863), ((((1462427,1463899),100),14195615687378),111617745862)),
    (((((1462427,1463899),111617),14195615687378),111617745862), ((((1463899,1465351),104),14196621727120),111721436172)), (((((1463899,1465351),111721),14196621727120),111721436172), ((((1465351,1466713),102),14197613107249),111823710451)), (((((1465351,1466713),111823),14197613107249),111823710451), ((((1466713,1468213),96),14198542145701),111919638928)), (((((1466713,1468213),111919),14198542145701),111919638928), ((((1468213,1469731),106),14199564318071),112025279771)),
    (((((1468213,1469731),112025),14199564318071),112025279771), ((((1469731,1471409),107),14200597693886),112132180566)), (((((1469731,1471409),112132),14200597693886),112132180566), ((((1471409,1472971),118),14201738748161),112250339855)), (((((1471409,1472971),112250),14201738748161),112250339855), ((((1472971,1474523),110),14202799752616),112360322275)), (((((1472971,1474523),112360),14202799752616),112360322275), ((((1474523,1476253),109),14203852850703),112469592450)),
    (((((1474523,1476253),112469),14203852850703),112469592450), ((((1476253,1477871),122),14205025423749),112591385357)), (((((1476253,1477871),112591),14205025423749),112591385357), ((((1477871,1479343),114),14206120841656),112705284313)), (((((1477871,1479343),112705),14206120841656),112705284313), ((((1479343,1480783),103),14207116373345),112808897987)), (((((1479343,1480783),112808),14207116373345),112808897987), ((((1480783,1482293),102),14208089304981),112910252168)),
    (((((1480783,1482293),112910),14208089304981),112910252168), ((((1482293,1483717),106),14209108516188),113016525838)), (((((1482293,1483717),113016),14209108516188),113016525838), ((((1483717,1485191),100),14210068728805),113116739855)), (((((1483717,1485191),113116),14210068728805),113116739855), ((((1485191,1486747),104),14211061686568),113220465494)), (((((1485191,1486747),113220),14211061686568),113220465494), ((((1486747,1488241),109),14212108814836),113329953628)),
    (((((1486747,1488241),113329),14212108814836),113329953628), ((((1488241,1489673),106),14213113188721),113435071537)), (((((1488241,1489673),113435),14213113188721),113435071537), ((((1489673,1491031),100),14214074935845),113535820155)), (((((1489673,1491031),113535),14214074935845),113535820155), ((((1491031,1492343),96),14214986130044),113631356195)), (((((1491031,1492343),113631),14214986130044),113631356195), ((((1492343,1493641),92),14215865671186),113723650296)),
    (((((1492343,1493641),113723),14215865671186),113723650296), ((((1493641,1494859),91),14216735066390),113814953935)), (((((1493641,1494859),113814),14216735066390),113814953935), ((((1494859,1496141),86),14217550191081),113900625156)), (((((1494859,1496141),113900),14217550191081),113900625156), ((((1496141,1497347),90),14218407429517),113990792681)), (((((1496141,1497347),113990),14218407429517),113990792681), ((((1497347,1498687),85),14219213178575),114075609901)),
    (((((1497347,1498687),114075),14219213178575),114075609901), ((((1498687,1500151),94),14220107694520),114169845622)), (((((1498687,1500151),114169),14220107694520),114169845622), ((((1500151,1501561),103),14221084072783),114272794891)), (((((1500151,1501561),114272),14221084072783),114272794891), ((((1501561,1502959),99),14222023536733),114371940172)), (((((1501561,1502959),114371),14222023536733),114371940172), ((((1502959,1504339),99),14222954134701),114470235201))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((1342969,1344491),103177),14110401137510),103177614503), true)) = (((((1502959,1504339),114470),14222954134701),114470235201), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 1342969 1344491 103177 14110401137510 103177614503 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 1344491 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk16 :
    (2 ≤ 1502959 ∧ 0 < 14222954134701 ∧ 1502959 ≤ 1504339 ∧ 114470 = ((Finset.range 1504339).filter Nat.Prime).card ∧ Real.log (1502959:ℝ) ≤ (14222954134701:ℝ)/1000000000000 ∧ (114470235201:ℝ)/1000000 ≤ liPV (1502959:ℝ) ∧ 114470 * 1000000 + 1 ≤ 114470235201) →
    (∀ p : ℕ, 10201 ≤ p → p < 1504339 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 1665107 ∧ 0 < 14325407688892 ∧ 1665107 ≤ 1667179 ∧ 125829 = ((Finset.range 1667179).filter Nat.Prime).card ∧ Real.log (1665107:ℝ) ≤ (14325407688892:ℝ)/1000000000000 ∧ (125829118614:ℝ)/1000000 ≤ liPV (1665107:ℝ) ∧ 125829 * 1000000 + 1 ≤ 125829118614)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 1667179 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((1502959,1504339),114470),14222954134701),114470235201), ((((1504339,1505459),97),14223871902145),114567258324)), (((((1504339,1505459),114567),14223871902145),114567258324), ((((1505459,1506563),78),14224616138173),114645997128)), (((((1505459,1506563),114645),14224616138173),114645997128), ((((1506563,1507697),78),14225349200582),114723607062)), (((((1506563,1507697),114723),14225349200582),114723607062), ((((1507697,1508833),80),14226101624099),114803321799)),
    (((((1507697,1508833),114803),14226101624099),114803321799), ((((1508833,1509967),80),14226854807430),114883172901)), (((((1508833,1509967),114883),14226854807430),114883172901), ((((1509967,1510963),79),14227606099371),114962879206)), (((((1509967,1510963),114962),14227606099371),114962879206), ((((1510963,1511977),70),14228265498985),115032882331)), (((((1510963,1511977),115032),14228265498985),115032882331), ((((1511977,1513069),72),14228936369092),115104147241)),
    (((((1511977,1513069),115104),14228936369092),115104147241), ((((1513069,1514039),76),14229658341617),115180890311)), (((((1513069,1514039),115180),14229658341617),115180890311), ((((1514039,1515053),69),14230299217354),115249056257)), (((((1514039,1515053),115249),14230299217354),115249056257), ((((1515053,1516157),71),14230968724943),115320310986)), (((((1515053,1516157),115320),14230968724943),115320310986), ((((1516157,1517261),77),14231697146960),115397886289)),
    (((((1516157,1517261),115397),14231697146960),115397886289), ((((1517261,1518337),78),14232425038765),115475457623)), (((((1517261,1518337),115475),14232425038765),115475457623), ((((1518337,1519451),76),14233133960070),115551057752)), (((((1518337,1519451),115551),14233133960070),115551057752), ((((1519451,1520587),78),14233867388507),115629323808)), (((((1519451,1520587),115629),14233867388507),115629323808), ((((1520587,1521791),80),14234614747622),115709131362)),
    (((((1520587,1521791),115709),14234614747622),115709131362), ((((1521791,1523117),84),14235406233798),115793711557)), (((((1521791,1523117),115793),14235406233798),115793711557), ((((1523117,1524337),93),14236277196130),115886856731)), (((((1523117,1524337),115886),14236277196130),115886856731), ((((1524337,1525501),86),14237077864536),115972550880)), (((((1524337,1525501),115972),14237077864536),115972550880), ((((1525501,1526741),82),14237841183807),116054307036)),
    (((((1525501,1526741),116054),14237841183807),116054307036), ((((1526741,1528013),87),14238653701340),116141396403)), (((((1526741,1528013),116141),14238653701340),116141396403), ((((1528013,1529369),89),14239486501674),116230728077)), (((((1528013,1529369),116230),14239486501674),116230728077), ((((1529369,1530709),95),14240373535150),116325953261)), (((((1529369,1530709),116325),14240373535150),116325953261), ((((1530709,1532183),95),14241249329877),116420049020)),
    (((((1530709,1532183),116420),14241249329877),116420049020), ((((1532183,1533793),103),14242211818999),116523547675)), (((((1532183,1533793),116523),14242211818999),116523547675), ((((1533793,1535441),113),14243262055629),116636587743)), (((((1533793,1535441),116636),14243262055629),116636587743), ((((1535441,1536989),116),14244335939315),116752287209)), (((((1535441,1536989),116752),14244335939315),116752287209), ((((1536989,1538461),108),14245343610854),116860958136)),
    (((((1536989,1538461),116860),14245343610854),116860958136), ((((1538461,1539997),104),14246300869216),116964286672)), (((((1538461,1539997),116964),14246300869216),116964286672), ((((1539997,1541503),108),14247298771497),117072100354)), (((((1539997,1541503),117072),14247298771497),117072100354), ((((1541503,1543067),105),14248276217626),117177800973)), (((((1541503,1543067),117177),14248276217626),117177800973), ((((1543067,1544863),110),14249290297473),117287564728)),
    (((((1543067,1544863),117287),14249290297473),117287564728), ((((1544863,1546469),126),14250453536410),117413600944)), (((((1544863,1546469),117413),14250453536410),117413600944), ((((1546469,1548073),113),14251492570812),117526294999)), (((((1546469,1548073),117526),14251492570812),117526294999), ((((1548073,1549577),112),14252529234814),117638840517)), (((((1548073,1549577),117638),14252529234814),117638840517), ((((1549577,1551113),106),14253500293598),117744362049)),
    (((((1549577,1551113),117744),14253500293598),117744362049), ((((1551113,1552723),108),14254491040902),117852121304)), (((((1551113,1552723),117852),14254491040902),117852121304), ((((1552723,1554359),113),14255528466943),117965064050)), (((((1552723,1554359),117965),14255528466943),117965064050), ((((1554359,1555907),114),14256581545139),118079822301)), (((((1554359,1555907),118079),14256581545139),118079822301), ((((1555907,1557397),109),14257576958477),118188399936)),
    (((((1555907,1557397),118188),14257576958477),118188399936), ((((1557397,1558867),104),14258534141018),118292902261)), (((((1557397,1558867),118292),14258534141018),118292902261), ((((1558867,1560239),103),14259477578488),118395994999)), (((((1558867,1560239),118395),14259477578488),118395994999), ((((1560239,1561711),97),14260357317805),118492208737)), (((((1560239,1561711),118492),14260357317805),118492208737), ((((1561711,1563389),103),14261300318245),118595428541)),
    (((((1561711,1563389),118595),14261300318245),118595428541), ((((1563389,1565023),118),14262374203986),118713085187)), (((((1563389,1565023),118713),14262374203986),118713085187), ((((1565023,1566571),114),14263418823525),118827648168)), (((((1565023,1566571),118827),14263418823525),118827648168), ((((1566571,1568173),109),14264407457511),118936173783)), (((((1566571,1568173),118936),14264407457511),118936173783), ((((1568173,1569839),112),14265429550634),119048477260)),
    (((((1568173,1569839),119048),14265429550634),119048477260), ((((1569839,1571551),117),14266491369492),119165258738)), (((((1569839,1571551),119165),14266491369492),119165258738), ((((1571551,1573133),120),14267581332962),119285255624)), (((((1571551,1573133),119285),14267581332962),119285255624), ((((1573133,1574681),111),14268587475478),119396132453)), (((((1573133,1574681),119396),14268587475478),119396132453), ((((1574681,1576321),108),14269571015247),119504618777)),
    (((((1574681,1576321),119504),14269571015247),119504618777), ((((1576321,1577909),115),14270611954066),119619544455)), (((((1576321,1577909),119619),14270611954066),119619544455), ((((1577909,1579621),111),14271618855996),119730818164)), (((((1577909,1579621),119730),14271618855996),119730818164), ((((1579621,1581299),120),14272703248018),119850771963)), (((((1579621,1581299),119850),14272703248018),119850771963), ((((1581299,1583107),118),14273764964329),119968334663)),
    (((((1581299,1583107),119968),14273764964329),119968334663), ((((1583107,1584899),126),14274907674967),120094995538)), (((((1583107,1584899),120094),14274907674967),120094995538), ((((1584899,1586777),126),14276038986078),120220525522)), (((((1584899,1586777),120220),14276038986078),120220525522), ((((1586777,1588751),132),14277223218151),120352069155)), (((((1586777,1588751),120352),14277223218151),120352069155), ((((1588751,1590541),138),14278466476127),120490325309)),
    (((((1588751,1590541),120490),14278466476127),120490325309), ((((1590541,1592639),125),14279592513114),120615683964)), (((((1590541,1592639),120615),14279592513114),120615683964), ((((1592639,1594693),147),14280910691984),120762600137)), (((((1592639,1594693),120762),14280910691984),120762600137), ((((1594693,1596697),144),14282199544408),120906422004)), (((((1594693,1596697),120906),14282199544408),120906422004), ((((1596697,1598699),140),14283455423675),121046730351)),
    (((((1596697,1598699),121046),14283455423675),121046730351), ((((1598699,1600877),140),14284708476671),121186886360)), (((((1598699,1600877),121186),14284708476671),121186886360), ((((1600877,1602833),153),14286069907273),121339349823)), (((((1600877,1602833),121339),14286069907273),121339349823), ((((1602833,1604513),137),14287290991732),121476260558)), (((((1602833,1604513),121476),14287290991732),121476260558), ((((1604513,1606321),117),14288338586944),121593843265)),
    (((((1604513,1606321),121593),14288338586944),121593843265), ((((1606321,1608083),127),14289464774218),121720375029)), (((((1606321,1608083),121720),14289464774218),121720375029), ((((1608083,1609991),123),14290561089541),121843677922)), (((((1608083,1609991),121843),14290561089541),121843677922), ((((1609991,1611763),134),14291746892122),121977187079)), (((((1609991,1611763),121977),14291746892122),121977187079), ((((1611763,1613741),124),14292846914148),122101169945)),
    (((((1611763,1613741),122101),14292846914148),122101169945), ((((1613741,1615717),138),14294073389298),122239554906)), (((((1613741,1615717),122239),14294073389298),122239554906), ((((1615717,1617767),138),14295297124210),122377788095)), (((((1615717,1617767),122377),14295297124210),122377788095), ((((1617767,1619741),144),14296565106534),122521185534)), (((((1617767,1619741),122521),14296565106534),122521185534), ((((1619741,1621679),138),14297784563133),122659254764)),
    (((((1619741,1621679),122659),14297784563133),122659254764), ((((1621679,1623679),135),14298980335501),122794794566)), (((((1621679,1623679),122794),14298980335501),122794794566), ((((1623679,1625747),140),14300212865321),122934658646)), (((((1623679,1625747),122934),14300212865321),122934658646), ((((1625747,1627603),145),14301485705683),123079265436)), (((((1625747,1627603),123079),14301485705683),123079265436), ((((1627603,1629359),130),14302626683570),123209036981)),
    (((((1627603,1629359),123209),14302626683570),123209036981), ((((1629359,1631171),122),14303704989165),123331807000)), (((((1629359,1631171),123331),14303704989165),123331807000), ((((1631171,1632941),127),14304816465023),123458482539)), (((((1631171,1632941),123458),14304816465023),123458482539), ((((1632941,1634579),124),14305900986741),123582212393)), (((((1632941,1634579),123582),14305900986741),123582212393), ((((1634579,1636157),114),14306903582067),123696706583)),
    (((((1634579,1636157),123696),14306903582067),123696706583), ((((1636157,1637773),110),14307868502577),123806999263)), (((((1636157,1637773),123806),14307868502577),123806999263), ((((1637773,1639723),113),14308855695421),123919940209)), (((((1637773,1639723),123919),14308855695421),123919940209), ((((1639723,1641797),137),14310045628366),124056213779)), (((((1639723,1641797),124056),14310045628366),124056213779), ((((1641797,1643797),145),14311309676904),124201140523)),
    (((((1641797,1643797),124201),14311309676904),124201140523), ((((1643797,1645757),139),14312527112930),124340884188)), (((((1643797,1645757),124340),14312527112930),124340884188), ((((1645757,1647689),137),14313718763978),124477821454)), (((((1645757,1647689),124477),14313718763978),124477821454), ((((1647689,1649707),135),14314892003330),124612791323)), (((((1647689,1649707),124612),14314892003330),124612791323), ((((1649707,1651681),141),14316115999632),124753757364)),
    (((((1649707,1651681),124753),14316115999632),124753757364), ((((1651681,1653583),138),14317311860427),124891638161)), (((((1651681,1653583),124891),14317311860427),124891638161), ((((1653583,1655393),133),14318462751982),125024478984)), (((((1653583,1655393),125024),14318462751982),125024478984), ((((1655393,1657099),126),14319556746126),125150884369)), (((((1655393,1657099),125150),14319556746126),125150884369), ((((1657099,1659011),120),14320586786442),125270017846)),
    (((((1657099,1659011),125270),14320586786442),125270017846), ((((1659011,1661021),133),14321739944941),125403526548)), (((((1659011,1661021),125403),14321739944941),125403526548), ((((1661021,1662959),140),14322950776794),125543866686)), (((((1661021,1662959),125543),14322950776794),125543866686), ((((1662959,1665107),136),14324116848926),125679168488)), (((((1662959,1665107),125679),14324116848926),125679168488), ((((1665107,1667179),150),14325407688892),125829118614))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((1502959,1504339),114470),14222954134701),114470235201), true)) = (((((1665107,1667179),125829),14325407688892),125829118614), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 1502959 1504339 114470 14222954134701 114470235201 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 1504339 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk17 :
    (2 ≤ 1665107 ∧ 0 < 14325407688892 ∧ 1665107 ≤ 1667179 ∧ 125829 = ((Finset.range 1667179).filter Nat.Prime).card ∧ Real.log (1665107:ℝ) ≤ (14325407688892:ℝ)/1000000000000 ∧ (125829118614:ℝ)/1000000 ≤ liPV (1665107:ℝ) ∧ 125829 * 1000000 + 1 ≤ 125829118614) →
    (∀ p : ℕ, 10201 ≤ p → p < 1667179 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 1868189 ∧ 0 < 14440487815884 ∧ 1868189 ≤ 1869929 ∧ 139947 = ((Finset.range 1869929).filter Nat.Prime).card ∧ Real.log (1868189:ℝ) ≤ (14440487815884:ℝ)/1000000000000 ∧ (139947747303:ℝ)/1000000 ≤ liPV (1868189:ℝ) ∧ 139947 * 1000000 + 1 ≤ 139947747303)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 1869929 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((1665107,1667179),125829),14325407688892),125829118614), ((((1667179,1669049),144),14326651279791),125973750448)), (((((1667179,1669049),125973),14326651279791),125973750448), ((((1669049,1670813),131),14327772306411),126104271303)), (((((1669049,1670813),126104),14327772306411),126104271303), ((((1670813,1672753),123),14328828637581),126227384295)), (((((1670813,1672753),126227),14328828637581),126227384295), ((((1672753,1674637),135),14329989075402),126362770196)),
    (((((1672753,1674637),126362),14329989075402),126362770196), ((((1674637,1676471),132),14331114728644),126494237564)), (((((1674637,1676471),126494),14331114728644),126494237564), ((((1676471,1678267),128),14332209292106),126622205970)), (((((1676471,1678267),126622),14332209292106),126622205970), ((((1678267,1679903),125),14333280016660),126747513438)), (((((1678267,1679903),126747),14333280016660),126747513438), ((((1679903,1681573),114),14334254356930),126861649515)),
    (((((1679903,1681573),126861),14334254356930),126861649515), ((((1681573,1683299),117),14335247968153),126978149615)), (((((1681573,1683299),126978),14335247968153),126978149615), ((((1683299,1685209),120),14336273861652),127098547824)), (((((1683299,1685209),127098),14336273861652),127098547824), ((((1685209,1687009),133),14337407895003),127231771032)), (((((1685209,1687009),127231),14337407895003),127231771032), ((((1687009,1688887),126),14338475441748),127357312060)),
    (((((1687009,1688887),127357),14338475441748),127357312060), ((((1688887,1690847),131),14339588035381),127488283242)), (((((1688887,1690847),127488),14339588035381),127488283242), ((((1690847,1692763),136),14340747890105),127624962250)), (((((1690847,1692763),127624),14340747890105),127624962250), ((((1692763,1694681),134),14341880408456),127758562275)), (((((1692763,1694681),127758),14341880408456),127758562275), ((((1694681,1696577),134),14343012825823),127892291198)),
    (((((1694681,1696577),127892),14343012825823),127892291198), ((((1696577,1698413),132),14344130995069),128024475841)), (((((1696577,1698413),128024),14344130995069),128024475841), ((((1698413,1700161),128),14345212588937),128152467611)), (((((1698413,1700161),128152),14345212588937),128152467611), ((((1700161,1701829),122),14346241255759),128274315737)), (((((1700161,1701829),128274),14346241255759),128274315737), ((((1701829,1703557),116),14347221858369),128390579148)),
    (((((1701829,1703557),128390),14347221858369),128390579148), ((((1703557,1705309),121),14348236721384),128511016320)), (((((1703557,1705309),128511),14348236721384),128511016320), ((((1705309,1707137),122),14349264629291),128633117539)), (((((1705309,1707137),128633),14349264629291),128633117539), ((((1707137,1708961),127),14350336001660),128760506067)), (((((1707137,1708961),128760),14350336001660),128760506067), ((((1708961,1710689),127),14351403886818),128887606371)),
    (((((1708961,1710689),128887),14351403886818),128887606371), ((((1710689,1712467),121),14352414516649),129008008467)), (((((1710689,1712467),129008),14352414516649),129008008467), ((((1712467,1714411),123),14353453324207),129131885575)), (((((1712467,1714411),129131),14353453324207),129131885575), ((((1714411,1716311),136),14354587884709),129267318008)), (((((1714411,1716311),129267),14354587884709),129267318008), ((((1716311,1718281),132),14355695523391),129399674760)),
    (((((1716311,1718281),129399),14355695523391),129399674760), ((((1718281,1720181),137),14356842675786),129536897037)), (((((1718281,1720181),129536),14356842675786),129536897037), ((((1720181,1722073),133),14357947821166),129669233015)), (((((1720181,1722073),129669),14357947821166),129669233015), ((((1722073,1724263),132),14359047100995),129801001673)), (((((1722073,1724263),129801),14359047100995),129801001673), ((((1724263,1726343),152),14360318016134),129953512002)),
    (((((1724263,1726343),129953),14360318016134),129953512002), ((((1726343,1728323),145),14361523601620),130098349506)), (((((1726343,1728323),130098),14361523601620),130098349506), ((((1728323,1730429),138),14362669877538),130236212380)), (((((1728323,1730429),130236),14362669877538),130236212380), ((((1730429,1732529),146),14363887657977),130382836278)), (((((1730429,1732529),130382),14363887657977),130382836278), ((((1732529,1734713),147),14365100494090),130529030074)),
    (((((1732529,1734713),130529),14365100494090),130529030074), ((((1734713,1736939),152),14366360285182),130681058537)), (((((1734713,1736939),130681),14366360285182),130681058537), ((((1736939,1739173),154),14367642671959),130835996915)), (((((1736939,1739173),130835),14367642671959),130835996915), ((((1739173,1741319),156),14368928016224),130991478231)), (((((1739173,1741319),130991),14368928016224),130991478231), ((((1741319,1743557),149),14370161175373),131140821859)),
    (((((1741319,1743557),131140),14370161175373),131140821859), ((((1743557,1745813),156),14371445582802),131296554274)), (((((1743557,1745813),131296),14371445582802),131296554274), ((((1745813,1748003),157),14372738653080),131453525151)), (((((1745813,1748003),131453),14372738653080),131453525151), ((((1748003,1749961),152),14373992296827),131605890296)), (((((1748003,1749961),131605),14373992296827),131605890296), ((((1749961,1751879),137),14375111805323),131742103232)),
    (((((1749961,1751879),131742),14375111805323),131742103232), ((((1751879,1753691),133),14376207229554),131875523193)), (((((1751879,1753691),131875),14376207229554),131875523193), ((((1753691,1755571),126),14377241013027),132001560246)), (((((1753691,1755571),132001),14377241013027),132001560246), ((((1755571,1757521),131),14378312463482),132132317593)), (((((1755571,1757521),132132),14378312463482),132132317593), ((((1757521,1759561),135),14379422596780),132267933276)),
    (((((1757521,1759561),132267),14379422596780),132267933276), ((((1759561,1761883),142),14380582649478),132409796945)), (((((1759561,1761883),132409),14380582649478),132409796945), ((((1761883,1764229),162),14381901426855),132571257262)), (((((1761883,1764229),132571),14381901426855),132571257262), ((((1764229,1766617),163),14383232071117),132734371395)), (((((1764229,1766617),132734),14383232071117),132734371395), ((((1766617,1768937),166),14384584721654),132900390243)),
    (((((1766617,1768937),132900),14384584721654),132900390243), ((((1768937,1771271),161),14385897104572),133061666646)), (((((1768937,1771271),133061),14385897104572),133061666646), ((((1771271,1773683),162),14387215671358),133223901432)), (((((1771271,1773683),133223),14387215671358),133223901432), ((((1773683,1776011),168),14388576479073),133391542335)), (((((1773683,1776011),133391),14388576479073),133391542335), ((((1776011,1778317),162),14389888141621),133553329973)),
    (((((1776011,1778317),133553),14389888141621),133553329973), ((((1778317,1780483),160),14391185714792),133713574161)), (((((1778317,1780483),133713),14391185714792),133713574161), ((((1780483,1782667),151),14392402979191),133864076584)), (((((1780483,1782667),133864),14392402979191),133864076584), ((((1782667,1784833),151),14393628860940),134015816840)), (((((1782667,1784833),134015),14393628860940),134015816840), ((((1784833,1787039),151),14394843156817),134166293734)),
    (((((1784833,1787039),134166),14394843156817),134166293734), ((((1787039,1789373),153),14396078363613),134319536479)), (((((1787039,1789373),134319),14396078363613),134319536479), ((((1789373,1791697),162),14397383582550),134481656610)), (((((1789373,1791697),134481),14397383582550),134481656610), ((((1791697,1793971),162),14398681518826),134643067546)), (((((1791697,1793971),134643),14398681518826),134643067546), ((((1793971,1796111),157),14399949901905),134800991711)),
    (((((1793971,1796111),134800),14399949901905),134800991711), ((((1796111,1798367),149),14401142075375),134949597182)), (((((1796111,1798367),134949),14401142075375),134949597182), ((((1798367,1800493),157),14402397334303),135106244591)), (((((1798367,1800493),135106),14402397334303),135106244591), ((((1800493,1802687),147),14403578819691),135253852845)), (((((1800493,1802687),135253),14403578819691),135253852845), ((((1802687,1804961),153),14404796632997),135406169655)),
    (((((1802687,1804961),135406),14404796632997),135406169655), ((((1804961,1807093),158),14406057288308),135564026824)), (((((1804961,1807093),135564),14406057288308),135564026824), ((((1807093,1809209),148),14407237780212),135712014058)), (((((1807093,1809209),135712),14407237780212),135712014058), ((((1809209,1811219),146),14408408036593),135858878712)), (((((1809209,1811219),135858),14408408036593),135858878712), ((((1811219,1813337),140),14409518402666),135998375212)),
    (((((1811219,1813337),135998),14409518402666),135998375212), ((((1813337,1815383),147),14410687097670),136145355422)), (((((1813337,1815383),136145),14410687097670),136145355422), ((((1815383,1817533),142),14411814768155),136287327825)), (((((1815383,1817533),136287),14411814768155),136287327825), ((((1817533,1819841),149),14412998390487),136436504849)), (((((1817533,1819841),136436),14412998390487),136436504849), ((((1819841,1822123),160),14414267438055),136596631024)),
    (((((1819841,1822123),136596),14414267438055),136596631024), ((((1822123,1824341),158),14415520608214),136754939501)), (((((1822123,1824341),136754),14415520608214),136754939501), ((((1824341,1826371),154),14416737129357),136908794946)), (((((1824341,1826371),136908),14416737129357),136908794946), ((((1826371,1828381),141),14417849241303),137049598071)), (((((1826371,1828381),137049),14417849241303),137049598071), ((((1828381,1830341),140),14418949179250),137189003278)),
    (((((1828381,1830341),137189),14418949179250),137189003278), ((((1830341,1832137),135),14420020591722),137324930459)), (((((1830341,1832137),137324),14420020591722),137324930459), ((((1832137,1833983),125),14421001348547),137449475279)), (((((1832137,1833983),137449),14421001348547),137449475279), ((((1833983,1835921),128),14422008407868),137577478560)), (((((1833983,1835921),137577),14422008407868),137577478560), ((((1835921,1838047),134),14423064566385),137711851591)),
    (((((1835921,1838047),137711),14423064566385),137711851591), ((((1838047,1840313),148),14424221898317),137859248465)), (((((1838047,1840313),137859),14424221898317),137859248465), ((((1840313,1842557),157),14425453969289),138016338612)), (((((1840313,1842557),138016),14425453969289),138016338612), ((((1842557,1844683),155),14426672584272),138171890399)), (((((1842557,1844683),138171),14426672584272),138171890399), ((((1844683,1846837),148),14427825750455),138319250433)),
    (((((1844683,1846837),138319),14427825750455),138319250433), ((((1846837,1848997),149),14428992749549),138468539234)), (((((1846837,1848997),138468),14428992749549),138468539234), ((((1848997,1851287),150),14430161633351),138618231764)), (((((1848997,1851287),138618),14430161633351),138618231764), ((((1851287,1853447),158),14431399376344),138776920333)), (((((1851287,1853447),138776),14431399376344),138776920333), ((((1853447,1855411),150),14432565452099),138926587916)),
    (((((1853447,1855411),138926),14432565452099),138926587916), ((((1855411,1857347),136),14433624538312),139062664062)), (((((1855411,1857347),139062),14433624538312),139062664062), ((((1857347,1859243),134),14434667428896),139196790455)), (((((1857347,1859243),139196),14434667428896),139196790455), ((((1859243,1861061),132),14435687719091),139328136255)), (((((1859243,1861061),139328),14435687719091),139328136255), ((((1861061,1863041),126),14436665058657),139454069875)),
    (((((1861061,1863041),139454),14436665058657),139454069875), ((((1863041,1864901),137),14437728402352),139591215609)), (((((1863041,1864901),139591),14437728402352),139591215609), ((((1864901,1866569),129),14438726272039),139720040284)), (((((1864901,1866569),139720),14438726272039),139720040284), ((((1866569,1868189),115),14439620289739),139835559360)), (((((1866569,1868189),139835),14439620289739),139835559360), ((((1868189,1869929),112),14440487815884),139947747303))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((1665107,1667179),125829),14325407688892),125829118614), true)) = (((((1868189,1869929),139947),14440487815884),139947747303), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 1665107 1667179 125829 14325407688892 125829118614 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 1667179 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk18 :
    (2 ≤ 1868189 ∧ 0 < 14440487815884 ∧ 1868189 ≤ 1869929 ∧ 139947 = ((Finset.range 1869929).filter Nat.Prime).card ∧ Real.log (1868189:ℝ) ≤ (14440487815884:ℝ)/1000000000000 ∧ (139947747303:ℝ)/1000000 ≤ liPV (1868189:ℝ) ∧ 139947 * 1000000 + 1 ≤ 139947747303) →
    (∀ p : ℕ, 10201 ≤ p → p < 1869929 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 2034017 ∧ 0 < 14525530959133 ∧ 2034017 ≤ 2035303 ∧ 151397 = ((Finset.range 2035303).filter Nat.Prime).card ∧ Real.log (2034017:ℝ) ≤ (14525530959133:ℝ)/1000000000000 ∧ (151397133847:ℝ)/1000000 ≤ liPV (2034017:ℝ) ∧ 151397 * 1000000 + 1 ≤ 151397133847)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 2035303 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((1868189,1869929),139947),14440487815884),139947747303), ((((1869929,1871641),121),14441418765698),140068237960)), (((((1869929,1871641),140068),14441418765698),140068237960), ((((1871641,1873367),118),14442333889629),140186782110)), (((((1871641,1873367),140186),14442333889629),140186782110), ((((1873367,1875163),120),14443255650077),140306288063)), (((((1873367,1875163),140306),14443255650077),140306288063), ((((1875163,1876951),124),14444213892450),140430632630)),
    (((((1875163,1876951),140430),14444213892450),140430632630), ((((1876951,1878641),124),14445166955251),140554415134)), (((((1876951,1878641),140554),14445166955251),140554415134), ((((1878641,1880497),117),14446066946580),140671405634)), (((((1878641,1880497),140671),14446066946580),140671405634), ((((1880497,1882147),128),14447054407085),140799879115)), (((((1880497,1882147),140799),14447054407085),140799879115), ((((1882147,1883939),115),14447931449988),140914085778)),
    (((((1882147,1883939),140914),14447931449988),140914085778), ((((1883939,1885649),124),14448883101192),141038113286)), (((((1883939,1885649),141038),14448883101192),141038113286), ((((1885649,1887359),118),14449790362209),141156457815)), (((((1885649,1887359),141156),14449790362209),141156457815), ((((1887359,1889117),118),14450696800849),141274794917)), (((((1887359,1889117),141274),14450696800849),141274794917), ((((1889117,1890731),122),14451627827621),141396446028)),
    (((((1889117,1890731),141396),14451627827621),141396446028), ((((1890731,1892413),112),14452481830269),141508125646)), (((((1890731,1892413),141508),14452481830269),141508125646), ((((1892413,1893973),116),14453371037824),141624503458)), (((((1892413,1893973),141624),14453371037824),141624503458), ((((1893973,1895609),108),14454195042609),141732433676)), (((((1893973,1895609),141732),14454195042609),141732433676), ((((1895609,1897177),113),14455058462429),141845615426)),
    (((((1895609,1897177),141845),14455058462429),141845615426), ((((1897177,1898801),109),14455885295312),141954086458)), (((((1897177,1898801),141954),14455885295312),141954086458), ((((1898801,1900529),112),14456740937838),142066424918)), (((((1898801,1900529),142066),14456740937838),142066424918), ((((1900529,1902343),119),14457650571969),142185950169)), (((((1900529,1902343),142185),14457650571969),142185950169), ((((1902343,1904179),126),14458604587850),142311415928)),
    (((((1902343,1904179),142311),14458604587850),142311415928), ((((1904179,1906133),127),14459569248055),142438394897)), (((((1904179,1906133),142438),14459569248055),142438394897), ((((1906133,1908013),135),14460594885942),142573525523)), (((((1906133,1908013),142573),14460594885942),142573525523), ((((1908013,1909799),130),14461580689923),142703529571)), (((((1908013,1909799),142703),14461580689923),142703529571), ((((1909799,1911523),124),14462516304423),142827025212)),
    (((((1909799,1911523),142827),14462516304423),142827025212), ((((1911523,1913221),119),14463418610023),142946226196)), (((((1911523,1913221),142946),14463418610023),142946226196), ((((1913221,1914889),117),14464306512646),143063622220)), (((((1913221,1914889),143063),14464306512646),143063622220), ((((1914889,1916471),115),14465177961015),143178937096)), (((((1914889,1916471),143178),14465177961015),143178937096), ((((1916471,1917967),110),14466003777484),143288300064)),
    (((((1916471,1917967),143288),14466003777484),143288300064), ((((1917967,1919633),103),14466784074403),143391712149)), (((((1917967,1919633),143391),14466784074403),143391712149), ((((1919633,1921267),115),14467652325449),143506869046)), (((((1919633,1921267),143506),14467652325449),143506869046), ((((1921267,1923037),113),14468503167752),143619807336)), (((((1921267,1923037),143619),14468503167752),143619807336), ((((1923037,1924799),123),14469424010707),143742138140)),
    (((((1923037,1924799),143742),14469424010707),143742138140), ((((1924799,1926461),121),14470339850221),143863908308)), (((((1924799,1926461),143863),14470339850221),143863908308), ((((1926461,1927963),115),14471202944432),143978760510)), (((((1926461,1927963),143978),14471202944432),143978760510), ((((1927963,1929497),104),14471982308653),144082550051)), (((((1927963,1929497),144082),14471982308653),144082550051), ((((1929497,1930961),106),14472777650709),144188545054)),
    (((((1929497,1930961),144188),14472777650709),144188545054), ((((1930961,1932367),101),14473536109976),144289697828)), (((((1930961,1932367),144289),14473536109976),144289697828), ((((1932367,1933927),97),14474263979867),144386838195)), (((((1932367,1933927),144386),14474263979867),144386838195), ((((1933927,1935509),108),14475070954240),144494612689)), (((((1933927,1935509),144494),14475070954240),144494612689), ((((1935509,1937071),109),14475888644514),144603900946)),
    (((((1935509,1937071),144603),14475888644514),144603900946), ((((1937071,1938773),108),14476695341903),144711801502)), (((((1937071,1938773),144711),14476695341903),144711801502), ((((1938773,1940327),118),14477573602283),144829366201)), (((((1938773,1940327),144829),14477573602283),144829366201), ((((1940327,1941839),107),14478374819105),144936701657)), (((((1940327,1941839),144936),14478374819105),144936701657), ((((1941839,1943323),105),14479153765744),145041130456)),
    (((((1941839,1943323),145041),14479153765744),145041130456), ((((1943323,1944799),102),14479917697892),145143619927)), (((((1943323,1944799),145143),14479917697892),145143619927), ((((1944799,1946173),102),14480676933366),145245551533)), (((((1944799,1946173),145245),14480676933366),145245551533), ((((1946173,1947497),95),14481383183660),145340434284)), (((((1946173,1947497),145340),14481383183660),145340434284), ((((1947497,1948783),91),14482063261866),145431859866)),
    (((((1947497,1948783),145431),14482063261866),145431859866), ((((1948783,1950227),89),14482723378721),145520657342)), (((((1948783,1950227),145520),14482723378721),145520657342), ((((1950227,1951759),100),14483464079601),145620359794)), (((((1950227,1951759),145620),14483464079601),145620359794), ((((1951759,1953349),106),14484249320800),145726132724)), (((((1951759,1953349),145726),14484249320800),145726132724), ((((1953349,1954709),109),14485063638914),145835904051)),
    (((((1953349,1954709),145835),14485063638914),145835904051), ((((1954709,1956109),94),14485759636802),145929791612)), (((((1954709,1956109),145929),14485759636802),145929791612), ((((1956109,1957639),97),14486475599582),146026435861)), (((((1956109,1957639),146026),14486475599582),146026435861), ((((1957639,1959241),106),14487257458854),146132048759)), (((((1957639,1959241),146132),14487257458854),146132048759), ((((1959241,1960877),110),14488075456900),146242625570)),
    (((((1959241,1960877),146242),14488075456900),146242625570), ((((1960877,1962397),113),14488910125702),146355542764)), (((((1960877,1962397),146355),14488910125702),146355542764), ((((1962397,1963889),105),14489684988778),146460447778)), (((((1962397,1963889),146460),14489684988778),146460447778), ((((1963889,1965517),103),14490444994582),146563414877)), (((((1963889,1965517),146563),14490444994582),146563414877), ((((1965517,1967129),112),14491273618601),146675761559)),
    (((((1965517,1967129),146675),14491273618601),146675761559), ((((1967129,1968817),111),14492093422923),146786997769)), (((((1967129,1968817),146786),14492093422923),146786997769), ((((1968817,1970627),117),14492951158322),146903471625)), (((((1968817,1970627),146903),14492951158322),146903471625), ((((1970627,1972613),125),14493870069788),147028355960)), (((((1970627,1972613),147028),14493870069788),147028355960), ((((1972613,1974751),137),14494877363370),147165374639)),
    (((((1972613,1974751),147165),14494877363370),147165374639), ((((1974751,1976851),147),14495960618024),147312869508)), (((((1974751,1976851),147312),14495960618024),147312869508), ((((1976851,1979039),145),14497023478201),147457732136)), (((((1976851,1979039),147457),14497023478201),147457732136), ((((1979039,1981037),151),14498129676921),147608653907)), (((((1979039,1981037),147608),14498129676921),147608653907), ((((1981037,1982951),138),14499138748551),147746459987)),
    (((((1981037,1982951),147746),14499138748551),147746459987), ((((1982951,1984859),132),14500104442772),147878463428)), (((((1982951,1984859),147878),14500104442772),147878463428), ((((1984859,1986899),132),14501066182447),148010044320)), (((((1984859,1986899),148010),14501066182447),148010044320), ((((1986899,1988837),140),14502093435458),148150718644)), (((((1986899,1988837),148150),14502093435458),148150718644), ((((1988837,1990871),134),14503068349364),148284350027)),
    (((((1988837,1990871),148284),14503068349364),148284350027), ((((1990871,1992839),140),14504090535002),148424591265)), (((((1990871,1992839),148424),14504090535002),148424591265), ((((1992839,1994827),136),14505078558811),148560272500)), (((((1992839,1994827),148560),14505078558811),148560272500), ((((1994827,1996717),137),14506075633375),148697323231)), (((((1994827,1996717),148697),14506075633375),148697323231), ((((1996717,1998427),130),14507022635410),148827609209)),
    (((((1996717,1998427),148827),14507022635410),148827609209), ((((1998427,2000209),118),14507878674696),148945479674)), (((((1998427,2000209),148945),14507878674696),148945479674), ((((2000209,2002001),123),14508769978691),149068305709)), (((((2000209,2002001),149068),14508769978691),149068305709), ((((2002001,2003767),123),14509665483986),149191813398)), (((((2002001,2003767),149191),14509665483986),149191813398), ((((2003767,2005459),122),14510547212592),149313521669)),
    (((((2003767,2005459),149313),14510547212592),149313521669), ((((2005459,2007209),117),14511391265835),149430123112)), (((((2005459,2007209),149430),14511391265835),149430123112), ((((2007209,2008717),120),14512263503515),149550714400)), (((((2007209,2008717),149550),14512263503515),149550714400), ((((2008717,2010227),104),14513014513406),149654623824)), (((((2008717,2010227),149654),14513014513406),149654623824), ((((2010227,2011897),104),14513765954618),149758665674)),
    (((((2010227,2011897),149758),14513765954618),149758665674), ((((2011897,2013511),115),14514596361686),149873725555)), (((((2011897,2013511),149873),14514596361686),149873725555), ((((2013511,2014979),111),14515398268022),149984920888)), (((((2013511,2014979),149984),14515398268022),149984920888), ((((2014979,2016401),102),14516127077113),150086052327)), (((((2014979,2016401),150086),14516127077113),150086052327), ((((2016401,2017837),98),14516832542766),150184009957)),
    (((((2016401,2017837),150184),14516832542766),150184009957), ((((2017837,2019289),98),14517544449234),150282927180)), (((((2017837,2019289),150282),14517544449234),150282927180), ((((2019289,2020771),100),14518263772865),150382941614)), (((((2019289,2020771),150382),14518263772865),150382941614), ((((2020771,2022191),103),14518997425370),150485017354)), (((((2020771,2022191),150485),14518997425370),150485017354), ((((2022191,2023597),97),14519699880680),150582817882)),
    (((((2022191,2023597),150582),14519699880680),150582817882), ((((2023597,2025203),97),14520394924543),150679649519)), (((((2023597,2025203),150679),14520394924543),150679649519), ((((2025203,2026769),111),14521188246064),150790249547)), (((((2025203,2026769),150790),14521188246064),150790249547), ((((2026769,2028263),108),14521961203074),150898089089)), (((((2026769,2028263),150898),14521961203074),150898089089), ((((2028263,2029721),102),14522698065358),151000965143)),
    (((((2028263,2029721),151000),14522698065358),151000965143), ((((2029721,2031251),101),14523416648805),151101357225)), (((((2029721,2031251),151101),14523416648805),151101357225), ((((2031251,2032711),105),14524170163026),151206701602)), (((((2031251,2032711),151206),14524170163026),151206701602), ((((2032711,2034017),101),14524888673714),151307221207)), (((((2032711,2034017),151307),14524888673714),151307221207), ((((2034017,2035303),90),14525530959133),151397133847))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((1868189,1869929),139947),14440487815884),139947747303), true)) = (((((2034017,2035303),151397),14525530959133),151397133847), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 1868189 1869929 139947 14440487815884 139947747303 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 1869929 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk19 :
    (2 ≤ 2034017 ∧ 0 < 14525530959133 ∧ 2034017 ≤ 2035303 ∧ 151397 = ((Finset.range 2035303).filter Nat.Prime).card ∧ Real.log (2034017:ℝ) ≤ (14525530959133:ℝ)/1000000000000 ∧ (151397133847:ℝ)/1000000 ≤ liPV (2034017:ℝ) ∧ 151397 * 1000000 + 1 ≤ 151397133847) →
    (∀ p : ℕ, 10201 ≤ p → p < 2035303 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 2197289 ∧ 0 < 14602742631551 ∧ 2197289 ≤ 2199133 ∧ 162607 = ((Finset.range 2199133).filter Nat.Prime).card ∧ Real.log (2197289:ℝ) ≤ (14602742631551:ℝ)/1000000000000 ∧ (162607328614:ℝ)/1000000 ≤ liPV (2197289:ℝ) ∧ 162607 * 1000000 + 1 ≤ 162607328614)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 2199133 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((2034017,2035303),151397),14525530959133),151397133847), ((((2035303,2036677),88),14526163005787),151485665688)), (((((2035303,2036677),151485),14526163005787),151485665688), ((((2036677,2038117),95),14526837861781),151580251440)), (((((2036677,2038117),151580),14526837861781),151580251440), ((((2038117,2039623),99),14527544646008),151679375898)), (((((2038117,2039623),151679),14527544646008),151679375898), ((((2039623,2041063),104),14528283290488),151783038404)),
    (((((2039623,2041063),151783),14528283290488),151783038404), ((((2041063,2042489),99),14528989054207),151882153004)), (((((2041063,2042489),151882),14528989054207),151882153004), ((((2042489,2043851),98),14529687465816),151980299247)), (((((2042489,2043851),151980),14529687465816),151980299247), ((((2043851,2045363),94),14530354077040),152074036206)), (((((2043851,2045363),152074),14530354077040),152074036206), ((((2045363,2046853),104),14531093583494),152178091584)),
    (((((2045363,2046853),152178),14531093583494),152178091584), ((((2046853,2048413),102),14531821795333),152280627750)), (((((2046853,2048413),152280),14531821795333),152280627750), ((((2048413,2050063),107),14532583650645),152387975548)), (((((2048413,2050063),152387),14532583650645),152387975548), ((((2050063,2051671),114),14533388828029),152501510367)), (((((2050063,2051671),152501),14533388828029),152501510367), ((((2051671,2053411),111),14534172886715),152612149159)),
    (((((2051671,2053411),152612),14534172886715),152612149159), ((((2053411,2055089),119),14535020616484),152731863519)), (((((2053411,2055089),152731),14535020616484),152731863519), ((((2055089,2056843),116),14535837459661),152847305585)), (((((2055089,2056843),152847),14535837459661),152847305585), ((((2056843,2058473),120),14536690586663),152967969323)), (((((2056843,2058473),152967),14536690586663),152967969323), ((((2058473,2060063),113),14537482749446),153080096326)),
    (((((2058473,2060063),153080),14537482749446),153080096326), ((((2060063,2061673),109),14538254868511),153189465862)), (((((2060063,2061673),153189),14538254868511),153189465862), ((((2061673,2063359),111),14539036092774),153300205199)), (((((2061673,2063359),153300),14539036092774),153300205199), ((((2063359,2064847),116),14539853541025),153416165607)), (((((2063359,2064847),153416),14539853541025),153416165607), ((((2064847,2066399),102),14540574435315),153518502475)),
    (((((2064847,2066399),153518),14540574435315),153518502475), ((((2066399,2068037),107),14541325782524),153625235525)), (((((2066399,2068037),153625),14541325782524),153625235525), ((((2068037,2069603),112),14542118151829),153737876928)), (((((2068037,2069603),153737),14542118151829),153737876928), ((((2069603,2071159),108),14542875105106),153845561324)), (((((2069603,2071159),153845),14542875105106),153845561324), ((((2071159,2072687),107),14543626657635),153952552531)),
    (((((2071159,2072687),153952),14543626657635),153952552531), ((((2072687,2074327),105),14544364136814),154057613068)), (((((2072687,2074327),154057),14544364136814),154057613068), ((((2074327,2075963),113),14545155067391),154170368452)), (((((2074327,2075963),154170),14545155067391),154170368452), ((((2075963,2077781),112),14545943446077),154282842717)), (((((2075963,2077781),154282),14545943446077),154282842717), ((((2077781,2079463),125),14546818800995),154407822252)),
    (((((2077781,2079463),154407),14546818800995),154407822252), ((((2079463,2081237),116),14547627990975),154523445688)), (((((2079463,2081237),154523),14547627990975),154523445688), ((((2081237,2083019),122),14548480732154),154645386390)), (((((2081237,2083019),154645),14548480732154),154645386390), ((((2083019,2084917),122),14549336587371),154767869801)), (((((2083019,2084917),154767),14549336587371),154767869801), ((((2084917,2086727),131),14550247349981),154898318398)),
    (((((2084917,2086727),154898),14550247349981),154898318398), ((((2086727,2088421),124),14551115113442),155022711196)), (((((2086727,2088421),155022),14551115113442),155022711196), ((((2088421,2090089),117),14551926581728),155139125142)), (((((2088421,2090089),155139),14551926581728),155139125142), ((((2090089,2091809),114),14552724952483),155253745993)), (((((2090089,2091809),155253),14552724952483),155253745993), ((((2091809,2093417),118),14553547545526),155371933573)),
    (((((2091809,2093417),155371),14553547545526),155371933573), ((((2093417,2095237),111),14554315962850),155482419178)), (((((2093417,2095237),155482),14554315962850),155482419178), ((((2095237,2097097),125),14555184977153),155607464259)), (((((2095237,2097097),155607),14555184977153),155607464259), ((((2097097,2098937),128),14556072311094),155735249874)), (((((2097097,2098937),155735),14556072311094),155735249874), ((((2098937,2100793),126),14556949329784),155861653789)),
    (((((2098937,2100793),155861),14556949329784),155861653789), ((((2100793,2102561),128),14557833196187),155989149157)), (((((2100793,2102561),155989),14557833196187),155989149157), ((((2102561,2104273),121),14558674429216),156110592290)), (((((2102561,2104273),156110),14558674429216),156110592290), ((((2104273,2105969),118),14559488343004),156228182124)), (((((2104273,2105969),156228),14559488343004),156228182124), ((((2105969,2107709),116),14560293997451),156344666508)),
    (((((2105969,2107709),156344),14560293997451),156344666508), ((((2107709,2109391),120),14561119879306),156464166197)), (((((2107709,2109391),156464),14561119879306),156464166197), ((((2109391,2111051),115),14561917583934),156579676124)), (((((2109391,2111051),156579),14561917583934),156579676124), ((((2111051,2112841),114),14562704231441),156693669018)), (((((2111051,2112841),156693),14562704231441),156693669018), ((((2112841,2114653),123),14563551791043),156816582169)),
    (((((2112841,2114653),156816),14563551791043),156816582169), ((((2114653,2116447),124),14564409036548),156940998702)), (((((2114653,2116447),156940),14564409036548),156940998702), ((((2116447,2118059),124),14565257043029),157064172098)), (((((2116447,2118059),157064),14565257043029),157064172098), ((((2118059,2119783),110),14566018406967),157174843528)), (((((2118059,2119783),157174),14566018406967),157174843528), ((((2119783,2121619),119),14566832028663),157293197890)),
    (((((2119783,2121619),157293),14566832028663),157293197890), ((((2121619,2123411),126),14567697780185),157419233901)), (((((2121619,2123411),157419),14567697780185),157419233901), ((((2123411,2125373),123),14568542061667),157542242221)), (((((2123411,2125373),157542),14568542061667),157542242221), ((((2125373,2127143),134),14569465620098),157676911686)), (((((2125373,2127143),157676),14569465620098),157676911686), ((((2127143,2128849),122),14570298068515),157798395166)),
    (((((2127143,2128849),157798),14570298068515),157798395166), ((((2128849,2130529),117),14571099761796),157915479457)), (((((2128849,2130529),157915),14571099761796),157915479457), ((((2130529,2132267),115),14571888609412),158030773053)), (((((2130529,2132267),158030),14571888609412),158030773053), ((((2132267,2134019),120),14572704036704),158150040457)), (((((2132267,2134019),158150),14572704036704),158150040457), ((((2134019,2135857),120),14573525360029),158270261837)),
    (((((2134019,2135857),158270),14573525360029),158270261837), ((((2135857,2137549),126),14574386275014),158396377215)), (((((2135857,2137549),158396),14574386275014),158396377215), ((((2137549,2139353),116),14575178149267),158512468141)), (((((2137549,2139353),158512),14575178149267),158512468141), ((((2139353,2141131),124),14576021750598),158636236628)), (((((2139353,2141131),158636),14576021750598),158636236628), ((((2141131,2142793),122),14576852497825),158758214306)),
    (((((2141131,2142793),158758),14576852497825),158758214306), ((((2142793,2144449),114),14577628421995),158872227652)), (((((2142793,2144449),158872),14577628421995),158872227652), ((((2144449,2146009),113),14578400946656),158985823364)), (((((2144449,2146009),158985),14578400946656),158985823364), ((((2146009,2147617),107),14579128141782),159092828313)), (((((2146009,2147617),159092),14579128141782),159092828313), ((((2147617,2149187),111),14579877159083),159203120138)),
    (((((2147617,2149187),159203),14579877159083),159203120138), ((((2149187,2150923),107),14580607934829),159310800100)), (((((2149187,2150923),159310),14580607934829),159310800100), ((((2150923,2152637),119),14581415356080),159429859051)), (((((2150923,2152637),159429),14581415356080),159429859051), ((((2152637,2154307),118),14582211905957),159547402726)), (((((2152637,2154307),159547),14582211905957),159547402726), ((((2154307,2155963),114),14582987397854),159661922770)),
    (((((2154307,2155963),159661),14582987397854),159661922770), ((((2155963,2157503),114),14583755795233),159775476755)), (((((2155963,2157503),159775),14583755795233),159775476755), ((((2157503,2158823),106),14584469838218),159881071108)), (((((2157503,2158823),159881),14584469838218),159881071108), ((((2158823,2160133),90),14585081469519),159971576440)), (((((2158823,2160133),159971),14585081469519),159971576440), ((((2160133,2161571),90),14585688097622),160061392375)),
    (((((2160133,2161571),160061),14585688097622),160061392375), ((((2161571,2162959),98),14586353575895),160159979919)), (((((2161571,2162959),160159),14586353575895),160159979919), ((((2162959,2164387),96),14586995495387),160255135259)), (((((2162959,2164387),160255),14586995495387),160255135259), ((((2164387,2165893),98),14587655484237),160353028459)), (((((2164387,2165893),160353),14587655484237),160353028459), ((((2165893,2167519),103),14588351051297),160456263970)),
    (((((2165893,2167519),160456),14588351051297),160456263970), ((((2167519,2169007),111),14589101499249),160567719894)), (((((2167519,2169007),160567),14589101499249),160567719894), ((((2169007,2170549),102),14589787762890),160669711437)), (((((2169007,2170549),160669),14589787762890),160669711437), ((((2170549,2172161),106),14590498434704),160775399226)), (((((2170549,2172161),160775),14590498434704),160775399226), ((((2172161,2173643),110),14591240828314),160885879273)),
    (((((2172161,2173643),160885),14591240828314),160885879273), ((((2173643,2175233),102),14591922865544),160987444681)), (((((2173643,2175233),160987),14591922865544),160987444681), ((((2175233,2176723),109),14592654089002),161096406340)), (((((2175233,2176723),161096),14592654089002),161096406340), ((((2176723,2178173),102),14593338838600),161198510111)), (((((2176723,2178173),161198),14593338838600),161198510111), ((((2178173,2179729),99),14594004755792),161297868243)),
    (((((2178173,2179729),161297),14594004755792),161297868243), ((((2179729,2181229),107),14594718860914),161404484756)), (((((2179729,2181229),161404),14594718860914),161404484756), ((((2181229,2182871),103),14595406783184),161507259234)), (((((2181229,2182871),161507),14595406783184),161507259234), ((((2182871,2184499),112),14596159286601),161619757478)), (((((2182871,2184499),161619),14596159286601),161619757478), ((((2184499,2186113),112),14596904815411),161731290817)),
    (((((2184499,2186113),161731),14596904815411),161731290817), ((((2186113,2187827),110),14597643384782),161841859403)), (((((2186113,2187827),161841),14597643384782),161841859403), ((((2187827,2189371),118),14598427117568),161959272461)), (((((2187827,2189371),161959),14598427117568),161959272461), ((((2189371,2190959),106),14599132591740),162065034722)), (((((2189371,2190959),162065),14599132591740),162065034722), ((((2190959,2192591),108),14599857651301),162173805604)),
    (((((2190959,2192591),162173),14599857651301),162173805604), ((((2192591,2194021),112),14600602253315),162285584663)), (((((2192591,2194021),162285),14600602253315),162285584663), ((((2194021,2195653),98),14601254237149),162383523639)), (((((2194021,2195653),162383),14601254237149),162383523639), ((((2195653,2197289),112),14601997800374),162495292011)), (((((2195653,2197289),162495),14601997800374),162495292011), ((((2197289,2199133),112),14602742631551),162607328614))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((2034017,2035303),151397),14525530959133),151397133847), true)) = (((((2197289,2199133),162607),14602742631551),162607328614), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 2034017 2035303 151397 14525530959133 151397133847 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 2035303 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk20 :
    (2 ≤ 2197289 ∧ 0 < 14602742631551 ∧ 2197289 ≤ 2199133 ∧ 162607 = ((Finset.range 2199133).filter Nat.Prime).card ∧ Real.log (2197289:ℝ) ≤ (14602742631551:ℝ)/1000000000000 ∧ (162607328614:ℝ)/1000000 ≤ liPV (2197289:ℝ) ∧ 162607 * 1000000 + 1 ≤ 162607328614) →
    (∀ p : ℕ, 10201 ≤ p → p < 2199133 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 2391523 ∧ 0 < 14687448705437 ∧ 2391523 ≤ 2393849 ∧ 175869 = ((Finset.range 2393849).filter Nat.Prime).card ∧ Real.log (2391523:ℝ) ≤ (14687448705437:ℝ)/1000000000000 ∧ (175869557324:ℝ)/1000000 ≤ liPV (2391523:ℝ) ∧ 175869 * 1000000 + 1 ≤ 175869557324)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 2393849 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((2197289,2199133),162607),14602742631551),162607328614), ((((2199133,2200987),126),14603581495569),162733602632)), (((((2199133,2200987),162733),14603581495569),162733602632), ((((2200987,2202919),127),14604424199910),162860554124)), (((((2200987,2202919),162860),14604424199910),162860554124), ((((2202919,2204737),132),14605301602892),162992838827)), (((((2202919,2204737),162992),14605301602892),162992838827), ((((2204737,2206627),125),14606126531202),163117310657)),
    (((((2204737,2206627),163117),14606126531202),163117310657), ((((2206627,2208407),129),14606983409083),163246704614)), (((((2206627,2208407),163246),14606983409083),163246704614), ((((2208407,2210057),122),14607789744935),163368560769)), (((((2208407,2210057),163368),14607789744935),163368560769), ((((2210057,2211689),113),14608536610850),163481511312)), (((((2210057,2211689),163481),14608536610850),163481511312), ((((2211689,2213381),112),14609274780830),163593223989)),
    (((((2211689,2213381),163593),14609274780830),163593223989), ((((2213381,2215303),116),14610039514534),163709037792)), (((((2213381,2215303),163709),14610039514534),163709037792), ((((2215303,2217143),131),14610907492527),163840587256)), (((((2215303,2217143),163840),14610907492527),163840587256), ((((2217143,2219123),126),14611737733937),163966516989)), (((((2217143,2219123),163966),14611737733937),163966516989), ((((2219123,2221253),136),14612630376594),164102020343)),
    (((((2219123,2221253),164102),14612630376594),164102020343), ((((2221253,2223383),145),14613589754884),164247779865)), (((((2221253,2223383),164247),14613589754884),164247779865), ((((2223383,2225473),146),14614548213650),164393529823)), (((((2223383,2225473),164393),14614548213650),164393529823), ((((2225473,2227441),143),14615487781106),164536533406)), (((((2225473,2227441),164536),14615487781106),164536533406), ((((2227441,2229349),135),14616371696732),164671181012)),
    (((((2227441,2229349),164671),14616371696732),164671181012), ((((2229349,2231311),130),14617227918416),164801715738)), (((((2229349,2231311),164801),14617227918416),164801715738), ((((2231311,2233303),134),14618107608924),164935936872)), (((((2231311,2233303),164935),14618107608924),164935936872), ((((2233303,2235221),137),14618999959365),165072202058)), (((((2233303,2235221),165072),14618999959365),165072202058), ((((2235221,2237009),131),14619858408428),165203397328)),
    (((((2235221,2237009),165203),14619858408428),165203397328), ((((2237009,2238823),122),14620658009566),165325693387)), (((((2237009,2238823),165325),14620658009566),165325693387), ((((2238823,2240737),124),14621468585165),165449760968)), (((((2238823,2240737),165449),14621468585165),165449760968), ((((2240737,2242781),131),14622323133433),165580660543)), (((((2240737,2242781),165580),14622323133433),165580660543), ((((2242781,2244769),140),14623234917503),165720442451)),
    (((((2242781,2244769),165720),14623234917503),165720442451), ((((2244769,2246687),136),14624120924404),165856386361)), (((((2244769,2246687),165856),14624120924404),165856386361), ((((2246687,2248633),131),14624974990489),165987535711)), (((((2246687,2248633),165987),14624974990489),165987535711), ((((2248633,2250713),133),14625840779854),166120591826)), (((((2248633,2250713),166120),14625840779854),166120591826), ((((2250713,2252933),142),14626765358738),166262801374)),
    (((((2250713,2252933),166262),14626765358738),166262801374), ((((2252933,2255009),152),14627751226714),166414572806)), (((((2252933,2255009),166414),14627751226714),166414572806), ((((2255009,2256901),142),14628672267912),166556490354)), (((((2255009,2256901),166556),14628672267912),166556490354), ((((2256901,2258657),129),14629510937174),166685821689)), (((((2256901,2258657),166685),14629510937174),166685821689), ((((2258657,2260451),120),14630288692699),166805849849)),
    (((((2258657,2260451),166805),14630288692699),166805849849), ((((2260451,2262313),123),14631082654737),166928468843)), (((((2260451,2262313),166928),14631082654737),166928468843), ((((2262313,2264153),127),14631906045084),167055728569)), (((((2262313,2264153),167055),14631906045084),167055728569), ((((2264153,2265953),126),14632719041406),167181477657)), (((((2264153,2265953),167181),14632719041406),167181477657), ((((2265953,2267653),123),14633513724841),167304486311)),
    (((((2265953,2267653),167304),14633513724841),167304486311), ((((2267653,2269307),116),14634263679770),167420655020)), (((((2267653,2269307),167420),14634263679770),167420655020), ((((2269307,2270837),113),14634992802388),167533674629)), (((((2269307,2270837),167533),14634992802388),167533674629), ((((2270837,2272241),105),14635666789848),167638216172)), (((((2270837,2272241),167638),14635666789848),167638216172), ((((2272241,2273567),96),14636284873028),167734144177)),
    (((((2272241,2273567),167734),14636284873028),167734144177), ((((2273567,2274841),90),14636868267681),167824739130)), (((((2273567,2274841),167824),14636868267681),167824739130), ((((2274841,2276137),87),14637428463704),167911777940)), (((((2274841,2276137),167911),14637428463704),167911777940), ((((2276137,2277571),89),14637998011629),168000316358)), (((((2276137,2277571),168000),14637998011629),168000316358), ((((2277571,2278967),98),14638627828056),168098278464)),
    (((((2277571,2278967),168098),14638627828056),168098278464), ((((2278967,2280433),95),14639240573982),168193640596)), (((((2278967,2280433),168193),14639240573982),168193640596), ((((2280433,2281973),100),14639883641076),168293780201)), (((((2280433,2281973),168293),14639883641076),168293780201), ((((2281973,2283719),105),14640558723505),168398969866)), (((((2281973,2283719),168398),14640558723505),168398969866), ((((2283719,2285509),120),14641323558316),168518224492)),
    (((((2283719,2285509),168518),14641323558316),168518224492), ((((2285509,2287279),122),14642107060516),168640477925)), (((((2285509,2287279),168640),14642107060516),168640477925), ((((2287279,2289059),121),14642881205345),168761358968)), (((((2287279,2289059),168761),14642881205345),168761358968), ((((2289059,2290829),121),14643659119954),168882916512)), (((((2289059,2290829),168882),14643659119954),168882916512), ((((2290829,2292523),121),14644432064660),169003784748)),
    (((((2290829,2292523),169003),14644432064660),169003784748), ((((2292523,2294251),116),14645171261685),169119457189)), (((((2292523,2294251),169119),14645171261685),169119457189), ((((2294251,2296027),118),14645924732462),169237445260)), (((((2294251,2296027),169237),14645924732462),169237445260), ((((2296027,2297857),121),14646698541844),169358704455)), (((((2296027,2297857),169358),14646698541844),169358704455), ((((2297857,2299603),125),14647495253341),169483643886)),
    (((((2297857,2299603),169483),14647495253341),169483643886), ((((2299603,2301227),119),14648254803217),169602842060)), (((((2299603,2301227),169602),14648254803217),169602842060), ((((2301227,2302879),111),14648960762825),169713705835)), (((((2301227,2302879),169713),14648960762825),169713705835), ((((2302879,2304541),113),14649678383173),169826475575)), (((((2302879,2304541),169826),14649678383173),169826475575), ((((2304541,2306327),113),14650399828179),169939922369)),
    (((((2304541,2306327),169939),14650399828179),169939922369), ((((2306327,2308099),122),14651174519666),170061827079)), (((((2306327,2308099),170061),14651174519666),170061827079), ((((2308099,2309743),121),14651942545891),170182769841)), (((((2308099,2309743),170182),14651942545891),170182769841), ((((2309743,2311363),112),14652654566819),170294970664)), (((((2309743,2311363),170294),14652654566819),170294970664), ((((2311363,2313187),111),14653355697704),170405528188)),
    (((((2311363,2313187),170405),14653355697704),170405528188), ((((2313187,2315023),125),14654144531255),170530001442)), (((((2313187,2315023),170530),14654144531255),170530001442), ((((2315023,2316911),125),14654937926585),170655286835)), (((((2315023,2316911),170655),14654937926585),170655286835), ((((2316911,2318863),129),14655753136866),170784113545)), (((((2316911,2318863),170784),14655753136866),170784113545), ((((2318863,2320909),133),14656595283234),170917299732)),
    (((((2318863,2320909),170917),14656595283234),170917299732), ((((2320909,2322973),139),14657477223181),171056891387)), (((((2320909,2322973),171056),14657477223181),171056891387), ((((2322973,2325149),141),14658366134717),171197702615)), (((((2322973,2325149),171197),14658366134717),171197702615), ((((2325149,2327251),149),14659302426907),171346145520)), (((((2325149,2327251),171346),14659302426907),171346145520), ((((2327251,2329331),143),14660206046607),171489531276)),
    (((((2327251,2329331),171489),14660206046607),171489531276), ((((2329331,2331587),142),14661099405789),171631407629)), (((((2329331,2331587),171631),14661099405789),171631407629), ((((2331587,2333791),154),14662067455508),171785279136)), (((((2331587,2333791),171785),14662067455508),171785279136), ((((2333791,2335909),150),14663012287917),171935594154)), (((((2333791,2335909),171935),14663012287917),171935594154), ((((2335909,2338043),145),14663919412636),172080034764)),
    (((((2335909,2338043),172080),14663919412636),172080034764), ((((2338043,2340269),145),14664832558579),172225557488)), (((((2338043,2340269),172225),14664832558579),172225557488), ((((2340269,2342399),152),14665784183940),172377344268)), (((((2340269,2342399),172377),14665784183940),172377344268), ((((2342399,2344571),145),14666693921786),172522575771)), (((((2342399,2344571),172522),14666693921786),172522575771), ((((2344571,2346997),148),14667620746647),172670661722)),
    (((((2344571,2346997),172670),14667620746647),172670661722), ((((2346997,2349329),166),14668654942558),172836054218)), (((((2346997,2349329),172836),14668654942558),172836054218), ((((2349329,2351761),159),14669648059388),172995027280)), (((((2349329,2351761),172995),14669648059388),172995027280), ((((2351761,2354161),165),14670682713148),173160805911)), (((((2351761,2354161),173160),14670682713148),173160805911), ((((2354161,2356661),164),14671702704645),173324391788)),
    (((((2354161,2356661),173324),14671702704645),173324391788), ((((2356661,2359061),170),14672764090636),173494781657)), (((((2356661,2359061),173494),14672764090636),173494781657), ((((2359061,2361467),164),14673781962432),173658344342)), (((((2359061,2361467),173658),14673781962432),173658344342), ((((2361467,2363831),164),14674801340015),173822304551)), (((((2361467,2363831),173822),14674801340015),173822304551), ((((2363831,2366059),161),14675801911916),173983391525)),
    (((((2363831,2366059),173983),14675801911916),173983391525), ((((2366059,2368309),152),14676744005778),174135201181)), (((((2366059,2368309),174135),14676744005778),174135201181), ((((2368309,2370517),153),14677694502306),174288499970)), (((((2368309,2370517),174288),14677694502306),174288499970), ((((2370517,2372789),150),14678626378751),174438927536)), (((((2370517,2372789),174438),14678626378751),174438927536), ((((2372789,2375221),155),14679584360453),174593705357)),
    (((((2372789,2375221),174593),14679584360453),174593705357), ((((2375221,2377621),166),14680608789726),174759371837)), (((((2375221,2377621),174759),14680608789726),174759371837), ((((2377621,2380123),163),14681618711877),174922847168)), (((((2377621,2380123),174922),14681618711877),174922847168), ((((2380123,2382451),171),14682670470961),175093258235)), (((((2380123,2382451),175093),14682670470961),175093258235), ((((2382451,2384803),158),14683648093646),175251807216)),
    (((((2382451,2384803),175251),14683648093646),175251807216), ((((2384803,2387111),160),14684634825293),175411980008)), (((((2384803,2387111),175411),14684634825293),175411980008), ((((2387111,2389391),158),14685602152107),175569145913)), (((((2387111,2389391),175569),14685602152107),175569145913), ((((2389391,2391523),155),14686556825706),175724394966)), (((((2389391,2391523),175724),14686556825706),175724394966), ((((2391523,2393849),145),14687448705437),175869557324))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((2197289,2199133),162607),14602742631551),162607328614), true)) = (((((2391523,2393849),175869),14687448705437),175869557324), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 2197289 2199133 162607 14602742631551 162607328614 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 2199133 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk21 :
    (2 ≤ 2391523 ∧ 0 < 14687448705437 ∧ 2391523 ≤ 2393849 ∧ 175869 = ((Finset.range 2393849).filter Nat.Prime).card ∧ Real.log (2391523:ℝ) ≤ (14687448705437:ℝ)/1000000000000 ∧ (175869557324:ℝ)/1000000 ≤ liPV (2391523:ℝ) ∧ 175869 * 1000000 + 1 ≤ 175869557324) →
    (∀ p : ℕ, 10201 ≤ p → p < 2393849 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 2633227 ∧ 0 < 14783728394365 ∧ 2633227 ≤ 2635487 ∧ 192271 = ((Finset.range 2635487).filter Nat.Prime).card ∧ Real.log (2633227:ℝ) ≤ (14783728394365:ℝ)/1000000000000 ∧ (192271493717:ℝ)/1000000 ≤ liPV (2633227:ℝ) ∧ 192271 * 1000000 + 1 ≤ 192271493717)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 2635487 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((2391523,2393849),175869),14687448705437),175869557324), ((((2393849,2396243),158),14688420834746),176027918590)), (((((2393849,2396243),176027),14688420834746),176027918590), ((((2396243,2398391),163),14689420398096),176190898566)), (((((2396243,2398391),176190),14689420398096),176190898566), ((((2398391,2400551),147),14690316399813),176337121792)), (((((2398391,2400551),176337),14690316399813),176337121792), ((((2400551,2402839),147),14691216598294),176484152918)),
    (((((2400551,2402839),176484),14691216598294),176484152918), ((((2402839,2405071),155),14692169258885),176639887179)), (((((2402839,2405071),176639),14692169258885),176639887179), ((((2405071,2407309),152),14693097728912),176791800037)), (((((2405071,2407309),176791),14693097728912),176791800037), ((((2407309,2409679),153),14694027830095),176944111629)), (((((2407309,2409679),176944),14694027830095),176944111629), ((((2409679,2412209),161),14695011847575),177105396241)),
    (((((2409679,2412209),177105),14695011847575),177105396241), ((((2412209,2414557),172),14696061229160),177277557354)), (((((2412209,2414557),177277),14696061229160),177277557354), ((((2414557,2416913),160),14697034137393),177437322762)), (((((2414557,2416913),177437),14697034137393),177437322762), ((((2416913,2419181),160),14698009410008),177597621891)), (((((2416913,2419181),177597),14698009410008),177597621891), ((((2419181,2421451),154),14698947357108),177751923573)),
    (((((2419181,2421451),177751),14698947357108),177751923573), ((((2421451,2423711),155),14699885251239),177906351470)), (((((2421451,2423711),177906),14699885251239),177906351470), ((((2423711,2426059),154),14700818140652),178060089285)), (((((2423711,2426059),178060),14700818140652),178060089285), ((((2426059,2428291),159),14701786434071),178219803023)), (((((2426059,2428291),178219),14701786434071),178219803023), ((((2428291,2430721),152),14702706021724),178371616556)),
    (((((2428291,2430721),178371),14702706021724),178371616556), ((((2430721,2433247),165),14703706225143),178536886628)), (((((2430721,2433247),178536),14703706225143),178536886628), ((((2433247,2435689),172),14704744883387),178708673977)), (((((2433247,2435689),178708),14704744883387),178708673977), ((((2435689,2438329),166),14705747977373),178874737153)), (((((2435689,2438329),178874),14705747977373),178874737153), ((((2438329,2440861),180),14706831272618),179054252176)),
    (((((2438329,2440861),179054),14706831272618),179054252176), ((((2440861,2443537),172),14707869149902),179226410987)), (((((2440861,2443537),179226),14707869149902),179226410987), ((((2443537,2445973),182),14708964883817),179408347623)), (((((2443537,2445973),179408),14708964883817),179408347623), ((((2445973,2448539),165),14709961302765),179573955295)), (((((2445973,2448539),179573),14709961302765),179573955295), ((((2448539,2451101),175),14711009824145),179748388689)),
    (((((2448539,2451101),179748),14711009824145),179748388689), ((((2451101,2453441),174),14712055615361),179922537772)), (((((2451101,2453441),179922),14712055615361),179922537772), ((((2453441,2455823),159),14713009832975),180081585842)), (((((2453441,2455823),180081),14713009832975),180081585842), ((((2455823,2458283),162),14713980243281),180243478032)), (((((2455823,2458283),180243),14713980243281),180243478032), ((((2458283,2460593),167),14714981442771),180410660276)),
    (((((2458283,2460593),180410),14714981442771),180410660276), ((((2460593,2462899),157),14715920681806),180567638131)), (((((2460593,2462899),180567),14715920681806),180567638131), ((((2462899,2465123),157),14716857415398),180724334175)), (((((2462899,2465123),180724),14716857415398),180724334175), ((((2465123,2467429),151),14717760008834),180875448756)), (((((2465123,2467429),180875),14717760008834),180875448756), ((((2467429,2469923),157),14718695021855),181032125227)),
    (((((2467429,2469923),181032),14718695021855),181032125227), ((((2469923,2472329),169),14719705280073),181201563777)), (((((2469923,2472329),181201),14719705280073),181201563777), ((((2472329,2474837),164),14720678925364),181365012727)), (((((2472329,2474837),181365),14720678925364),181365012727), ((((2474837,2477329),170),14721692839277),181535379432)), (((((2474837,2477329),181535),14721692839277),181535379432), ((((2477329,2479901),169),14722699267662),181704647653)),
    (((((2477329,2479901),181704),14722699267662),181704647653), ((((2479901,2482523),175),14723736944040),181879337718)), (((((2479901,2482523),181879),14723736944040),181879337718), ((((2482523,2485183),178),14724793685765),182057411114)), (((((2482523,2485183),182057),14724793685765),182057411114), ((((2485183,2487637),181),14725864602707),182238052232)), (((((2485183,2487637),182238),14725864602707),182238052232), ((((2487637,2490127),166),14726851567931),182404692206)),
    (((((2487637,2490127),182404),14726851567931),182404692206), ((((2490127,2492729),169),14727852017214),182573765368)), (((((2490127,2492729),182573),14727852017214),182573765368), ((((2492729,2495323),177),14728896398284),182750431162)), (((((2492729,2495323),182750),14728896398284),182750431162), ((((2495323,2497879),176),14729936483768),182926541325)), (((((2495323,2497879),182926),14729936483768),182926541325), ((((2497879,2500529),174),14730960275807),183100059460)),
    (((((2497879,2500529),183100),14730960275807),183100059460), ((((2500529,2503069),179),14732020613520),183279946209)), (((((2500529,2503069),183279),14732020613520),183279946209), ((((2503069,2505499),173),14733035883021),183452353815)), (((((2503069,2505499),183452),14733035883021),183452353815), ((((2505499,2508047),165),14734006220329),183617283836)), (((((2505499,2508047),183617),14734006220329),183617283836), ((((2508047,2510609),173),14735022666662),183790211145)),
    (((((2508047,2510609),183790),14735022666662),183790211145), ((((2510609,2513083),174),14736043657233),183964076583)), (((((2510609,2513083),183964),14736043657233),183964076583), ((((2513083,2515477),167),14737028590308),184131958636)), (((((2513083,2515477),184131),14737028590308),184131958636), ((((2515477,2518151),163),14737980751637),184294401328)), (((((2515477,2518151),184294),14737980751637),184294401328), ((((2518151,2520821),181),14739043206096),184475830765)),
    (((((2518151,2520821),184475),14739043206096),184475830765), ((((2520821,2523457),181),14740102946160),184656975762)), (((((2520821,2523457),184656),14740102946160),184656975762), ((((2523457,2525729),179),14741148090874),184835801275)), (((((2523457,2525729),184835),14741148090874),184835801275), ((((2525729,2528231),154),14742048037977),184989922961)), (((((2525729,2528231),184989),14742048037977),184989922961), ((((2528231,2530457),170),14743038152742),185159635874)),
    (((((2528231,2530457),185159),14743038152742),185159635874), ((((2530457,2532709),151),14743918222890),185310617882)), (((((2530457,2532709),185310),14743918222890),185310617882), ((((2532709,2535019),153),14744807784936),185463354216)), (((((2532709,2535019),185463),14744807784936),185463354216), ((((2535019,2537503),157),14745719436139),185620014687)), (((((2535019,2537503),185620),14745719436139),185620014687), ((((2537503,2539961),168),14746698830690),185788464755)),
    (((((2537503,2539961),185788),14746698830690),185788464755), ((((2539961,2542531),167),14747667030640),185955140652)), (((((2539961,2542531),185955),14747667030640),185955140652), ((((2542531,2545057),174),14748678345650),186129399524)), (((((2542531,2545057),186129),14748678345650),186129399524), ((((2545057,2547761),171),14749671350670),186300663338)), (((((2545057,2547761),186300),14749671350670),186300663338), ((((2547761,2550343),183),14750733238316),186483982852)),
    (((((2547761,2550343),186483),14750733238316),186483982852), ((((2550343,2552969),176),14751746163994),186659018983)), (((((2550343,2552969),186659),14751746163994),186659018983), ((((2552969,2555477),178),14752775299675),186837025593)), (((((2552969,2555477),186837),14752775299675),186837025593), ((((2555477,2558131),170),14753757203059),187007021843)), (((((2555477,2558131),187007),14753757203059),187007021843), ((((2558131,2560721),179),14754795217800),187186901892)),
    (((((2558131,2560721),187186),14754795217800),187186901892), ((((2560721,2563237),176),14755807163535),187362432022)), (((((2560721,2563237),187362),14755807163535),187362432022), ((((2563237,2565989),170),14756789216942),187532935484)), (((((2563237,2565989),187532),14756789216942),187532935484), ((((2565989,2568509),187),14757862283431),187719419131)), (((((2565989,2568509),187719),14757862283431),187719419131), ((((2568509,2571031),171),14758843878986),187890169886)),
    (((((2568509,2571031),187890),14758843878986),187890169886), ((((2571031,2573591),171),14759825289854),188061044794)), (((((2571031,2573591),188061),14759825289854),188061044794), ((((2573591,2576053),173),14760820503969),188234482730)), (((((2573591,2576053),188234),14760820503969),188234482730), ((((2576053,2578343),167),14761776686646),188401270220)), (((((2576053,2578343),188401),14761776686646),188401270220), ((((2578343,2580667),155),14762665248625),188556395926)),
    (((((2578343,2580667),188556),14762665248625),188556395926), ((((2580667,2582773),157),14763566196738),188713815267)), (((((2580667,2582773),188713),14763566196738),188713815267), ((((2582773,2584891),143),14764381932031),188856459784)), (((((2582773,2584891),188856),14764381932031),188856459784), ((((2584891,2587007),143),14765201644815),188999909145)), (((((2584891,2587007),188999),14765201644815),188999909145), ((((2587007,2589161),144),14766019913127),189143215100)),
    (((((2587007,2589161),189143),14766019913127),189143215100), ((((2589161,2591363),146),14766852189100),189289086449)), (((((2589161,2591363),189289),14766852189100),189289086449), ((((2591363,2593627),149),14767702296208),189438199919)), (((((2591363,2593627),189438),14767702296208),189438199919), ((((2593627,2595737),153),14768575586281),189591502915)), (((((2593627,2595737),189591),14768575586281),189591502915), ((((2595737,2597857),143),14769388788099),189734369900)),
    (((((2595737,2597857),189734),14769388788099),189734369900), ((((2597857,2599981),143),14770205178491),189877906061)), (((((2597857,2599981),189877),14770205178491),189877906061), ((((2599981,2602217),144),14771022441408),190021705092)), (((((2599981,2602217),190021),14771022441408),190021705092), ((((2602217,2604559),152),14771882078101),190173078153)), (((((2602217,2604559),190173),14771882078101),190173078153), ((((2604559,2606951),158),14772781675150),190331617777)),
    (((((2604559,2606951),190331),14772781675150),190331617777), ((((2606951,2609371),162),14773699643329),190493532146)), (((((2606951,2609371),190493),14773699643329),190493532146), ((((2609371,2611841),164),14774627500228),190657331601)), (((((2609371,2611841),190657),14774627500228),190657331601), ((((2611841,2614223),167),14775573640775),190824504740)), (((((2611841,2614223),190824),14775573640775),190824504740), ((((2614223,2616491),161),14776485225543),190985711778)),
    (((((2614223,2616491),190985),14776485225543),190985711778), ((((2616491,2618767),154),14777352411226),191139194380)), (((((2616491,2618767),191139),14777352411226),191139194380), ((((2618767,2621197),154),14778221900427),191293209316)), (((((2618767,2621197),191293),14778221900427),191293209316), ((((2621197,2623583),164),14779149387783),191457635301)), (((((2621197,2623583),191457),14779149387783),191457635301), ((((2623583,2625977),162),14780059244886),191619073990)),
    (((((2623583,2625977),191619),14780059244886),191619073990), ((((2625977,2628559),162),14780971321392),191781043982)), (((((2625977,2628559),191781),14780971321392),191781043982), ((((2628559,2631007),174),14781954091407),191955722225)), (((((2628559,2631007),191955),14781954091407),191955722225), ((((2631007,2633227),166),14782884966761),192121324340)), (((((2631007,2633227),192121),14782884966761),192121324340), ((((2633227,2635487),150),14783728394365),192271493717))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((2391523,2393849),175869),14687448705437),175869557324), true)) = (((((2633227,2635487),192271),14783728394365),192271493717), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 2391523 2393849 175869 14687448705437 175869557324 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 2393849 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk22 :
    (2 ≤ 2633227 ∧ 0 < 14783728394365 ∧ 2633227 ≤ 2635487 ∧ 192271 = ((Finset.range 2635487).filter Nat.Prime).card ∧ Real.log (2633227:ℝ) ≤ (14783728394365:ℝ)/1000000000000 ∧ (192271493717:ℝ)/1000000 ≤ liPV (2633227:ℝ) ∧ 192271 * 1000000 + 1 ≤ 192271493717) →
    (∀ p : ℕ, 10201 ≤ p → p < 2635487 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 2848459 ∧ 0 < 14862296450579 ∧ 2848459 ≤ 2850041 ∧ 206791 = ((Finset.range 2850041).filter Nat.Prime).card ∧ Real.log (2848459:ℝ) ≤ (14862296450579:ℝ)/1000000000000 ∧ (206791149049:ℝ)/1000000 ≤ liPV (2848459:ℝ) ∧ 206791 * 1000000 + 1 ≤ 206791149049)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 2850041 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((2633227,2635487),192271),14783728394365),192271493717), ((((2635487,2637797),153),14784586288774),192424360052)), (((((2635487,2637797),192424),14784586288774),192424360052), ((((2637797,2640251),156),14785462403223),192580599223)), (((((2637797,2640251),192580),14785462403223),192580599223), ((((2640251,2642603),166),14786392292523),192746567842)), (((((2640251,2642603),192746),14786392292523),192746567842), ((((2642603,2644919),159),14787282720371),192905628219)),
    (((((2642603,2644919),192905),14787282720371),192905628219), ((((2644919,2647159),157),14788158745153),193062244643)), (((((2644919,2647159),193062),14788158745153),193062244643), ((((2647159,2649391),151),14789005293574),193213712846)), (((((2647159,2649391),193213),14789005293574),193213712846), ((((2649391,2651569),151),14789848106400),193364631471)), (((((2649391,2651569),193364),14789848106400),193364631471), ((((2651569,2653801),147),14790669844397),193511890552)),
    (((((2651569,2653801),193511),14790669844397),193511890552), ((((2653801,2655937),151),14791511256075),193662792201)), (((((2653801,2655937),193662),14791511256075),193662792201), ((((2655937,2657911),145),14792315815592),193807195422)), (((((2655937,2657911),193807),14792315815592),193807195422), ((((2657911,2659841),133),14793058780048),193940639733)), (((((2657911,2659841),193940),14793058780048),193940639733), ((((2659841,2661871),131),14793784650712),194071103124)),
    (((((2659841,2661871),194071),14793784650712),194071103124), ((((2661871,2664041),137),14794547563137),194208319371)), (((((2661871,2664041),194208),14794547563137),194208319371), ((((2664041,2665931),146),14795362447095),194354990986)), (((((2664041,2665931),194354),14795362447095),194354990986), ((((2665931,2668027),128),14796071644098),194482730652)), (((((2665931,2668027),194482),14796071644098),194482730652), ((((2668027,2670197),142),14796857552091),194624386109)),
    (((((2668027,2670197),194624),14796857552091),194624386109), ((((2670197,2672557),147),14797670556612),194771034837)), (((((2670197,2672557),194771),14797670556612),194771034837), ((((2672557,2674979),159),14798553996186),194930514634)), (((((2672557,2674979),194930),14798553996186),194930514634), ((((2674979,2677273),164),14799459834004),195094174260)), (((((2674979,2677273),195094),14799459834004),195094174260), ((((2677273,2679613),155),14800317043323),195249175425)),
    (((((2677273,2679613),195249),14800317043323),195249175425), ((((2679613,2681929),158),14801190685268),195407275476)), (((((2679613,2681929),195407),14801190685268),195407275476), ((((2681929,2684237),156),14802054615887),195563744804)), (((((2681929,2684237),195563),14802054615887),195563744804), ((((2684237,2686573),156),14802914820415),195719664570)), (((((2684237,2686573),195719),14802914820415),195719664570), ((((2686573,2688883),158),14803784707881),195877466688)),
    (((((2686573,2688883),195877),14803784707881),195877466688), ((((2688883,2691053),156),14804644169905),196033503333)), (((((2688883,2691053),196033),14804644169905),196033503333), ((((2691053,2693263),147),14805450870997),196180074963)), (((((2691053,2693263),196180),14805450870997),196180074963), ((((2693263,2695409),149),14806271773830),196329340170)), (((((2693263,2695409),196329),14806271773830),196329340170), ((((2695409,2697553),145),14807068259538),196474274848)),
    (((((2695409,2697553),196474),14807068259538),196474274848), ((((2697553,2699621),145),14807863369949),196619066670)), (((((2697553,2699621),196619),14807863369949),196619066670), ((((2699621,2701663),139),14808629696958),196758718583)), (((((2699621,2701663),196758),14808629696958),196758718583), ((((2701663,2703887),138),14809385813504),196896607629)), (((((2701663,2703887),196896),14809385813504),196896607629), ((((2703887,2705957),150),14810208671541),197046778486)),
    (((((2703887,2705957),197046),14810208671541),197046778486), ((((2705957,2707979),140),14810973943185),197186543328)), (((((2705957,2707979),197186),14810973943185),197186543328), ((((2707979,2709923),137),14811720904397),197323060277)), (((((2707979,2709923),197323),14811720904397),197323060277), ((((2709923,2712007),131),14812438525383),197454304504)), (((((2709923,2712007),197454),14812438525383),197454304504), ((((2712007,2713993),140),14813207255377),197594993417)),
    (((((2712007,2713993),197594),14813207255377),197594993417), ((((2713993,2715949),135),14813939286373),197729059650)), (((((2713993,2715949),197729),14813939286373),197729059650), ((((2715949,2717839),132),14814659736090),197861094240)), (((((2715949,2717839),197861),14814659736090),197861094240), ((((2717839,2719501),127),14815355383429),197988667578)), (((((2717839,2719501),197988),14815355383429),197988667578), ((((2719501,2721307),112),14815966711783),198100846168)),
    (((((2719501,2721307),198100),14815966711783),198100846168), ((((2721307,2723249),122),14816630583793),198222738957)), (((((2721307,2723249),198222),14816630583793),198222738957), ((((2723249,2725259),131),14817343956963),198353804735)), (((((2723249,2725259),198353),14817343956963),198353804735), ((((2725259,2727367),136),14818081773663),198489453197)), (((((2725259,2727367),198489),14818081773663),198489453197), ((((2727367,2729491),142),14818854979127),198631708112)),
    (((((2727367,2729491),198631),14818854979127),198631708112), ((((2729491,2731691),144),14819633449123),198775035256)), (((((2729491,2731691),198775),14819633449123),198775035256), ((((2731691,2733851),148),14820439135556),198923482932)), (((((2731691,2733851),198923),14820439135556),198923482932), ((((2733851,2736211),146),14821229542113),199069223712)), (((((2733851,2736211),199069),14821229542113),199069223712), ((((2736211,2738651),159),14822092420870),199228450127)),
    (((((2736211,2738651),199228),14822092420870),199228450127), ((((2738651,2741047),165),14822983767598),199393064306)), (((((2738651,2741047),199393),14822983767598),199393064306), ((((2741047,2743219),161),14823858268403),199554700405)), (((((2741047,2743219),199554),14823858268403),199554700405), ((((2743219,2745521),147),14824650352564),199701217046)), (((((2743219,2745521),199701),14824650352564),199701217046), ((((2745521,2747753),155),14825489160793),199856494558)),
    (((((2745521,2747753),199856),14825489160793),199856494558), ((((2747753,2750249),151),14826301790976),200007041954)), (((((2747753,2750249),200007),14826301790976),200007041954), ((((2750249,2752613),168),14827209757243),200175386262)), (((((2750249,2752613),200175),14827209757243),200175386262), ((((2752613,2755163),159),14828068946570),200334818245)), (((((2752613,2755163),200334),14828068946570),200334818245), ((((2755163,2757659),172),14828994910221),200506784017)),
    (((((2755163,2757659),200506),14828994910221),200506784017), ((((2757659,2760151),169),14829900435622),200675097767)), (((((2757659,2760151),200675),14829900435622),200675097767), ((((2760151,2762491),168),14830803692593),200843131535)), (((((2760151,2762491),200843),14830803692593),200843131535), ((((2762491,2764891),157),14831651113137),201000906740)), (((((2762491,2764891),201000),14831651113137),201000906740), ((((2764891,2767229),162),14832519517078),201162718103)),
    (((((2764891,2767229),201162),14832519517078),201162718103), ((((2767229,2769493),158),14833364762714),201320340234)), (((((2767229,2769493),201320),14833364762714),201320340234), ((((2769493,2771837),152),14834182575178),201472964913)), (((((2769493,2771837),201472),14834182575178),201472964913), ((((2771837,2774207),158),14835028581514),201630973829)), (((((2771837,2774207),201630),14835028581514),201630973829), ((((2774207,2776727),160),14835883244820),201790726246)),
    (((((2774207,2776727),201790),14835883244820),201790726246), ((((2776727,2779201),170),14836791200194),201960579486)), (((((2776727,2779201),201960),14836791200194),201960579486), ((((2779201,2781703),167),14837681780550),202127322123)), (((((2779201,2781703),202127),14837681780550),202127322123), ((((2781703,2784167),168),14838581634305),202295941730)), (((((2781703,2784167),202295),14838581634305),202295941730), ((((2784167,2786513),166),14839467030538),202461990379)),
    (((((2784167,2786513),202461),14839467030538),202461990379), ((((2786513,2789077),159),14840309297602),202620077820)), (((((2786513,2789077),202620),14840309297602),202620077820), ((((2789077,2791699),172),14841229020962),202792845142)), (((((2789077,2791699),202792),14841229020962),202792845142), ((((2791699,2794289),177),14842168675303),202969509550)), (((((2791699,2794289),202969),14842168675303),202969509550), ((((2794289,2797057),175),14843095995659),203144006895)),
    (((((2794289,2797057),203144),14843095995659),203144006895), ((((2797057,2799637),186),14844086097231),203330484677)), (((((2797057,2799637),203330),14844086097231),203330484677), ((((2799637,2802143),174),14845008070163),203504285866)), (((((2799637,2802143),203504),14845008070163),203504285866), ((((2802143,2804449),169),14845902785833),203673091731)), (((((2802143,2804449),203673),14845902785833),203673091731), ((((2804449,2806757),155),14846725388988),203828416476)),
    (((((2804449,2806757),203828),14846725388988),203828416476), ((((2806757,2809099),155),14847548028590),203983867321)), (((((2806757,2809099),203983),14847548028590),203983867321), ((((2809099,2811217),158),14848382095610),204141599370)), (((((2809099,2811217),204141),14848382095610),204141599370), ((((2811217,2813249),143),14849135789924),204284237550)), (((((2811217,2813249),204284),14849135789924),204284237550), ((((2813249,2815237),137),14849858347441),204421077198)),
    (((((2813249,2815237),204421),14849858347441),204421077198), ((((2815237,2817251),133),14850564754133),204554947342)), (((((2815237,2817251),204554),14850564754133),204554947342), ((((2817251,2819221),136),14851279891064),204690561812)), (((((2817251,2819221),204690),14851279891064),204690561812), ((((2819221,2821009),133),14851978909913),204823207188)), (((((2819221,2821009),204823),14851978909913),204823207188), ((((2821009,2822741),120),14852612926634),204943592614)),
    (((((2821009,2822741),204943),14852612926634),204943592614), ((((2822741,2824433),117),14853226702956),205060202680)), (((((2822741,2824433),205060),14853226702956),205060202680), ((((2824433,2826179),114),14853825940754),205174115022)), (((((2824433,2826179),205174),14853825940754),205174115022), ((((2826179,2828257),117),14854443926933),205291658048)), (((((2826179,2828257),205291),14854443926933),205291658048), ((((2828257,2830237),140),14855178925118),205431545381)),
    (((((2828257,2830237),205431),14855178925118),205431545381), ((((2830237,2832163),133),14855878758001),205564829088)), (((((2830237,2832163),205564),14855878758001),205564829088), ((((2832163,2833921),130),14856559034943),205694471763)), (((((2832163,2833921),205694),14856559034943),205694471763), ((((2833921,2835563),118),14857179569358),205812800862)), (((((2833921,2835563),205812),14857179569358),205812800862), ((((2835563,2837167),111),14857758810802),205923317663)),
    (((((2835563,2837167),205923),14857758810802),205923317663), ((((2837167,2838697),108),14858324323367),206031272669)), (((((2837167,2838697),206031),14858324323367),206031272669), ((((2838697,2840209),103),14858863448350),206134243380)), (((((2838697,2840209),206134),14858863448350),206134243380), ((((2840209,2841821),101),14859395945292),206235999001)), (((((2840209,2841821),206235),14859395945292),206235999001), ((((2841821,2843287),109),14859963348156),206344480476)),
    (((((2841821,2843287),206344),14859963348156),206344480476), ((((2843287,2844953),99),14860479081555),206443133110)), (((((2843287,2844953),206443),14860479081555),206443133110), ((((2844953,2846759),112),14861064851513),206555240339)), (((((2844953,2846759),206555),14861064851513),206555240339), ((((2846759,2848459),121),14861699458487),206676763354)), (((((2846759,2848459),206676),14861699458487),206676763354), ((((2848459,2850041),115),14862296450579),206791149049))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((2633227,2635487),192271),14783728394365),192271493717), true)) = (((((2848459,2850041),206791),14862296450579),206791149049), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 2633227 2635487 192271 14783728394365 192271493717 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 2635487 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk23 :
    (2 ≤ 2848459 ∧ 0 < 14862296450579 ∧ 2848459 ≤ 2850041 ∧ 206791 = ((Finset.range 2850041).filter Nat.Prime).card ∧ Real.log (2848459:ℝ) ≤ (14862296450579:ℝ)/1000000000000 ∧ (206791149049:ℝ)/1000000 ≤ liPV (2848459:ℝ) ∧ 206791 * 1000000 + 1 ≤ 206791149049) →
    (∀ p : ℕ, 10201 ≤ p → p < 2850041 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 3077953 ∧ 0 < 14939783070083 ∧ 3077953 ≤ 3080573 ∧ 222191 = ((Finset.range 3080573).filter Nat.Prime).card ∧ Real.log (3077953:ℝ) ≤ (14939783070083:ℝ)/1000000000000 ∧ (222191873541:ℝ)/1000000 ≤ liPV (3077953:ℝ) ∧ 222191 * 1000000 + 1 ≤ 222191873541)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 3080573 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((2848459,2850041),206791),14862296450579),206791149049), ((((2850041,2851633),106),14862851684428),206897590905)), (((((2850041,2851633),206897),14862851684428),206897590905), ((((2851633,2853247),107),14863410116932),207004701579)), (((((2851633,2853247),207004),14863410116932),207004701579), ((((2853247,2854903),109),14863975948307),207113288319)), (((((2853247,2854903),207113),14863975948307),207113288319), ((((2854903,2856559),111),14864556171339),207224696441)),
    (((((2854903,2856559),207224),14864556171339),207224696441), ((((2856559,2858309),112),14865136057908),207336100216)), (((((2856559,2858309),207336),14865136057908),207336100216), ((((2858309,2860141),117),14865748495521),207453822914)), (((((2858309,2860141),207453),14865748495521),207453822914), ((((2860141,2861921),124),14866389228610),207577056567)), (((((2860141,2861921),207577),14866389228610),207577056567), ((((2861921,2863823),119),14867011381974),207696787235)),
    (((((2861921,2863823),207696),14867011381974),207696787235), ((((2863823,2865607),128),14867675749810),207824718627)), (((((2863823,2865607),207824),14867675749810),207824718627), ((((2865607,2867287),120),14868298499390),207944707967)), (((((2865607,2867287),207944),14868298499390),207944707967), ((((2867287,2869001),113),14868884590831),208057697820)), (((((2867287,2869001),208057),14868884590831),208057697820), ((((2869001,2870831),115),14869482189855),208172969784)),
    (((((2869001,2870831),208172),14869482189855),208172969784), ((((2870831,2872741),124),14870119839203),208296038005)), (((((2870831,2872741),208296),14870119839203),208296038005), ((((2872741,2874569),128),14870784930569),208424480632)), (((((2872741,2874569),208424),14870784930569),208424480632), ((((2874569,2876567),123),14871421054274),208547403590)), (((((2874569,2876567),208547),14871421054274),208547403590), ((((2876567,2878699),134),14872115873553),208681752102)),
    (((((2876567,2878699),208681),14872115873553),208681752102), ((((2878699,2880817),144),14872856760282),208825104055)), (((((2878699,2880817),208825),14872856760282),208825104055), ((((2880817,2882857),142),14873592238784),208967507604)), (((((2880817,2882857),208967),14873592238784),208967507604), ((((2882857,2884919),137),14874300120628),209104660175)), (((((2882857,2884919),209104),14874300120628),209104660175), ((((2884919,2886997),139),14875015127623),209243285212)),
    (((((2884919,2886997),209243),14875015127623),209243285212), ((((2886997,2889091),139),14875735165854),209382979165)), (((((2886997,2889091),209382),14875735165854),209382979165), ((((2889091,2891093),141),14876460224093),209523741884)), (((((2889091,2891093),209523),14876460224093),209523741884), ((((2891093,2893249),135),14877152935635),209658313773)), (((((2891093,2893249),209658),14877152935635),209658313773), ((((2893249,2895371),145),14877898396434),209803230341)),
    (((((2893249,2895371),209803),14877898396434),209803230341), ((((2895371,2897533),142),14878631559122),209945854495)), (((((2895371,2897533),209945),14878631559122),209945854495), ((((2897533,2899781),146),14879377989619),210091159909)), (((((2897533,2899781),210091),14879377989619),210091159909), ((((2899781,2901931),151),14880153521225),210242237553)), (((((2899781,2901931),210242),14880153521225),210242237553), ((((2901931,2904197),144),14880894681801),210386721708)),
    (((((2901931,2904197),210386),14880894681801),210386721708), ((((2904197,2906363),152),14881675236456),210538993502)), (((((2904197,2906363),210538),14881675236456),210538993502), ((((2906363,2908567),146),14882420775648),210684537983)), (((((2906363,2908567),210684),14882420775648),210684537983), ((((2908567,2910671),148),14883178824364),210832628395)), (((((2908567,2910671),210832),14883178824364),210832628395), ((((2910671,2912891),141),14883901943128),210973992607)),
    (((((2910671,2912891),210973),14883901943128),210973992607), ((((2912891,2915201),150),14884664363142),211123143220)), (((((2912891,2915201),211123),14884664363142),211123143220), ((((2915201,2917493),155),14885457075448),211278332372)), (((((2915201,2917493),211278),14885457075448),211278332372), ((((2917493,2919667),154),14886242990198),211432304093)), (((((2917493,2919667),211432),14886242990198),211432304093), ((((2919667,2921879),146),14886987873019),211578341315)),
    (((((2919667,2921879),211578),14886987873019),211578341315), ((((2921879,2924023),148),14887745206817),211726923668)), (((((2921879,2924023),211726),14887745206817),211726923668), ((((2924023,2926069),144),14888478712134),211870931180)), (((((2924023,2926069),211870),14888478712134),211870931180), ((((2926069,2928281),138),14889178188343),212008349646)), (((((2926069,2928281),212008),14889178188343),212008349646), ((((2928281,2930489),148),14889933865783),212156910150)),
    (((((2928281,2930489),212156),14889933865783),212156910150), ((((2930489,2932751),149),14890687607647),212305194494)), (((((2930489,2932751),212305),14890687607647),212305194494), ((((2932751,2935109),152),14891459194727),212457097577)), (((((2932751,2935109),212457),14891459194727),212457097577), ((((2935109,2937377),158),14892262894928),212615439099)), (((((2935109,2937377),212615),14892262894928),212615439099), ((((2937377,2939399),152),14893035310603),212767728993)),
    (((((2937377,2939399),212767),14893035310603),212767728993), ((((2939399,2941649),136),14893723443036),212903494014)), (((((2939399,2941649),212903),14893723443036),212903494014), ((((2941649,2944063),151),14894488612820),213054560479)), (((((2941649,2944063),213054),14894488612820),213054560479), ((((2944063,2946431),162),14895308904448),213216629385)), (((((2944063,2946431),213216),14895308904448),213216629385), ((((2946431,2948951),159),14896112911763),213375601318)),
    (((((2946431,2948951),213375),14896112911763),213375601318), ((((2948951,2951309),169),14896967818250),213544768110)), (((((2948951,2951309),213544),14896967818250),213544768110), ((((2951309,2953777),159),14897767105105),213703051106)), (((((2951309,2953777),213703),14897767105105),213703051106), ((((2953777,2956171),165),14898602994760),213868708865)), (((((2953777,2956171),213868),14898602994760),213868708865), ((((2956171,2958859),161),14899413154218),214029390699)),
    (((((2956171,2958859),214029),14899413154218),214029390699), ((((2958859,2961533),180),14900322025412),214209794983)), (((((2958859,2961533),214209),14900322025412),214209794983), ((((2961533,2964067),180),14901225344039),214389248748)), (((((2961533,2964067),214389),14901225344039),214389248748), ((((2964067,2966599),170),14902080616133),214559296994)), (((((2964067,2966599),214559),14902080616133),214559296994), ((((2966599,2968967),170),14902934483189),214729201283)),
    (((((2966599,2968967),214729),14902934483189),214729201283), ((((2968967,2971321),159),14903732385236),214888091907)), (((((2968967,2971321),214888),14903732385236),214888091907), ((((2971321,2973787),158),14904524939445),215046034716)), (((((2971321,2973787),215046),14904524939445),215046034716), ((((2973787,2976263),165),14905354529133),215211483218)), (((((2973787,2976263),215211),14905354529133),215211483218), ((((2976263,2978797),166),14906186791096),215377593378)),
    (((((2976263,2978797),215377),14906186791096),215377593378), ((((2978797,2981189),170),14907037832112),215547585050)), (((((2978797,2981189),215547),14907037832112),215547585050), ((((2981189,2983511),161),14907840518606),215708041848)), (((((2981189,2983511),215708),14907840518606),215708041848), ((((2983511,2985733),155),14908619099296),215863794743)), (((((2983511,2985733),215863),14908619099296),215863794743), ((((2985733,2988053),149),14909363582218),216012832321)),
    (((((2985733,2988053),216012),14909363582218),216012832321), ((((2988053,2990609),156),14910140309112),216168435175)), (((((2988053,2990609),216168),14910140309112),216168435175), ((((2990609,2993027),171),14910995349976),216339857214)), (((((2990609,2993027),216339),14910995349976),216339857214), ((((2993027,2995493),163),14911803554264),216502015029)), (((((2993027,2995493),216502),14911803554264),216502015029), ((((2995493,2997859),165),14912627130087),216667382809)),
    (((((2995493,2997859),216667),14912627130087),216667382809), ((((2997859,3000161),159),14913416671608),216826036097)), (((((2997859,3000161),216826),14913416671608),216826036097), ((((3000161,3002507),154),14914184258284),216980389775)), (((((3000161,3002507),216980),14914184258284),216980389775), ((((3002507,3004681),157),14914965910751),217137685570)), (((((3002507,3004681),217137),14914965910751),217137685570), ((((3004681,3007001),146),14915689710339),217283441666)),
    (((((3004681,3007001),217283),14915689710339),217283441666), ((((3007001,3009341),155),14916461540958),217438978552)), (((((3007001,3009341),217438),14916461540958),217438978552), ((((3009341,3011549),157),14917239422309),217595848124)), (((((3009341,3011549),217595),14917239422309),217595848124), ((((3011549,3013721),148),14917972868728),217743861145)), (((((3011549,3013721),217743),14917972868728),217743861145), ((((3013721,3015997),146),14918693832303),217889453813)),
    (((((3013721,3015997),217889),14918693832303),217889453813), ((((3015997,3018317),153),14919448759851),218042010223)), (((((3015997,3018317),218042),14919448759851),218042010223), ((((3018317,3020761),155),14920217695680),218197507937)), (((((3018317,3020761),218197),14920217695680),218197507937), ((((3020761,3023329),164),14921027090802),218361308071)), (((((3020761,3023329),218361),14921027090802),218361308071), ((((3023329,3025849),172),14921876846567),218533409281)),
    (((((3023329,3025849),218533),14921876846567),218533409281), ((((3025849,3028321),169),14922710017669),218702284123)), (((((3025849,3028321),218702),14922710017669),218702284123), ((((3028321,3030817),165),14923526644933),218867933144)), (((((3028321,3030817),218867),14923526644933),218867933144), ((((3030817,3033383),168),14924350524550),219035181215)), (((((3030817,3033383),219035),14924350524550),219035181215), ((((3033383,3036001),172),14925196802759),219207110117)),
    (((((3033383,3036001),219207),14925196802759),219207110117), ((((3036001,3038657),175),14926059493328),219382513116)), (((((3036001,3038657),219382),14926059493328),219382513116), ((((3038657,3041393),178),14926933945906),219560451717)), (((((3038657,3041393),219560),14926933945906),219560451717), ((((3041393,3043951),183),14927833938567),219743739020)), (((((3041393,3043951),219743),14927833938567),219743739020), ((((3043951,3046639),172),14928674647048),219915091939)),
    (((((3043951,3046639),219915),14928674647048),219915091939), ((((3046639,3049421),180),14929557320214),220095142783)), (((((3046639,3049421),220095),14929557320214),220095142783), ((((3049421,3052271),186),14930470040954),220281478844)), (((((3049421,3052271),220281),14930470040954),220281478844), ((((3052271,3055097),191),14931404208137),220472357682)), (((((3052271,3055097),220472),14931404208137),220472357682), ((((3055097,3057997),189),14932329647772),220661617334)),
    (((((3055097,3057997),220661),14932329647772),220661617334), ((((3057997,3060859),194),14933278430900),220855820641)), (((((3057997,3060859),220855),14933278430900),220855820641), ((((3060859,3063727),192),14934213899953),221047467124)), (((((3060859,3063727),221047),14934213899953),221047467124), ((((3063727,3066857),192),14935150453122),221239503345)), (((((3063727,3066857),221239),14935150453122),221239503345), ((((3066857,3069893),210),14936171563110),221449068889)),
    (((((3066857,3069893),221449),14936171563110),221449068889), ((((3069893,3072749),203),14937161012005),221652327090)), (((((3069893,3072749),221652),14937161012005),221652327090), ((((3072749,3075379),191),14938090905107),221843522126)), (((((3072749,3075379),221843),14938090905107),221843522126), ((((3075379,3077953),176),14938946450133),222019577062)), (((((3075379,3077953),222019),14938946450133),222019577062), ((((3077953,3080573),172),14939783070083),222191873541))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((2848459,2850041),206791),14862296450579),206791149049), true)) = (((((3077953,3080573),222191),14939783070083),222191873541), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 2848459 2850041 206791 14862296450579 206791149049 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 2850041 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk24 :
    (2 ≤ 3077953 ∧ 0 < 14939783070083 ∧ 3077953 ≤ 3080573 ∧ 222191 = ((Finset.range 3080573).filter Nat.Prime).card ∧ Real.log (3077953:ℝ) ≤ (14939783070083:ℝ)/1000000000000 ∧ (222191873541:ℝ)/1000000 ≤ liPV (3077953:ℝ) ∧ 222191 * 1000000 + 1 ≤ 222191873541) →
    (∀ p : ℕ, 10201 ≤ p → p < 3080573 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 3283421 ∧ 0 < 15004404171253 ∧ 3283421 ≤ 3284959 ∧ 235914 = ((Finset.range 3284959).filter Nat.Prime).card ∧ Real.log (3283421:ℝ) ≤ (15004404171253:ℝ)/1000000000000 ∧ (235914973688:ℝ)/1000000 ≤ liPV (3283421:ℝ) ∧ 235914 * 1000000 + 1 ≤ 235914973688)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 3284959 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((3077953,3080573),222191),14939783070083),222191873541), ((((3080573,3083191),176),14940633923084),222367239229)), (((((3080573,3083191),222367),14940633923084),222367239229), ((((3083191,3085769),175),14941483404071),222542461079)), (((((3083191,3085769),222542),14941483404071),222542461079), ((((3085769,3088291),172),14942319201403),222714996012)), (((((3085769,3088291),222714),14942319201403),222714996012), ((((3088291,3090697),169),14943136167919),222883773761)),
    (((((3088291,3090697),222883),14943136167919),222883773761), ((((3090697,3093011),161),14943914936263),223044779940)), (((((3090697,3093011),223044),14943914936263),223044779940), ((((3093011,3095497),155),14944663354562),223199621695)), (((((3093011,3095497),223199),14944663354562),223199621695), ((((3095497,3097951),166),14945466779277),223365964226)), (((((3095497,3097951),223365),14945466779277),223365964226), ((((3097951,3100703),165),14946259229664),223530156816)),
    (((((3097951,3100703),223530),14946259229664),223530156816), ((((3100703,3103297),184),14947147164427),223714277682)), (((((3100703,3103297),223714),14947147164427),223714277682), ((((3103297,3105887),173),14947983399165),223887817646)), (((((3103297,3105887),223887),14947983399165),223887817646), ((((3105887,3108431),174),14948817647322),224061080327)), (((((3105887,3108431),224061),14948817647322),224061080327), ((((3108431,3110953),170),14949636401736),224231256346)),
    (((((3108431,3110953),224231),14949636401736),224231256346), ((((3110953,3113573),168),14950447414577),224399951522)), (((((3110953,3113573),224399),14950447414577),224399951522), ((((3113573,3116149),176),14951289245797),224575192176)), (((((3113573,3116149),224575),14951289245797),224575192176), ((((3116149,3118567),172),14952116249041),224747480242)), (((((3116149,3118567),224747),14952116249041),224747480242), ((((3118567,3120973),162),14952891905904),224909192283)),
    (((((3118567,3120973),224909),14952891905904),224909192283), ((((3120973,3123413),161),14953663116642),225070093460)), (((((3120973,3123413),225070),14953663116642),225070093460), ((((3123413,3125893),163),14954444618660),225233259915)), (((((3123413,3125893),225233),14954444618660),225233259915), ((((3125893,3128393),166),14955238306834),225399092495)), (((((3125893,3128393),225399),14955238306834),225399092495), ((((3128393,3130817),167),14956037758646),225566253531)),
    (((((3128393,3130817),225566),14956037758646),225566253531), ((((3130817,3133289),162),14956812297326),225728324343)), (((((3130817,3133289),225728),14956812297326),225728324343), ((((3133289,3135709),165),14957601556043),225893595838)), (((((3133289,3135709),225893),14957601556043),225893595838), ((((3135709,3138361),162),14958373609288),226055382304)), (((((3135709,3138361),226055),14958373609288),226055382304), ((((3138361,3140981),177),14959218993596),226232669292)),
    (((((3138361,3140981),226232),14959218993596),226232669292), ((((3140981,3143561),175),14960053475985),226407807237)), (((((3140981,3143561),226407),14960053475985),226407807237), ((((3143561,3146219),173),14960874538252),226580261778)), (((((3143561,3146219),226580),14960874538252),226580261778), ((((3146219,3148829),177),14961719718898),226757920167)), (((((3146219,3148829),226757),14961719718898),226757920167), ((((3148829,3151501),175),14962548942171),226932360517)),
    (((((3148829,3151501),226932),14962548942171),226932360517), ((((3151501,3153923),178),14963397151762),227110934650)), (((((3151501,3153923),227110),14963397151762),227110934650), ((((3153923,3156341),162),14964165379283),227272792132)), (((((3153923,3156341),227272),14964165379283),227272792132), ((((3156341,3158851),162),14964931749794),227434374016)), (((((3156341,3158851),227434),14964931749794),227434374016), ((((3158851,3161407),168),14965726658369),227602095014)),
    (((((3158851,3161407),227602),14965726658369),227602095014), ((((3161407,3164059),170),14966535486156),227772880632)), (((((3161407,3164059),227772),14966535486156),227772880632), ((((3164059,3166441),178),14967374001503),227950070982)), (((((3164059,3166441),227950),14967374001503),227950070982), ((((3166441,3168989),159),14968126548732),228109213132)), (((((3166441,3168989),228109),14968126548732),228109213132), ((((3168989,3171449),170),14968930914069),228279436939)),
    (((((3168989,3171449),228279),14968930914069),228279436939), ((((3171449,3173699),164),14969706885738),228443773070)), (((((3171449,3173699),228443),14969706885738),228443773070), ((((3173699,3176099),151),14970416089085),228594073051)), (((((3173699,3176099),228594),14970416089085),228594073051), ((((3176099,3178499),160),14971172018681),228754385186)), (((((3176099,3178499),228754),14971172018681),228754385186), ((((3178499,3181049),160),14971927377279),228914689229)),
    (((((3178499,3181049),228914),14971927377279),228914689229), ((((3181049,3183511),171),14972729321110),229085003417)), (((((3181049,3183511),229085),14972729321110),229085003417), ((((3183511,3185899),164),14973502980288),229249431444)), (((((3183511,3185899),229249),14973502980288),229249431444), ((((3185899,3188369),159),14974252814297),229408909167)), (((((3185899,3188369),229408),14974252814297),229408909167), ((((3188369,3190597),165),14975027805285),229573854695)),
    (((((3188369,3190597),229573),14975027805285),229573854695), ((((3190597,3192877),149),14975726351129),229722632248)), (((((3190597,3192877),229722),14975726351129),229722632248), ((((3192877,3195109),152),14976440695733),229874874986)), (((((3192877,3195109),229874),14976440695733),229874874986), ((((3195109,3197287),149),14977139507564),230023905582)), (((((3195109,3197287),230023),14977139507564),230023905582), ((((3197287,3199387),146),14977820942221),230169323898)),
    (((((3197287,3199387),230169),14977820942221),230169323898), ((((3199387,3201371),140),14978477533468),230309528133)), (((((3199387,3201371),230309),14978477533468),230309528133), ((((3201371,3203147),132),14979097460067),230441982109)), (((((3201371,3203147),230441),14979097460067),230441982109), ((((3203147,3205003),119),14979652068564),230560545133)), (((((3203147,3205003),230560),14979652068564),230560545133), ((((3205003,3206933),124),14980231330927),230684444144)),
    (((((3205003,3206933),230684),14980231330927),230684444144), ((((3206933,3208811),129),14980833333212),230813278015)), (((((3206933,3208811),230813),14980833333212),230813278015), ((((3208811,3210551),125),14981418768061),230938635746)), (((((3208811,3210551),230938),14981418768061),230938635746), ((((3210551,3212173),116),14981960878024),231054777516)), (((((3210551,3212173),231054),14981960878024),231054777516), ((((3212173,3214087),109),14982465959681),231163039221)),
    (((((3212173,3214087),231163),14982465959681),231163039221), ((((3214087,3215833),127),14983061640547),231290786010)), (((((3214087,3215833),231290),14983061640547),231290786010), ((((3215833,3217519),117),14983604726634),231407315486)), (((((3215833,3217519),231407),14983604726634),231407315486), ((((3217519,3219193),112),14984128870204),231519836506)), (((((3217519,3219193),231519),14984128870204),231519836506), ((((3219193,3220873),112),14984649011556),231631552771)),
    (((((3219193,3220873),231631),14984649011556),231631552771), ((((3220873,3222617),112),14985170745353),231743665555)), (((((3220873,3222617),231743),14985170745353),231743665555), ((((3222617,3224293),117),14985712066919),231860045174)), (((((3222617,3224293),231860),14985712066919),231860045174), ((((3224293,3225973),111),14986232005942),231971883096)), (((((3224293,3225973),231971),14986232005942),231971883096), ((((3225973,3227747),112),14986752914705),232083984041)),
    (((((3225973,3227747),232083),14986752914705),232083984041), ((((3227747,3229357),119),14987302675169),232202353073)), (((((3227747,3229357),232202),14987302675169),232202353073), ((((3229357,3231101),107),14987801350748),232309775551)), (((((3229357,3231101),232309),14987801350748),232309775551), ((((3231101,3232769),117),14988341250565),232426134750)), (((((3231101,3232769),232426),14988341250565),232426134750), ((((3232769,3234377),111),14988857350066),232537419329)),
    (((((3232769,3234377),232537),14988857350066),232537419329), ((((3234377,3235963),107),14989354632805),232644697239)), (((((3234377,3235963),232644),14989354632805),232644697239), ((((3235963,3237413),106),14989844869805),232750503931)), (((((3235963,3237413),232750),14989844869805),232750503931), ((((3237413,3238769),97),14990292858622),232847234639)), (((((3237413,3238769),232847),14990292858622),232847234639), ((((3238769,3240143),90),14990711623884),232937691913)),
    (((((3238769,3240143),232937),14990711623884),232937691913), ((((3240143,3241673),92),14991135769180),233029347371)), (((((3240143,3241673),233029),14991135769180),233029347371), ((((3241673,3243239),102),14991607859111),233131406075)), (((((3241673,3243239),233131),14991607859111),233131406075), ((((3243239,3244889),104),14992090826354),233235862832)), (((((3243239,3244889),233235),14992090826354),233235862832), ((((3244889,3246499),110),14992599447651),233345918994)),
    (((((3244889,3246499),233345),14992599447651),233345918994), ((((3246499,3248027),108),14993095489495),233453303530)), (((((3246499,3248027),233453),14993095489495),233453303530), ((((3248027,3249667),102),14993566039627),233555215506)), (((((3248027,3249667),233555),14993566039627),233555215506), ((((3249667,3251279),109),14994070834109),233664593913)), (((((3249667,3251279),233664),14994070834109),233664593913), ((((3251279,3252877),108),14994566761944),233772101296)),
    (((((3251279,3252877),233772),14994566761944),233772101296), ((((3252877,3254579),106),14995058140083),233878671483)), (((((3252877,3254579),233878),14995058140083),233878671483), ((((3254579,3256327),114),14995581232377),233992173563)), (((((3254579,3256327),233992),14995581232377),233992173563), ((((3256327,3258049),116),14996118177634),234108739146)), (((((3256327,3258049),234108),14996118177634),234108739146), ((((3258049,3259783),115),14996646854531),234223566836)),
    (((((3258049,3259783),234223),14996646854531),234223566836), ((((3259783,3261317),116),14997178933310),234339190630)), (((((3259783,3261317),234339),14997178933310),234339190630), ((((3261317,3262949),102),14997649406093),234441474927)), (((((3261317,3262949),234441),14997649406093),234441474927), ((((3262949,3264601),109),14998149692267),234550290162)), (((((3262949,3264601),234550),14998149692267),234550290162), ((((3264601,3266177),110),14998655854622),234660435222)),
    (((((3264601,3266177),234660),14998655854622),234660435222), ((((3266177,3267731),105),14999138492383),234765509612)), (((((3266177,3267731),234765),14999138492383),234765509612), ((((3267731,3269327),104),14999614164839),234869113918)), (((((3267731,3269327),234869),14999614164839),234869113918), ((((3269327,3270893),106),15000102457902),234975514921)), (((((3269327,3270893),234975),15000102457902),234975514921), ((((3270893,3272543),104),15000581340886),235079912540)),
    (((((3270893,3272543),235079),15000581340886),235079912540), ((((3272543,3274237),110),15001085663092),235189906426)), (((((3272543,3274237),235189),15001085663092),235189906426), ((((3274237,3275873),113),15001603169421),235302829636)), (((((3274237,3275873),235302),15001603169421),235302829636), ((((3275873,3277387),109),15002102703029),235411882829)), (((((3275873,3277387),235411),15002102703029),235411882829), ((((3277387,3278701),101),15002564763143),235512800459)),
    (((((3277387,3278701),235512),15002564763143),235512800459), ((((3278701,3280307),88),15002965611949),235600384312)), (((((3278701,3280307),235600),15002965611949),235600384312), ((((3280307,3281827),107),15003455320160),235707428066)), (((((3280307,3281827),235707),15003455320160),235707428066), ((((3281827,3283421),101),15003918584102),235808736496)), (((((3281827,3283421),235808),15003918584102),235808736496), ((((3283421,3284959),106),15004404171253),235914973688))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((3077953,3080573),222191),14939783070083),222191873541), true)) = (((((3283421,3284959),235914),15004404171253),235914973688), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 3077953 3080573 222191 14939783070083 222191873541 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 3080573 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk25 :
    (2 ≤ 3283421 ∧ 0 < 15004404171253 ∧ 3283421 ≤ 3284959 ∧ 235914 = ((Finset.range 3284959).filter Nat.Prime).card ∧ Real.log (3283421:ℝ) ≤ (15004404171253:ℝ)/1000000000000 ∧ (235914973688:ℝ)/1000000 ≤ liPV (3283421:ℝ) ∧ 235914 * 1000000 + 1 ≤ 235914973688) →
    (∀ p : ℕ, 10201 ≤ p → p < 3284959 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 3462037 ∧ 0 < 15057375448899 ∧ 3462037 ≤ 3463783 ∧ 247798 = ((Finset.range 3463783).filter Nat.Prime).card ∧ Real.log (3462037:ℝ) ≤ (15057375448899:ℝ)/1000000000000 ∧ (247798062824:ℝ)/1000000 ≤ liPV (3462037:ℝ) ∧ 247798 * 1000000 + 1 ≤ 247798062824)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 3463783 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((3283421,3284959),235914),15004404171253),235914973688), ((((3284959,3286573),103),15004872475472),236017475324)), (((((3284959,3286573),236017),15004872475472),236017475324), ((((3286573,3288163),108),15005363685143),236125038621)), (((((3286573,3288163),236125),15005363685143),236125038621), ((((3288163,3289711),105),15005847354764),236230999022)), (((((3288163,3289711),236230),15005847354764),236230999022), ((((3289711,3291227),104),15006318023565),236334157188)),
    (((((3289711,3291227),236334),15006318023565),236334157188), ((((3291227,3292633),101),15006778748170),236435179750)), (((((3291227,3292633),236435),15006778748170),236435179750), ((((3292633,3294251),93),15007205853250),236528869408)), (((((3292633,3294251),236528),15007205853250),236528869408), ((((3294251,3295811),108),15007697132598),236636682515)), (((((3294251,3295811),236636),15007697132598),236636682515), ((((3295811,3297397),104),15008170572767),236740627534)),
    (((((3295811,3297397),236740),15008170572767),236740627534), ((((3297397,3298979),106),15008651673935),236846301610)), (((((3297397,3298979),236846),15008651673935),236846301610), ((((3298979,3300823),105),15009131331261),236951705795)), (((((3298979,3300823),236951),15009131331261),236951705795), ((((3300823,3302749),123),15009690135920),237074562048)), (((((3300823,3302749),237074),15009690135920),237074562048), ((((3302749,3304751),128),15010273456601),237202876658)),
    (((((3302749,3304751),237202),15010273456601),237202876658), ((((3304751,3306557),134),15010879434676),237336249282)), (((((3304751,3306557),237336),15010879434676),237336249282), ((((3306557,3308483),120),15011425771362),237456559828)), (((((3306557,3308483),237456),15011425771362),237456559828), ((((3308483,3310187),128),15012008080784),237584859607)), (((((3308483,3310187),237584),15012008080784),237584859607), ((((3310187,3311899),114),15012522987870),237698366790)),
    (((((3310187,3311899),237698),15012522987870),237698366790), ((((3311899,3313603),114),15013040045499),237812402951)), (((((3311899,3313603),237812),15013040045499),237812402951), ((((3313603,3315283),113),15013554421630),237925902334)), (((((3313603,3315283),237925),15013554421630),237925902334), ((((3315283,3316913),112),15014061294139),238037799328)), (((((3315283,3316913),238037),15014061294139),238037799328), ((((3316913,3318631),109),15014552835715),238146362445)),
    (((((3316913,3318631),238146),15014552835715),238146362445), ((((3318631,3320477),114),15015070653107),238260782792)), (((((3318631,3320477),238260),15015070653107),238260782792), ((((3320477,3322237),123),15015626751924),238383723658)), (((((3320477,3322237),238383),15015626751924),238383723658), ((((3322237,3324109),117),15016156655830),238500932812)), (((((3322237,3324109),238500),15016156655830),238500932812), ((((3324109,3325801),125),15016719972893),238625596193)),
    (((((3324109,3325801),238625),15016719972893),238625596193), ((((3325801,3327517),113),15017228851973),238738268688)), (((((3325801,3327517),238738),15017228851973),238738268688), ((((3327517,3329231),114),15017744684838),238852535476)), (((((3327517,3329231),238852),15017744684838),238852535476), ((((3329231,3330967),114),15018259651018),238966665169)), (((((3329231,3330967),238966),15018259651018),238966665169), ((((3330967,3332843),116),15018780956854),239082255782)),
    (((((3330967,3332843),239082),15018780956854),239082255782), ((((3332843,3334801),125),15019343998134),239207163709)), (((((3332843,3334801),239207),15019343998134),239207163709), ((((3334801,3336803),130),15019931312052),239337526372)), (((((3334801,3336803),239337),15019931312052),239337526372), ((((3336803,3338767),133),15020531467596),239470813264)), (((((3336803,3338767),239470),15020531467596),239470813264), ((((3338767,3340691),131),15021119881787),239601565062)),
    (((((3338767,3340691),239601),15021119881787),239601565062), ((((3340691,3342419),128),15021695976452),239729648926)), (((((3340691,3342419),239729),15021695976452),239729648926), ((((3342419,3344267),115),15022213100977),239844680560)), (((((3342419,3344267),239844),15022213100977),239844680560), ((((3344267,3346139),123),15022765841169),239967696121)), (((((3344267,3346139),239967),15022765841169),239967696121), ((((3346139,3348001),125),15023325448480),240092304673)),
    (((((3346139,3348001),240092),15023325448480),240092304673), ((((3348001,3349777),124),15023881755953),240216242978)), (((((3348001,3349777),240216),15023881755953),240216242978), ((((3349777,3351553),118),15024412081099),240334452683)), (((((3349777,3351553),240334),15024412081099),240334452683), ((((3351553,3353429),118),15024942125149),240452658216)), (((((3351553,3353429),240452),15024942125149),240452658216), ((((3353429,3355459),125),15025501709069),240577514939)),
    (((((3353429,3355459),240577),15025501709069),240577514939), ((((3355459,3357667),135),15026106876443),240712615858)), (((((3355459,3357667),240712),15026106876443),240712615858), ((((3357667,3360053),147),15026764692216),240859556889)), (((((3357667,3360053),240859),15026764692216),240859556889), ((((3360053,3362519),159),15027475052310),241018336481)), (((((3360053,3362519),241018),15027475052310),241018336481), ((((3362519,3364987),164),15028208700121),241182431896)),
    (((((3362519,3364987),241182),15028208700121),241182431896), ((((3364987,3367193),164),15028942404444),241346652380)), (((((3364987,3367193),241346),15028942404444),241346652380), ((((3367193,3369347),147),15029597764248),241493432626)), (((((3367193,3369347),241493),15029597764248),241493432626), ((((3369347,3371399),143),15030237261699),241636746783)), (((((3369347,3371399),241636),15030237261699),241636746783), ((((3371399,3373589),137),15030846096409),241773268806)),
    (((((3371399,3373589),241773),15030846096409),241773268806), ((((3373589,3375751),145),15031495467492),241918966037)), (((((3373589,3375751),241918),15031495467492),241918966037), ((((3375751,3377863),144),15032136122750),242062794300)), (((((3375751,3377863),242062),15032136122750),242062794300), ((((3377863,3379897),141),15032761565683),242203290369)), (((((3377863,3379897),242203),15032761565683),242203290369), ((((3379897,3382117),135),15033363540322),242338592138)),
    (((((3379897,3382117),242338),15033363540322),242338592138), ((((3382117,3384331),148),15034020149458),242486260454)), (((((3382117,3384331),242486),15034020149458),242486260454), ((((3384331,3386431),147),15034674554867),242633523246)), (((((3384331,3386431),242633),15034674554867),242633523246), ((((3386431,3388379),140),15035294869116),242773197479)), (((((3386431,3388379),242773),15035294869116),242773197479), ((((3388379,3390323),129),15035869940611),242902756808)),
    (((((3388379,3390323),242902),15035869940611),242902756808), ((((3390323,3392327),130),15036443501761),243032045163)), (((((3390323,3392327),243032),15036443501761),243032045163), ((((3392327,3394459),133),15037034421258),243165318738)), (((((3392327,3394459),243165),15037034421258),243165318738), ((((3394459,3396469),142),15037662700999),243307099049)), (((((3394459,3396469),243307),15037662700999),243307099049), ((((3396469,3398401),133),15038254667241),243440760805)),
    (((((3396469,3398401),243440),15038254667241),243440760805), ((((3398401,3400469),129),15038823331559),243569230729)), (((((3398401,3400469),243569),15038823331559),243569230729), ((((3400469,3402407),137),15039431667965),243706738704)), (((((3400469,3402407),243706),15039431667965),243706738704), ((((3402407,3404197),129),15040001427007),243835597513)), (((((3402407,3404197),243835),15040001427007),243835597513), ((((3404197,3406027),119),15040527386809),243954611376)),
    (((((3404197,3406027),243954),15040527386809),243954611376), ((((3406027,3407983),122),15041064814080),244076280466)), (((((3406027,3407983),244076),15041064814080),244076280466), ((((3407983,3409789),130),15041638925377),244206321966)), (((((3407983,3409789),244206),15041638925377),244206321966), ((((3409789,3411533),120),15042168717235),244326386553)), (((((3409789,3411533),244326),15042168717235),244326386553), ((((3411533,3413167),116),15042680055079),244442325309)),
    (((((3411533,3413167),244442),15042680055079),244442325309), ((((3413167,3414727),108),15043158903977),244550947839)), (((((3413167,3414727),244550),15043158903977),244550947839), ((((3414727,3416503),104),15043615853084),244654647886)), (((((3414727,3416503),244654),15043615853084),244654647886), ((((3416503,3418193),118),15044135818023),244772702567)), (((((3416503,3418193),244772),15044135818023),244772702567), ((((3418193,3420061),113),15044630353563),244885036849)),
    (((((3418193,3420061),244885),15044630353563),244885036849), ((((3420061,3421903),124),15045176691869),245009198494)), (((((3420061,3421903),245009),15045176691869),245009198494), ((((3421903,3423727),122),15045715133770),245131627565)), (((((3421903,3423727),245131),15045715133770),245131627565), ((((3423727,3425473),121),15046248028492),245252855945)), (((((3423727,3425473),245252),15046248028492),245252855945), ((((3425473,3427187),116),15046757869070),245368896195)),
    (((((3425473,3427187),245368),15046757869070),245368896195), ((((3427187,3428891),114),15047258112783),245482805882)), (((((3427187,3428891),245482),15047258112783),245482805882), ((((3428891,3430727),114),15047755189987),245596047232)), (((((3428891,3430727),245596),15047755189987),245596047232), ((((3430727,3432503),122),15048290496778),245718056614)), (((((3430727,3432503),245718),15048290496778),245718056614), ((((3432503,3434203),118),15048808037366),245836074633)),
    (((((3432503,3434203),245836),15048808037366),245836074633), ((((3434203,3435911),113),15049303180172),245949038530)), (((((3434203,3435911),245949),15049303180172),245949038530), ((((3435911,3437429),113),15049800406285),246062530280)), (((((3435911,3437429),246062),15049800406285),246062530280), ((((3437429,3438887),101),15050242112946),246163393923)), (((((3437429,3438887),246163),15050242112946),246163393923), ((((3438887,3440323),97),15050666177235),246260268074)),
    (((((3438887,3440323),246260),15050666177235),246260268074), ((((3440323,3441811),95),15051083667042),246355677808)), (((((3440323,3441811),246355),15051083667042),246355677808), ((((3441811,3443227),99),15051516091063),246454539699)), (((((3441811,3443227),246454),15051516091063),246454539699), ((((3443227,3444563),94),15051927417776),246548615313)), (((((3443227,3444563),246548),15051927417776),246548615313), ((((3444563,3445789),89),15052315350632),246637373564)),
    (((((3444563,3445789),246637),15052315350632),246637373564), ((((3445789,3447247),81),15052671210541),246718821863)), (((((3445789,3447247),246718),15052671210541),246718821863), ((((3447247,3448703),97),15053094246204),246815680385)), (((((3447247,3448703),246815),15053094246204),246815680385), ((((3448703,3450049),97),15053516523055),246912403326)), (((((3448703,3450049),246912),15053516523055),246912403326), ((((3450049,3451297),89),15053906738567),247001816489)),
    (((((3450049,3451297),247001),15053906738567),247001816489), ((((3451297,3452789),83),15054268407151),247084717559)), (((((3451297,3452789),247084),15054268407151),247084717559), ((((3452789,3454307),99),15054700614985),247183824239)), (((((3452789,3454307),247183),15054700614985),247183824239), ((((3454307,3455729),101),15055140162960),247284655059)), (((((3454307,3455729),247284),15055140162960),247284655059), ((((3455729,3457217),95),15055551738247),247379106557)),
    (((((3455729,3457217),247379),15055551738247),247379106557), ((((3457217,3458677),98),15055982234891),247477939116)), (((((3457217,3458677),247477),15055982234891),247477939116), ((((3458677,3460357),97),15056404450740),247574909176)), (((((3458677,3460357),247574),15056404450740),247574909176), ((((3460357,3462037),112),15056890067674),247686487799)), (((((3460357,3462037),247686),15056890067674),247686487799), ((((3462037,3463783),112),15057375448899),247798062824))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((3283421,3284959),235914),15004404171253),235914973688), true)) = (((((3462037,3463783),247798),15057375448899),247798062824), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 3283421 3284959 235914 15004404171253 235914973688 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 3284959 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk26 :
    (2 ≤ 3462037 ∧ 0 < 15057375448899 ∧ 3462037 ≤ 3463783 ∧ 247798 = ((Finset.range 3463783).filter Nat.Prime).card ∧ Real.log (3462037:ℝ) ≤ (15057375448899:ℝ)/1000000000000 ∧ (247798062824:ℝ)/1000000 ≤ liPV (3462037:ℝ) ∧ 247798 * 1000000 + 1 ≤ 247798062824) →
    (∀ p : ℕ, 10201 ≤ p → p < 3463783 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 3737711 ∧ 0 < 15133991696871 ∧ 3737711 ≤ 3739889 ∧ 266059 = ((Finset.range 3739889).filter Nat.Prime).card ∧ Real.log (3737711:ℝ) ≤ (15133991696871:ℝ)/1000000000000 ∧ (266059286559:ℝ)/1000000 ≤ liPV (3737711:ℝ) ∧ 266059 * 1000000 + 1 ≤ 266059286559)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 3739889 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((3462037,3463783),247798),15057375448899),247798062824), ((((3463783,3465673),116),15057879649136),247914017344)), (((((3463783,3465673),247914),15057879649136),247914017344), ((((3465673,3467533),125),15058425146518),248039530748)), (((((3465673,3467533),248039),15058425146518),248039530748), ((((3467533,3469313),124),15058961694848),248163047438)), (((((3467533,3469313),248163),15058961694848),248163047438), ((((3469313,3471283),118),15059474896394),248281247462)),
    (((((3469313,3471283),248281),15059474896394),248281247462), ((((3471283,3473149),131),15060042571002),248412059648)), (((((3471283,3473149),248412),15060042571002),248412059648), ((((3473149,3474931),123),15060579979979),248535961467)), (((((3473149,3474931),248535),15060579979979),248535961467), ((((3474931,3477041),119),15061092927454),248654281587)), (((((3474931,3477041),248654),15061092927454),248654281587), ((((3477041,3479183),140),15061699949482),248794374836)),
    (((((3477041,3479183),248794),15061699949482),248794374836), ((((3479183,3481319),142),15062315800861),248936586949)), (((((3479183,3481319),248936),15062315800861),248936586949), ((((3481319,3483709),142),15062929549718),249078394920)), (((((3481319,3483709),249078),15062929549718),249078394920), ((((3483709,3486187),159),15063615835573),249237058977)), (((((3483709,3486187),249237),15063615835573),249237058977), ((((3486187,3488753),164),15064326893560),249401557428)),
    (((((3486187,3488753),249401),15064326893560),249401557428), ((((3488753,3491291),170),15065062670533),249571889452)), (((((3488753,3491291),249571),15065062670533),249571889452), ((((3491291,3493759),169),15065789886613),249740354646)), (((((3491291,3493759),249740),15065789886613),249740354646), ((((3493759,3496291),164),15066496538708),249904165644)), (((((3493759,3496291),249904),15066496538708),249904165644), ((((3496291,3498919),168),15067220997078),250072216596)),
    (((((3496291,3498919),250072),15067220997078),250072216596), ((((3498919,3501703),174),15067972368410),250246630606)), (((((3498919,3501703),250246),15067972368410),250246630606), ((((3501703,3504287),185),15068767726352),250431388475)), (((((3501703,3504287),250431),15068767726352),250431388475), ((((3504287,3506989),171),15069505380880),250602864786)), (((((3504287,3506989),250602),15069505380880),250602864786), ((((3506989,3509741),180),15070276139338),250782162698)),
    (((((3506989,3509741),250782),15070276139338),250782162698), ((((3509741,3512351),182),15071060550352),250964769062)), (((((3509741,3512351),250964),15071060550352),250964769062), ((((3512351,3514933),173),15071803918603),251137944372)), (((((3512351,3514933),251137),15071803918603),251137944372), ((((3514933,3517751),172),15072538768688),251309253462)), (((((3514933,3517751),251309),15072538768688),251309253462), ((((3517751,3520537),187),15073340169734),251496211019)),
    (((((3517751,3520537),251496),15073340169734),251496211019), ((((3520537,3523397),185),15074131839569),251681035799)), (((((3520537,3523397),251681),15074131839569),251681035799), ((((3523397,3526379),189),15074943885838),251870759688)), (((((3523397,3526379),251870),15074943885838),251870759688), ((((3526379,3529601),198),15075789870216),252068565815)), (((((3526379,3529601),252068),15075789870216),252068565815), ((((3529601,3532691),214),15076703138176),252282279482)),
    (((((3529601,3532691),252282),15076703138176),252282279482), ((((3532691,3535673),205),15077578208253),252487225499)), (((((3532691,3535673),252487),15077578208253),252487225499), ((((3535673,3538901),197),15078421967907),252684997082)), (((((3535673,3538901),252684),15078421967907),252684997082), ((((3538901,3542243),215),15079334531753),252899071357)), (((((3538901,3542243),252899),15079334531753),252899071357), ((((3542243,3545567),221),15080278447102),253120692233)),
    (((((3542243,3545567),253120),15080278447102),253120692233), ((((3545567,3548807),221),15081216395566),253341105707)), (((((3545567,3548807),253341),15081216395566),253341105707), ((((3548807,3552203),214),15082129795460),253555935979)), (((((3548807,3552203),253555),15082129795460),253555935979), ((((3552203,3555649),226),15083086279190),253781095972)), (((((3552203,3555649),253781),15083086279190),253781095972), ((((3555649,3559013),228),15084055911162),254009556454)),
    (((((3555649,3559013),254009),15084055911162),254009556454), ((((3559013,3562463),223),15085001564028),254232566399)), (((((3559013,3562463),254232),15085001564028),254232566399), ((((3562463,3565741),229),15085970464373),254461263036)), (((((3562463,3565741),254461),15085970464373),254461263036), ((((3565741,3568991),217),15086890191204),254678544385)), (((((3565741,3568991),254678),15086890191204),254678544385), ((((3568991,3572137),215),15087801227591),254893956691)),
    (((((3568991,3572137),254893),15087801227591),254893956691), ((((3572137,3575573),209),15088682320945),255102463420)), (((((3572137,3575573),255102),15088682320945),255102463420), ((((3575573,3578951),228),15089643747827),255330176509)), (((((3575573,3578951),255330),15089643747827),255330176509), ((((3578951,3582463),224),15090588045521),255554031644)), (((((3578951,3582463),255554),15090588045521),255554031644), ((((3582463,3585971),232),15091568857491),255786751918)),
    (((((3582463,3585971),255786),15091568857491),255786751918), ((((3585971,3589373),233),15092547592954),256019192044)), (((((3585971,3589373),256019),15092547592954),256019192044), ((((3589373,3592913),225),15093495840247),256244594219)), (((((3589373,3592913),256244),15093495840247),256244594219), ((((3592913,3596381),235),15094481598902),256479124666)), (((((3592913,3596381),256479),15094481598902),256479124666), ((((3596381,3599737),229),15095446366868),256708870158)),
    (((((3596381,3599737),256708),15095446366868),256708870158), ((((3599737,3602999),223),15096379092054),256931181984)), (((((3599737,3602999),256931),15096379092054),256931181984), ((((3602999,3606277),216),15097284859037),257147253802)), (((((3602999,3606277),257147),15097284859037),257147253802), ((((3606277,3609337),217),15098194243067),257364372392)), (((((3606277,3609337),257364),15098194243067),257364372392), ((((3609337,3612263),203),15099042403789),257567039939)),
    (((((3609337,3612263),257567),15099042403789),257567039939), ((((3612263,3614957),193),15099852750573),257760821859)), (((((3612263,3614957),257760),15099852750573),257760821859), ((((3614957,3617639),179),15100598265482),257939229787)), (((((3614957,3617639),257939),15100598265482),257939229787), ((((3617639,3620489),177),15101339907938),258116834280)), (((((3617639,3620489),258116),15101339907938),258116834280), ((((3620489,3622987),189),15102127404416),258305554331)),
    (((((3620489,3622987),258305),15102127404416),258305554331), ((((3622987,3625487),165),15102817128550),258470957711)), (((((3622987,3625487),258470),15102817128550),258470957711), ((((3625487,3628007),166),15103506928942),258636485959)), (((((3625487,3628007),258636),15103506928942),258636485959), ((((3628007,3630433),167),15104201766522),258803330785)), (((((3628007,3630433),258803),15104201766522),258803330785), ((((3630433,3632833),160),15104870229744),258963944786)),
    (((((3630433,3632833),258963),15104870229744),258963944786), ((((3632833,3635257),159),15105531089499),259122830458)), (((((3632833,3635257),259122),15105531089499),259122830458), ((((3635257,3637927),161),15106198114837),259283297934)), (((((3635257,3637927),259283),15106198114837),259283297934), ((((3637927,3640577),177),15106932318764),259460042278)), (((((3637927,3640577),259460),15106932318764),259460042278), ((((3640577,3643271),175),15107660490411),259635454204)),
    (((((3640577,3643271),259635),15107660490411),259635454204), ((((3643271,3645979),178),15108400209342),259813769966)), (((((3643271,3645979),259813),15108400209342),259813769966), ((((3645979,3648847),180),15109143221347),259993003593)), (((((3645979,3648847),259993),15109143221347),259993003593), ((((3648847,3652031),189),15109929532125),260182817488)), (((((3648847,3652031),260182),15109929532125),260182817488), ((((3652031,3655343),211),15110801756043),260393533761)),
    (((((3652031,3655343),260393),15110801756043),260393533761), ((((3655343,3658381),219),15111708237696),260612708140)), (((((3655343,3658381),260612),15111708237696),260612708140), ((((3658381,3661597),201),15112539004671),260813738784)), (((((3658381,3661597),260813),15112539004671),260813738784), ((((3661597,3664781),213),15113417695895),261026536014)), (((((3661597,3664781),261026),15113417695895),261026536014), ((((3664781,3667997),211),15114286883973),261237203677)),
    (((((3664781,3667997),261237),15114286883973),261237203677), ((((3667997,3671089),212),15115164041365),261449976310)), (((((3667997,3671089),261449),15115164041365),261449976310), ((((3671089,3674101),205),15116006653153),261654533386)), (((((3671089,3674101),261654),15116006653153),261654533386), ((((3674101,3676963),199),15116826781747),261853786952)), (((((3674101,3676963),261853),15116826781747),261853786952), ((((3676963,3679519),190),15117605444577),262043107520)),
    (((((3676963,3679519),262043),15117605444577),262043107520), ((((3679519,3682271),169),15118300341977),262212178027)), (((((3679519,3682271),262212),15118300341977),262212178027), ((((3682271,3685111),182),15119047986268),262394204567)), (((((3682271,3685111),262394),15119047986268),262394204567), ((((3685111,3687979),188),15119818952168),262582042289)), (((((3685111,3687979),262582),15119818952168),262582042289), ((((3687979,3690773),189),15120596916400),262771722217)),
    (((((3687979,3690773),262771),15120596916400),262771722217), ((((3690773,3693661),185),15121354226075),262956498651)), (((((3690773,3693661),262956),15121354226075),262956498651), ((((3693661,3696271),191),15122136411996),263147481893)), (((((3693661,3696271),263147),15122136411996),263147481893), ((((3696271,3698917),173),15122842778473),263320072520)), (((((3696271,3698917),263320),15122842778473),263320072520), ((((3698917,3701471),175),15123558378974),263495035481)),
    (((((3698917,3701471),263495),15123558378974),263495035481), ((((3701471,3704003),168),15124248613083),263663907225)), (((((3701471,3704003),263663),15124248613083),263663907225), ((((3704003,3706631),168),15124932431595),263831316713)), (((((3704003,3706631),263831),15124932431595),263831316713), ((((3706631,3709157),174),15125641682684),264005065478)), (((((3706631,3709157),264005),15125641682684),264005065478), ((((3709157,3711907),167),15126322931960),264172062894)),
    (((((3709157,3711907),264172),15126322931960),264172062894), ((((3711907,3714563),181),15127064065612),264353860717)), (((((3711907,3714563),264353),15127064065612),264353860717), ((((3714563,3717247),176),15127779344909),264529435908)), (((((3714563,3717247),264529),15127779344909),264529435908), ((((3717247,3719803),177),15128501645431),264706853612)), (((((3717247,3719803),264706),15128501645431),264706853612), ((((3719803,3722273),169),15129189014779),264875802392)),
    (((((3719803,3722273),264875),15129189014779),264875802392), ((((3722273,3724813),164),15129852808080),265039059376)), (((((3722273,3724813),265039),15129852808080),265039059376), ((((3724813,3727057),167),15130534954118),265206935609)), (((((3724813,3727057),265206),15130534954118),265206935609), ((((3727057,3729293),149),15131137219073),265355242018)), (((((3727057,3729293),265355),15131137219073),265355242018), ((((3729293,3731443),148),15131736976346),265503013836)),
    (((((3729293,3731443),265503),15131736976346),265503013836), ((((3731443,3733507),142),15132313327008),265645096600)), (((((3731443,3733507),265645),15132313327008),265645096600), ((((3733507,3735661),136),15132866311303),265781490964)), (((((3733507,3735661),265781),15132866311303),265781490964), ((((3735661,3737711),142),15133443082388),265923827444)), (((((3735661,3737711),265923),15133443082388),265923827444), ((((3737711,3739889),136),15133991696871),266059286559))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((3462037,3463783),247798),15057375448899),247798062824), true)) = (((((3737711,3739889),266059),15133991696871),266059286559), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 3462037 3463783 247798 15057375448899 247798062824 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 3463783 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk27 :
    (2 ≤ 3737711 ∧ 0 < 15133991696871 ∧ 3737711 ≤ 3739889 ∧ 266059 = ((Finset.range 3739889).filter Nat.Prime).card ∧ Real.log (3737711:ℝ) ≤ (15133991696871:ℝ)/1000000000000 ∧ (266059286559:ℝ)/1000000 ≤ liPV (3737711:ℝ) ∧ 266059 * 1000000 + 1 ≤ 266059286559) →
    (∀ p : ℕ, 10201 ≤ p → p < 3739889 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 3989243 ∧ 0 < 15199119793643 ∧ 3989243 ≤ 3992213 ∧ 282643 = ((Finset.range 3992213).filter Nat.Prime).card ∧ Real.log (3989243:ℝ) ≤ (15199119793643:ℝ)/1000000000000 ∧ (282643574078:ℝ)/1000000 ≤ liPV (3989243:ℝ) ∧ 282643 * 1000000 + 1 ≤ 282643574078)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 3992213 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((3737711,3739889),266059),15133991696871),266059286559), ((((3739889,3742133),144),15134574236741),266203198231)), (((((3739889,3742133),266203),15134574236741),266203198231), ((((3742133,3744493),148),15135174074612),266351465071)), (((((3742133,3744493),266351),15135174074612),266351465071), ((((3744493,3746839),156),15135804532200),266507389991)), (((((3744493,3746839),266507),15135804532200),266507389991), ((((3746839,3749183),155),15136430856085),266662383498)),
    (((((3746839,3749183),266662),15136430856085),266662383498), ((((3749183,3751463),155),15137056254485),266817238467)), (((((3749183,3751463),266817),15137056254485),266817238467), ((((3751463,3753647),150),15137664202141),266967859178)), (((((3751463,3753647),266967),15137664202141),266967859178), ((((3753647,3755837),145),15138246205621),267112132294)), (((((3753647,3755837),267112),15138246205621),267112132294), ((((3755837,3757981),144),15138829468084),267256796197)),
    (((((3755837,3757981),267256),15138829468084),267256796197), ((((3757981,3760193),142),15139400150010),267398416100)), (((((3757981,3760193),267398),15139400150010),267398416100), ((((3760193,3762833),146),15139988590786),267544522085)), (((((3760193,3762833),267544),15139988590786),267544522085), ((((3762833,3765521),174),15140690436058),267718890695)), (((((3762833,3765521),267718),15140690436058),267718890695), ((((3765521,3768181),178),15141404536410),267896421342)),
    (((((3765521,3768181),267896),15141404536410),267896421342), ((((3768181,3770941),176),15142110696573),268072094472)), (((((3768181,3770941),268072),15142110696573),268072094472), ((((3770941,3773831),182),15142842877357),268254363198)), (((((3770941,3773831),268254),15142842877357),268254363198), ((((3773831,3776659),191),15143608970792),268445207603)), (((((3773831,3776659),268445),15143608970792),268445207603), ((((3776659,3779353),186),15144358061285),268631948426)),
    (((((3776659,3779353),268631),15144358061285),268631948426), ((((3779353,3782123),178),15145071135886),268809832264)), (((((3779353,3782123),268809),15145071135886),268809832264), ((((3782123,3784813),183),15145803797110),268992725624)), (((((3782123,3784813),268992),15145803797110),268992725624), ((((3784813,3787501),178),15146514785050),269170328401)), (((((3784813,3787501),269170),15146514785050),269170328401), ((((3787501,3790433),177),15147224739793),269347790807)),
    (((((3787501,3790433),269347),15147224739793),269347790807), ((((3790433,3793177),194),15147998565522),269541352671)), (((((3790433,3793177),269541),15147998565522),269541352671), ((((3793177,3796217),181),15148722231461),269722494384)), (((((3793177,3796217),269722),15148722231461),269722494384), ((((3796217,3799043),201),15149523349487),269923166065)), (((((3796217,3799043),269923),15149523349487),269923166065), ((((3799043,3801803),186),15150267497847),270109702003)),
    (((((3799043,3801803),270109),15150267497847),270109702003), ((((3801803,3804607),182),15150993732829),270291872635)), (((((3801803,3804607),270291),15150993732829),270291872635), ((((3804607,3807449),185),15151731005769),270476938498)), (((((3804607,3807449),270476),15151731005769),270476938498), ((((3807449,3810277),188),15152477716024),270664503201)), (((((3807449,3810277),270664),15152477716024),270664503201), ((((3810277,3813013),187),15153220194852),270851134768)),
    (((((3810277,3813013),270851),15153220194852),270851134768), ((((3813013,3815627),180),15153937995204),271031686170)), (((((3813013,3815627),271031),15153937995204),271031686170), ((((3815627,3818093),173),15154623307424),271204178683)), (((((3815627,3818093),271204),15154623307424),271204178683), ((((3818093,3820567),162),15155269388258),271366897831)), (((((3818093,3820567),271366),15155269388258),271366897831), ((((3820567,3822869),164),15155917145873),271530137891)),
    (((((3820567,3822869),271530),15155917145873),271530137891), ((((3822869,3825257),152),15156519492795),271682022742)), (((((3822869,3825257),271682),15156519492795),271682022742), ((((3825257,3827809),157),15157143959516),271839575455)), (((((3825257,3827809),271839),15157143959516),271839575455), ((((3827809,3830111),168),15157810881793),272007941199)), (((((3827809,3830111),272007),15157810881793),272007941199), ((((3830111,3832417),152),15158412089451),272159807080)),
    (((((3830111,3832417),272159),15158412089451),272159807080), ((((3832417,3834983),152),15159013979604),272311930810)), (((((3832417,3834983),272311),15159013979604),272311930810), ((((3834983,3837467),170),15159683306912),272481199294)), (((((3834983,3837467),272481),15159683306912),272481199294), ((((3837467,3840007),164),15160330818487),272645051458)), (((((3837467,3840007),272645),15160330818487),272645051458), ((((3840007,3842353),167),15160992494475),272812590317)),
    (((((3840007,3842353),272812),15160992494475),272812590317), ((((3842353,3844807),155),15161603244317),272967326408)), (((((3842353,3844807),272967),15161603244317),272967326408), ((((3844807,3847157),162),15162241711603),273129179231)), (((((3844807,3847157),273129),15162241711603),273129179231), ((((3847157,3849409),155),15162852738924),273284166380)), (((((3847157,3849409),273284),15162852738924),273284166380), ((((3849409,3851819),148),15163437934989),273432684376)),
    (((((3849409,3851819),273432),15163437934989),273432684376), ((((3851819,3854197),159),15164063809222),273591616027)), (((((3851819,3854197),273591),15164063809222),273591616027), ((((3854197,3856661),157),15164680989379),273748430955)), (((((3854197,3856661),273748),15164680989379),273748430955), ((((3856661,3859049),162),15165320088190),273910910340)), (((((3856661,3859049),273910),15165320088190),273910910340), ((((3859049,3861463),158),15165939085037),274068371654)),
    (((((3859049,3861463),274068),15165939085037),274068371654), ((((3861463,3863887),159),15166564432186),274227540841)), (((((3861463,3863887),274227),15166564432186),274227540841), ((((3863887,3866453),160),15167191976591),274387362785)), (((((3863887,3866453),274387),15167191976591),274387362785), ((((3866453,3868973),169),15167855854273),274556540033)), (((((3866453,3868973),274556),15167855854273),274556540033), ((((3868973,3871603),166),15168507402124),274722677281)),
    (((((3868973,3871603),274722),15168507402124),274722677281), ((((3871603,3874279),174),15169186938145),274896058945)), (((((3871603,3874279),274896),15169186938145),274896058945), ((((3874279,3876997),176),15169877885958),275072465170)), (((((3874279,3876997),275072),15169877885958),275072465170), ((((3876997,3879751),179),15170579189877),275251631881)), (((((3876997,3879751),275251),15170579189877),275251631881), ((((3879751,3882553),182),15171289281302),275433163217)),
    (((((3879751,3882553),275433),15171289281302),275433163217), ((((3882553,3885347),184),15172011231931),275617849781)), (((((3882553,3885347),275617),15172011231931),275617849781), ((((3885347,3887971),185),15172730602707),275802000298)), (((((3885347,3887971),275802),15172730602707),275802000298), ((((3887971,3890581),172),15173405732711),275974938291)), (((((3887971,3890581),275974),15173405732711),275974938291), ((((3890581,3893107),172),15174076808794),276146945966)),
    (((((3890581,3893107),276146),15174076808794),276146945966), ((((3893107,3895481),167),15174725858472),276313410521)), (((((3893107,3895481),276313),15174725858472),276313410521), ((((3895481,3897871),156),15175335468347),276469851718)), (((((3895481,3897871),276469),15175335468347),276469851718), ((((3897871,3900341),158),15175948811638),276627340933)), (((((3897871,3900341),276627),15175948811638),276627340933), ((((3900341,3902887),163),15176582290207),276790095067)),
    (((((3900341,3902887),276790),15176582290207),276790095067), ((((3902887,3905543),167),15177234840689),276957849913)), (((((3902887,3905543),276957),15177234840689),276957849913), ((((3905543,3908081),175),15177915131121),277132844928)), (((((3905543,3908081),277132),15177915131121),277132844928), ((((3908081,3910427),168),15178564765681),277300057989)), (((((3908081,3910427),277300),15178564765681),277300057989), ((((3910427,3912901),154),15179164880198),277454614999)),
    (((((3910427,3912901),277454),15179164880198),277454614999), ((((3912901,3915469),163),15179797347631),277617598170)), (((((3912901,3915469),277617),15179797347631),277617598170), ((((3915469,3918151),169),15180453422931),277786766730)), (((((3915469,3918151),277786),15180453422931),277786766730), ((((3918151,3920687),177),15181138163858),277963437307)), (((((3918151,3920687),277963),15181138163858),277963437307), ((((3920687,3923281),167),15181785198557),278130483143)),
    (((((3920687,3923281),278130),15181785198557),278130483143), ((((3923281,3925751),171),15182446598527),278301342065)), (((((3923281,3925751),278301),15182446598527),278301342065), ((((3925751,3928157),163),15183075975522),278464026567)), (((((3925751,3928157),278464),15183075975522),278464026567), ((((3928157,3930463),158),15183688664156),278622489280)), (((((3928157,3930463),278622),15183688664156),278622489280), ((((3930463,3932779),152),15184275535661),278774359847)),
    (((((3930463,3932779),278774),15184275535661),278774359847), ((((3932779,3935207),152),15184864605684),278926883096)), (((((3932779,3935207),278926),15184864605684),278926883096), ((((3935207,3937573),160),15185481790332),279086775903)), (((((3935207,3937573),279086),15185481790332),279086775903), ((((3937573,3939997),156),15186082848682),279242579530)), (((((3937573,3939997),279242),15186082848682),279242579530), ((((3939997,3942397),160),15186698266909),279402196126)),
    (((((3939997,3942397),279402),15186698266909),279402196126), ((((3942397,3944599),158),15187307218981),279560225989)), (((((3942397,3944599),279560),15187307218981),279560225989), ((((3944599,3946843),145),15187865606500),279705212816)), (((((3944599,3946843),279705),15187865606500),279705212816), ((((3946843,3949003),147),15188434323869),279852959577)), (((((3946843,3949003),279852),15188434323869),279852959577), ((((3949003,3951131),143),15188981447017),279995170487)),
    (((((3949003,3951131),279995),15188981447017),279995170487), ((((3951131,3953437),140),15189520172071),280135269561)), (((((3951131,3953437),280135),15189520172071),280135269561), ((((3953437,3955709),152),15190103632185),280287081840)), (((((3953437,3955709),280287),15190103632185),280287081840), ((((3955709,3958013),149),15190678156936),280436650076)), (((((3955709,3958013),280436),15190678156936),280436650076), ((((3958013,3960427),152),15191260436695),280588319131)),
    (((((3958013,3960427),280588),15191260436695),280588319131), ((((3960427,3962909),159),15191870152771),280747223096)), (((((3960427,3962909),280747),15191870152771),280747223096), ((((3962909,3965447),163),15192496656579),280910596582)), (((((3962909,3965447),280910),15192496656579),280910596582), ((((3965447,3968183),167),15193136890215),281077649209)), (((((3965447,3968183),281077),15193136890215),281077649209), ((((3968183,3970793),180),15193826612351),281257726429)),
    (((((3968183,3970793),281257),15193826612351),281257726429), ((((3970793,3973429),172),15194484127905),281429503003)), (((((3970793,3973429),281429),15194484127905),281429503003), ((((3973429,3976019),173),15195147754904),281602983219)), (((((3973429,3976019),281602),15195147754904),281602983219), ((((3976019,3978431),171),15195799372500),281773428710)), (((((3976019,3978431),281773),15195799372500),281773428710), ((((3978431,3980957),159),15196405825512),281932153616)),
    (((((3978431,3980957),281932),15196405825512),281932153616), ((((3980957,3983509),166),15197040547702),282098373658)), (((((3980957,3983509),282098),15197040547702),282098373658), ((((3983509,3986357),168),15197681394205),282266297547)), (((((3983509,3986357),282266),15197681394205),282266297547), ((((3986357,3989243),187),15198396086303),282453690144)), (((((3986357,3989243),282453),15198396086303),282453690144), ((((3989243,3992213),190),15199119793643),282643574078))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((3737711,3739889),266059),15133991696871),266059286559), true)) = (((((3989243,3992213),282643),15199119793643),282643574078), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 3737711 3739889 266059 15133991696871 266059286559 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 3739889 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk28 :
    (2 ≤ 3989243 ∧ 0 < 15199119793643 ∧ 3989243 ≤ 3992213 ∧ 282643 = ((Finset.range 3992213).filter Nat.Prime).card ∧ Real.log (3989243:ℝ) ≤ (15199119793643:ℝ)/1000000000000 ∧ (282643574078:ℝ)/1000000 ≤ liPV (3989243:ℝ) ∧ 282643 * 1000000 + 1 ≤ 282643574078) →
    (∀ p : ℕ, 10201 ≤ p → p < 3992213 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 4252757 ∧ 0 < 15263085783706 ∧ 4252757 ≤ 4255387 ∧ 299944 = ((Finset.range 4255387).filter Nat.Prime).card ∧ Real.log (4252757:ℝ) ≤ (15263085783706:ℝ)/1000000000000 ∧ (299944257329:ℝ)/1000000 ≤ liPV (4252757:ℝ) ∧ 299944 * 1000000 + 1 ≤ 299944257329)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 4255387 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((3989243,3992213),282643),15199119793643),282643574078), ((((3992213,3995129),195),15199864018793),282838975343)), (((((3992213,3995129),282838),15199864018793),282838975343), ((((3995129,3998263),192),15200594174115),283030814554)), (((((3995129,3998263),283030),15200594174115),283030814554), ((((3998263,4001269),206),15201378321863),283236985383)), (((((3998263,4001269),283236),15201378321863),283236985383), ((((4001269,4004339),198),15202129865865),283434725718)),
    (((((4001269,4004339),283434),15202129865865),283434725718), ((((4004339,4007431),202),15202896828264),283636666007)), (((((4004339,4007431),283636),15202896828264),283636666007), ((((4007431,4010507),204),15203668692698),283840043132)), (((((4007431,4010507),283840),15203668692698),283840043132), ((((4010507,4013573),202),15204435972305),284042357612)), (((((4010507,4013573),284042),15204435972305),284042357612), ((((4013573,4016549),202),15205200172103),284244004217)),
    (((((4013573,4016549),284244),15205200172103),284244004217), ((((4016549,4019579),195),15205941381301),284439721957)), (((((4016549,4019579),284439),15205941381301),284439721957), ((((4019579,4022587),199),15206695475848),284638981229)), (((((4019579,4022587),284638),15206695475848),284638981229), ((((4022587,4025543),198),15207443533062),284836783965)), (((((4022587,4025543),284836),15207443533062),284836783965), ((((4025543,4028471),195),15208178113676),285031157763)),
    (((((4025543,4028471),285031),15208178113676),285031157763), ((((4028471,4031351),192),15208905204574),285223681150)), (((((4028471,4031351),285223),15208905204574),285223681150), ((((4031351,4034203),190),15209619860587),285413039440)), (((((4031351,4034203),285413),15209619860587),285413039440), ((((4034203,4036927),187),15210327065604),285600547982)), (((((4034203,4036927),285600),15210327065604),285600547982), ((((4036927,4039487),179),15211002064051),285779632857)),
    (((((4036927,4039487),285779),15211002064051),285779632857), ((((4039487,4041949),168),15211636008792),285947928582)), (((((4039487,4041949),285947),15211636008792),285947928582), ((((4041949,4044437),162),15212245306467),286109775122)), (((((4041949,4044437),286109),15212245306467),286109775122), ((((4044437,4046711),164),15212860661728),286273324262)), (((((4044437,4046711),286273),15212860661728),286273324262), ((((4046711,4048921),149),15213422757506),286422800288)),
    (((((4046711,4048921),286422),15213422757506),286422800288), ((((4048921,4051181),146),15213968730955),286568064135)), (((((4048921,4051181),286568),15213968730955),286568064135), ((((4051181,4053541),148),15214526748635),286716609104)), (((((4051181,4053541),286716),15214526748635),286716609104), ((((4053541,4055993),155),15215109125198),286871721046)), (((((4053541,4055993),286871),15215109125198),286871721046), ((((4055993,4058387),161),15215713845539),287032873438)),
    (((((4055993,4058387),287032),15215713845539),287032873438), ((((4058387,4060879),158),15216303909124),287190207729)), (((((4058387,4060879),287190),15216303909124),287190207729), ((((4060879,4063369),163),15216917757737),287353976126)), (((((4060879,4063369),287353),15216917757737),287353976126), ((((4063369,4065937),164),15217530737568),287517606491)), (((((4063369,4065937),287517),15217530737568),287517606491), ((((4065937,4068487),169),15218162525839),287686355725)),
    (((((4065937,4068487),287686),15218162525839),287686355725), ((((4068487,4071043),167),15218789490966),287853915207)), (((((4068487,4071043),287853),15218789490966),287853915207), ((((4071043,4073561),168),15219417537079),288021862022)), (((((4071043,4073561),288021),15219417537079),288021862022), ((((4073561,4076021),166),15220035860594),288187305200)), (((((4073561,4076021),288187),15220035860594),288187305200), ((((4076021,4078409),161),15220639572559),288348931046)),
    (((((4076021,4078409),288348),15220639572559),288348931046), ((((4078409,4080707),157),15221225266488),288505820249)), (((((4078409,4080707),288505),15221225266488),288505820249), ((((4080707,4083239),151),15221788562822),288656790845)), (((((4080707,4083239),288656),15221788562822),288656790845), ((((4083239,4085747),167),15222408851121),288823127958)), (((((4083239,4085747),288823),15222408851121),288823127958), ((((4085747,4088047),164),15223022880839),288987881737)),
    (((((4085747,4088047),288987),15223022880839),288987881737), ((((4088047,4090433),151),15223585655009),289138965886)), (((((4088047,4090433),289138),15223585655009),289138965886), ((((4090433,4092761),157),15224169137532),289295693367)), (((((4090433,4092761),289295),15224169137532),289295693367), ((((4092761,4095037),153),15224738108540),289448605256)), (((((4092761,4095037),289448),15224738108540),289448605256), ((((4095037,4097279),150),15225294057787),289598096065)),
    (((((4095037,4097279),289598),15225294057787),289598096065), ((((4097279,4099493),147),15225841399970),289745348371)), (((((4097279,4099493),289745),15225841399970),289745348371), ((((4099493,4101949),145),15226381612644),289890756472)), (((((4099493,4101949),289890),15226381612644),289890756472), ((((4101949,4104473),162),15226980531732),290052052289)), (((((4101949,4104473),290052),15226980531732),290052052289), ((((4104473,4106749),165),15227595659759),290217807343)),
    (((((4104473,4106749),290217),15227595659759),290217807343), ((((4106749,4109093),150),15228150023060),290367270107)), (((((4106749,4109093),290367),15228150023060),290367270107), ((((4109093,4111291),154),15228720628013),290521192681)), (((((4109093,4111291),290521),15228720628013),290521192681), ((((4111291,4113647),144),15229255396233),290665522689)), (((((4111291,4113647),290665),15229255396233),290665522689), ((((4113647,4116041),155),15229828288107),290820222022)),
    (((((4113647,4116041),290820),15229828288107),290820222022), ((((4116041,4118591),157),15230410084178),290977410547)), (((((4116041,4118591),290977),15230410084178),290977410547), ((((4118591,4121167),167),15231029419708),291144835331)), (((((4118591,4121167),291144),15231029419708),291144835331), ((((4121167,4123913),169),15231654680812),291313960281)), (((((4121167,4123913),291313),15231654680812),291313960281), ((((4123913,4126571),181),15232320775042),291494238785)),
    (((((4123913,4126571),291494),15232320775042),291494238785), ((((4126571,4129189),174),15232965100902),291668732467)), (((((4126571,4129189),291668),15232965100902),291668732467), ((((4129189,4132033),172),15233599324788),291840592997)), (((((4129189,4132033),291840),15233599324788),291840592997), ((((4132033,4135037),187),15234287842811),292027281358)), (((((4132033,4135037),292027),15234287842811),292027281358), ((((4135037,4138223),197),15235014581580),292224463421)),
    (((((4135037,4138223),292224),15235014581580),292224463421), ((((4138223,4141289),209),15235784773781),292433581660)), (((((4138223,4141289),292433),15235784773781),292433581660), ((((4141289,4144241),201),15236525397177),292634813528)), (((((4141289,4144241),292634),15236525397177),292634813528), ((((4144241,4147411),194),15237237964781),292828553954)), (((((4144241,4147411),292828),15237237964781),292828553954), ((((4147411,4150343),208),15238002589288),293036591685)),
    (((((4147411,4150343),293036),15238002589288),293036591685), ((((4150343,4153393),193),15238709286577),293229000890)), (((((4150343,4153393),293229),15238709286577),293229000890), ((((4153393,4156277),200),15239443895708),293429144247)), (((((4153393,4156277),293429),15239443895708),293429144247), ((((4156277,4159223),189),15240138026792),293618385685)), (((((4156277,4159223),293618),15240138026792),293618385685), ((((4159223,4161943),193),15240846583134),293811686524)),
    (((((4159223,4161943),293811),15240846583134),293811686524), ((((4161943,4164521),179),15241500337693),293990150470)), (((((4161943,4164521),293990),15241500337693),293990150470), ((((4164521,4167077),169),15242119568158),294159290485)), (((((4164521,4167077),294159),15242119568158),294159290485), ((((4167077,4169713),167),15242733135948),294326980320)), (((((4167077,4169713),294326),15242733135948),294326980320), ((((4169713,4172479),173),15243365513660),294499911595)),
    (((((4169713,4172479),294499),15243365513660),294499911595), ((((4172479,4175273),182),15244028648747),294681363637)), (((((4172479,4175273),294681),15244028648747),294681363637), ((((4175273,4178177),183),15244698050548),294864644492)), (((((4175273,4178177),294864),15244698050548),294864644492), ((((4178177,4181071),191),15245393332168),295055132603)), (((((4178177,4181071),295055),15245393332168),295055132603), ((((4181071,4183813),189),15246085738978),295244956124)),
    (((((4181071,4183813),295244),15246085738978),295244956124), ((((4183813,4186339),180),15246741336857),295424801696)), (((((4183813,4186339),295424),15246741336857),295424801696), ((((4186339,4188869),166),15247344910145),295590473160)), (((((4186339,4188869),295590),15247344910145),295590473160), ((((4188869,4191329),166),15247949074264),295756400399)), (((((4188869,4191329),295756),15247949074264),295756400399), ((((4191329,4193803),161),15248536172582),295917730463)),
    (((((4191329,4193803),295917),15248536172582),295917730463), ((((4193803,4196299),162),15249126264683),296079972403)), (((((4193803,4196299),296079),15249126264683),296079972403), ((((4196299,4198921),164),15249721251509),296243650716)), (((((4196299,4198921),296243),15249721251509),296243650716), ((((4198921,4201447),172),15250345892696),296415584761)), (((((4198921,4201447),296415),15250345892696),296415584761), ((((4201447,4204001),166),15250947294940),296581217080)),
    (((((4201447,4204001),296581),15250947294940),296581217080), ((((4204001,4206409),167),15251554996061),296748678748)), (((((4204001,4206409),296748),15251554996061),296748678748), ((((4206409,4208821),158),15252127619767),296906561322)), (((((4206409,4208821),296906),15252127619767),296906561322), ((((4208821,4211149),158),15252700866148),297064700219)), (((((4208821,4211149),297064),15252700866148),297064700219), ((((4211149,4213567),153),15253253837255),297217326156)),
    (((((4211149,4213567),297217),15253253837255),297217326156), ((((4213567,4216027),158),15253827862557),297375846724)), (((((4213567,4216027),297375),15253827862557),297375846724), ((((4216027,4218517),162),15254411520578),297537114631)), (((((4216027,4218517),297537),15254411520578),297537114631), ((((4218517,4220987),163),15255001949670),297700342939)), (((((4218517,4220987),297700),15255001949670),297700342939), ((((4220987,4223413),162),15255587292144),297862253936)),
    (((((4220987,4223413),297862),15255587292144),297862253936), ((((4223413,4225783),159),15256161874133),298021274643)), (((((4223413,4225783),298021),15256161874133),298021274643), ((((4225783,4228309),155),15256722874273),298176618851)), (((((4225783,4228309),298176),15256722874273),298176618851), ((((4228309,4230923),166),15257320454730),298342181961)), (((((4228309,4230923),298342),15257320454730),298342181961), ((((4230923,4233553),171),15257938477758),298513506082)),
    (((((4230923,4233553),298513),15257938477758),298513506082), ((((4233553,4236109),172),15258559898409),298685871858)), (((((4233553,4236109),298685),15258559898409),298685871858), ((((4236109,4239013),168),15259163464427),298853381074)), (((((4236109,4239013),298853),15259163464427),298853381074), ((((4239013,4241759),190),15259848764325),299043688672)), (((((4239013,4241759),299043),15259848764325),299043688672), ((((4241759,4244447),180),15260496346904),299223634210)),
    (((((4241759,4244447),299223),15260496346904),299223634210), ((((4244447,4247371),176),15261129845571),299399771611)), (((((4244447,4247371),299399),15261129845571),299399771611), ((((4247371,4250107),192),15261818508499),299591365157)), (((((4247371,4250107),299591),15261818508499),299591365157), ((((4250107,4252757),179),15262462464294),299770632276)), (((((4250107,4252757),299770),15262462464294),299770632276), ((((4252757,4255387),174),15263085783706),299944257329))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((3989243,3992213),282643),15199119793643),282643574078), true)) = (((((4252757,4255387),299944),15263085783706),299944257329), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 3989243 3992213 282643 15199119793643 282643574078 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 3992213 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk29 :
    (2 ≤ 4252757 ∧ 0 < 15263085783706 ∧ 4252757 ≤ 4255387 ∧ 299944 = ((Finset.range 4255387).filter Nat.Prime).card ∧ Real.log (4252757:ℝ) ≤ (15263085783706:ℝ)/1000000000000 ∧ (299944257329:ℝ)/1000000 ≤ liPV (4252757:ℝ) ∧ 299944 * 1000000 + 1 ≤ 299944257329) →
    (∀ p : ℕ, 10201 ≤ p → p < 4255387 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 4557803 ∧ 0 < 15332359014542 ∧ 4557803 ≤ 4561043 ∧ 319884 = ((Finset.range 4561043).filter Nat.Prime).card ∧ Real.log (4557803:ℝ) ≤ (15332359014542:ℝ)/1000000000000 ∧ (319884385379:ℝ)/1000000 ≤ liPV (4557803:ℝ) ∧ 319884 * 1000000 + 1 ≤ 319884385379)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 4561043 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((4252757,4255387),299944),15263085783706),299944257329), ((((4255387,4258057),172),15263704014918),300116564996)), (((((4255387,4258057),300116),15263704014918),300116564996), ((((4258057,4260689),175),15264331258157),300291486175)), (((((4258057,4260689),300291),15264331258157),300291486175), ((((4260689,4263341),172),15264949189503),300463910806)), (((((4260689,4263341),300463),15264949189503),300463910806), ((((4263341,4265897),174),15265571430413),300637638597)),
    (((((4263341,4265897),300637),15265571430413),300637638597), ((((4265897,4268647),168),15266170780574),300805070900)), (((((4265897,4268647),300805),15266170780574),300805070900), ((((4268647,4271389),180),15266815220418),300985203951)), (((((4268647,4271389),300985),15266815220418),300985203951), ((((4271389,4274099),179),15267457372301),301164805410)), (((((4271389,4274099),301164),15267457372301),301164805410), ((((4274099,4276963),178),15268091625160),301342303444)),
    (((((4274099,4276963),301342),15268091625160),301342303444), ((((4276963,4279843),187),15268761483504),301529880071)), (((((4276963,4279843),301529),15268761483504),301529880071), ((((4279843,4282693),189),15269434631900),301718496317)), (((((4279843,4282693),301718),15269434631900),301718496317), ((((4282693,4285679),187),15270100322558),301905139628)), (((((4282693,4285679),301905),15270100322558),301905139628), ((((4285679,4288847),195),15270797304465),302100680701)),
    (((((4285679,4288847),302100),15270797304465),302100680701), ((((4288847,4292089),208),15271536237474),302308130465)), (((((4288847,4292089),302308),15271536237474),302308130465), ((((4292089,4295371),212),15272291866035),302520415574)), (((((4292089,4295371),302520),15272291866035),302520415574), ((((4295371,4298683),215),15273056236446),302735309176)), (((((4295371,4298683),302735),15273056236446),302735309176), ((((4298683,4301981),217),15273827001948),302952156173)),
    (((((4298683,4301981),302952),15273827001948),302952156173), ((((4301981,4305073),216),15274593919518),303168075677)), (((((4301981,4305073),303168),15274593919518),303168075677), ((((4305073,4308263),202),15275312399997),303370498553)), (((((4305073,4308263),303370),15275312399997),303370498553), ((((4308263,4311487),209),15276053111877),303579327186)), (((((4308263,4311487),303579),15276053111877),303579327186), ((((4311487,4314689),211),15276801161451),303790371294)),
    (((((4311487,4314689),303790),15276801161451),303790371294), ((((4314689,4317823),209),15277543553017),303999965051)), (((((4314689,4317823),303999),15277543553017),303999965051), ((((4317823,4320863),206),15278269645293),304205097863)), (((((4317823,4320863),304205),15278269645293),304205097863), ((((4320863,4324279),199),15278973456065),304404068689)), (((((4320863,4324279),304404),15278973456065),304404068689), ((((4324279,4327451),223),15279763726528),304627638133)),
    (((((4324279,4327451),304627),15279763726528),304627638133), ((((4327451,4330661),208),15280496990314),304835227982)), (((((4327451,4330661),304835),15280496990314),304835227982), ((((4330661,4333933),210),15281238491499),305045294583)), (((((4330661,4333933),305045),15281238491499),305045294583), ((((4333933,4337167),214),15281993749082),305259408059)), (((((4333933,4337167),305259),15281993749082),305259408059), ((((4337167,4340381),212),15282739675241),305471024493)),
    (((((4337167,4340381),305471),15282739675241),305471024493), ((((4340381,4343671),210),15283480437529),305681322000)), (((((4340381,4343671),305681),15283480437529),305681322000), ((((4343671,4347137),215),15284238148368),305896581764)), (((((4343671,4347137),305896),15284238148368),305896581764), ((((4347137,4350629),227),15285035772752),306123345406)), (((((4347137,4350629),306123),15285035772752),306123345406), ((((4350629,4354027),228),15285838737604),306351798140)),
    (((((4350629,4354027),306351),15285838737604),306351798140), ((((4354027,4357571),223),15286619469245),306574089715)), (((((4354027,4357571),306574),15286619469245),306574089715), ((((4357571,4361257),231),15287433097285),306805920280)), (((((4357571,4361257),306805),15287433097285),306805920280), ((((4361257,4364933),242),15288278623823),307047026683)), (((((4361257,4364933),307047),15288278623823),307047026683), ((((4364933,4368583),240),15289121145066),307287465697)),
    (((((4364933,4368583),307287),15289121145066),307287465697), ((((4368583,4372259),239),15289957005496),307526191006)), (((((4368583,4372259),307526),15289957005496),307526191006), ((((4372259,4375687),240),15290798114447),307766603639)), (((((4372259,4375687),307766),15290798114447),307766603639), ((((4375687,4379327),224),15291581841320),307990785010)), (((((4375687,4379327),307990),15291581841320),307990785010), ((((4379327,4382737),238),15292413364883),308228818001)),
    (((((4379327,4382737),308228),15292413364883),308228818001), ((((4382737,4386197),223),15293191720343),308451798709)), (((((4382737,4386197),308451),15293191720343),308451798709), ((((4386197,4389727),227),15293980869899),308678037334)), (((((4386197,4389727),308678),15293980869899),308678037334), ((((4389727,4393219),230),15294785343638),308908841016)), (((((4389727,4393219),308908),15294785343638),308908841016), ((((4393219,4396813),229),15295580521063),309137148187)),
    (((((4393219,4396813),309137),15295580521063),309137148187), ((((4396813,4400549),235),15296398265573),309372111735)), (((((4396813,4400549),309372),15296398265573),309372111735), ((((4400549,4404319),244),15297247611145),309616345452)), (((((4400549,4404319),309616),15297247611145),309616345452), ((((4404319,4408199),246),15298103955667),309862788113)), (((((4404319,4408199),309862),15298103955667),309862788113), ((((4408199,4412087),254),15298984521303),310116407011)),
    (((((4408199,4412087),310116),15298984521303),310116407011), ((((4412087,4415881),254),15299866125428),310370534198)), (((((4412087,4415881),310370),15299866125428),310370534198), ((((4415881,4419517),248),15300725666432),310618503254)), (((((4415881,4419517),310618),15300725666432),310618503254), ((((4419517,4422967),238),15301548719386),310856132646)), (((((4419517,4422967),310856),15301548719386),310856132646), ((((4422967,4426283),225),15302329043146),311081594267)),
    (((((4422967,4426283),311081),15302329043146),311081594267), ((((4426283,4429483),217),15303078485226),311298287996)), (((((4426283,4429483),311298),15303078485226),311298287996), ((((4429483,4432739),209),15303801178248),311507391308)), (((((4429483,4432739),311507),15303801178248),311507391308), ((((4432739,4436051),213),15304535982714),311720143796)), (((((4432739,4436051),311720),15304535982714),311720143796), ((((4436051,4439129),216),15305282871559),311936544942)),
    (((((4436051,4439129),311936),15305282871559),311936544942), ((((4439129,4442027),201),15305976491323),312137647413)), (((((4439129,4442027),312137),15305976491323),312137647413), ((((4442027,4444877),189),15306629109093),312326981179)), (((((4442027,4444877),312326),15306629109093),312326981179), ((((4444877,4447783),187),15307270502340),312513171112)), (((((4444877,4447783),312513),15307270502340),312513171112), ((((4447783,4450603),190),15307924075087),312703011483)),
    (((((4447783,4450603),312703),15307924075087),312703011483), ((((4450603,4453441),184),15308557897918),312887225983)), (((((4450603,4453441),312887),15308557897918),312887225983), ((((4453441,4456297),185),15309195361098),313072608622)), (((((4453441,4456297),313072),15309195361098),313072608622), ((((4456297,4459003),187),15309836457414),313259159260)), (((((4456297,4459003),313259),15309836457414),313259159260), ((((4459003,4461727),176),15310443503748),313435904865)),
    (((((4459003,4461727),313435),15310443503748),313435904865), ((((4461727,4464533),178),15311054216121),313613819086)), (((((4461727,4464533),313613),15311054216121),313613819086), ((((4464533,4467257),184),15311682922903),313797081604)), (((((4464533,4467257),313797),15311682922903),313797081604), ((((4467257,4469911),177),15312292879046),313974981428)), (((((4467257,4469911),313974),15312292879046),313974981428), ((((4469911,4472693),174),15312886803225),314148302858)),
    (((((4469911,4472693),314148),15312886803225),314148302858), ((((4472693,4475423),181),15313508993383),314329976208)), (((((4472693,4475423),314329),15313508993383),314329976208), ((((4475423,4478081),179),15314119177715),314508246621)), (((((4475423,4478081),314508),15314119177715),314508246621), ((((4478081,4480793),173),15314712911763),314681808574)), (((((4478081,4480793),314681),15314712911763),314681808574), ((((4480793,4483489),177),15315318345010),314858889684)),
    (((((4480793,4483489),314858),15315318345010),314858889684), ((((4483489,4485941),176),15315919843287),315034919131)), (((((4483489,4485941),315034),15315919843287),315034919131), ((((4485941,4488277),161),15316466589305),315195011128)), (((((4485941,4488277),315195),15316466589305),315195011128), ((((4488277,4490657),152),15316987191782),315347524128)), (((((4488277,4490657),315347),15316987191782),315347524128), ((((4490657,4493033),155),15317517321542),315502904475)),
    (((((4490657,4493033),315502),15317517321542),315502904475), ((((4493033,4495471),156),15318046280146),315658018316)), (((((4493033,4495471),315658),15318046280146),315658018316), ((((4495471,4497943),159),15318588750855),315817174174)), (((((4495471,4497943),315817),15318588750855),315817174174), ((((4497943,4500407),161),15319138486488),315978543844)), (((((4497943,4500407),315978),15319138486488),315978543844), ((((4500407,4502941),161),15319686142462),316139385521)),
    (((((4500407,4502941),316139),15319686142462),316139385521), ((((4502941,4505287),165),15320249044190),316304790568)), (((((4502941,4505287),316304),15320249044190),316304790568), ((((4505287,4507651),153),15320769901357),316457918633)), (((((4505287,4507651),316457),15320769901357),316457918633), ((((4507651,4510291),155),15321294480592),316612216329)), (((((4507651,4510291),316612),15321294480592),316612216329), ((((4510291,4512961),172),15321879980051),316784522234)),
    (((((4510291,4512961),316784),15321879980051),316784522234), ((((4512961,4515697),174),15322471784444),316958779466)), (((((4512961,4515697),316958),15322471784444),316958779466), ((((4515697,4518443),179),15323077854602),317137337201)), (((((4515697,4518443),317137),15323077854602),317137337201), ((((4518443,4521299),179),15323685770816),317316540460)), (((((4518443,4521299),317316),15323685770816),317316540460), ((((4521299,4524209),186),15324317647279),317502914751)),
    (((((4521299,4524209),317502),15324317647279),317502914751), ((((4524209,4527071),190),15324961060586),317692805024)), (((((4524209,4527071),317692),15324961060586),317692805024), ((((4527071,4529929),187),15325593457353),317879555313)), (((((4527071,4529929),317879),15325593457353),317879555313), ((((4529929,4532951),187),15326224571431),318066036908)), (((((4529929,4532951),318066),15326224571431),318066036908), ((((4532951,4536023),197),15326891467632),318263210986)),
    (((((4532951,4536023),318263),15326891467632),318263210986), ((((4536023,4539217),200),15327568942311),318463638585)), (((((4536023,4539217),318463),15327568942311),318463638585), ((((4539217,4542361),209),15328272835572),318672016484)), (((((4539217,4542361),318672),15328272835572),318672016484), ((((4542361,4545479),205),15328965226285),318877123020)), (((((4542361,4545479),318877),15328965226285),318877123020), ((((4545479,4548611),203),15329651417972),319080524236)),
    (((((4545479,4548611),319080),15329651417972),319080524236), ((((4548611,4551853),204),15330340216990),319284829572)), (((((4548611,4551853),319284),15330340216990),319284829572), ((((4551853,4554821),212),15331052708165),319496300718)), (((((4551853,4554821),319496),15331052708165),319496300718), ((((4554821,4557803),193),15331704537826),319689890612)), (((((4554821,4557803),319689),15331704537826),319689890612), ((((4557803,4561043),195),15332359014542),319884385379))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((4252757,4255387),299944),15263085783706),299944257329), true)) = (((((4557803,4561043),319884),15332359014542),319884385379), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 4252757 4255387 299944 15263085783706 299944257329 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 4255387 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk30 :
    (2 ≤ 4557803 ∧ 0 < 15332359014542 ∧ 4557803 ≤ 4561043 ∧ 319884 = ((Finset.range 4561043).filter Nat.Prime).card ∧ Real.log (4557803:ℝ) ≤ (15332359014542:ℝ)/1000000000000 ∧ (319884385379:ℝ)/1000000 ≤ liPV (4557803:ℝ) ∧ 319884 * 1000000 + 1 ≤ 319884385379) →
    (∀ p : ℕ, 10201 ≤ p → p < 4561043 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 4857089 ∧ 0 < 15395957592786 ∧ 4857089 ≤ 4860301 ∧ 339363 = ((Finset.range 4860301).filter Nat.Prime).card ∧ Real.log (4857089:ℝ) ≤ (15395957592786:ℝ)/1000000000000 ∧ (339363477709:ℝ)/1000000 ≤ liPV (4857089:ℝ) ∧ 339363 * 1000000 + 1 ≤ 339363477709)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 4860301 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((4557803,4561043),319884),15332359014542),319884385379), ((((4561043,4563919),211),15333069630807),320095698254)), (((((4561043,4563919),320095),15333069630807),320095698254), ((((4563919,4566853),188),15333699989619),320283262839)), (((((4563919,4566853),320283),15333699989619),320283262839), ((((4566853,4569613),191),15334342651621),320474602077)), (((((4566853,4569613),320474),15334342651621),320474602077), ((((4569613,4572671),180),15334946823976),320654586681)),
    (((((4569613,4572671),320654),15334946823976),320654586681), ((((4572671,4575731),199),15335615803439),320853996127)), (((((4572671,4575731),320853),15335615803439),320853996127), ((((4575731,4578653),200),15336284772757),321053527287)), (((((4575731,4578653),321053),15336284772757),321053527287), ((((4578653,4581589),191),15336923155439),321244051862)), (((((4578653,4581589),321244),15336923155439),321244051862), ((((4581589,4584413),191),15337564186562),321435481301)),
    (((((4581589,4584413),321435),15337564186562),321435481301), ((((4584413,4587337),184),15338180376717),321619600709)), (((((4584413,4587337),321619),15338180376717),321619600709), ((((4587337,4590373),191),15338817986793),321810232134)), (((((4587337,4590373),321810),15338817986793),321810232134), ((((4590373,4593227),198),15339479589768),322008157064)), (((((4590373,4593227),322008),15339479589768),322008157064), ((((4593227,4596089),186),15340101132540),322194209148)),
    (((((4593227,4596089),322194),15340101132540),322194209148), ((((4596089,4598933),186),15340724029848),322380775183)), (((((4596089,4598933),322380),15340724029848),322380775183), ((((4598933,4601977),186),15341342625453),322566160346)), (((((4598933,4601977),322566),15341342625453),322566160346), ((((4601977,4604953),198),15342004299161),322764574161)), (((((4601977,4604953),322764),15342004299161),322764574161), ((((4604953,4607893),194),15342650768747),322958547334)),
    (((((4604953,4607893),322958),15342650768747),322958547334), ((((4607893,4610731),192),15343289008029),323150166035)), (((((4607893,4610731),323150),15343289008029),323150166035), ((((4610731,4613467),185),15343904718160),323335129182)), (((((4610731,4613467),323335),15343904718160),323335129182), ((((4613467,4616431),178),15344497940484),323513437580)), (((((4613467,4616431),323513),15344497940484),323513437580), ((((4616431,4619143),193),15345140201126),323706597235)),
    (((((4616431,4619143),323706),15345140201126),323706597235), ((((4619143,4621963),177),15345727495448),323883327329)), (((((4619143,4621963),323883),15345727495448),323883327329), ((((4621963,4624757),184),15346337812026),324067088176)), (((((4621963,4624757),324067),15346337812026),324067088176), ((((4624757,4627673),182),15346942134443),324249147569)), (((((4624757,4627673),324249),15346942134443),324249147569), ((((4627673,4630553),190),15347572455365),324439148942)),
    (((((4627673,4630553),324439),15347572455365),324439148942), ((((4630553,4633501),187),15348194604814),324626796962)), (((((4630553,4633501),324626),15348194604814),324626796962), ((((4633501,4636451),192),15348831043269),324818867685)), (((((4633501,4636451),324818),15348831043269),324818867685), ((((4636451,4639387),193),15349467508292),325011060744)), (((((4636451,4639387),325011),15349467508292),325011060744), ((((4639387,4642397),191),15350100550849),325202333791)),
    (((((4639387,4642397),325202),15350100550849),325202333791), ((((4642397,4645541),196),15350749133085),325398419566)), (((((4642397,4645541),325398),15350749133085),325398419566), ((((4645541,4648447),205),15351426140216),325603225898)), (((((4645541,4648447),325603),15351426140216),325603225898), ((((4648447,4651369),189),15352051490733),325792520413)), (((((4648447,4651369),325792),15352051490733),325792520413), ((((4651369,4654439),190),15352679890285),325982849384)),
    (((((4651369,4654439),325982),15352679890285),325982849384), ((((4654439,4657787),200),15353339693307),326182810173)), (((((4654439,4657787),326182),15353339693307),326182810173), ((((4657787,4661113),218),15354058748053),326400868369)), (((((4657787,4661113),326400),15354058748053),326400868369), ((((4661113,4664381),217),15354772566239),326617483577)), (((((4661113,4664381),326617),15354772566239),326617483577), ((((4664381,4667743),213),15355473440668),326830311566)),
    (((((4664381,4667743),326830),15355473440668),326830311566), ((((4667743,4670969),219),15356193962631),327049251157)), (((((4667743,4670969),327049),15356193962631),327049251157), ((((4670969,4674169),210),15356884850226),327259324525)), (((((4670969,4674169),327259),15356884850226),327259324525), ((((4674169,4677319),208),15357569698354),327467695469)), (((((4674169,4677319),327467),15357569698354),327467695469), ((((4677319,4680383),205),15358243387959),327672801545)),
    (((((4677319,4680383),327672),15358243387959),327672801545), ((((4680383,4683227),200),15358898249616),327872299271)), (((((4680383,4683227),327872),15358898249616),327872299271), ((((4683227,4685971),185),15359505707657),328057465139)), (((((4683227,4685971),328057),15359505707657),328057465139), ((((4685971,4688581),179),15360091456850),328236113312)), (((((4685971,4688581),328236),15360091456850),328236113312), ((((4688581,4691443),170),15360648283475),328406031093)),
    (((((4688581,4691443),328406),15360648283475),328406031093), ((((4691443,4694467),186),15361258516476),328592347651)), (((((4691443,4694467),328592),15361258516476),328592347651), ((((4694467,4697197),197),15361902886625),328789202390)), (((((4694467,4697197),328789),15361902886625),328789202390), ((((4697197,4700039),177),15362484253268),328966911384)), (((((4697197,4700039),328966),15362484253268),328966911384), ((((4700039,4702723),185),15363089111993),329151903861)),
    (((((4700039,4702723),329151),15363089111993),329151903861), ((((4702723,4705403),175),15363660008094),329326605060)), (((((4702723,4705403),329326),15363660008094),329326605060), ((((4705403,4708339),175),15364229728372),329501039425)), (((((4705403,4708339),329501),15364229728372),329501039425), ((((4708339,4711241),191),15364853497348),329692128755)), (((((4708339,4711241),329692),15364853497348),329692128755), ((((4711241,4714301),188),15365469660722),329880997576)),
    (((((4711241,4714301),329880),15365469660722),329880997576), ((((4714301,4717151),200),15366118960277),330080141199)), (((((4714301,4717151),330080),15366118960277),330080141199), ((((4717151,4719943),185),15366723321110),330265610537)), (((((4717151,4719943),330265),15366723321110),330265610537), ((((4719943,4722703),182),15367315028703),330447298340)), (((((4719943,4722703),330447),15367315028703),330447298340), ((((4722703,4725551),179),15367899610628),330626896888)),
    (((((4722703,4725551),330626),15367899610628),330626896888), ((((4725551,4728343),186),15368502473357),330812214607)), (((((4725551,4728343),330812),15368502473357),330812214607), ((((4728343,4731163),181),15369093129459),330993881384)), (((((4728343,4731163),330993),15369093129459),330993881384), ((((4731163,4733767),184),15369689355116),331177362949)), (((((4731163,4733767),331177),15369689355116),331177362949), ((((4733767,4736383),169),15370239596919),331346784288)),
    (((((4733767,4736383),331346),15370239596919),331346784288), ((((4736383,4738891),170),15370792069704),331516980265)), (((((4736383,4738891),331516),15370792069704),331516980265), ((((4738891,4741643),164),15371321447549),331680144061)), (((((4738891,4741643),331680),15371321447549),331680144061), ((((4741643,4744237),179),15371902005582),331859175382)), (((((4741643,4744237),331859),15371902005582),331859175382), ((((4744237,4746983),168),15372448923753),332027921827)),
    (((((4744237,4746983),332027),15372448923753),332027921827), ((((4746983,4749779),179),15373027563819),332206549728)), (((((4746983,4749779),332206),15373027563819),332206549728), ((((4749779,4752767),182),15373616396115),332388423234)), (((((4749779,4752767),332388),15373616396115),332388423234), ((((4752767,4755649),194),15374245280228),332582778210)), (((((4752767,4755649),332582),15374245280228),332582778210), ((((4755649,4758701),188),15374851480061),332770230868)),
    (((((4755649,4758701),332770),15374851480061),332770230868), ((((4758701,4761553),198),15375493037311),332968732706)), (((((4758701,4761553),332968),15375493037311),332968732706), ((((4761553,4764581),186),15376092181009),333154219076)), (((((4761553,4764581),333154),15376092181009),333154219076), ((((4764581,4767431),197),15376727905871),333351144103)), (((((4764581,4767431),333351),15376727905871),333351144103), ((((4767431,4770313),185),15377325890870),333536485520)),
    (((((4767431,4770313),333536),15377325890870),333536485520), ((((4770313,4773529),187),15377930226674),333723900637)), (((((4770313,4773529),333723),15377930226674),333723900637), ((((4773529,4776641),210),15378604169124),333933026926)), (((((4773529,4776641),333933),15378604169124),333933026926), ((((4776641,4779913),202),15379255885296),334135381703)), (((((4776641,4779913),334135),15379255885296),334135381703), ((((4779913,4782961),213),15379940650984),334348131080)),
    (((((4779913,4782961),334348),15379940650984),334348131080), ((((4782961,4786147),198),15380578116271),334546307189)), (((((4782961,4786147),334546),15380578116271),334546307189), ((((4786147,4789249),207),15381244009085),334753447061)), (((((4786147,4789249),334753),15381244009085),334753447061), ((((4789249,4792633),202),15381891919650),334955117005)), (((((4789249,4792633),334955),15381891919650),334955117005), ((((4792633,4796017),220),15382598252737),335175110896)),
    (((((4792633,4796017),335175),15382598252737),335175110896), ((((4796017,4799339),220),15383304087270),335395094689)), (((((4796017,4799339),335395),15383304087270),335395094689), ((((4799339,4802599),216),15383996505590),335611038232)), (((((4799339,4802599),335611),15383996505590),335611038232), ((((4802599,4805659),211),15384675535205),335822942077)), (((((4802599,4805659),335822),15384675535205),335822942077), ((((4805659,4808717),199),15385312487317),336021837179)),
    (((((4805659,4808717),336021),15385312487317),336021837179), ((((4808717,4812011),199),15385948618068),336220594061)), (((((4808717,4812011),336220),15385948618068),336220594061), ((((4812011,4815329),214),15386633389561),336434680740)), (((((4812011,4815329),336434),15386633389561),336434680740), ((((4815329,4818491),216),15387322676558),336650317621)), (((((4815329,4818491),336650),15387322676558),336650317621), ((((4818491,4821671),205),15387979114009),336855807073)),
    (((((4818491,4821671),336855),15387979114009),336855807073), ((((4821671,4824773),207),15388638853985),337062457457)), (((((4821671,4824773),337062),15388638853985),337062457457), ((((4824773,4828133),202),15389281992558),337264030524)), (((((4824773,4828133),337264),15389281992558),337264030524), ((((4828133,4831703),218),15389978156002),337482359355)), (((((4828133,4831703),337482),15389978156002),337482359355), ((((4831703,4835111),232),15390717299021),337714322921)),
    (((((4831703,4835111),337714),15390717299021),337714322921), ((((4835111,4838023),221),15391422391753),337935750020)), (((((4835111,4838023),337935),15391422391753),337935750020), ((((4838023,4841071),189),15392024471719),338124942606)), (((((4838023,4841071),338124),15392024471719),338124942606), ((((4841071,4844293),198),15392654282755),338322963185)), (((((4841071,4844293),338322),15392654282755),338322963185), ((((4844293,4847593),210),15393319616578),338532279282)),
    (((((4844293,4847593),338532),15393319616578),338532279282), ((((4847593,4850689),214),15394000598615),338746653247)), (((((4847593,4850689),338746),15394000598615),338746653247), ((((4850689,4853791),201),15394639062234),338947766384)), (((((4850689,4853791),338947),15394639062234),338947766384), ((((4853791,4857089),202),15395278354625),339149260913)), (((((4853791,4857089),339149),15395278354625),339149260913), ((((4857089,4860301),214),15395957592786),339363477709))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((4557803,4561043),319884),15332359014542),319884385379), true)) = (((((4857089,4860301),339363),15395957592786),339363477709), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 4557803 4561043 319884 15332359014542 319884385379 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 4561043 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk31 :
    (2 ≤ 4857089 ∧ 0 < 15395957592786 ∧ 4857089 ≤ 4860301 ∧ 339363 = ((Finset.range 4860301).filter Nat.Prime).card ∧ Real.log (4857089:ℝ) ≤ (15395957592786:ℝ)/1000000000000 ∧ (339363477709:ℝ)/1000000 ≤ liPV (4857089:ℝ) ∧ 339363 * 1000000 + 1 ≤ 339363477709) →
    (∀ p : ℕ, 10201 ≤ p → p < 4860301 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 5091661 ∧ 0 < 15443122409137 ∧ 5091661 ≤ 5093789 ∧ 354575 = ((Finset.range 5093789).filter Nat.Prime).card ∧ Real.log (5091661:ℝ) ≤ (15443122409137:ℝ)/1000000000000 ∧ (354575952265:ℝ)/1000000 ≤ liPV (5091661:ℝ) ∧ 354575 * 1000000 + 1 ≤ 354575952265)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 5093789 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((4857089,4860301),339363),15395957592786),339363477709), ((((4860301,4863623),209),15396618675674),339572099419)), (((((4860301,4863623),339572),15396618675674),339572099419), ((((4863623,4866727),215),15397301938961),339787856288)), (((((4863623,4866727),339787),15397301938961),339787856288), ((((4866727,4869731),202),15397939942756),339989445869)), (((((4866727,4869731),339989),15397939942756),339989445869), ((((4869731,4872599),195),15398557004957),340184532990)),
    (((((4869731,4872599),340184),15398557004957),340184532990), ((((4872599,4875713),186),15399145775834),340370780645)), (((((4872599,4875713),340370),15399145775834),340370780645), ((((4875713,4878893),202),15399784655696),340572995456)), (((((4875713,4878893),340572),15399784655696),340572995456), ((((4878893,4881931),207),15400436655402),340779487476)), (((((4878893,4881931),340779),15400436655402),340779487476), ((((4881931,4884937),197),15401059143853),340976750620)),
    (((((4881931,4884937),340976),15401059143853),340976750620), ((((4884937,4887917),195),15401674694325),341171928098)), (((((4884937,4887917),341171),15401674694325),341171928098), ((((4887917,4890671),194),15402284546902),341365409717)), (((((4887917,4890671),341365),15402284546902),341365409717), ((((4890671,4893377),179),15402847818426),341544211089)), (((((4890671,4893377),341544),15402847818426),341544211089), ((((4893377,4895959),175),15403400963725),341719889730)),
    (((((4893377,4895959),341719),15403400963725),341719889730), ((((4895959,4898449),168),15403928476534),341887512176)), (((((4895959,4898449),341887),15403928476534),341887512176), ((((4898449,4900669),162),15404436929942),342049156582)), (((((4898449,4900669),342049),15404436929942),342049156582), ((((4900669,4902913),144),15404890031955),342193268784)), (((((4900669,4902913),342193),15404890031955),342193268784), ((((4902913,4905377),145),15405347823821),342338934649)),
    (((((4902913,4905377),342338),15405347823821),342338934649), ((((4905377,4907753),160),15405850255959),342498876496)), (((((4905377,4907753),342498),15405850255959),342498876496), ((((4907753,4910141),155),15406334505134),342653101195)), (((((4907753,4910141),342653),15406334505134),342653101195), ((((4910141,4912591),155),15406820963850),342808099924)), (((((4910141,4912591),342808),15406820963850),342808099924), ((((4912591,4915051),159),15407319806750),342967117823)),
    (((((4912591,4915051),342967),15407319806750),342967117823), ((((4915051,4917779),159),15407820435499),343126779596)), (((((4915051,4917779),343126),15407820435499),343126779596), ((((4917779,4920407),177),15408375311375),343303829352)), (((((4917779,4920407),343303),15408375311375),343303829352), ((((4920407,4922917),171),15408909556219),343474382986)), (((((4920407,4922917),343474),15408909556219),343474382986), ((((4922917,4925411),163),15409419546556),343637273061)),
    (((((4922917,4925411),343637),15409419546556),343637273061), ((((4925411,4927873),162),15409926028481),343799119455)), (((((4925411,4927873),343799),15409926028481),343799119455), ((((4927873,4930381),159),15410425760359),343958884015)), (((((4927873,4930381),343958),15410425760359),343958884015), ((((4930381,4932827),163),15410934572581),344121628290)), (((((4930381,4932827),344121),15410934572581),344121628290), ((((4932827,4935331),159),15411430557266),344280344207)),
    (((((4932827,4935331),344280),15411430557266),344280344207), ((((4935331,4937941),162),15411938048139),344442818335)), (((((4935331,4937941),344442),15411938048139),344442818335), ((((4937941,4940417),170),15412466748264),344612164668)), (((((4937941,4940417),344612),15412466748264),344612164668), ((((4940417,4943051),160),15412968046164),344772811224)), (((((4940417,4943051),344772),15412968046164),344772811224), ((((4943051,4945511),171),15413501057465),344943703320)),
    (((((4943051,4945511),344943),15413501057465),344943703320), ((((4945511,4947871),160),15413998602014),345103301081)), (((((4945511,4947871),345103),15413998602014),345103301081), ((((4947871,4950401),153),15414475688626),345256406288)), (((((4947871,4950401),345256),15414475688626),345256406288), ((((4950401,4952833),164),15414986888977),345420534998)), (((((4950401,4952833),345420),15414986888977),345420534998), ((((4952833,4955221),158),15415478041676),345578301024)),
    (((((4952833,4955221),345578),15415478041676),345578301024), ((((4955221,4957471),155),15415960073779),345733207841)), (((((4955221,4957471),345733),15415960073779),345733207841), ((((4957471,4960049),146),15416414037253),345879158325)), (((((4957471,4960049),345879),15416414037253),345879158325), ((((4960049,4962389),167),15416933925303),346046379865)), (((((4960049,4962389),346046),15416933925303),346046379865), ((((4962389,4964699),152),15417405583589),346198158694)),
    (((((4962389,4964699),346198),15417405583589),346198158694), ((((4964699,4966849),149),15417870976874),346347987087)), (((((4964699,4966849),346347),15417870976874),346347987087), ((((4966849,4968869),140),15418303940606),346487433693)), (((((4966849,4968869),346487),15418303940606),346487433693), ((((4968869,4971047),131),15418710554408),346618445077)), (((((4968869,4971047),346618),15418710554408),346618445077), ((((4971047,4973233),141),15419148787496),346759700016)),
    (((((4971047,4973233),346759),15419148787496),346759700016), ((((4973233,4975513),142),15419588437233),346901469762)), (((((4973233,4975513),346901),15419588437233),346901469762), ((((4975513,4977541),148),15420046786466),347049331431)), (((((4975513,4977541),347049),15420046786466),347049331431), ((((4977541,4979537),131),15420454299584),347180846802)), (((((4977541,4979537),347180),15420454299584),347180846802), ((((4979537,4981631),130),15420855220423),347310283587)),
    (((((4979537,4981631),347310),15420855220423),347310283587), ((((4981631,4983773),136),15421275653055),347446071868)), (((((4981631,4983773),347446),15421275653055),347446071868), ((((4983773,4985803),138),15421705540301),347584968945)), (((((4983773,4985803),347584),15421705540301),347584968945), ((((4985803,4987673),132),15422112779292),347716599857)), (((((4985803,4987673),347716),15422112779292),347716599857), ((((4987673,4989463),121),15422487773934),347837852844)),
    (((((4987673,4989463),347837),15422487773934),347837852844), ((((4989463,4991249),116),15422846594346),347953915776)), (((((4989463,4991249),347953),15422846594346),347953915776), ((((4991249,4992929),116),15423204484650),348069716659)), (((((4991249,4992929),348069),15423204484650),348069716659), ((((4992929,4994659),109),15423541017116),348178642249)), (((((4992929,4994659),348178),15423541017116),348178642249), ((((4994659,4996493),112),15423887447110),348290807188)),
    (((((4994659,4996493),348290),15423887447110),348290807188), ((((4996493,4998599),119),15424254571948),348409712240)), (((((4996493,4998599),348409),15424254571948),348409712240), ((((4998599,5000581),137),15424675978782),348546248576)), (((((4998599,5000581),348546),15424675978782),348546248576), ((((5000581,5002579),128),15425072411296),348674742329)), (((((5000581,5002579),348674),15425072411296),348674742329), ((((5002579,5004653),130),15425471885069),348804270026)),
    (((((5002579,5004653),348804),15425471885069),348804270026), ((((5004653,5006693),134),15425886385310),348938721155)), (((((5004653,5006693),348938),15425886385310),348938721155), ((((5006693,5008711),132),15426293922925),349070964643)), (((((5006693,5008711),349070),15426293922925),349070964643), ((((5008711,5010763),131),15426696902183),349201778539)), (((((5008711,5010763),349201),15426696902183),349201778539), ((((5010763,5012927),133),15427106504531),349334792932)),
    (((((5010763,5012927),349334),15427106504531),349334792932), ((((5012927,5015207),141),15427538281659),349475063545)), (((((5012927,5015207),349475),15427538281659),349475063545), ((((5015207,5017417),147),15427993002357),349622849039)), (((((5015207,5017417),349622),15427993002357),349622849039), ((((5017417,5019601),144),15428433565074),349766093103)), (((((5017417,5019601),349766),15428433565074),349766093103), ((((5019601,5021701),141),15428868754100),349907647925)),
    (((((5019601,5021701),349907),15428868754100),349907647925), ((((5021701,5024011),136),15429287026559),350043754566)), (((((5021701,5024011),350043),15429287026559),350043754566), ((((5024011,5026129),150),15429746924284),350193467611)), (((((5024011,5026129),350193),15429746924284),350193467611), ((((5026129,5028197),137),15430168410958),350330733054)), (((((5026129,5028197),350330),15430168410958),350330733054), ((((5028197,5030239),134),15430579776183),350464754430)),
    (((((5028197,5030239),350464),15430579776183),350464754430), ((((5030239,5032319),133),15430985803529),350597087313)), (((((5030239,5032319),350597),15430985803529),350597087313), ((((5032319,5034503),134),15431399217303),350731879227)), (((((5032319,5034503),350731),15431399217303),350731879227), ((((5034503,5036683),142),15431833117901),350873406851)), (((((5034503,5036683),350873),15431833117901),350873406851), ((((5036683,5038939),141),15432266036138),351014671299)),
    (((((5036683,5038939),351014),15432266036138),351014671299), ((((5038939,5041181),146),15432713849691),351160856391)), (((((5038939,5041181),351160),15432713849691),351160856391), ((((5041181,5043317),146),15433158685674),351306130105)), (((((5041181,5043317),351306),15433158685674),351306130105), ((((5043317,5045609),138),15433582306173),351444531498)), (((((5043317,5045609),351444),15433582306173),351444531498), ((((5045609,5047921),149),15434036665744),351593036633)),
    (((((5045609,5047921),351593),15434036665744),351593036633), ((((5047921,5050417),149),15434494781002),351742833197)), (((((5047921,5050417),351742),15434494781002),351742833197), ((((5050417,5052821),162),15434989119785),351904546297)), (((((5050417,5052821),351904),15434989119785),351904546297), ((((5052821,5055157),156),15435465006833),352060293923)), (((((5052821,5055157),352060),15435465006833),352060293923), ((((5055157,5057251),151),15435927216001),352211631443)),
    (((((5055157,5057251),352211),15435927216001),352211631443), ((((5057251,5059367),136),15436341360691),352347287167)), (((((5057251,5059367),352347),15436341360691),352347287167), ((((5059367,5061673),137),15436759682316),352484364422)), (((((5059367,5061673),352484),15436759682316),352484364422), ((((5061673,5064043),149),15437215366721),352633745897)), (((((5061673,5064043),352633),15437215366721),352633745897), ((((5064043,5066363),154),15437683481776),352787268665)),
    (((((5064043,5066363),352787),15437683481776),352787268665), ((((5066363,5068787),150),15438141508838),352937548048)), (((((5066363,5068787),352937),15438141508838),352937548048), ((((5068787,5071057),157),15438619844147),353094559332)), (((((5068787,5071057),353094),15438619844147),353094559332), ((((5071057,5073493),147),15439067582800),353241591066)), (((((5071057,5073493),353241),15439067582800),353241591066), ((((5073493,5075867),158),15439547840683),353399370159)),
    (((((5073493,5075867),353399),15439547840683),353399370159), ((((5075867,5078273),154),15440015653442),353553128807)), (((((5075867,5078273),353553),15440015653442),353553128807), ((((5078273,5080567),155),15440489548829),353708955271)), (((((5078273,5080567),353708),15440489548829),353708955271), ((((5080567,5082767),149),15440941175205),353857523515)), (((((5080567,5082767),353857),15440941175205),353857523515), ((((5082767,5084999),142),15441374104014),353999999877)),
    (((((5082767,5084999),353999),15441374104014),353999999877), ((((5084999,5087183),145),15441813138516),354144544542)), (((((5084999,5087183),354144),15441813138516),354144544542), ((((5087183,5089423),141),15442242544919),354285976742)), (((((5087183,5089423),354285),15442242544919),354285976742), ((((5089423,5091661),146),15442682770284),354431031324)), (((((5089423,5091661),354431),15442682770284),354431031324), ((((5091661,5093789),144),15443122409137),354575952265))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((4857089,4860301),339363),15395957592786),339363477709), true)) = (((((5091661,5093789),354575),15443122409137),354575952265), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 4857089 4860301 339363 15395957592786 339363477709 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 4860301 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk32 :
    (2 ≤ 5091661 ∧ 0 < 15443122409137 ∧ 5091661 ≤ 5093789 ∧ 354575 = ((Finset.range 5093789).filter Nat.Prime).card ∧ Real.log (5091661:ℝ) ≤ (15443122409137:ℝ)/1000000000000 ∧ (354575952265:ℝ)/1000000 ≤ liPV (5091661:ℝ) ∧ 354575 * 1000000 + 1 ≤ 354575952265) →
    (∀ p : ℕ, 10201 ≤ p → p < 5093789 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 5331043 ∧ 0 < 15489065209666 ∧ 5331043 ≤ 5333269 ∧ 370053 = ((Finset.range 5333269).filter Nat.Prime).card ∧ Real.log (5331043:ℝ) ≤ (15489065209666:ℝ)/1000000000000 ∧ (370053645186:ℝ)/1000000 ≤ liPV (5331043:ℝ) ∧ 370053 * 1000000 + 1 ≤ 370053645186)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 5333269 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((5091661,5093789),354575),15443122409137),354575952265), ((((5093789,5096111),138),15443540260099),354713746367)), (((((5093789,5096111),354713),15443540260099),354713746367), ((((5096111,5098259),151),15443996005503),354864098273)), (((((5096111,5098259),354864),15443996005503),354864098273), ((((5098259,5100631),139),15444417414583),355003179549)), (((((5098259,5100631),355003),15444417414583),355003179549), ((((5100631,5103031),153),15444882563251),355156760237)),
    (((((5100631,5103031),355156),15444882563251),355156760237), ((((5103031,5105377),156),15445352982607),355312149144)), (((((5103031,5105377),355312),15445352982607),355312149144), ((((5105377,5107919),152),15445812603745),355464037227)), (((((5105377,5107919),355464),15445812603745),355464037227), ((((5107919,5110433),164),15446310386255),355628609922)), (((((5107919,5110433),355628),15446310386255),355628609922), ((((5110433,5112929),163),15446802442128),355791364642)),
    (((((5110433,5112929),355791),15446802442128),355791364642), ((((5112929,5115421),161),15447290735521),355952948926)), (((((5112929,5115421),355952),15447290735521),355952948926), ((((5115421,5117977),162),15447778008650),356114269167)), (((((5115421,5117977),356114),15447778008650),356114269167), ((((5117977,5120503),165),15448277549479),356279727179)), (((((5117977,5120503),356279),15448277549479),356279727179), ((((5120503,5122903),164),15448770982109),356443237940)),
    (((((5120503,5122903),356443),15448770982109),356443237940), ((((5122903,5125273),155),15449239576257),356598587746)), (((((5122903,5125273),356598),15449239576257),356598587746), ((((5125273,5127569),153),15449702097597),356751991056)), (((((5125273,5127569),356751),15449702097597),356751991056), ((((5127569,5130017),149),15450149973424),356900600180)), (((((5127569,5130017),356900),15450149973424),356900600180), ((((5130017,5132443),159),15450627278719),357059042794)),
    (((((5130017,5132443),357059),15450627278719),357059042794), ((((5132443,5134733),157),15451100069853),357216056668)), (((((5132443,5134733),357216),15451100069853),357216056668), ((((5134733,5137037),148),15451546151628),357364264038)), (((((5134733,5137037),357364),15451546151628),357364264038), ((((5137037,5139383),149),15451994759813),357513373163)), (((((5137037,5139383),357513),15451994759813),357513373163), ((((5139383,5141603),152),15452451339059),357665195976)),
    (((((5139383,5141603),357665),15452451339059),357665195976), ((((5141603,5143837),143),15452883204260),357808860492)), (((((5141603,5143837),357808),15452883204260),357808860492), ((((5143837,5146061),145),15453317604741),357953426949)), (((((5143837,5146061),357953),15453317604741),357953426949), ((((5146061,5148497),144),15453749873368),358097342251)), (((((5146061,5148497),358097),15453749873368),358097342251), ((((5148497,5150941),157),15454223133134),358254971479)),
    (((((5148497,5150941),358254),15454223133134),358254971479), ((((5150941,5153327),159),15454697722146),358413113523)), (((((5150941,5153327),358413),15454697722146),358413113523), ((((5153327,5155729),154),15455160831229),358567497922)), (((((5153327,5155729),358567),15455160831229),358567497922), ((((5155729,5158189),155),15455626829290),358722912918)), (((((5155729,5158189),358722),15455626829290),358722912918), ((((5158189,5160593),160),15456103854617),358882075793)),
    (((((5158189,5160593),358882),15456103854617),358882075793), ((((5160593,5162923),155),15456569801092),359037610704)), (((((5160593,5162923),359037),15456569801092),359037610704), ((((5162923,5165483),151),15457021197699),359188353461)), (((((5162923,5165483),359188),15457021197699),359188353461), ((((5165483,5167933),165),15457516917960),359353971330)), (((((5165483,5167933),359353),15457516917960),359353971330), ((((5167933,5170369),159),15457991107725),359512467834)),
    (((((5167933,5170369),359512),15457991107725),359512467834), ((((5170369,5172703),158),15458462365007),359670053824)), (((((5170369,5172703),359670),15458462365007),359670053824), ((((5172703,5175059),151),15458913681608),359821036881)), (((((5172703,5175059),359821),15458913681608),359821036881), ((((5175059,5177687),152),15459369045782),359973438616)), (((((5175059,5177687),359973),15459369045782),359973438616), ((((5177687,5180419),170),15459876737184),360143429824)),
    (((((5177687,5180419),360143),15459876737184),360143429824), ((((5180419,5183183),177),15460404246764),360320142317)), (((((5180419,5183183),360320),15460404246764),360320142317), ((((5183183,5185913),178),15460937652056),360498918515)), (((((5183183,5185913),360498),15460937652056),360498918515), ((((5185913,5188679),177),15461464216777),360675489531)), (((((5185913,5188679),360675),15461464216777),360675489531), ((((5188679,5191411),179),15461997442580),360854382825)),
    (((((5188679,5191411),360854),15461997442580),360854382825), ((((5191411,5194337),177),15462523834947),361031071087)), (((((5191411,5194337),361031),15462523834947),361031071087), ((((5194337,5197169),189),15463087299434),361220299358)), (((((5194337,5197169),361220),15463087299434),361220299358), ((((5197169,5199917),183),15463632360001),361403441960)), (((((5197169,5199917),361403),15463632360001),361403441960), ((((5199917,5202643),178),15464160969666),361581146197)),
    (((((5199917,5202643),361581),15464160969666),361581146197), ((((5202643,5205173),176),15464685071439),361757421766)), (((((5202643,5205173),361757),15464685071439),361757421766), ((((5205173,5207567),164),15465171244534),361921017739)), (((((5205173,5207567),361921),15465171244534),361921017739), ((((5207567,5210119),154),15465631065878),362075814885)), (((((5207567,5210119),362075),15465631065878),362075814885), ((((5210119,5212807),165),15466121001946),362240823318)),
    (((((5210119,5212807),362240),15466121001946),362240823318), ((((5212807,5215333),174),15466636788025),362414619653)), (((((5212807,5215333),362414),15466636788025),362414619653), ((((5215333,5217869),163),15467121246434),362577936374)), (((((5215333,5217869),362577),15467121246434),362577936374), ((((5217869,5220323),164),15467607386750),362741894493)), (((((5217869,5220323),362741),15467607386750),362741894493), ((((5220323,5222797),159),15468077583131),362900546223)),
    (((((5220323,5222797),362900),15468077583131),362900546223), ((((5222797,5225219),160),15468551387905),363060486077)), (((((5222797,5225219),363060),15468551387905),363060486077), ((((5225219,5227753),157),15469015016608),363217059476)), (((((5225219,5227753),363217),15469015016608),363217059476), ((((5227753,5230229),163),15469499854807),363380868242)), (((((5227753,5230229),363380),15469499854807),363380868242), ((((5230229,5232727),160),15469973368732),363540922678)),
    (((((5230229,5232727),363540),15469973368732),363540922678), ((((5232727,5235253),162),15470450862866),363702394282)), (((((5232727,5235253),363702),15470450862866),363702394282), ((((5235253,5237851),163),15470933477479),363865670749)), (((((5235253,5237851),363865),15470933477479),363865670749), ((((5237851,5240357),168),15471429605477),364033595866)), (((((5237851,5240357),364033),15471429605477),364033595866), ((((5240357,5242883),162),15471907931553),364195569342)),
    (((((5240357,5242883),364195),15471907931553),364195569342), ((((5242883,5245241),163),15472389843644),364358830437)), (((((5242883,5245241),364358),15472389843644),364358830437), ((((5245241,5247499),153),15472839495087),364511228724)), (((((5245241,5247499),364511),15472839495087),364511228724), ((((5247499,5249659),146),15473269887919),364657159829)), (((((5247499,5249659),364657),15473269887919),364657159829), ((((5249659,5251783),139),15473681427888),364796753545)),
    (((((5249659,5251783),364796),15473681427888),364796753545), ((((5251783,5253769),138),15474085943770),364934017080)), (((((5251783,5253769),364934),15474085943770),364934017080), ((((5253769,5255867),128),15474464029573),365062359117)), (((((5253769,5255867),365062),15474464029573),365062359117), ((((5255867,5258171),135),15474863282228),365197935567)), (((((5255867,5258171),365197),15474863282228),365197935567), ((((5258171,5260481),149),15475301553432),365346820071)),
    (((((5258171,5260481),365346),15475301553432),365346820071), ((((5260481,5262701),150),15475740773219),365496088063)), (((((5260481,5262701),365496),15475740773219),365496088063), ((((5262701,5264837),143),15476162698838),365639536428)), (((((5262701,5264837),365639),15476162698838),365639536428), ((((5264837,5267077),138),15476568491728),365777553326)), (((((5264837,5267077),365777),15476568491728),365777553326), ((((5267077,5269343),145),15476993865509),365922286261)),
    (((((5267077,5269343),365922),15476993865509),365922286261), ((((5269343,5271491),146),15477423992638),366068695086)), (((((5269343,5271491),366068),15477423992638),366068695086), ((((5271491,5273581),139),15477831550529),366207476041)), (((((5271491,5273581),366207),15477831550529),366207476041), ((((5273581,5275693),135),15478227944226),366342506145)), (((((5273581,5275693),366342),15478227944226),366342506145), ((((5275693,5277917),136),15478628350934),366478954107)),
    (((((5275693,5277917),366478),15478628350934),366478954107), ((((5277917,5280083),144),15479049818098),366622634131)), (((((5277917,5280083),366622),15479049818098),366622634131), ((((5280083,5282441),140),15479460123087),366762563344)), (((((5280083,5282441),366762),15479460123087),366762563344), ((((5282441,5284891),152),15479906607289),366914892039)), (((((5282441,5284891),366914),15479906607289),366914892039), ((((5284891,5287517),159),15480370300500),367073159355)),
    (((((5284891,5287517),367073),15480370300500),367073159355), ((((5287517,5289929),169),15480867065298),367242790816)), (((((5287517,5289929),367242),15480867065298),367242790816), ((((5289929,5292251),156),15481323130032),367398593746)), (((((5289929,5292251),367398),15481323130032),367398593746), ((((5292251,5294519),150),15481761981015),367548578798)), (((((5292251,5294519),367548),15481761981015),367548578798), ((((5294519,5296757),147),15482190440317),367695071722)),
    (((((5294519,5296757),367695),15482190440317),367695071722), ((((5296757,5299001),144),15482613052293),367839622936)), (((((5296757,5299001),367839),15482613052293),367839622936), ((((5299001,5301227),145),15483036618033),367984557726)), (((((5299001,5301227),367984),15483036618033),367984557726), ((((5301227,5303477),144),15483456609007),368128326021)), (((((5301227,5303477),368128),15483456609007),368128326021), ((((5303477,5305589),145),15483880949006),368273640417)),
    (((((5303477,5305589),368273),15483880949006),368273640417), ((((5305589,5307683),137),15484279099048),368410038574)), (((((5305589,5307683),368410),15484279099048),368410038574), ((((5307683,5309891),135),15484673699325),368545270784)), (((((5307683,5309891),368545),15484673699325),368545270784), ((((5309891,5312273),142),15485089613552),368687861475)), (((((5309891,5312273),368687),15485089613552),368687861475), ((((5312273,5314637),154),15485538109743),368841684639)),
    (((((5312273,5314637),368841),15485538109743),368841684639), ((((5314637,5316901),153),15485983018008),368994341007)), (((((5314637,5316901),368994),15485983018008),368994341007), ((((5316901,5319161),146),15486408920646),369140535720)), (((((5316901,5319161),369140),15486408920646),369140535720), ((((5319161,5321647),146),15486833889971),369286468129)), (((((5319161,5321647),369286),15486833889971),369286468129), ((((5321647,5324149),160),15487301147731),369446989155)),
    (((((5321647,5324149),369446),15487301147731),369446989155), ((((5324149,5326427),162),15487771192442),369608538412)), (((((5324149,5326427),369608),15487771192442),369608538412), ((((5326427,5328761),147),15488198962742),369755620163)), (((((5326427,5328761),369755),15488198962742),369755620163), ((((5328761,5331043),151),15488637059197),369906313408)), (((((5328761,5331043),369906),15488637059197),369906313408), ((((5331043,5333269),147),15489065209666),370053645186))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((5091661,5093789),354575),15443122409137),354575952265), true)) = (((((5331043,5333269),370053),15489065209666),370053645186), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 5091661 5093789 354575 15443122409137 354575952265 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 5093789 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk33 :
    (2 ≤ 5331043 ∧ 0 < 15489065209666 ∧ 5331043 ≤ 5333269 ∧ 370053 = ((Finset.range 5333269).filter Nat.Prime).card ∧ Real.log (5331043:ℝ) ≤ (15489065209666:ℝ)/1000000000000 ∧ (370053645186:ℝ)/1000000 ≤ liPV (5331043:ℝ) ∧ 370053 * 1000000 + 1 ≤ 370053645186) →
    (∀ p : ℕ, 10201 ≤ p → p < 5333269 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 5572979 ∧ 0 < 15533448046396 ∧ 5572979 ≤ 5575783 ∧ 385650 = ((Finset.range 5575783).filter Nat.Prime).card ∧ Real.log (5572979:ℝ) ≤ (15533448046396:ℝ)/1000000000000 ∧ (385650937373:ℝ)/1000000 ≤ liPV (5572979:ℝ) ∧ 385650 * 1000000 + 1 ≤ 385650937373)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 5575783 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((5331043,5333269),370053),15489065209666),370053645186), ((((5333269,5335531),144),15489482676829),370197357537)), (((((5333269,5335531),370197),15489482676829),370197357537), ((((5335531,5337853),146),15489906717029),370343390110)), (((((5335531,5337853),370343),15489906717029),370343390110), ((((5337853,5340151),150),15490341818033),370493292069)), (((((5337853,5340151),370493),15490341818033),370493292069), ((((5340151,5342353),148),15490772235561),370641640509)),
    (((((5340151,5342353),370641),15490772235561),370641640509), ((((5342353,5344459),142),15491184498461),370783787759)), (((((5342353,5344459),370783),15491184498461),370783787759), ((((5344459,5346479),136),15491578629103),370919734315)), (((((5344459,5346479),370919),15491578629103),370919734315), ((((5346479,5348669),131),15491956519244),371050126148)), (((((5346479,5348669),371050),15491956519244),371050126148), ((((5348669,5351077),141),15492366050751),371191487959)),
    (((((5348669,5351077),371191),15492366050751),371191487959), ((((5351077,5353399),155),15492816154903),371346917090)), (((((5351077,5353399),371346),15492816154903),371346917090), ((((5353399,5355709),150),15493249992121),371496790905)), (((((5353399,5355709),371496),15493249992121),371496790905), ((((5355709,5357999),149),15493681400609),371645886015)), (((((5355709,5357999),371645),15493681400609),371645886015), ((((5357999,5360263),148),15494108890334),371793686161)),
    (((((5357999,5360263),371793),15494108890334),371793686161), ((((5360263,5362439),146),15494531346893),371939804219)), (((((5360263,5362439),371939),15494531346893),371939804219), ((((5362439,5364823),141),15494937214749),372080239023)), (((((5362439,5364823),372080),15494937214749),372080239023), ((((5364823,5367287),154),15495381689779),372234093520)), (((((5364823,5367287),372234),15495381689779),372234093520), ((((5367287,5369627),159),15495840872559),372393106283)),
    (((((5367287,5369627),372393),15495840872559),372393106283), ((((5369627,5372243),151),15496276752002),372544112419)), (((((5369627,5372243),372544),15496276752002),372544112419), ((((5372243,5374651),168),15496763818045),372712924508)), (((((5372243,5374651),372712),15496763818045),372712924508), ((((5374651,5376883),156),15497211947532),372868309541)), (((((5374651,5376883),372868),15497211947532),372868309541), ((((5376883,5379047),144),15497627144106),373012333516)),
    (((((5376883,5379047),373012),15497627144106),373012333516), ((((5379047,5381329),139),15498029526799),373151965981)), (((((5379047,5381329),373151),15498029526799),373151965981), ((((5381329,5383363),148),15498453675554),373299208489)), (((((5381329,5383363),373299),15498453675554),373299208489), ((((5383363,5385337),131),15498831577687),373430445786)), (((((5383363,5385337),373430),15498831577687),373430445786), ((((5385337,5387399),127),15499198195762),373557808718)),
    (((((5385337,5387399),373557),15499198195762),373557808718), ((((5387399,5389427),133),15499581014023),373690846213)), (((((5387399,5389427),373690),15499581014023),373690846213), ((((5389427,5391521),131),15499957377162),373821686869)), (((((5389427,5391521),373821),15499957377162),373821686869), ((((5391521,5393723),135),15500345840224),373956782320)), (((((5391521,5393723),373956),15500345840224),373956782320), ((((5393723,5395921),142),15500754175916),374098841793)),
    (((((5393723,5395921),374098),15500754175916),374098841793), ((((5395921,5398213),142),15501161603638),374240639480)), (((((5395921,5398213),374240),15501161603638),374240639480), ((((5398213,5400443),148),15501586278752),374388497339)), (((((5398213,5400443),374388),15501586278752),374388497339), ((((5400443,5402701),144),15501999293120),374532351666)), (((((5400443,5402701),374532),15501999293120),374532351666), ((((5402701,5405111),146),15502417319584),374678008332)),
    (((((5402701,5405111),374678),15502417319584),374678008332), ((((5405111,5407463),155),15502863293302),374833465720)), (((((5405111,5407463),374833),15502863293302),374833465720), ((((5407463,5409847),152),15503298342356),374985177499)), (((((5407463,5409847),374985),15503298342356),374985177499), ((((5409847,5412257),153),15503739117382),375138949040)), (((((5409847,5412257),375138),15503739117382),375138949040), ((((5412257,5414599),156),15504184502133),375294393177)),
    (((((5412257,5414599),375294),15504184502133),375294393177), ((((5414599,5416949),151),15504617130044),375445447061)), (((((5414599,5416949),375445),15504617130044),375445447061), ((((5416949,5419507),152),15505051047716),375597012692)), (((((5416949,5419507),375597),15505051047716),375597012692), ((((5419507,5421893),164),15505523157796),375761988674)), (((((5419507,5421893),375761),15505523157796),375761988674), ((((5421893,5424203),154),15505963322359),375915867139)),
    (((((5421893,5424203),375915),15505963322359),375915867139), ((((5424203,5426489),149),15506389282086),376064840034)), (((((5424203,5426489),376064),15506389282086),376064840034), ((((5426489,5428747),148),15506810637709),376212261131)), (((((5426489,5428747),376212),15506810637709),376212261131), ((((5428747,5430923),145),15507226658151),376357872613)), (((((5428747,5430923),376357),15507226658151),376357872613), ((((5430923,5433229),141),15507627406984),376498192472)),
    (((((5430923,5433229),376498),15507627406984),376498192472), ((((5433229,5435663),148),15508051922407),376646891454)), (((((5433229,5435663),376646),15508051922407),376646891454), ((((5435663,5437969),157),15508499806156),376803839911)), (((((5435663,5437969),376803),15508499806156),376803839911), ((((5437969,5440223),149),15508923951472),376952530530)), (((((5437969,5440223),376952),15508923951472),376952530530), ((((5440223,5442509),145),15509338358579),377097864266)),
    (((((5440223,5442509),377097),15509338358579),377097864266), ((((5442509,5444891),148),15509758473683),377245257337)), (((((5442509,5444891),377245),15509758473683),377245257337), ((((5444891,5447311),153),15510196043727),377398835897)), (((((5444891,5447311),377398),15510196043727),377398835897), ((((5447311,5449727),156),15510640398330),377554860057)), (((((5447311,5449727),377554),15510640398330),377554860057), ((((5449727,5451871),156),15511083821588),377710621868)),
    (((((5449727,5451871),377710),15511083821588),377710621868), ((((5451871,5454079),138),15511477158425),377848843852)), (((((5451871,5454079),377848),15511477158425),377848843852), ((((5454079,5456417),143),15511882075014),377991188203)), (((((5454079,5456417),377991),15511882075014),377991188203), ((((5456417,5458543),150),15512310653155),378141909286)), (((((5456417,5458543),378141),15512310653155),378141909286), ((((5458543,5460703),137),15512700210246),378278960002)),
    (((((5458543,5460703),378278),15512700210246),378278960002), ((((5460703,5462783),140),15513095841966),378418198974)), (((((5460703,5462783),378418),15513095841966),378418198974), ((((5462783,5464829),134),15513476672780),378552277591)), (((((5462783,5464829),378552),15513476672780),378552277591), ((((5464829,5466953),132),15513851137033),378684161328)), (((((5464829,5466953),378684),15513851137033),378684161328), ((((5466953,5469161),137),15514239728762),378821069524)),
    (((((5466953,5469161),378821),15514239728762),378821069524), ((((5469161,5471533),142),15514643528510),378963388534)), (((((5469161,5471533),378963),15514643528510),378963388534), ((((5471533,5473789),153),15515077139037),379116274214)), (((((5471533,5473789),379116),15515077139037),379116274214), ((((5473789,5476117),145),15515489369950),379261679227)), (((((5473789,5476117),379261),15515489369950),379261679227), ((((5476117,5478541),150),15515914579088),379411720777)),
    (((((5476117,5478541),379411),15515914579088),379411720777), ((((5478541,5480929),156),15516357130567),379567945239)), (((((5478541,5480929),379567),15516357130567),379567945239), ((((5480929,5483341),154),15516792918072),379721845179)), (((((5480929,5483341),379721),15516792918072),379721845179), ((((5483341,5485691),156),15517232892653),379877287466)), (((((5483341,5485691),379877),15517232892653),379877287466), ((((5485691,5488139),151),15517661371674),380028729900)),
    (((((5485691,5488139),380028),15517661371674),380028729900), ((((5488139,5490701),158),15518107524029),380186483360)), (((((5488139,5490701),380186),15518107524029),380186483360), ((((5490701,5493277),165),15518574240013),380351578326)), (((((5490701,5493277),380351),15518574240013),380351578326), ((((5493277,5495717),166),15519043286847),380517570446)), (((((5493277,5495717),380517),15519043286847),380517570446), ((((5495717,5498257),157),15519487367542),380674794381)),
    (((((5495717,5498257),380674),15519487367542),380674794381), ((((5498257,5500669),164),15519949438865),380838457142)), (((((5498257,5500669),380838),15519949438865),380838457142), ((((5500669,5503067),155),15520388027150),380993867822)), (((((5500669,5503067),380993),15520388027150),380993867822), ((((5503067,5505427),155),15520823879127),381148372097)), (((((5503067,5505427),381148),15520823879127),381148372097), ((((5505427,5507669),152),15521252638964),381300423779)),
    (((((5505427,5507669),381300),15521252638964),381300423779), ((((5507669,5510093),144),15521659790602),381444868987)), (((((5507669,5510093),381444),15521659790602),381444868987), ((((5510093,5512609),157),15522099807376),381601035637)), (((((5510093,5512609),381601),15522099807376),381601035637), ((((5512609,5515093),162),15522556319772),381763124723)), (((((5512609,5515093),381763),15522556319772),381763124723), ((((5515093,5517599),160),15523006821617),381923147587)),
    (((((5515093,5517599),381923),15523006821617),381923147587), ((((5517599,5520371),161),15523461107851),382084583018)), (((((5517599,5520371),382084),15523461107851),382084583018), ((((5520371,5523173),179),15523963374131),382263148552)), (((((5520371,5523173),382263),15523963374131),382263148552), ((((5523173,5526019),180),15524470819942),382443640743)), (((((5523173,5526019),382443),15524470819942),382443640743), ((((5526019,5528917),183),15524985970746),382626961178)),
    (((((5526019,5528917),382626),15524985970746),382626961178), ((((5528917,5532019),187),15525510261447),382813624859)), (((((5528917,5532019),382813),15525510261447),382813624859), ((((5532019,5534891),200),15526071154321),383013421444)), (((((5532019,5534891),383013),15526071154321),383013421444), ((((5534891,5537489),185),15526590179066),383198397536)), (((((5534891,5537489),383198),15526590179066),383198397536), ((((5537489,5540069),167),15527059454878),383365720862)),
    (((((5537489,5540069),383365),15527059454878),383365720862), ((((5540069,5542777),166),15527525261521),383531879900)), (((((5540069,5542777),383531),15527525261521),383531879900), ((((5542777,5545681),175),15528013944674),383706277127)), (((((5542777,5545681),383706),15528013944674),383706277127), ((((5545681,5548733),187),15528537732576),383893290804)), (((((5545681,5548733),383893),15528537732576),383893290804), ((((5548733,5551801),196),15529087919379),384089828685)),
    (((((5548733,5551801),384089),15529087919379),384089828685), ((((5551801,5554849),198),15529640685595),384287389892)), (((((5551801,5554849),384287),15529640685595),384287389892), ((((5554849,5557987),196),15530189545978),384483656255)), (((((5554849,5557987),384483),15530189545978),384483656255), ((((5557987,5561123),202),15530754298322),384685710640)), (((((5557987,5561123),384685),15530754298322),384685710640), ((((5561123,5564269),202),15531318372262),384887628908)),
    (((((5561123,5564269),384887),15531318372262),384887628908), ((((5564269,5567327),203),15531883925385),385090183682)), (((((5564269,5567327),385090),15531883925385),385090183682), ((((5567327,5570269),197),15532433352455),385287065521)), (((((5567327,5570269),385287),15532433352455),385287065521), ((((5570269,5572979),189),15532961653190),385476472413)), (((((5570269,5572979),385476),15532961653190),385476472413), ((((5572979,5575783),174),15533448046396),385650937373))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((5331043,5333269),370053),15489065209666),370053645186), true)) = (((((5572979,5575783),385650),15533448046396),385650937373), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 5331043 5333269 370053 15489065209666 370053645186 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 5333269 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk34 :
    (2 ≤ 5572979 ∧ 0 < 15533448046396 ∧ 5572979 ≤ 5575783 ∧ 385650 = ((Finset.range 5575783).filter Nat.Prime).card ∧ Real.log (5572979:ℝ) ≤ (15533448046396:ℝ)/1000000000000 ∧ (385650937373:ℝ)/1000000 ≤ liPV (5572979:ℝ) ∧ 385650 * 1000000 + 1 ≤ 385650937373) →
    (∀ p : ℕ, 10201 ≤ p → p < 5575783 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 5925839 ∧ 0 < 15594840586509 ∧ 5925839 ≤ 5928919 ∧ 408321 = ((Finset.range 5928919).filter Nat.Prime).card ∧ Real.log (5925839:ℝ) ≤ (15594840586509:ℝ)/1000000000000 ∧ (408321848543:ℝ)/1000000 ≤ liPV (5925839:ℝ) ∧ 408321 * 1000000 + 1 ≤ 408321848543)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 5928919 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((5572979,5575783),385650),15533448046396),385650937373), ((((5575783,5579033),181),15533951061900),385831448136)), (((((5575783,5579033),385831),15533951061900),385831448136), ((((5579033,5582021),209),15534533769871),386040663357)), (((((5579033,5582021),386040),15534533769871),386040663357), ((((5582021,5584913),193),15535069203188),386233005690)), (((((5582021,5584913),386233),15535069203188),386233005690), ((((5584913,5587811),186),15535587160950),386419162038)),
    (((((5584913,5587811),386419),15535587160950),386419162038), ((((5587811,5590961),186),15536105924337),386605698379)), (((((5587811,5590961),386605),15536105924337),386605698379), ((((5590961,5593933),203),15536669492516),386808448209)), (((((5590961,5593933),386808),15536669492516),386808448209), ((((5593933,5596937),191),15537200923583),386999734323)), (((((5593933,5596937),386999),15537200923583),386999734323), ((((5596937,5599921),194),15537737789811),387193073399)),
    (((((5596937,5599921),387193),15537737789811),387193073399), ((((5599921,5602939),192),15538270796495),387385118652)), (((((5599921,5602939),387385),15538270796495),387385118652), ((((5602939,5606189),194),15538809587497),387579345389)), (((((5602939,5606189),387579),15538809587497),387579345389), ((((5606189,5609293),209),15539389472052),387788495215)), (((((5606189,5609293),387788),15539389472052),387788495215), ((((5609293,5612287),200),15539942992639),387988242102)),
    (((((5609293,5612287),387988),15539942992639),387988242102), ((((5612287,5615479),192),15540476607349),388180903591)), (((((5612287,5615479),388180),15540476607349),388180903591), ((((5615479,5618573),206),15541045197769),388386298937)), (((((5615479,5618573),388386),15541045197769),388386298937), ((((5618573,5621899),199),15541596023079),388585381115)), (((((5618573,5621899),388585),15541596023079),388585381115), ((((5621899,5625157),214),15542187813193),388799383373)),
    (((((5621899,5625157),388799),15542187813193),388799383373), ((((5625157,5628379),210),15542767164821),389009002461)), (((((5625157,5628379),389009),15542767164821),389009002461), ((((5628379,5631583),207),15543339784857),389216297634)), (((((5628379,5631583),389216),15543339784857),389216297634), ((((5631583,5634731),206),15543908880933),389422427163)), (((((5631583,5634731),389422),15543908880933),389422427163), ((((5634731,5637881),202),15544467715010),389624946581)),
    (((((5634731,5637881),389624),15544467715010),389624946581), ((((5637881,5641189),203),15545026591709),389827587378)), (((((5637881,5641189),389827),15545026591709),389827587378), ((((5641189,5644673),213),15545613164911),390040384540)), (((((5641189,5644673),390040),15545613164911),390040384540), ((((5644673,5648077),224),15546230574573),390264494759)), (((((5644673,5648077),390264),15546230574573),390264494759), ((((5648077,5651501),219),15546833439263),390483450340)),
    (((((5648077,5651501),390483),15546833439263),390483450340), ((((5651501,5655031),220),15547439479615),390703683819)), (((((5651501,5655031),390703),15547439479615),390703683819), ((((5655031,5658673),227),15548063897451),390930726289)), (((((5655031,5658673),390930),15548063897451),390930726289), ((((5658673,5662253),234),15548707718455),391164962820)), (((((5658673,5662253),391164),15548707718455),391164962820), ((((5662253,5665883),231),15549340175575),391395202349)),
    (((((5662253,5665883),391395),15549340175575),391395202349), ((((5665883,5669693),233),15549981057735),391628647955)), (((((5665883,5669693),391628),15549981057735),391628647955), ((((5669693,5673373),245),15550653277683),391873659031)), (((((5669693,5673373),391873),15550653277683),391873659031), ((((5673373,5677073),237),15551302132259),392110300098)), (((((5673373,5677073),392110),15551302132259),392110300098), ((((5677073,5680877),238),15551954089044),392348217307)),
    (((((5677073,5680877),392348),15551954089044),392348217307), ((((5680877,5684741),244),15552623928258),392592811524)), (((((5680877,5684741),392592),15552623928258),392592811524), ((((5684741,5688577),249),15553303873714),392841252912)), (((((5684741,5688577),392841),15553303873714),392841252912), ((((5688577,5692133),246),15553978435026),393087883261)), (((((5688577,5692133),393087),15553978435026),393087883261), ((((5692133,5695819),229),15554603352122),393316501845)),
    (((((5692133,5695819),393316),15554603352122),393316501845), ((((5695819,5699171),237),15555250702960),393553468559)), (((((5695819,5699171),393553),15555250702960),393553468559), ((((5699171,5702471),215),15555839031709),393768954419)), (((((5699171,5702471),393768),15555839031709),393768954419), ((((5702471,5705803),213),15556417895718),393981089461)), (((((5702471,5705803),393981),15556417895718),393981089461), ((((5705803,5709287),214),15557002033179),394195273563)),
    (((((5705803,5709287),394195),15557002033179),394195273563), ((((5709287,5712743),224),15557612453266),394419219770)), (((((5709287,5712743),394419),15557612453266),394419219770), ((((5712743,5716043),222),15558217599657),394641357502)), (((((5712743,5716043),394641),15558217599657),394641357502), ((((5716043,5719151),212),15558795088832),394853460122)), (((((5716043,5719151),394853),15558795088832),394853460122), ((((5719151,5722267),200),15559338673853),395053215029)),
    (((((5719151,5722267),395053),15559338673853),395053215029), ((((5722267,5725471),200),15559883361598),395253477102)), (((((5722267,5725471),395253),15559883361598),395253477102), ((((5725471,5728651),206),15560443122853),395459387536)), (((((5725471,5728651),395459),15560443122853),395459387536), ((((5728651,5731799),204),15560998381491),395663748247)), (((((5728651,5731799),395663),15560998381491),395663748247), ((((5731799,5735179),203),15561547749114),395866045318)),
    (((((5731799,5735179),395866),15561547749114),395866045318), ((((5735179,5738693),217),15562137268010),396083243247)), (((((5735179,5738693),396083),15562137268010),396083243247), ((((5738693,5742103),226),15562749790116),396309043260)), (((((5738693,5742103),396309),15562749790116),396309043260), ((((5742103,5745491),219),15563343825601),396528152024)), (((((5742103,5745491),396528),15563343825601),396528152024), ((((5745491,5748881),217),15563933679335),396745838904)),
    (((((5745491,5748881),396745),15563933679335),396745838904), ((((5748881,5752141),218),15564523533240),396963646034)), (((((5748881,5752141),396963),15564523533240),396963646034), ((((5752141,5755319),210),15565090439398),397173092895)), (((((5752141,5755319),397173),15565090439398),397173092895), ((((5755319,5758667),204),15565642776767),397377264119)), (((((5755319,5758667),397377),15565642776767),397377264119), ((((5758667,5762041),215),15566224330384),397592349192)),
    (((((5758667,5762041),397592),15566224330384),397592349192), ((((5762041,5765561),217),15566810058293),397809096452)), (((((5762041,5765561),397809),15566810058293),397809096452), ((((5765561,5769199),226),15567420766421),398035214128)), (((((5765561,5769199),398035),15567420766421),398035214128), ((((5769199,5772661),233),15568051555467),398268902566)), (((((5769199,5772661),398268),15568051555467),398268902566), ((((5772661,5776241),223),15568651458795),398491276782)),
    (((((5772661,5776241),398491),15568651458795),398491276782), ((((5776241,5780197),230),15569271431174),398721221468)), (((((5776241,5780197),398721),15569271431174),398721221468), ((((5780197,5784083),254),15569956071227),398975306123)), (((((5780197,5784083),398975),15569956071227),398975306123), ((((5784083,5788043),249),15570628140764),399224883968)), (((((5784083,5788043),399224),15570628140764),399224883968), ((((5788043,5791993),255),15571312543987),399479203375)),
    (((((5788043,5791993),399479),15571312543987),399479203375), ((((5791993,5795987),253),15571994752602),399732869430)), (((((5791993,5795987),399732),15571994752602),399732869430), ((((5795987,5799953),257),15572684087614),399989349836)), (((((5795987,5799953),399989),15572684087614),399989349836), ((((5799953,5803937),255),15573368120157),400244020952)), (((((5799953,5803937),400244),15573368120157),400244020952), ((((5803937,5807771),255),15574054786467),400499836655)),
    (((((5803937,5807771),400499),15574054786467),400499836655), ((((5807771,5811517),247),15574715154459),400746010097)), (((((5807771,5811517),400746),15574715154459),400746010097), ((((5811517,5815231),240),15575359944422),400986523158)), (((((5811517,5815231),400986),15575359944422),400986523158), ((((5815231,5819153),238),15575998816123),401224971823)), (((((5815231,5819153),401224),15575998816123),401224971823), ((((5819153,5823067),252),15576673024600),401476764027)),
    (((((5819153,5823067),401476),15576673024600),401476764027), ((((5823067,5827259),252),15577345404980),401728031770)), (((((5823067,5827259),401728),15577345404980),401728031770), ((((5827259,5831363),269),15578065041528),401997134303)), (((((5827259,5831363),401997),15578065041528),401997134303), ((((5831363,5835343),263),15578769069873),402260575699)), (((((5831363,5835343),402260),15578769069873),402260575699), ((((5835343,5839567),256),15579451353315),402516045998)),
    (((((5835343,5839567),402516),15579451353315),402516045998), ((((5839567,5843671),271),15580174956357),402787166062)), (((((5839567,5843671),402787),15580174956357),402787166062), ((((5843671,5847593),263),15580877501350),403050571796)), (((((5843671,5847593),403050),15580877501350),403050571796), ((((5847593,5851511),252),15581548429687),403302285187)), (((((5847593,5851511),403302),15581548429687),403302285187), ((((5851511,5855413),251),15582218224597),403553731040)),
    (((((5851511,5855413),403553),15582218224597),403553731040), ((((5855413,5859547),251),15582884838671),403804139321)), (((((5855413,5859547),403804),15582884838671),403804139321), ((((5859547,5863789),265),15583590602955),404069424367)), (((((5859547,5863789),404069),15583590602955),404069424367), ((((5863789,5867957),272),15584314287782),404341627452)), (((((5863789,5867957),404341),15584314287782),404341627452), ((((5867957,5872151),268),15585024838485),404609069756)),
    (((((5867957,5872151),404609),15585024838485),404609069756), ((((5872151,5876249),269),15585739312353),404878168064)), (((((5872151,5876249),404878),15585739312353),404878168064), ((((5876249,5880493),263),15586436939294),405141094843)), (((((5876249,5880493),405141),15586436939294),405141094843), ((((5880493,5884321),272),15587158908049),405413376550)), (((((5880493,5884321),405413),15587158908049),405413376550), ((((5884321,5887993),245),15587809662093),405658958190)),
    (((((5884321,5887993),405658),15587809662093),405658958190), ((((5887993,5891783),236),15588433498686),405894522169)), (((((5887993,5891783),405894),15588433498686),405894522169), ((((5891783,5895389),243),15589076974443),406137646132)), (((((5891783,5895389),406137),15589076974443),406137646132), ((((5895389,5899171),231),15589688826060),406368957402)), (((((5895389,5899171),406368),15589688826060),406368957402), ((((5899171,5902783),243),15590330138689),406611548656)),
    (((((5899171,5902783),406611),15590330138689),406611548656), ((((5902783,5906441),232),15590942240740),406843226178)), (((((5902783,5906441),406843),15590942240740),406843226178), ((((5906441,5910029),234),15591561756489),407077844921)), (((((5906441,5910029),407077),15591561756489),407077844921), ((((5910029,5913373),230),15592169044473),407307964914)), (((((5910029,5913373),407307),15592169044473),407307964914), ((((5913373,5916613),215),15592734702326),407522427654)),
    (((((5913373,5916613),407522),15592734702326),407522427654), ((((5916613,5919787),208),15593282462922),407730213082)), (((((5916613,5919787),407730),15593282462922),407730213082), ((((5919787,5922841),203),15593818774653),407933758768)), (((((5919787,5922841),407933),15593818774653),407933758768), ((((5922841,5925839),196),15594334538566),408129602358)), (((((5922841,5925839),408129),15594334538566),408129602358), ((((5925839,5928919),192),15594840586509),408321848543))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((5572979,5575783),385650),15533448046396),385650937373), true)) = (((((5925839,5928919),408321),15594840586509),408321848543), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 5572979 5575783 385650 15533448046396 385650937373 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 5575783 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk35 :
    (2 ≤ 5925839 ∧ 0 < 15594840586509 ∧ 5925839 ≤ 5928919 ∧ 408321 = ((Finset.range 5928919).filter Nat.Prime).card ∧ Real.log (5925839:ℝ) ≤ (15594840586509:ℝ)/1000000000000 ∧ (408321848543:ℝ)/1000000 ≤ liPV (5925839:ℝ) ∧ 408321 * 1000000 + 1 ≤ 408321848543) →
    (∀ p : ℕ, 10201 ≤ p → p < 5928919 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 6275233 ∧ 0 < 15652128922098 ∧ 6275233 ≤ 6279041 ∧ 430684 = ((Finset.range 6279041).filter Nat.Prime).card ∧ Real.log (6275233:ℝ) ≤ (15652128922098:ℝ)/1000000000000 ∧ (430684866606:ℝ)/1000000 ≤ liPV (6275233:ℝ) ∧ 430684 * 1000000 + 1 ≤ 430684866606)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 6279041 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((5925839,5928919),408321),15594840586509),408321848543), ((((5928919,5932061),198),15595360209108),408519346468)), (((((5928919,5932061),408519),15595360209108),408519346468), ((((5932061,5935051),201),15595890013573),408720813222)), (((((5932061,5935051),408720),15595890013573),408720813222), ((((5935051,5938007),192),15596393927259),408912527299)), (((((5935051,5938007),408912),15596393927259),408912527299), ((((5938007,5941003),190),15596891861333),409102055262)),
    (((((5938007,5941003),409102),15596891861333),409102055262), ((((5941003,5943887),192),15597396280485),409294141707)), (((((5941003,5943887),409294),15597396280485),409294141707), ((((5943887,5946893),185),15597881602615),409479041484)), (((((5943887,5946893),409479),15597881602615),409479041484), ((((5946893,5949971),192),15598387204447),409671756836)), (((((5946893,5949971),409671),15598387204447),409671756836), ((((5949971,5952983),198),15598904651747),409869081654)),
    (((((5949971,5952983),409869),15598904651747),409869081654), ((((5952983,5956037),193),15599410744617),410062169000)), (((((5952983,5956037),410062),15599410744617),410062169000), ((((5956037,5959199),195),15599923633180),410257942405)), (((((5956037,5959199),410257),15599923633180),410257942405), ((((5959199,5962259),203),15600454382228),410460632254)), (((((5959199,5962259),410460),15600454382228),410460632254), ((((5962259,5965409),196),15600967742268),410656777157)),
    (((((5962259,5965409),410656),15600967742268),410656777157), ((((5965409,5968621),202),15601495925997),410858684288)), (((((5965409,5968621),410858),15601495925997),410858684288), ((((5968621,5971877),206),15602034218608),411064558428)), (((((5968621,5971877),411064),15602034218608),411064558428), ((((5971877,5975267),209),15602579589511),411273245514)), (((((5971877,5975267),411273),15602579589511),411273245514), ((((5975267,5978653),217),15603147089175),411490513325)),
    (((((5975267,5978653),411490),15603147089175),411490513325), ((((5978653,5982191),217),15603713597919),411707516887)), (((((5978653,5982191),411707),15603713597919),411707516887), ((((5982191,5985659),227),15604305194986),411934253482)), (((((5982191,5985659),411934),15604305194986),411934253482), ((((5985659,5988989),222),15604884747722),412156495710)), (((((5985659,5988989),412156),15604884747722),412156495710), ((((5988989,5992247),213),15605440922750),412369886624)),
    (((((5988989,5992247),412369),15605440922750),412369886624), ((((5992247,5995699),209),15605984773166),412578656322)), (((((5992247,5995699),412578),15605984773166),412578656322), ((((5995699,5999303),221),15606560685020),412799849429)), (((((5995699,5999303),412799),15606560685020),412799849429), ((((5999303,6002869),231),15607161601988),413030773503)), (((((5999303,6002869),413030),15607161601988),413030773503), ((((6002869,6006361),229),15607755827785),413259254002)),
    (((((6002869,6006361),413259),15607755827785),413259254002), ((((6006361,6009613),223),15608337380492),413482984751)), (((((6006361,6009613),413482),15608337380492),413482984751), ((((6009613,6012857),209),15608878659974),413691331322)), (((((6009613,6012857),413691),15608878659974),413691331322), ((((6012857,6016063),208),15609418316149),413899158159)), (((((6012857,6016063),413899),15609418316149),413899158159), ((((6016063,6019367),205),15609951364849),414104543469)),
    (((((6016063,6019367),414104),15609951364849),414104543469), ((((6019367,6022651),212),15610500410474),414316199596)), (((((6019367,6022651),414316),15610500410474),414316199596), ((((6022651,6025697),210),15611045834022),414526567137)), (((((6022651,6025697),414526),15611045834022),414526567137), ((((6025697,6028511),195),15611551463520),414721682228)), (((((6025697,6028511),414721),15611551463520),414721682228), ((((6028511,6031409),180),15612018354428),414901930674)),
    (((((6028511,6031409),414901),15612018354428),414901930674), ((((6031409,6034687),186),15612498954642),415087554038)), (((((6031409,6034687),415087),15612498954642),415087554038), ((((6034687,6038113),210),15613042295270),415297510364)), (((((6034687,6038113),415297),15613042295270),415297510364), ((((6038113,6041573),219),15613609852109),415516938303)), (((((6038113,6041573),415516),15613609852109),415516938303), ((((6041573,6045037),222),15614182714699),415738535776)),
    (((((6041573,6045037),415738),15614182714699),415738535776), ((((6045037,6048709),222),15614755911005),415960381289)), (((((6045037,6048709),415960),15614755911005),415960381289), ((((6048709,6052181),235),15615363167040),416195538891)), (((((6048709,6052181),416195),15615363167040),416195538891), ((((6052181,6055669),222),15615937009147),416417879936)), (((((6052181,6055669),416417),15615937009147),416417879936), ((((6055669,6059003),224),15616513164303),416641237370)),
    (((((6055669,6059003),416641),15616513164303),416641237370), ((((6059003,6062543),213),15617063571296),416854725565)), (((((6059003,6062543),416854),15617063571296),416854725565), ((((6062543,6066163),227),15617647655226),417081396459)), (((((6062543,6066163),417081),15617647655226),417081396459), ((((6066163,6069871),232),15618244586196),417313181095)), (((((6066163,6069871),417313),15618244586196),417313181095), ((((6069871,6073423),237),15618855658994),417550591093)),
    (((((6069871,6073423),417550),15618855658994),417550591093), ((((6073423,6076883),228),15619440673260),417778004260)), (((((6073423,6076883),417778),15619440673260),417778004260), ((((6076883,6080443),221),15620010206258),417999519034)), (((((6076883,6080443),417999),15620010206258),417999519034), ((((6080443,6084037),228),15620595861378),418227427542)), (((((6080443,6084037),418227),15620595861378),418227427542), ((((6084037,6087929),230),15621186762118),418457504039)),
    (((((6084037,6087929),418457),15621186762118),418457504039), ((((6087929,6091663),249),15621826264421),418706647740)), (((((6087929,6091663),418706),15621826264421),418706647740), ((((6091663,6095497),239),15622439421270),418945667597)), (((((6091663,6095497),418945),15622439421270),418945667597), ((((6095497,6099161),246),15623068608076),419191078870)), (((((6095497,6099161),419191),15623068608076),419191078870), ((((6099161,6102703),234),15623669526957),419425599346)),
    (((((6099161,6102703),419425),15623669526957),419425599346), ((((6102703,6106223),227),15624250094010),419652302435)), (((((6102703,6106223),419652),15624250094010),419652302435), ((((6106223,6109723),225),15624826721325),419877589088)), (((((6106223,6109723),419877),15624826721325),419877589088), ((((6109723,6113189),224),15625399742867),420101587462)), (((((6109723,6113189),420101),15625399742867),420101587462), ((((6113189,6116687),222),15625966874513),420323401759)),
    (((((6113189,6116687),420323),15625966874513),420323401759), ((((6116687,6120203),224),15626538916307),420547255806)), (((((6116687,6120203),420547),15626538916307),420547255806), ((((6120203,6123739),225),15627113572140),420772253506)), (((((6120203,6123739),420772),15627113572140),420772253506), ((((6123739,6127399),226),15627691163917),420998522714)), (((((6123739,6127399),420998),15627691163917),420998522714), ((((6127399,6130973),234),15628288659451),421232717897)),
    (((((6127399,6130973),421232),15628288659451),421232717897), ((((6130973,6134699),229),15628871771158),421461401495)), (((((6130973,6134699),421461),15628871771158),421461401495), ((((6134699,6138383),238),15629479320443),421699801783)), (((((6134699,6138383),421699),15629479320443),421699801783), ((((6138383,6141893),236),15630079658666),421935505681)), (((((6138383,6141893),421935),15630079658666),421935505681), ((((6141893,6145583),225),15630651307073),422160068565)),
    (((((6141893,6145583),422160),15630651307073),422160068565), ((((6145583,6149287),236),15631251918642),422396138642)), (((((6145583,6149287),422396),15631251918642),422396138642), ((((6149287,6152801),237),15631854446383),422633095259)), (((((6149287,6152801),422633),15631854446383),422633095259), ((((6152801,6156317),224),15632425731535),422857888533)), (((((6152801,6156317),422857),15632425731535),422857888533), ((((6156317,6159827),225),15632997015376),423082801529)),
    (((((6156317,6159827),423082),15632997015376),423082801529), ((((6159827,6163361),225),15633566998985),423307322519)), (((((6159827,6163361),423307),15633566998985),423307322519), ((((6163361,6166877),226),15634140551885),423533370428)), (((((6163361,6166877),423533),15634140551885),423533370428), ((((6166877,6170119),225),15634710857195),423758258762)), (((((6166877,6170119),423758),15634710857195),423758258762), ((((6170119,6173459),207),15635236430857),423965614402)),
    (((((6170119,6173459),423965),15635236430857),423965614402), ((((6173459,6176839),214),15635777602969),424179230753)), (((((6173459,6176839),424179),15635777602969),424179230753), ((((6176839,6180203),216),15636324958198),424395397859)), (((((6176839,6180203),424395),15636324958198),424395397859), ((((6180203,6183917),215),15636869425085),424610534178)), (((((6180203,6183917),424610),15636869425085),424610534178), ((((6183917,6187633),238),15637470195722),424848045185)),
    (((((6183917,6187633),424848),15637470195722),424848045185), ((((6187633,6191491),237),15638070928875),425085674963)), (((((6187633,6191491),425085),15638070928875),425085674963), ((((6191491,6195353),247),15638694236329),425332375664)), (((((6191491,6195353),425332),15638694236329),425332375664), ((((6195353,6198917),247),15639317801159),425579322302)), (((((6195353,6198917),425579),15639317801159),425579322302), ((((6198917,6202447),228),15639892905640),425807205287)),
    (((((6198917,6202447),425807),15639892905640),425807205287), ((((6202447,6205879),225),15640462197873),426032906047)), (((((6202447,6205879),426032),15640462197873),426032906047), ((((6205879,6209461),220),15641015374844),426252333019)), (((((6205879,6209461),426252),15641015374844),426252333019), ((((6209461,6213149),229),15641592402957),426481342057)), (((((6209461,6213149),426481),15641592402957),426481342057), ((((6213149,6216929),236),15642186159039),426717119199)),
    (((((6213149,6216929),426717),15642186159039),426717119199), ((((6216929,6220937),241),15642794361196),426958768699)), (((((6216929,6220937),426958),15642794361196),426958768699), ((((6220937,6224791),256),15643438844767),427214983624)), (((((6220937,6224791),427214),15643438844767),427214983624), ((((6224791,6228721),247),15644058173766),427461344012)), (((((6224791,6228721),427461),15644058173766),427461344012), ((((6228721,6232753),251),15644689321050),427712552530)),
    (((((6228721,6232753),427712),15644689321050),427712552530), ((((6232753,6236623),258),15645336435533),427970270435)), (((((6232753,6236623),427970),15645336435533),427970270435), ((((6236623,6240499),247),15645957156271),428217623581)), (((((6236623,6240499),428217),15645957156271),428217623581), ((((6240499,6244471),248),15646578453415),428465350387)), (((((6240499,6244471),428465),15646578453415),428465350387), ((((6244471,6248563),254),15647214738507),428719202640)),
    (((((6244471,6248563),428719),15647214738507),428719202640), ((((6248563,6252469),261),15647869823598),428980713354)), (((((6248563,6252469),428980),15647869823598),428980713354), ((((6252469,6256421),250),15648494732027),429230327008)), (((((6252469,6256421),429230),15648494732027),429230327008), ((((6256421,6260273),252),15649126602663),429482870159)), (((((6256421,6260273),429482),15649126602663),429482870159), ((((6260273,6264023),247),15649742100674),429729013238)),
    (((((6260273,6264023),429729),15649742100674),429729013238), ((((6264023,6267841),239),15650340936748),429968629213)), (((((6264023,6267841),429968),15650340936748),429968629213), ((((6267841,6271561),244),15650950263521),430212580808)), (((((6267841,6271561),430212),15650950263521),430212580808), ((((6271561,6275233),238),15651543593270),430450261548)), (((((6271561,6275233),430450),15651543593270),430450261548), ((((6275233,6279041),234),15652128922098),430684866606))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((5925839,5928919),408321),15594840586509),408321848543), true)) = (((((6275233,6279041),430684),15652128922098),430684866606), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 5925839 5928919 408321 15594840586509 408321848543 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 5928919 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk36 :
    (2 ≤ 6275233 ∧ 0 < 15652128922098 ∧ 6275233 ≤ 6279041 ∧ 430684 = ((Finset.range 6279041).filter Nat.Prime).card ∧ Real.log (6275233:ℝ) ≤ (15652128922098:ℝ)/1000000000000 ∧ (430684866606:ℝ)/1000000 ≤ liPV (6275233:ℝ) ∧ 430684 * 1000000 + 1 ≤ 430684866606) →
    (∀ p : ℕ, 10201 ≤ p → p < 6279041 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 6643249 ∧ 0 < 15709119457499 ∧ 6643249 ≤ 6646973 ∧ 454153 = ((Finset.range 6646973).filter Nat.Prime).card ∧ Real.log (6643249:ℝ) ≤ (15709119457499:ℝ)/1000000000000 ∧ (454153961007:ℝ)/1000000 ≤ liPV (6643249:ℝ) ∧ 454153 * 1000000 + 1 ≤ 454153961007)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 6646973 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((6275233,6279041),430684),15652128922098),430684866606), ((((6279041,6282547),244),15652735568110),430928151477)), (((((6279041,6282547),430928),15652735568110),430928151477), ((((6282547,6285973),224),15653293777805),431152133887)), (((((6282547,6285973),431152),15653293777805),431152133887), ((((6285973,6289411),218),15653838949407),431370997747)), (((((6285973,6289411),431370),15653838949407),431370997747), ((((6289411,6292831),220),15654385731930),431590620545)),
    (((((6289411,6292831),431590),15654385731930),431590620545), ((((6292831,6296117),219),15654929355251),431809085877)), (((((6292831,6296117),431809),15654929355251),431809085877), ((((6296117,6299131),209),15655451400474),432018984312)), (((((6296117,6299131),432018),15655451400474),432018984312), ((((6299131,6302047),193),15655929993681),432211502165)), (((((6299131,6302047),432211),15655929993681),432211502165), ((((6302047,6304853),186),15656392807564),432397754714)),
    (((((6302047,6304853),432397),15656392807564),432397754714), ((((6304853,6307621),179),15656837960624),432576976078)), (((((6304853,6307621),432576),15656837960624),432576976078), ((((6307621,6310483),177),15657276891171),432753765362)), (((((6307621,6310483),432753),15657276891171),432753765362), ((((6310483,6313493),183),15657730525102),432936553118)), (((((6310483,6313493),432936),15657730525102),432936553118), ((((6313493,6316589),192),15658207395474),433128787499)),
    (((((6313493,6316589),433128),15658207395474),433128787499), ((((6316589,6319591),198),15658697653585),433326508184)), (((((6316589,6319591),433326),15658697653585),433326508184), ((((6319591,6322637),192),15659172797191),433518219812)), (((((6319591,6322637),433518),15659172797191),433518219812), ((((6322637,6325511),194),15659654674289),433712735393)), (((((6322637,6325511),433712),15659654674289),433712735393), ((((6325511,6328327),184),15660109128184),433896261679)),
    (((((6325511,6328327),433896),15660109128184),433896261679), ((((6328327,6331043),180),15660554210547),434076079069)), (((((6328327,6331043),434076),15660554210547),434076079069), ((((6331043,6333907),173),15660983299838),434249506058)), (((((6331043,6333907),434249),15660983299838),434249506058), ((((6333907,6336721),183),15661435571668),434432378267)), (((((6333907,6336721),434432),15661435571668),434432378267), ((((6336721,6339611),180),15661879748556),434612052732)),
    (((((6336721,6339611),434612),15661879748556),434612052732), ((((6339611,6342527),184),15662335716427),434796574510)), (((((6339611,6342527),434796),15662335716427),434796574510), ((((6342527,6345457),186),15662795575807),434982750902)), (((((6342527,6345457),434982),15662795575807),434982750902), ((((6345457,6348647),187),15663257430119),435169815641)), (((((6345457,6348647),435169),15663257430119),435169815641), ((((6348647,6351673),204),15663760025667),435373473711)),
    (((((6348647,6351673),435373),15663760025667),435373473711), ((((6351673,6354709),193),15664236549104),435566655548)), (((((6351673,6354709),435566),15664236549104),435566655548), ((((6354709,6357787),194),15664714419212),435760469887)), (((((6354709,6357787),435760),15664714419212),435760469887), ((((6357787,6360847),196),15665198667163),435956959418)), (((((6357787,6360847),435956),15665198667163),435956959418), ((((6360847,6364117),196),15665679850924),436152293868)),
    (((((6360847,6364117),436152),15665679850924),436152293868), ((((6364117,6367187),209),15666193801310),436361026994)), (((((6364117,6367187),436361),15666193801310),436361026994), ((((6367187,6370487),195),15666676077135),436556987337)), (((((6367187,6370487),436556),15666676077135),436556987337), ((((6370487,6373973),211),15667194225124),436767622023)), (((((6370487,6373973),436767),15667194225124),436767622023), ((((6373973,6377621),223),15667741286372),436990121282)),
    (((((6373973,6377621),436990),15667741286372),436990121282), ((((6377621,6381371),232),15668313450152),437222952121)), (((((6377621,6381371),437222),15668313450152),437222952121), ((((6381371,6385061),240),15668901270901),437462284173)), (((((6381371,6385061),437462),15668901270901),437462284173), ((((6385061,6389083),235),15669479349430),437697778151)), (((((6385061,6389083),437697),15669479349430),437697778151), ((((6389083,6393091),257),15670109058966),437954450313)),
    (((((6389083,6393091),437954),15670109058966),437954450313), ((((6393091,6397033),256),15670736182355),438210218779)), (((((6393091,6397033),438210),15670736182355),438210218779), ((((6397033,6400951),251),15671352595477),438461765508)), (((((6397033,6400951),438461),15671352595477),438461765508), ((((6400951,6404771),250),15671964879432),438711770949)), (((((6400951,6404771),438711),15671964879432),438711770949), ((((6404771,6408691),244),15672561487749),438955513662)),
    (((((6404771,6408691),438955),15672561487749),438955513662), ((((6408691,6412589),250),15673173344269),439205627432)), (((((6408691,6412589),439205),15673173344269),439205627432), ((((6412589,6416537),249),15673781395903),439454327823)), (((((6412589,6416537),439454),15673781395903),439454327823), ((((6416537,6420451),252),15674396870431),439706208485)), (((((6416537,6420451),439706),15674396870431),439706208485), ((((6420451,6424343),249),15675006670819),439955910202)),
    (((((6420451,6424343),439955),15675006670819),439955910202), ((((6424343,6428141),249),15675612675108),440204198755)), (((((6424343,6428141),440204),15675612675108),440204198755), ((((6428141,6432071),242),15676203689284),440446481365)), (((((6428141,6432071),440446),15676203689284),440446481365), ((((6432071,6436153),251),15676814876741),440697174927)), (((((6432071,6436153),440697),15676814876741),440697174927), ((((6436153,6440429),260),15677449307747),440957554180)),
    (((((6436153,6440429),440957),15677449307747),440957554180), ((((6440429,6444653),273),15678113459176),441230296849)), (((((6440429,6444653),441230),15678113459176),441230296849), ((((6444653,6448913),269),15678769101129),441499711383)), (((((6444653,6448913),441499),15678769101129),441499711383), ((((6448913,6453023),272),15679429895849),441771410657)), (((((6448913,6453023),441771),15679429895849),441771410657), ((((6453023,6456949),262),15680067009558),442033532206)),
    (((((6453023,6456949),442033),15680067009558),442033532206), ((((6456949,6461041),250),15680675221587),442283908930)), (((((6456949,6461041),442283),15680675221587),442283908930), ((((6461041,6465077),261),15681308756703),442544861805)), (((((6461041,6465077),442544),15681308756703),442544861805), ((((6465077,6469159),258),15681933228821),442802233154)), (((((6465077,6469159),442802),15681933228821),442802233154), ((((6469159,6473347),260),15682564421904),443062527452)),
    (((((6469159,6473347),443062),15682564421904),443062527452), ((((6473347,6477463),267),15683211591804),443329570100)), (((((6473347,6477463),443329),15683211591804),443329570100), ((((6477463,6481789),263),15683847227745),443592011024)), (((((6477463,6481789),443592),15683847227745),443592011024), ((((6481789,6486041),275),15684514858897),443867830331)), (((((6481789,6486041),443867),15684514858897),443867830331), ((((6486041,6490307),271),15685170635563),444138920071)),
    (((((6486041,6490307),444138),15685170635563),444138920071), ((((6490307,6494641),272),15685828139533),444410891007)), (((((6490307,6494641),444410),15685828139533),444410891007), ((((6494641,6498853),277),15686495681701),444687185487)), (((((6494641,6498853),444687),15686495681701),444687185487), ((((6498853,6502817),268),15687144006187),444955691149)), (((((6498853,6502817),444955),15687144006187),444955691149), ((((6502817,6507031),253),15687753774030),445208377228)),
    (((((6502817,6507031),445208),15687753774030),445208377228), ((((6507031,6511121),268),15688401591000),445476988847)), (((((6507031,6511121),445476),15688401591000),445476988847), ((((6511121,6515329),261),15689029944417),445737685771)), (((((6511121,6515329),445737),15689029944417),445737685771), ((((6515329,6519397),268),15689676014552),446005893131)), (((((6515329,6519397),446005),15689676014552),446005893131), ((((6519397,6523607),260),15690300193402),446265166747)),
    (((((6519397,6523607),446265),15690300193402),446265166747), ((((6523607,6527803),268),15690945750232),446533479863)), (((((6523607,6527803),446533),15690945750232),446533479863), ((((6527803,6531709),267),15691588745917),446800889747)), (((((6527803,6531709),446800),15691588745917),446800889747), ((((6531709,6535927),249),15692186930616),447049808169)), (((((6531709,6535927),447049),15692186930616),447049808169), ((((6535927,6540103),269),15692832494995),447318598823)),
    (((((6535927,6540103),447318),15692832494995),447318598823), ((((6540103,6544177),266),15693471220992),447584702152)), (((((6540103,6544177),447584),15693471220992),447584702152), ((((6544177,6548177),260),15694093953025),447844295397)), (((((6544177,6548177),447844),15694093953025),447844295397), ((((6548177,6552349),255),15694704996713),448099163381)), (((((6548177,6552349),448099),15694704996713),448099163381), ((((6552349,6556607),265),15695341917727),448364980120)),
    (((((6552349,6556607),448364),15695341917727),448364980120), ((((6556607,6560651),272),15695991549957),448636265183)), (((((6556607,6560651),448636),15695991549957),448636265183), ((((6560651,6564661),257),15696608142257),448893905518)), (((((6560651,6564661),448893),15696608142257),448893905518), ((((6564661,6568669),256),15697219175371),449149369747)), (((((6564661,6568669),449149),15697219175371),449149369747), ((((6568669,6572729),255),15697829530876),449404696629)),
    (((((6568669,6572729),449404),15697829530876),449404696629), ((((6572729,6576631),259),15698447425584),449663326017)), (((((6572729,6576631),449663),15698447425584),449663326017), ((((6576631,6580663),248),15699040914564),449911880928)), (((((6576631,6580663),449911),15699040914564),449911880928), ((((6580663,6584311),257),15699653806567),450168706888)), (((((6580663,6584311),450168),15699653806567),450168706888), ((((6584311,6587951),233),15700208004411),450401064596)),
    (((((6584311,6587951),450401),15700208004411),450401064596), ((((6587951,6591749),231),15700760680952),450632904575)), (((((6587951,6591749),450632),15700760680952),450632904575), ((((6591749,6595559),242),15701337021857),450874799240)), (((((6591749,6595559),450874),15701337021857),450874799240), ((((6595559,6599363),243),15701914850193),451117449267)), (((((6595559,6599363),451117),15701914850193),451117449267), ((((6599363,6603137),242),15702491435658),451359708262)),
    (((((6599363,6603137),451359),15702491435658),451359708262), ((((6603137,6606749),241),15703063145579),451600047909)), (((((6603137,6606749),451600),15703063145579),451600047909), ((((6606749,6610441),230),15703610008754),451830062718)), (((((6606749,6610441),451830),15703610008754),451830062718), ((((6610441,6613987),235),15704168675173),452065163710)), (((((6610441,6613987),452065),15704168675173),452065163710), ((((6613987,6617407),225),15704704955471),452290959770)),
    (((((6613987,6617407),452290),15704704955471),452290959770), ((((6617407,6620777),218),15705221907817),452508725318)), (((((6617407,6620777),452508),15705221907817),452508725318), ((((6620777,6624469),215),15705731041106),452723300149)), (((((6620777,6624469),452723),15705731041106),452723300149), ((((6624469,6628103),235),15706288524162),452958369400)), (((((6624469,6628103),452958),15706288524162),452958369400), ((((6628103,6631733),231),15706836946023),453189737652)),
    (((((6628103,6631733),453189),15706836946023),453189737652), ((((6631733,6635597),231),15707384464122),453420843170)), (((((6631733,6635597),453420),15707384464122),453420843170), ((((6635597,6639511),246),15707966947579),453666837550)), (((((6635597,6639511),453666),15707966947579),453666837550), ((((6639511,6643249),250),15708556622650),453916005791)), (((((6639511,6643249),453916),15708556622650),453916005791), ((((6643249,6646973),237),15709119457499),454153961007))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((6275233,6279041),430684),15652128922098),430684866606), true)) = (((((6643249,6646973),454153),15709119457499),454153961007), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 6275233 6279041 430684 15652128922098 430684866606 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 6279041 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk37 :
    (2 ≤ 6643249 ∧ 0 < 15709119457499 ∧ 6643249 ≤ 6646973 ∧ 454153 = ((Finset.range 6646973).filter Nat.Prime).card ∧ Real.log (6643249:ℝ) ≤ (15709119457499:ℝ)/1000000000000 ∧ (454153961007:ℝ)/1000000 ≤ liPV (6643249:ℝ) ∧ 454153 * 1000000 + 1 ≤ 454153961007) →
    (∀ p : ℕ, 10201 ≤ p → p < 6646973 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 6991799 ∧ 0 < 15760256197409 ∧ 6991799 ≤ 6994693 ∧ 476305 = ((Finset.range 6994693).filter Nat.Prime).card ∧ Real.log (6991799:ℝ) ≤ (15760256197409:ℝ)/1000000000000 ∧ (476305368153:ℝ)/1000000 ≤ liPV (6991799:ℝ) ∧ 476305 * 1000000 + 1 ≤ 476305368153)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 6994693 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((6643249,6646973),454153),15709119457499),454153961007), ((((6646973,6650911),238),15709679869523),454391016530)), (((((6646973,6650911),454391),15709679869523),454391016530), ((((6650911,6654919),250),15710272144223),454641685274)), (((((6650911,6654919),454641),15710272144223),454641685274), ((((6654919,6659077),255),15710874586931),454896800085)), (((((6654919,6659077),454896),15710874586931),454896800085), ((((6659077,6663193),265),15711499192819),455161452271)),
    (((((6659077,6663193),455161),15711499192819),455161452271), ((((6663193,6667327),262),15712117105553),455423420843)), (((((6663193,6667327),455423),15712117105553),455423420843), ((((6667327,6671503),263),15712737336443),455686524684)), (((((6667327,6671503),455686),15712737336443),455686524684), ((((6671503,6675587),266),15713363478338),455952291027)), (((((6671503,6675587),455952),15713363478338),455952291027), ((((6675587,6679747),260),15713975446960),456212192125)),
    (((((6675587,6679747),456212),15713975446960),456212192125), ((((6679747,6684023),264),15714598419047),456476919374)), (((((6679747,6684023),456476),15714598419047),456476919374), ((((6684023,6688499),273),15715238358249),456749017507)), (((((6684023,6688499),456749),15715238358249),456749017507), ((((6688499,6692759),284),15715907790713),457033830534)), (((((6688499,6692759),457033),15715907790713),457033830534), ((((6692759,6697087),271),15716544502172),457304887969)),
    (((((6692759,6697087),457304),15716544502172),457304887969), ((((6697087,6701323),276),15717190962208),457580260901)), (((((6697087,6701323),457580),15717190962208),457580260901), ((((6701323,6705553),269),15717823276065),457849769285)), (((((6701323,6705553),457849),15717823276065),457849769285), ((((6705553,6709529),269),15718454295573),458118885114)), (((((6705553,6709529),458118),15718454295573),458118885114), ((((6709529,6713533),253),15719047061257),458371831422)),
    (((((6709529,6713533),458371),15719047061257),458371831422), ((((6713533,6717341),255),15719643646467),458626549406)), (((((6713533,6717341),458626),15719643646467),458626549406), ((((6717341,6721237),242),15720210698189),458868789711)), (((((6717341,6721237),458868),15720210698189),458868789711), ((((6721237,6724981),248),15720790521459),459116618966)), (((((6721237,6724981),459116),15720790521459),459116618966), ((((6724981,6728713),238),15721347406690),459354770708)),
    (((((6724981,6728713),459354),15721347406690),459354770708), ((((6728713,6732541),238),15721902198572),459592150750)), (((((6728713,6732541),459592),15721902198572),459592150750), ((((6732541,6736253),243),15722470942036),459835628331)), (((((6732541,6736253),459835),15722470942036),459835628331), ((((6736253,6740089),236),15723022142107),460071719395)), (((((6736253,6740089),460071),15723022142107),460071719395), ((((6740089,6744071),244),15723591436076),460315688428)),
    (((((6740089,6744071),460315),15723591436076),460315688428), ((((6744071,6747779),253),15724182055013),460568933699)), (((((6744071,6747779),460568),15724182055013),460568933699), ((((6747779,6751513),236),15724731720197),460804744702)), (((((6747779,6751513),460804),15724731720197),460804744702), ((((6751513,6755149),238),15725284934411),461042200853)), (((((6751513,6755149),461042),15725284934411),461042200853), ((((6755149,6758723),231),15725823335401),461273416868)),
    (((((6755149,6758723),461273),15725823335401),461273416868), ((((6758723,6762149),227),15726352273383),461500682543)), (((((6758723,6762149),461500),15726352273383),461500682543), ((((6762149,6765617),218),15726859045444),461718529931)), (((((6762149,6765617),461718),15726859045444),461718529931), ((((6765617,6769283),221),15727371768696),461939040805)), (((((6765617,6769283),461939),15727371768696),461939040805), ((((6769283,6772981),233),15727913479399),462172133586)),
    (((((6769283,6772981),462172),15727913479399),462172133586), ((((6772981,6776713),235),15728459621477),462407252870)), (((((6772981,6776713),462407),15728459621477),462407252870), ((((6776713,6780383),237),15729010482641),462644525603)), (((((6776713,6780383),462644),15729010482641),462644525603), ((((6780383,6784081),233),15729551896540),462877848405)), (((((6780383,6784081),462877),15729551896540),462877848405), ((((6784081,6787867),235),15730097144786),463112943206)),
    (((((6784081,6787867),463112),15730097144786),463112943206), ((((6787867,6792083),241),15730655060291),463353624035)), (((((6787867,6792083),463353),15730655060291),463353624035), ((((6792083,6796261),268),15731275975706),463621630468)), (((((6792083,6796261),463621),15731275975706),463621630468), ((((6796261,6800231),266),15731890914530),463887210851)), (((((6796261,6800231),463887),15731890914530),463887210851), ((((6800231,6804173),252),15732474888709),464139559808)),
    (((((6800231,6804173),464139),15732474888709),464139559808), ((((6804173,6807979),251),15733054406947),464390119709)), (((((6804173,6807979),464390),15733054406947),464390119709), ((((6807979,6811813),242),15733613613178),464632026475)), (((((6807979,6811813),464632),15733613613178),464632026475), ((((6811813,6815693),243),15734176617387),464875704212)), (((((6811813,6815693),464875),15734176617387),464875704212), ((((6815693,6819383),247),15734746053954),465122296699)),
    (((((6815693,6819383),465122),15734746053954),465122296699), ((((6819383,6823057),234),15735287305077),465356805504)), (((((6819383,6823057),465356),15735287305077),465356805504), ((((6823057,6826873),234),15735825918419),465590289457)), (((((6823057,6826873),465590),15735825918419),465590289457), ((((6826873,6830627),242),15736385042182),465832789100)), (((((6826873,6830627),465832),15736385042182),465832789100), ((((6830627,6834371),239),15736934776775),466071340354)),
    (((((6830627,6834371),466071),15736934776775),466071340354), ((((6834371,6838151),238),15737482746135),466309247852)), (((((6834371,6838151),466309),15737482746135),466309247852), ((((6838151,6842113),240),15738035679984),466549434521)), (((((6838151,6842113),466549),15738035679984),466549434521), ((((6842113,6845821),252),15738614908590),466801176678)), (((((6842113,6845821),466801),15738614908590),466801176678), ((((6845821,6849683),235),15739156699645),467036771497)),
    (((((6845821,6849683),467036),15739156699645),467036771497), ((((6849683,6853523),246),15739720680366),467282142379)), (((((6849683,6853523),467282),15739720680366),467282142379), ((((6853523,6857063),244),15740281133170),467526106784)), (((((6853523,6857063),467526),15740281133170),467526106784), ((((6857063,6860591),225),15740797522490),467751003777)), (((((6857063,6860591),467751),15740797522490),467751003777), ((((6860591,6863861),224),15741311896171),467975131069)),
    (((((6860591,6863861),467975),15741311896171),467975131069), ((((6863861,6866969),207),15741788417940),468182861561)), (((((6863861,6866969),468182),15741788417940),468182861561), ((((6866969,6870041),198),15742241121828),468380294991)), (((((6866969,6870041),468380),15742241121828),468380294991), ((((6870041,6873257),195),15742688380738),468575435969)), (((((6870041,6873257),468575),15742688380738),468575435969), ((((6873257,6876377),204),15743156390683),468779718242)),
    (((((6873257,6876377),468779),15743156390683),468779718242), ((((6876377,6879533),198),15743610220954),468977896734)), (((((6876377,6879533),468977),15743610220954),468977896734), ((((6879533,6882653),201),15744069078284),469178356091)), (((((6879533,6882653),469178),15744069078284),469178356091), ((((6882653,6885583),198),15744522494633),469376523098)), (((((6882653,6885583),469376),15744522494633),469376523098), ((((6885583,6888667),186),15744948111982),469562617047)),
    (((((6885583,6888667),469562),15744948111982),469562617047), ((((6888667,6891617),196),15745395904067),469758486610)), (((((6888667,6891617),469758),15745395904067),469758486610), ((((6891617,6894619),187),15745824052000),469945840417)), (((((6891617,6894619),469945),15745824052000),469945840417), ((((6894619,6897599),191),15746259558843),470136491503)), (((((6894619,6897599),470136),15746259558843),470136491503), ((((6897599,6900727),189),15746691686592),470325740198)),
    (((((6897599,6900727),470325),15746691686592),470325740198), ((((6900727,6903977),199),15747145074933),470524382236)), (((((6900727,6903977),470524),15747145074933),470524382236), ((((6903977,6907039),206),15747615928936),470730765765)), (((((6903977,6907039),470730),15747615928936),470730765765), ((((6907039,6910133),195),15748059343101),470925205156)), (((((6907039,6910133),470925),15748059343101),470925205156), ((((6910133,6913301),196),15748507191628),471121671013)),
    (((((6910133,6913301),471121),15748507191628),471121671013), ((((6913301,6916561),201),15748965543737),471322830007)), (((((6913301,6916561),471322),15748965543737),471322830007), ((((6916561,6919547),207),15749436987352),471529824629)), (((((6916561,6919547),471529),15749436987352),471529824629), ((((6919547,6922633),190),15749868611629),471719416108)), (((((6919547,6922633),471719),15749868611629),471719416108), ((((6922633,6925781),196),15750314495162),471915351475)),
    (((((6922633,6925781),471915),15750314495162),471915351475), ((((6925781,6929099),200),15750769132071),472115217613)), (((((6925781,6929099),472115),15750769132071),472115217613), ((((6929099,6932377),210),15751248096894),472325870787)), (((((6929099,6932377),472325),15751248096894),472325870787), ((((6932377,6935407),208),15751721062410),472533978153)), (((((6932377,6935407),472533),15751721062410),472533978153), ((((6935407,6938381),193),15752158046438),472726335415)),
    (((((6935407,6938381),472726),15752158046438),472726335415), ((((6938381,6941419),189),15752586768580),472915132371)), (((((6938381,6941419),472915),15752586768580),472915132371), ((((6941419,6944489),192),15753024527058),473107986903)), (((((6941419,6944489),473107),15753024527058),473107986903), ((((6944489,6947539),195),15753466701968),473302867377)), (((((6944489,6947539),473302),15753466701968),473302867377), ((((6947539,6950491),194),15753905802733),473496472856)),
    (((((6947539,6950491),473496),15753905802733),473496472856), ((((6950491,6953129),187),15754330611149),473683852431)), (((((6950491,6953129),473683),15754330611149),473683852431), ((((6953129,6955639),168),15754710080675),473851296435)), (((((6953129,6955639),473851),15754710080675),473851296435), ((((6955639,6958379),159),15755071004092),474010612043)), (((((6955639,6958379),474010),15755071004092),474010612043), ((((6958379,6961169),174),15755464851512),474184522127)),
    (((((6958379,6961169),474184),15755464851512),474184522127), ((((6961169,6963941),177),15755865726605),474361601287)), (((((6961169,6963941),474361),15755865726605),474361601287), ((((6963941,6966613),176),15756263856321),474537533539)), (((((6963941,6966613),474537),15756263856321),474537533539), ((((6966613,6969359),170),15756647473519),474707114822)), (((((6966613,6969359),474707),15756647473519),474707114822), ((((6969359,6972037),174),15757041561573),474881388292)),
    (((((6969359,6972037),474881),15757041561573),474881388292), ((((6972037,6974687),170),15757425741184),475051341980)), (((((6972037,6974687),475051),15757425741184),475051341980), ((((6974687,6977317),168),15757805758748),475219514628)), (((((6974687,6977317),475219),15757805758748),475219514628), ((((6977317,6980117),167),15758182765527),475386414040)), (((((6977317,6980117),475386),15758182765527),475386414040), ((((6980117,6982957),178),15758583985414),475564097239)),
    (((((6980117,6982957),475564),15758583985414),475564097239), ((((6982957,6985961),180),15758990772637),475744314149)), (((((6982957,6985961),475744),15758990772637),475744314149), ((((6985961,6988871),190),15759420870381),475934932890)), (((((6985961,6988871),475934),15759420870381),475934932890), ((((6988871,6991799),185),15759837333356),476119581904)), (((((6988871,6991799),476119),15759837333356),476119581904), ((((6991799,6994693),186),15760256197409),476305368153))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((6643249,6646973),454153),15709119457499),454153961007), true)) = (((((6991799,6994693),476305),15760256197409),476305368153), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 6643249 6646973 454153 15709119457499 454153961007 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 6646973 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk38 :
    (2 ≤ 6991799 ∧ 0 < 15760256197409 ∧ 6991799 ≤ 6994693 ∧ 476305 = ((Finset.range 6994693).filter Nat.Prime).card ∧ Real.log (6991799:ℝ) ≤ (15760256197409:ℝ)/1000000000000 ∧ (476305368153:ℝ)/1000000 ≤ liPV (6991799:ℝ) ∧ 476305 * 1000000 + 1 ≤ 476305368153) →
    (∀ p : ℕ, 10201 ≤ p → p < 6994693 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 7253669 ∧ 0 < 15797025716576 ∧ 7253669 ≤ 7256531 ∧ 492901 = ((Finset.range 7256531).filter Nat.Prime).card ∧ Real.log (7253669:ℝ) ≤ (15797025716576:ℝ)/1000000000000 ∧ (492901743384:ℝ)/1000000 ≤ liPV (7253669:ℝ) ∧ 492901 * 1000000 + 1 ≤ 492901743384)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 7256531 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((6991799,6994693),476305),15760256197409),476305368153), ((((6994693,6997559),183),15760670025273),476488992197)), (((((6994693,6997559),476488),15760670025273),476488992197), ((((6997559,7000333),182),15761079680567),476670834893)), (((((6997559,7000333),476670),15761079680567),476670834893), ((((7000333,7003223),176),15761476025966),476846835849)), (((((7000333,7003223),476846),15761476025966),476846835849), ((((7003223,7006189),184),15761888778277),477030191908)),
    (((((7003223,7006189),477030),15761888778277),477030191908), ((((7006189,7009147),188),15762312207905),477218364796)), (((((7006189,7009147),477218),15762312207905),477218364796), ((((7009147,7012249),188),15762734316951),477406025104)), (((((7009147,7012249),477406),15762734316951),477406025104), ((((7012249,7015457),196),15763176783601),477602815608)), (((((7012249,7015457),477602),15763176783601),477602815608), ((((7015457,7018441),204),15763634164169),477806324930)),
    (((((7015457,7018441),477806),15763634164169),477806324930), ((((7018441,7021321),189),15764059420225),477995618825)), (((((7018441,7021321),477995),15764059420225),477995618825), ((((7021321,7024253),183),15764469683597),478178310505)), (((((7021321,7024253),478178),15764469683597),478178310505), ((((7024253,7027133),186),15764887181672),478364295901)), (((((7024253,7027133),478364),15764887181672),478364295901), ((((7027133,7029797),182),15765297105654),478546977990)),
    (((((7027133,7029797),478546),15765297105654),478546977990), ((((7029797,7032397),169),15765676135790),478715954694)), (((((7029797,7032397),478715),15765676135790),478715954694), ((((7032397,7034887),165),15766045921620),478880867981)), (((((7032397,7034887),478880),15766045921620),478880867981), ((((7034887,7037383),158),15766399934525),479038800542)), (((((7034887,7037383),479038),15766399934525),479038800542), ((((7037383,7039849),159),15766754674739),479197110106)),
    (((((7037383,7039849),479197),15766754674739),479197110106), ((((7039849,7042093),156),15767105027711),479353513413)), (((((7039849,7042093),479353),15767105027711),479353513413), ((((7042093,7044449),142),15767423733757),479495833597)), (((((7042093,7044449),479495),15767423733757),479495833597), ((((7044449,7046713),150),15767758237432),479645254011)), (((((7044449,7046713),479645),15767758237432),479645254011), ((((7046713,7048777),143),15768079573604),479788836686)),
    (((((7046713,7048777),479788),15768079573604),479788836686), ((((7048777,7050931),131),15768372433239),479919732829)), (((((7048777,7050931),479919),15768372433239),479919732829), ((((7050931,7053049),137),15768677971485),480056334061)), (((((7050931,7053049),480056),15768677971485),480056334061), ((((7053049,7055177),134),15768978312244),480190649684)), (((((7053049,7055177),480190),15768978312244),480190649684), ((((7055177,7057301),135),15769279980225),480325596893)),
    (((((7055177,7057301),480325),15769279980225),480325596893), ((((7057301,7059433),135),15769580990441),480460287868)), (((((7057301,7059433),480460),15769580990441),480460287868), ((((7059433,7061657),135),15769883043313),480595483569)), (((((7059433,7061657),480595),15769883043313),480595483569), ((((7061657,7064207),141),15770198033166),480736510472)), (((((7061657,7064207),480736),15770198033166),480736510472), ((((7064207,7066771),162),15770559073034),480898206018)),
    (((((7064207,7066771),480898),15770559073034),480898206018), ((((7066771,7069523),162),15770921963704),481060785573)), (((((7066771,7069523),481060),15770921963704),481060785573), ((((7069523,7072057),175),15771311316111),481235281776)), (((((7069523,7072057),481235),15771311316111),481235281776), ((((7072057,7074527),160),15771669691913),481395951433)), (((((7072057,7074527),481395),15771669691913),481395951433), ((((7074527,7077041),157),15772018892828),481552559622)),
    (((((7074527,7077041),481552),15772018892828),481552559622), ((((7077041,7079417),159),15772374189151),481711954033)), (((((7077041,7079417),481711),15772374189151),481711954033), ((((7079417,7081903),151),15772709866343),481862595570)), (((((7079417,7081903),481862),15772709866343),481862595570), ((((7081903,7084417),158),15773060963562),482020207821)), (((((7081903,7084417),482020),15773060963562),482020207821), ((((7084417,7086889),159),15773415889900),482179591703)),
    (((((7084417,7086889),482179),15773415889900),482179591703), ((((7086889,7089301),157),15773764763890),482336309351)), (((((7086889,7089301),482336),15773764763890),482336309351), ((((7089301,7091519),153),15774105052788),482489219832)), (((((7089301,7091519),482489),15774105052788),482489219832), ((((7091519,7093837),140),15774417869681),482629828632)), (((((7091519,7093837),482629),15774417869681),482629828632), ((((7093837,7096307),147),15774744685593),482776773894)),
    (((((7093837,7096307),482776),15774744685593),482776773894), ((((7096307,7098671),157),15775092814553),482933351561)), (((((7096307,7098671),482933),15775092814553),482933351561), ((((7098671,7100897),150),15775425890100),483083206465)), (((((7098671,7100897),483083),15775425890100),483083206465), ((((7100897,7102961),141),15775739420769),483224310602)), (((((7100897,7102961),483224),15775739420769),483224310602), ((((7102961,7104941),131),15776030046038),483355143199)),
    (((((7102961,7104941),483355),15776030046038),483355143199), ((((7104941,7106941),125),15776308764180),483480648949)), (((((7104941,7106941),483480),15776308764180),483480648949), ((((7106941,7108993),127),15776590218814),483607420183)), (((((7106941,7108993),483607),15776590218814),483607420183), ((((7108993,7111007),130),15776878908959),483737485119)), (((((7108993,7111007),483737),15776878908959),483737485119), ((((7111007,7113133),128),15777162171972),483865139131)),
    (((((7111007,7113133),483865),15777162171972),483865139131), ((((7113133,7115117),134),15777461100417),483999889589)), (((((7113133,7115117),483999),15777461100417),483999889589), ((((7115117,7117133),126),15777739982222),484125637479)), (((((7115117,7117133),484125),15777739982222),484125637479), ((((7117133,7119349),128),15778023282477),484253411284)), (((((7117133,7119349),484253),15778023282477),484253411284), ((((7119349,7121687),140),15778334595346),484393858416)),
    (((((7119349,7121687),484393),15778334595346),484393858416), ((((7121687,7123903),149),15778662942249),484542034742)), (((((7121687,7123903),484542),15778662942249),484542034742), ((((7123903,7126201),140),15778974056078),484682476181)), (((((7123903,7126201),484682),15778974056078),484682476181), ((((7126201,7128727),146),15779296580044),484828111536)), (((((7126201,7128727),484828),15779296580044),484828111536), ((((7128727,7131469),160),15779650983803),484988192918)),
    (((((7128727,7131469),484988),15779650983803),484988192918), ((((7131469,7134157),173),15780035550753),485161958901)), (((((7131469,7134157),485161),15780035550753),485161958901), ((((7134157,7136791),171),15780412400678),485332298687)), (((((7134157,7136791),485332),15780412400678),485332298687), ((((7136791,7139731),167),15780781542243),485499212523)), (((((7136791,7139731),485499),15780781542243),485499212523), ((((7139731,7142501),186),15781193407269),485685512650)),
    (((((7139731,7142501),485685),15781193407269),485685512650), ((((7142501,7145191),176),15781581301829),485861035873)), (((((7142501,7145191),485861),15781581301829),485861035873), ((((7145191,7147873),170),15781957849706),486031485705)), (((((7145191,7147873),486031),15781957849706),486031485705), ((((7147873,7150589),170),15782333136634),486201424575)), (((((7147873,7150589),486201),15782333136634),486201424575), ((((7150589,7153261),172),15782713037639),486373513661)),
    (((((7150589,7153261),486373),15782713037639),486373513661), ((((7153261,7156063),169),15783086643352),486542810812)), (((((7153261,7156063),486542),15783086643352),486542810812), ((((7156063,7158709),178),15783478276115),486720340421)), (((((7156063,7158709),486720),15783478276115),486720340421), ((((7158709,7161379),167),15783847964160),486887982112)), (((((7158709,7161379),486887),15783847964160),486887982112), ((((7161379,7164127),170),15784220866902),487057140383)),
    (((((7161379,7164127),487057),15784220866902),487057140383), ((((7164127,7166813),174),15784604518278),487231236184)), (((((7164127,7166813),487231),15784604518278),487231236184), ((((7166813,7169501),170),15784979371573),487401399971)), (((((7166813,7169501),487401),15784979371573),487401399971), ((((7169501,7172029),170),15785354363365),487571686417)), (((((7169501,7172029),487571),15785354363365),487571686417), ((((7172029,7174681),160),15785706905951),487731833075)),
    (((((7172029,7174681),487731),15785706905951),487731833075), ((((7174681,7177663),168),15786076607442),487899831184)), (((((7174681,7177663),487899),15786076607442),487899831184), ((((7177663,7180583),189),15786492149329),488088729337)), (((((7177663,7180583),488088),15786492149329),488088729337), ((((7180583,7183637),185),15786898884253),488273695213)), (((((7180583,7183637),488273),15786898884253),488273695213), ((((7183637,7186561),194),15787324107489),488467144152)),
    (((((7183637,7186561),488467),15787324107489),488467144152), ((((7186561,7189573),185),15787731060831),488652353644)), (((((7186561,7189573),488652),15787731060831),488652353644), ((((7189573,7192417),191),15788150088652),488843132166)), (((((7189573,7192417),488843),15788150088652),488843132166), ((((7192417,7195411),180),15788545583302),489023265008)), (((((7192417,7195411),489023),15788545583302),489023265008), ((((7195411,7198369),189),15788961768435),489212893653)),
    (((((7195411,7198369),489212),15788961768435),489212893653), ((((7198369,7201157),188),15789372779309),489400237287)), (((((7198369,7201157),489400),15789372779309),489400237287), ((((7201157,7203941),176),15789760014284),489576809582)), (((((7201157,7203941),489576),15789760014284),489576809582), ((((7203941,7206847),177),15790146544115),489753124225)), (((((7203941,7206847),489753),15790146544115),489753124225), ((((7206847,7209737),184),15790549853087),489937160697)),
    (((((7206847,7209737),489937),15790549853087),489937160697), ((((7209737,7212703),183),15790950780248),490120179231)), (((((7209737,7212703),490120),15790950780248),490120179231), ((((7212703,7215661),188),15791362083752),490308005878)), (((((7212703,7215661),490308),15791362083752),490308005878), ((((7215661,7218577),187),15791772109456),490495321041)), (((((7215661,7218577),490495),15791772109456),490495321041), ((((7218577,7221547),184),15792176148803),490679971797)),
    (((((7218577,7221547),490679),15792176148803),490679971797), ((((7221547,7224407),189),15792587502619),490868037157)), (((((7221547,7224407),490868),15792587502619),490868037157), ((((7224407,7227229),181),15792983461245),491049132504)), (((((7224407,7227229),491049),15792983461245),491049132504), ((((7227229,7230173),178),15793374005270),491227817240)), (((((7227229,7230173),491227),15793374005270),491227817240), ((((7230173,7233263),187),15793781270704),491414222122)),
    (((((7230173,7233263),491414),15793781270704),491414222122), ((((7233263,7236319),195),15794208555072),491609866098)), (((((7233263,7236319),491609),15794208555072),491609866098), ((((7236319,7239389),194),15794630958436),491803352153)), (((((7236319,7239389),491803),15794630958436),491803352153), ((((7239389,7242341),194),15795055117317),491997719388)), (((((7239389,7242341),491997),15795055117317),491997719388), ((((7242341,7245241),187),15795462803422),492184610909)),
    (((((7242341,7245241),492184),15795462803422),492184610909), ((((7245241,7248083),184),15795863146288),492368205607)), (((((7245241,7248083),492368),15795863146288),492368205607), ((((7248083,7250843),180),15796255326860),492548123897)), (((((7248083,7250843),492548),15796255326860),492548123897), ((((7250843,7253669),174),15796636044721),492722846744)), (((((7250843,7253669),492722),15796636044721),492722846744), ((((7253669,7256531),179),15797025716576),492901743384))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((6991799,6994693),476305),15760256197409),476305368153), true)) = (((((7253669,7256531),492901),15797025716576),492901743384), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 6991799 6994693 476305 15760256197409 476305368153 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 6994693 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk39 :
    (2 ≤ 7253669 ∧ 0 < 15797025716576 ∧ 7253669 ≤ 7256531 ∧ 492901 = ((Finset.range 7256531).filter Nat.Prime).card ∧ Real.log (7253669:ℝ) ≤ (15797025716576:ℝ)/1000000000000 ∧ (492901743384:ℝ)/1000000 ≤ liPV (7253669:ℝ) ∧ 492901 * 1000000 + 1 ≤ 492901743384) →
    (∀ p : ℕ, 10201 ≤ p → p < 7256531 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 7559411 ∧ 0 < 15838311584011 ∧ 7559411 ≤ 7562809 ∧ 512230 = ((Finset.range 7562809).filter Nat.Prime).card ∧ Real.log (7559411:ℝ) ≤ (15838311584011:ℝ)/1000000000000 ∧ (512230724908:ℝ)/1000000 ≤ liPV (7559411:ℝ) ∧ 512230 * 1000000 + 1 ≤ 512230724908)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 7562809 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((7253669,7256531),492901),15797025716576),492901743384), ((((7256531,7259621),181),15797420197706),493082914466)), (((((7256531,7259621),493082),15797420197706),493082914466), ((((7259621,7262513),196),15797845930374),493278513386)), (((((7259621,7262513),493278),15797845930374),493278513386), ((((7262513,7265281),183),15798244218952),493461574009)), (((((7262513,7265281),493461),15798244218952),493461574009), ((((7265281,7268003),175),15798625281630),493636781238)),
    (((((7265281,7268003),493636),15798625281630),493636781238), ((((7268003,7270859),173),15798999870063),493809072665)), (((((7268003,7270859),493809),15798999870063),493809072665), ((((7270859,7273601),180),15799392748137),493989841352)), (((((7270859,7273601),493989),15799392748137),493989841352), ((((7273601,7276189),174),15799769798924),494163390253)), (((((7273601,7276189),494163),15799769798924),494163390253), ((((7276189,7278829),164),15800125542895),494327188262)),
    (((((7276189,7278829),494327),15800125542895),494327188262), ((((7278829,7281737),167),15800488304389),494494273622)), (((((7278829,7281737),494494),15800488304389),494494273622), ((((7281737,7284463),184),15800887739418),494678316239)), (((((7281737,7284463),494678),15800887739418),494678316239), ((((7284463,7287331),172),15801262030591),494850836146)), (((((7284463,7287331),494850),15801262030591),494850836146), ((((7287331,7289987),182),15801655667785),495032338373)),
    (((((7287331,7289987),495032),15801655667785),495032338373), ((((7289987,7292513),168),15802020069528),495200420086)), (((((7289987,7292513),495200),15802020069528),495200420086), ((((7292513,7295143),160),15802366512187),495360271312)), (((((7292513,7295143),495360),15802366512187),495360271312), ((((7295143,7297649),166),15802727091027),495526700180)), (((((7295143,7297649),495526),15802727091027),495526700180), ((((7297649,7300303),159),15803070548267),495685278679)),
    (((((7297649,7300303),495685),15803070548267),495685278679), ((((7300303,7303069),168),15803434160922),495853218791)), (((((7300303,7303069),495853),15803434160922),495853218791), ((((7303069,7305731),175),15803812977547),496028241940)), (((((7303069,7305731),496028),15803812977547),496028241940), ((((7305731,7308403),168),15804177415426),496196680359)), (((((7305731,7308403),496196),15804177415426),496196680359), ((((7308403,7311197),169),15804543088827),496365747624)),
    (((((7308403,7311197),496365),15804543088827),496365747624), ((((7311197,7314193),177),15804925315433),496542530095)), (((((7311197,7314193),496542),15804925315433),496542530095), ((((7314193,7316893),190),15805335013917),496732088798)), (((((7314193,7316893),496732),15805335013917),496732088798), ((((7316893,7319657),170),15805704091105),496902915196)), (((((7316893,7319657),496902),15805704091105),496902915196), ((((7319657,7322389),175),15806081775743),497077786681)),
    (((((7319657,7322389),497077),15806081775743),497077786681), ((((7322389,7325069),173),15806454947640),497250629499)), (((((7322389,7325069),497250),15806454947640),497250629499), ((((7325069,7327843),170),15806820881448),497420178519)), (((((7325069,7327843),497420),15806820881448),497420178519), ((((7327843,7330619),175),15807199509265),497595670275)), (((((7327843,7330619),497595),15807199509265),497595670275), ((((7330619,7333423),176),15807578266606),497771284349)),
    (((((7330619,7333423),497771),15807578266606),497771284349), ((((7333423,7336037),177),15807960698686),497948665476)), (((((7333423,7336037),497948),15807960698686),497948665476), ((((7336037,7339051),166),15808317085361),498114023333)), (((((7336037,7339051),498114),15808317085361),498114023333), ((((7339051,7342087),190),15808727849515),498304679985)), (((((7339051,7342087),498304),15808727849515),498304679985), ((((7342087,7345223),192),15809141441439),498496723284)),
    (((((7342087,7345223),498496),15809141441439),498496723284), ((((7345223,7348409),199),15809568476758),498695086846)), (((((7345223,7348409),498695),15809568476758),498695086846), ((((7348409,7351609),201),15810002134013),498896607607)), (((((7348409,7351609),498896),15810002134013),498896607607), ((((7351609,7354751),203),15810437507638),499099008333)), (((((7351609,7354751),499099),15810437507638),499099008333), ((((7354751,7357711),198),15810864805767),499297735124)),
    (((((7354751,7357711),499297),15810864805767),499297735124), ((((7357711,7360757),187),15811267185743),499484945776)), (((((7357711,7360757),499484),15811267185743),499484945776), ((((7360757,7363739),193),15811681087523),499677590683)), (((((7360757,7363739),499677),15811681087523),499677590683), ((((7363739,7366703),189),15812086126860),499866183013)), (((((7363739,7366703),499866),15812086126860),499866183013), ((((7366703,7369519),187),15812488558783),500053632172)),
    (((((7366703,7369519),500053),15812488558783),500053632172), ((((7369519,7372553),178),15812870746300),500231717103)), (((((7369519,7372553),500231),15812870746300),500231717103), ((((7372553,7375441),192),15813282357375),500423583623)), (((((7372553,7375441),500423),15813282357375),500423583623), ((((7375441,7378229),183),15813674003866),500606212640)), (((((7375441,7378229),500606),15813674003866),500606212640), ((((7378229,7380887),176),15814051943734),500782513647)),
    (((((7378229,7380887),500782),15814051943734),500782513647), ((((7380887,7383473),168),15814412127913),500950590096)), (((((7380887,7383473),500950),15814412127913),500950590096), ((((7383473,7386187),164),15814762430945),501114110011)), (((((7383473,7386187),501114),15814762430945),501114110011), ((((7386187,7389079),171),15815129941103),501285719825)), (((((7386187,7389079),501285),15815129941103),501285719825), ((((7389079,7391999),183),15815521406143),501468580427)),
    (((((7389079,7391999),501468),15815521406143),501468580427), ((((7391999,7395067),185),15815916505885),501653206872)), (((((7391999,7395067),501653),15815916505885),501653206872), ((((7395067,7398133),194),15816331463126),501847186128)), (((((7395067,7398133),501847),15816331463126),501847186128), ((((7398133,7401211),194),15816745977911),502041033848)), (((((7398133,7401211),502041),15816745977911),502041033848), ((((7401211,7404379),194),15817161942302),502235635158)),
    (((((7401211,7404379),502235),15817161942302),502235635158), ((((7404379,7407581),200),15817589888782),502435921222)), (((((7404379,7407581),502435),15817589888782),502435921222), ((((7407581,7410857),203),15818022242105),502638351316)), (((((7407581,7410857),502638),15818022242105),502638351316), ((((7410857,7414067),207),15818464393979),502845453957)), (((((7410857,7414067),502845),15818464393979),502845453957), ((((7414067,7417217),203),15818897448484),503048378587)),
    (((((7414067,7417217),503048),15818897448484),503048378587), ((((7417217,7420333),199),15819322226279),503247504834)), (((((7417217,7420333),503247),15819322226279),503247504834), ((((7420333,7423463),197),15819742241720),503444476522)), (((((7420333,7423463),503444),15819742241720),503444476522), ((((7423463,7426483),198),15820163966737),503642327928)), (((((7423463,7426483),503642),15820163966737),503642327928), ((((7426483,7429559),191),15820570702230),503833221091)),
    (((((7426483,7429559),503833),15820570702230),503833221091), ((((7429559,7432571),194),15820984809844),504027648951)), (((((7429559,7432571),504027),15820984809844),504027648951), ((((7432571,7435609),191),15821390135333),504218026568)), (((((7432571,7435609),504218),15821390135333),504218026568), ((((7435609,7438789),192),15821798793293),504410042611)), (((((7435609,7438789),504410),15821798793293),504410042611), ((((7438789,7441877),201),15822226373631),504611028418)),
    (((((7438789,7441877),504611),15822226373631),504611028418), ((((7441877,7444781),195),15822641408826),504806194344)), (((((7441877,7444781),504806),15822641408826),504806194344), ((((7444781,7447637),183),15823031556843),504989726543)), (((((7444781,7447637),504989),15823031556843),504989726543), ((((7447637,7450349),181),15823415107727),505170220739)), (((((7447637,7450349),505170),15823415107727),505170220739), ((((7450349,7453049),171),15823779183790),505341610338)),
    (((((7450349,7453049),505341),15823779183790),505341610338), ((((7453049,7455997),171),15824141517271),505512237660)), (((((7453049,7455997),505512),15824141517271),505512237660), ((((7455997,7458991),186),15824536981884),505698532956)), (((((7455997,7458991),505698),15824536981884),505698532956), ((((7458991,7462277),189),15824938457239),505887730403)), (((((7458991,7462277),505887),15824938457239),505887730403), ((((7462277,7465483),208),15825378902389),506095374448)),
    (((((7462277,7465483),506095),15825378902389),506095374448), ((((7465483,7468819),202),15825808437706),506297957683)), (((((7465483,7468819),506297),15825808437706),506297957683), ((((7468819,7472323),211),15826255194450),506508749624)), (((((7468819,7472323),506508),15826255194450),506508749624), ((((7472323,7475603),222),15826724234912),506730150581)), (((((7472323,7475603),506730),15826724234912),506730150581), ((((7475603,7478707),207),15827163091789),506937392108)),
    (((((7475603,7478707),506937),15827163091789),506937392108), ((((7478707,7481911),196),15827578222953),507133508067)), (((((7478707,7481911),507133),15827578222953),507133508067), ((((7481911,7485073),202),15828006547513),507335936800)), (((((7481911,7485073),507335),15828006547513),507335936800), ((((7485073,7488127),200),15828429077538),507535706604)), (((((7485073,7488127),507535),15828429077538),507535706604), ((((7488127,7491299),193),15828837006378),507728648089)),
    (((((7488127,7491299),507728),15828837006378),507728648089), ((((7491299,7494631),201),15829260520611),507929039156)), (((((7491299,7494631),507929),15829260520611),507929039156), ((((7494631,7498157),210),15829705204400),508139532448)), (((((7494631,7498157),508139),15829705204400),508139532448), ((((7498157,7501727),223),15830175563892),508362274914)), (((((7498157,7501727),508362),15830175563892),508362274914), ((((7501727,7505161),225),15830651567584),508587790182)),
    (((((7501727,7505161),508587),15830651567584),508587790182), ((((7505161,7508659),217),15831109224104),508804707996)), (((((7505161,7508659),508804),15831109224104),508804707996), ((((7508659,7512493),221),15831575194800),509025662096)), (((((7508659,7512493),509025),15831575194800),509025662096), ((((7512493,7516097),242),15832085674968),509267832449)), (((((7512493,7516097),509267),15832085674968),509267832449), ((((7516097,7519691),228),15832565294158),509495467989)),
    (((((7516097,7519691),509495),15832565294158),509495467989), ((((7519691,7523317),227),15833043353583),509722465045)), (((((7519691,7523317),509722),15833043353583),509722465045), ((((7523317,7527257),229),15833525438028),509951476277)), (((((7523317,7527257),509951),15833525438028),509951476277), ((((7527257,7531031),249),15834049006113),510200311246)), (((((7527257,7531031),510200),15834049006113),510200311246), ((((7531031,7534801),238),15834550258326),510438654592)),
    (((((7531031,7534801),510438),15834550258326),510438654592), ((((7534801,7538693),238),15835050728541),510676737791)), (((((7534801,7538693),510676),15835050728541),510676737791), ((((7538693,7542187),246),15835567131718),510922517648)), (((((7538693,7542187),510922),15835567131718),510922517648), ((((7542187,7545787),221),15836030499913),511143156973)), (((((7542187,7545787),511143),15836030499913),511143156973), ((((7545787,7549211),227),15836507701170),511370483242)),
    (((((7545787,7549211),511370),15836507701170),511370483242), ((((7549211,7552583),216),15836961361392),511586689428)), (((((7549211,7552583),511586),15836961361392),511586689428), ((((7552583,7556047),213),15837407930861),511799606057)), (((((7552583,7556047),511799),15837407930861),511799606057), ((((7556047,7559411),219),15837866476748),512018325549)), (((((7556047,7559411),512018),15837866476748),512018325549), ((((7559411,7562809),212),15838311584011),512230724908))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((7253669,7256531),492901),15797025716576),492901743384), true)) = (((((7559411,7562809),512230),15838311584011),512230724908), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 7253669 7256531 492901 15797025716576 492901743384 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 7256531 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk40 :
    (2 ≤ 7559411 ∧ 0 < 15838311584011 ∧ 7559411 ≤ 7562809 ∧ 512230 = ((Finset.range 7562809).filter Nat.Prime).card ∧ Real.log (7559411:ℝ) ≤ (15838311584011:ℝ)/1000000000000 ∧ (512230724908:ℝ)/1000000 ≤ liPV (7559411:ℝ) ∧ 512230 * 1000000 + 1 ≤ 512230724908) →
    (∀ p : ℕ, 10201 ≤ p → p < 7562809 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 7906957 ∧ 0 < 15883261311909 ∧ 7906957 ≤ 7910107 ∧ 534142 = ((Finset.range 7910107).filter Nat.Prime).card ∧ Real.log (7906957:ℝ) ≤ (15883261311909:ℝ)/1000000000000 ∧ (534142787166:ℝ)/1000000 ≤ liPV (7906957:ℝ) ∧ 534142 * 1000000 + 1 ≤ 534142787166)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 7910107 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((7559411,7562809),512230),15838311584011),512230724908), ((((7562809,7566397),215),15838760988935),512445264933)), (((((7562809,7566397),512445),15838760988935),512445264933), ((((7566397,7569907),226),15839235303328),512671794410)), (((((7566397,7569907),512671),15839235303328),512671794410), ((((7569907,7573589),222),15839699088949),512893392771)), (((((7569907,7573589),512893),15839699088949),512893392771), ((((7573589,7577363),232),15840185370331),513125843111)),
    (((((7573589,7577363),513125),15840185370331),513125843111), ((((7577363,7581131),239),15840683556859),513364094149)), (((((7577363,7581131),513364),15840683556859),513364094149), ((((7581131,7585057),237),15841180703883),513601958937)), (((((7581131,7585057),513601),15841180703883),513601958937), ((((7585057,7588891),248),15841698434522),513849789946)), (((((7585057,7588891),513849),15841698434522),513849789946), ((((7588891,7592777),242),15842203774344),514091805588)),
    (((((7588891,7592777),514091),15842203774344),514091805588), ((((7592777,7596497),246),15842715707565),514337095778)), (((((7592777,7596497),514337),15842715707565),514337095778), ((((7596497,7600093),234),15843205526905),514571900374)), (((((7596497,7600093),514571),15843205526905),514571900374), ((((7600093,7603559),227),15843678790983),514798871251)), (((((7600093,7603559),514798),15843678790983),514798871251), ((((7603559,7606849),219),15844134734078),515017630425)),
    (((((7603559,7606849),515017),15844134734078),515017630425), ((((7606849,7610063),208),15844567332607),515225275406)), (((((7606849,7610063),515225),15844567332607),515225275406), ((((7610063,7613171),203),15844989757349),515428118252)), (((((7610063,7613171),515428),15844989757349),515428118252), ((((7613171,7616689),196),15845398080581),515624266055)), (((((7613171,7616689),515624),15845398080581),515624266055), ((((7616689,7620191),222),15845860067766),515846283114)),
    (((((7616689,7620191),515846),15845860067766),515846283114), ((((7620191,7623907),221),15846319741935),516067284003)), (((((7620191,7623907),516067),15846319741935),516067284003), ((((7623907,7627153),234),15846807274892),516301782793)), (((((7623907,7627153),516301),15846807274892),516301782793), ((((7627153,7630261),205),15847232950230),516506616253)), (((((7627153,7630261),516506),15847232950230),516506616253), ((((7630261,7633679),196),15847640358727),516702736297)),
    (((((7630261,7633679),516702),15847640358727),516702736297), ((((7633679,7637033),216),15848088211649),516918412044)), (((((7633679,7637033),516918),15848088211649),516918412044), ((((7637033,7640519),212),15848527483906),517130043468)), (((((7637033,7640519),517130),15848527483906),517130043468), ((((7640519,7643957),219),15848983839750),517349997642)), (((((7640519,7643957),517349),15848983839750),517349997642), ((((7643957,7647439),217),15849433707978),517566916986)),
    (((((7643957,7647439),517566),15849433707978),517566916986), ((((7647439,7650757),220),15849889127493),517786606219)), (((((7647439,7650757),517786),15849889127493),517786606219), ((((7650757,7654081),209),15850322904137),517995942356)), (((((7650757,7654081),517995),15850322904137),517995942356), ((((7654081,7657541),210),15850757276597),518205651296)), (((((7654081,7657541),518205),15850757276597),518205651296), ((((7657541,7660787),218),15851209220887),518423934283)),
    (((((7657541,7660787),518423),15851209220887),518423934283), ((((7660787,7664177),205),15851633026939),518628710873)), (((((7660787,7664177),518628),15851633026939),518628710873), ((((7664177,7667531),214),15852075442343),518842565979)), (((((7664177,7667531),518842),15852075442343),518842565979), ((((7667531,7670879),212),15852512966990),519054144185)), (((((7667531,7670879),519054),15852512966990),519054144185), ((((7670879,7674049),211),15852949518114),519265338074)),
    (((((7670879,7674049),519265),15852949518114),519265338074), ((((7674049,7677323),200),15853362683957),519465298255)), (((((7674049,7677323),519465),15853362683957),519465298255), ((((7677323,7680697),206),15853789225645),519671813175)), (((((7677323,7680697),519671),15853789225645),519671813175), ((((7680697,7684133),213),15854228605209),519884630008)), (((((7680697,7684133),519884),15854228605209),519884630008), ((((7684133,7687409),217),15854675860411),520101351464)),
    (((((7684133,7687409),520101),15854675860411),520101351464), ((((7687409,7690609),206),15855102102627),520307975425)), (((((7687409,7690609),520307),15855102102627),520307975425), ((((7690609,7693687),202),15855518281104),520509800550)), (((((7690609,7693687),520509),15855518281104),520509800550), ((((7693687,7696753),194),15855918429418),520703926095)), (((((7693687,7696753),520703),15855918429418),520703926095), ((((7696753,7699801),194),15856316858579),520897289946)),
    (((((7696753,7699801),520897),15856316858579),520897289946), ((((7699801,7702901),192),15856712791338),521089513773)), (((((7699801,7702901),521089),15856712791338),521089513773), ((((7702901,7706143),196),15857115318122),521285012087)), (((((7702901,7706143),521285),15857115318122),521285012087), ((((7706143,7709479),204),15857536109971),521489460178)), (((((7706143,7709479),521489),15857536109971),521489460178), ((((7709479,7712701),210),15857968917686),521699830466)),
    (((((7709479,7712701),521699),15857968917686),521699830466), ((((7712701,7715959),204),15858386757454),521903006392)), (((((7712701,7715959),521903),15858386757454),521903006392), ((((7715959,7719181),205),15858809088371),522108446998)), (((((7715959,7719181),522108),15858809088371),522108446998), ((((7719181,7722287),203),15859226577303),522311612162)), (((((7719181,7722287),522311),15859226577303),522311612162), ((((7722287,7725299),196),15859628870667),522507457814)),
    (((((7722287,7725299),522507),15859628870667),522507457814), ((((7725299,7728439),190),15860018834516),522697371649)), (((((7725299,7728439),522697),15860018834516),522697371649), ((((7728439,7731629),198),15860425208696),522895351221)), (((((7728439,7731629),522895),15860425208696),522895351221), ((((7731629,7734971),201),15860837884767),523096478141)), (((((7731629,7734971),523096),15860837884767),523096478141), ((((7734971,7738397),211),15861270041810),523307182926)),
    (((((7734971,7738397),523307),15861270041810),523307182926), ((((7738397,7741871),216),15861712867195),523523177744)), (((((7738397,7741871),523523),15861712867195),523523177744), ((((7741871,7745429),219),15862161696643),523742192603)), (((((7741871,7745429),523742),15862161696643),523742192603), ((((7745429,7749029),224),15862621169898),523966496736)), (((((7745429,7749029),523966),15862621169898),523966496736), ((((7749029,7752583),227),15863085852183),524193442031)),
    (((((7749029,7752583),524193),15863085852183),524193442031), ((((7752583,7756139),224),15863544385150),524417480950)), (((((7752583,7756139),524417),15863544385150),524417480950), ((((7756139,7759859),224),15864002965821),524641639466)), (((((7756139,7759859),524641),15864002965821),524641639466), ((((7759859,7763557),235),15864482470921),524876129068)), (((((7759859,7763557),524876),15864482470921),524876129068), ((((7763557,7767247),233),15864958912457),525109224881)),
    (((((7763557,7767247),525109),15864958912457),525109224881), ((((7767247,7771081),232),15865434097139),525341809454)), (((((7767247,7771081),525341),15865434097139),525341809454), ((((7771081,7774577),242),15865927586540),525583463121)), (((((7771081,7774577),525583),15865927586540),525583463121), ((((7774577,7778327),220),15866377358440),525803806394)), (((((7774577,7778327),525803),15866377358440),525803806394), ((((7778327,7781909),237),15866859583507),526040151647)),
    (((((7778327,7781909),526040),15866859583507),526040151647), ((((7781909,7785653),225),15867319987845),526265901927)), (((((7781909,7785653),526265),15867319987845),526265901927), ((((7785653,7789703),236),15867800988028),526501855019)), (((((7785653,7789703),526501),15867800988028),526501855019), ((((7789703,7793833),256),15868321040360),526757084688)), (((((7789703,7793833),526757),15868321040360),526757084688), ((((7793833,7797841),260),15868851086956),527017347319)),
    (((((7793833,7797841),527017),15868851086956),527017347319), ((((7797841,7801813),252),15869365207518),527269913495)), (((((7797841,7801813),527269),15869365207518),527269913495), ((((7801813,7805657),251),15869874449594),527520203042)), (((((7801813,7805657),527520),15869874449594),527520203042), ((((7805657,7809601),242),15870367034246),527762419218)), (((((7805657,7809601),527762),15870367034246),527762419218), ((((7809601,7813291),248),15870872181211),528010928732)),
    (((((7809601,7813291),528010),15870872181211),528010928732), ((((7813291,7816933),233),15871344564952),528243426669)), (((((7813291,7816933),528243),15871344564952),528243426669), ((((7816933,7820821),229),15871810585155),528472893459)), (((((7816933,7820821),528472),15871810585155),528472893459), ((((7820821,7824497),245),15872307843277),528717852220)), (((((7820821,7824497),528717),15872307843277),528717852220), ((((7824497,7828427),232),15872777760230),528949447120)),
    (((((7824497,7828427),528949),15872777760230),528949447120), ((((7828427,7832387),248),15873279902845),529197036915)), (((((7828427,7832387),529197),15873279902845),529197036915), ((((7832387,7836347),249),15873785623697),529446508789)), (((((7832387,7836347),529446),15873785623697),529446508789), ((((7836347,7840153),249),15874291088924),529695972717)), (((((7836347,7840153),529695),15874291088924),529695972717), ((((7840153,7843747),240),15874776656504),529935727786)),
    (((((7840153,7843747),529935),15874776656504),529935727786), ((((7843747,7847159),227),15875234960889),530162121402)), (((((7843747,7847159),530162),15875234960889),530162121402), ((((7847159,7850669),215),15875669862489),530377044409)), (((((7847159,7850669),530377),15875669862489),530377044409), ((((7850669,7854151),221),15876117058123),530598134326)), (((((7850669,7854151),530598),15876117058123),530598134326), ((((7854151,7857607),219),15876560488875),530817454411)),
    (((((7854151,7857607),530817),15876560488875),530817454411), ((((7857607,7861039),218),15877000414193),531035130783)), (((((7857607,7861039),531035),15877000414193),531035130783), ((((7861039,7864301),216),15877437093035),531251289546)), (((((7861039,7864301),531251),15877437093035),531251289546), ((((7864301,7867891),205),15877851964835),531456735635)), (((((7864301,7867891),531456),15877851964835),531456735635), ((((7867891,7871389),226),15878308353884),531682833496)),
    (((((7867891,7871389),531682),15878308353884),531682833496), ((((7871389,7874677),221),15878752846906),531903130956)), (((((7871389,7874677),531903),15878752846906),531903130956), ((((7874677,7878097),207),15879170475037),532110197390)), (((((7874677,7878097),532110),15879170475037),532110197390), ((((7878097,7881253),215),15879604684284),532325570933)), (((((7878097,7881253),532325),15879604684284),532325570933), ((((7881253,7884403),199),15880005208424),532524313926)),
    (((((7881253,7884403),532524),15880005208424),532524313926), ((((7884403,7887631),198),15880404811213),532722674084)), (((((7884403,7887631),532722),15880404811213),532722674084), ((((7887631,7890763),203),15880814143333),532925940840)), (((((7887631,7890763),532925),15880814143333),532925940840), ((((7890763,7893793),198),15881211141919),533123157481)), (((((7890763,7893793),533123),15881211141919),533123157481), ((((7893793,7896871),190),15881595061498),533313946667)),
    (((((7893793,7896871),533313),15881595061498),533313946667), ((((7896871,7900007),194),15881984912115),533507753535)), (((((7896871,7900007),533507),15881984912115),533507753535), ((((7900007,7903531),198),15882381952600),533705207492)), (((((7900007,7903531),533705),15882381952600),533705207492), ((((7903531,7906957),222),15882827928693),533927085451)), (((((7903531,7906957),533927),15882827928693),533927085451), ((((7906957,7910107),215),15883261311909),534142787166))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((7559411,7562809),512230),15838311584011),512230724908), true)) = (((((7906957,7910107),534142),15883261311909),534142787166), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 7559411 7562809 512230 15838311584011 512230724908 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 7562809 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk41 :
    (2 ≤ 7906957 ∧ 0 < 15883261311909 ∧ 7906957 ≤ 7910107 ∧ 534142 = ((Finset.range 7910107).filter Nat.Prime).card ∧ Real.log (7906957:ℝ) ≤ (15883261311909:ℝ)/1000000000000 ∧ (534142787166:ℝ)/1000000 ≤ liPV (7906957:ℝ) ∧ 534142 * 1000000 + 1 ≤ 534142787166) →
    (∀ p : ℕ, 10201 ≤ p → p < 7910107 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 8282137 ∧ 0 < 15929619334096 ∧ 8282137 ≤ 8285617 ∧ 557729 = ((Finset.range 8285617).filter Nat.Prime).card ∧ Real.log (8282137:ℝ) ≤ (15929619334096:ℝ)/1000000000000 ∧ (557729210699:ℝ)/1000000 ≤ liPV (8282137:ℝ) ∧ 557729 * 1000000 + 1 ≤ 557729210699)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 8285617 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((7906957,7910107),534142),15883261311909),534142787166), ((((7910107,7913383),199),15883659615925),534341106668)), (((((7910107,7913383),534341),15883659615925),534341106668), ((((7913383,7916719),206),15884073683878),534547353676)), (((((7913383,7916719),534547),15884073683878),534547353676), ((((7916719,7920067),210),15884495159376),534757372578)), (((((7916719,7920067),534757),15884495159376),534757372578), ((((7920067,7923469),211),15884917972447),534968141342)),
    (((((7920067,7923469),534968),15884917972447),534968141342), ((((7923469,7926859),214),15885347422043),535182303857)), (((((7923469,7926859),535182),15885347422043),535182303857), ((((7926859,7930229),213),15885775173452),535395705191)), (((((7926859,7930229),535395),15885775173452),535395705191), ((((7930229,7933487),212),15886200219975),535607841826)), (((((7930229,7933487),535607),15886200219975),535607841826), ((((7933487,7936891),205),15886610968637),535812922827)),
    (((((7933487,7936891),535812),15886610968637),535812922827), ((((7936891,7940249),215),15887039943935),536027188413)), (((((7936891,7940249),536027),15887039943935),536027188413), ((((7940249,7943531),211),15887462942039),536238552851)), (((((7940249,7943531),536238),15887462942039),536238552851), ((((7943531,7946681),207),15887876193804),536445128142)), (((((7943531,7946681),536445),15887876193804),536445128142), ((((7946681,7949803),198),15888272664292),536643390051)),
    (((((7946681,7949803),536643),15888272664292),536643390051), ((((7949803,7953061),196),15888665455560),536839884751)), (((((7949803,7953061),536839),15888665455560),536839884751), ((((7953061,7956523),205),15889075193084),537044933940)), (((((7953061,7956523),537044),15889075193084),537044933940), ((((7956523,7960037),218),15889510402461),537262816511)), (((((7956523,7960037),537262),15889510402461),537262816511), ((((7960037,7963411),221),15889951955167),537483965625)),
    (((((7960037,7963411),537483),15889951955167),537483965625), ((((7963411,7966873),213),15890375732739),537696298235)), (((((7963411,7966873),537696),15890375732739),537696298235), ((((7966873,7970327),218),15890810376599),537914162978)), (((((7966873,7970327),537914),15890810376599),537914162978), ((((7970327,7973689),217),15891243827904),538131518341)), (((((7970327,7973689),538131),15891243827904),538131518341), ((((7973689,7977043),212),15891665553530),538343078581)),
    (((((7973689,7977043),538343),15891665553530),538343078581), ((((7977043,7980391),211),15892086098501),538554129813)), (((((7977043,7980391),538554),15892086098501),538554129813), ((((7980391,7983739),210),15892505714845),538764797925)), (((((7980391,7983739),538764),15892505714845),538764797925), ((((7983739,7986907),211),15892925155185),538975460475)), (((((7983739,7986907),538975),15892925155185),538975460475), ((((7986907,7990249),199),15893321883039),539174791963)),
    (((((7986907,7990249),539174),15893321883039),539174791963), ((((7990249,7993693),211),15893740230342),539385066191)), (((((7990249,7993693),539385),15893740230342),539385066191), ((((7993693,7997083),216),15894171162845),539601752335)), (((((7993693,7997083),539601),15894171162845),539601752335), ((((7997083,8000561),214),15894595157286),539815035224)), (((((7997083,8000561),539815),15894595157286),539815035224), ((((8000561,8004071),218),15895029971321),540033848749)),
    (((((8000561,8004071),540033),15895029971321),540033848749), ((((8004071,8007551),221),15895468594348),540254669442)), (((((8004071,8007551),540254),15895468594348),540254669442), ((((8007551,8011013),219),15895903278613),540473596765)), (((((8007551,8011013),540473),15895903278613),540473596765), ((((8011013,8014583),218),15896335527105),540691385766)), (((((8011013,8014583),540691),15896335527105),540691385766), ((((8014583,8018207),224),15896781064366),540915962677)),
    (((((8014583,8018207),540915),15896781064366),540915962677), ((((8018207,8021863),228),15897233137907),541143930114)), (((((8018207,8021863),541143),15897233137907),541143930114), ((((8021863,8025469),230),15897688996276),541373903941)), (((((8021863,8025469),541373),15897688996276),541373903941), ((((8025469,8029019),227),15898138416787),541600726154)), (((((8025469,8029019),541600),15898138416787),541600726154), ((((8029019,8032879),224),15898580660734),541824019630)),
    (((((8029019,8032879),541824),15898580660734),541824019630), ((((8032879,8036837),242),15899061301327),542066804926)), (((((8032879,8036837),542066),15899061301327),542066804926), ((((8036837,8040757),249),15899553904941),542315746582)), (((((8036837,8040757),542315),15899553904941),542315746582), ((((8040757,8044627),247),15900041540105),542562290597)), (((((8040757,8044627),542562),15900041540105),542562290597), ((((8044627,8048473),243),15900522722287),542805682502)),
    (((((8044627,8048473),542805),15900522722287),542805682502), ((((8048473,8052413),242),15901000691117),543047557705)), (((((8048473,8052413),543047),15901000691117),543047557705), ((((8052413,8056211),248),15901490105189),543295337037)), (((((8052413,8056211),543295),15901490105189),543295337037), ((((8056211,8059697),239),15901961653855),543534179034)), (((((8056211,8059697),543534),15901961653855),543534179034), ((((8059697,8063123),219),15902394269885),543753394287)),
    (((((8059697,8063123),543753),15902394269885),543753394287), ((((8063123,8066549),215),15902819257581),543968830663)), (((((8063123,8066549),543968),15902819257581),543968830663), ((((8066549,8070157),216),15903244064739),544184261283)), (((((8066549,8070157),544184),15903244064739),544184261283), ((((8070157,8073577),227),15903691243993),544411130042)), (((((8070157,8073577),544411),15903691243993),544411130042), ((((8073577,8077217),215),15904114937801),544626171592)),
    (((((8073577,8077217),544626),15904114937801),544626171592), ((((8077217,8080951),229),15904565689643),544855039932)), (((((8077217,8080951),544855),15904565689643),544855039932), ((((8080951,8084803),234),15905027870761),545089811870)), (((((8080951,8084803),545089),15905027870761),545089811870), ((((8084803,8088611),242),15905504433758),545331995806)), (((((8084803,8088611),545331),15905504433758),545331995806), ((((8088611,8092723),240),15905975330018),545571406232)),
    (((((8088611,8092723),545571),15905975330018),545571406232), ((((8092723,8096827),258),15906483569957),545829921298)), (((((8092723,8096827),545829),15906483569957),545829921298), ((((8096827,8101097),258),15906990563678),546087925183)), (((((8096827,8101097),546087),15906990563678),546087925183), ((((8101097,8105509),269),15907517791749),546356356171)), (((((8101097,8105509),546356),15907517791749),546356356171), ((((8105509,8109793),277),15908062261100),546633704561)),
    (((((8105509,8109793),546633),15908062261100),546633704561), ((((8109793,8114111),269),15908590650903),546902997498)), (((((8109793,8114111),546902),15908590650903),546902997498), ((((8114111,8118359),272),15909122951897),547174418632)), (((((8114111,8118359),547174),15909122951897),547174418632), ((((8118359,8122619),267),15909646347303),547441430842)), (((((8118359,8122619),547441),15909646347303),547441430842), ((((8122619,8126431),268),15910170946266),547709188505)),
    (((((8122619,8126431),547709),15910170946266),547709188505), ((((8126431,8130509),239),15910640142937),547948780133)), (((((8126431,8130509),547948),15910640142937),547948780133), ((((8130509,8134613),257),15911141836380),548205082559)), (((((8130509,8134613),548205),15911141836380),548205082559), ((((8134613,8138891),258),15911646474476),548463010929)), (((((8134613,8138891),548463),15911646474476),548463010929), ((((8138891,8143207),268),15912172237104),548731866153)),
    (((((8138891,8143207),548731),15912172237104),548731866153), ((((8143207,8147791),272),15912702389927),549003100526)), (((((8143207,8147791),549003),15912702389927),549003100526), ((((8147791,8151991),288),15913265154729),549291167178)), (((((8147791,8151991),549291),15913265154729),549291167178), ((((8151991,8156167),264),15913780499058),549555093651)), (((((8151991,8156167),549555),15913780499058),549555093651), ((((8156167,8160227),262),15914292635389),549817503502)),
    (((((8156167,8160227),549817),15914292635389),549817503502), ((((8160227,8164201),255),15914790294381),550072616096)), (((((8160227,8164201),550072),15914790294381),550072616096), ((((8164201,8168269),250),15915277172095),550322317104)), (((((8164201,8168269),550322),15915277172095),550322317104), ((((8168269,8172371),255),15915775320887),550577916567)), (((((8168269,8172371),550577),15915775320887),550577916567), ((((8172371,8176769),258),15916277382018),550835644210)),
    (((((8172371,8176769),550835),15916277382018),550835644210), ((((8176769,8180911),276),15916815391983),551111960431)), (((((8176769,8180911),551111),15916815391983),551111960431), ((((8180911,8184793),261),15917321820780),551372184224)), (((((8180911,8184793),551372),15917321820780),551372184224), ((((8184793,8188799),244),15917796227513),551616065836)), (((((8184793,8188799),551616),15917796227513),551616065836), ((((8188799,8192927),251),15918285552041),551867729969)),
    (((((8188799,8192927),551867),15918285552041),551867729969), ((((8192927,8196959),260),15918789528252),552127050271)), (((((8192927,8196959),552127),15918789528252),552127050271), ((((8196959,8201183),253),15919281539007),552380331944)), (((((8196959,8201183),552380),15919281539007),552380331944), ((((8201183,8205251),265),15919796719337),552645666256)), (((((8201183,8205251),552645),15919796719337),552645666256), ((((8205251,8209129),256),15920292622358),552901193175)),
    (((((8205251,8209129),552901),15920292622358),552901193175), ((((8209129,8212931),243),15920765134885),553144778045)), (((((8209129,8212931),553144),15920765134885),553144778045), ((((8212931,8216671),239),15921228170592),553383582188)), (((((8212931,8216671),553383),15921228170592),553383582188), ((((8216671,8220523),235),15921683446390),553618485328)), (((((8216671,8220523),553618),15921683446390),553618485328), ((((8220523,8224441),242),15922152139536),553860415981)),
    (((((8220523,8224441),553860),15922152139536),553860415981), ((((8224441,8228183),246),15922628638005),554106484559)), (((((8224441,8228183),554106),15922628638005),554106484559), ((((8228183,8232109),235),15923083519862),554341492647)), (((((8228183,8232109),554341),15923083519862),554341492647), ((((8232109,8235923),247),15923560546647),554588049236)), (((((8232109,8235923),554588),15923560546647),554588049236), ((((8235923,8239667),239),15924023747117),554827565045)),
    (((((8235923,8239667),554827),15924023747117),554827565045), ((((8239667,8243239),235),15924478237679),555062678142)), (((((8239667,8243239),555062),15924478237679),555062678142), ((((8243239,8246803),224),15924911656406),555286983849)), (((((8243239,8246803),555286),15924911656406),555286983849), ((((8246803,8250443),224),15925343917290),555510781109)), (((((8246803,8250443),555510),15925343917290),555510781109), ((((8250443,8254223),229),15925785203074),555739344432)),
    (((((8250443,8254223),555739),15925785203074),555739344432), ((((8254223,8258101),237),15926243255370),555976691951)), (((((8254223,8258101),555976),15926243255370),555976691951), ((((8258101,8262101),244),15926712965156),556220185832)), (((((8258101,8262101),556220),15926712965156),556220185832), ((((8262101,8266163),251),15927197220747),556471332391)), (((((8262101,8266163),556471),15927197220747),556471332391), ((((8266163,8270201),255),15927688742433),556726363909)),
    (((((8266163,8270201),556726),15927688742433),556726363909), ((((8270201,8274143),253),15928177120663),556979880795)), (((((8270201,8274143),556979),15928177120663),556979880795), ((((8274143,8278159),248),15928653658154),557227363038)), (((((8274143,8278159),557227),15928653658154),557227363038), ((((8278159,8282137),252),15929138907890),557479483454)), (((((8278159,8282137),557479),15929138907890),557479483454), ((((8282137,8285617),250),15929619334096),557729210699))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((7906957,7910107),534142),15883261311909),534142787166), true)) = (((((8282137,8285617),557729),15929619334096),557729210699), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 7906957 7910107 534142 15883261311909 534142787166 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 7910107 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk42 :
    (2 ≤ 8282137 ∧ 0 < 15929619334096 ∧ 8282137 ≤ 8285617 ∧ 557729 = ((Finset.range 8285617).filter Nat.Prime).card ∧ Real.log (8282137:ℝ) ≤ (15929619334096:ℝ)/1000000000000 ∧ (557729210699:ℝ)/1000000 ≤ liPV (8282137:ℝ) ∧ 557729 * 1000000 + 1 ≤ 557729210699) →
    (∀ p : ℕ, 10201 ≤ p → p < 8285617 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 8665651 ∧ 0 < 15974885357540 ∧ 8665651 ≤ 8668831 ∧ 581770 = ((Finset.range 8668831).filter Nat.Prime).card ∧ Real.log (8665651:ℝ) ≤ (15974885357540:ℝ)/1000000000000 ∧ (581770339232:ℝ)/1000000 ≤ liPV (8665651:ℝ) ∧ 581770 * 1000000 + 1 ≤ 581770339232)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 8668831 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((8282137,8285617),557729),15929619334096),557729210699), ((((8285617,8289469),218),15930039427256),557947668781)), (((((8285617,8289469),557947),15930039427256),557947668781), ((((8289469,8293423),242),15930504221234),558189472562)), (((((8289469,8293423),558189),15930504221234),558189472562), ((((8293423,8297351),248),15930981098257),558437671911)), (((((8293423,8297351),558437),15930981098257),558437671911), ((((8297351,8301199),247),15931454614452),558684231841)),
    (((((8297351,8301199),558684),15931454614452),558684231841), ((((8301199,8305021),241),15931918269420),558925763080)), (((((8301199,8305021),558925),15931918269420),558925763080), ((((8305021,8308981),240),15932378578880),559165655395)), (((((8305021,8308981),559165),15932378578880),559165655395), ((((8308981,8312737),249),15932855285225),559414202133)), (((((8308981,8312737),559414),15932855285225),559414202133), ((((8312737,8316611),235),15933307224077),559649938078)),
    (((((8312737,8316611),559649),15933307224077),559649938078), ((((8316611,8320373),244),15933773147345),559893072994)), (((((8316611,8320373),559893),15933773147345),559893072994), ((((8320373,8324167),236),15934225392785),560129171911)), (((((8320373,8324167),560129),15934225392785),560129171911), ((((8324167,8328121),238),15934681278028),560367272327)), (((((8324167,8328121),560367),15934681278028),560367272327), ((((8328121,8332171),248),15935156167735),560615406631)),
    (((((8328121,8332171),560615),15935156167735),560615406631), ((((8332171,8336201),254),15935642353702),560869557775)), (((((8332171,8336201),560869),15935642353702),560869557775), ((((8336201,8340187),253),15936125904236),561122446157)), (((((8336201,8340187),561122),15936125904236),561122446157), ((((8340187,8344013),250),15936603945415),561372565929)), (((((8340187,8344013),561372),15936603945415),561372565929), ((((8344013,8347657),240),15937062582938),561612638715)),
    (((((8344013,8347657),561612),15937062582938),561612638715), ((((8347657,8351227),229),15937499207922),561841284993)), (((((8347657,8351227),561841),15937499207922),561841284993), ((((8351227,8354729),224),15937926781413),562065281997)), (((((8351227,8354729),562065),15937926781413),562065281997), ((((8354729,8358397),220),15938346033094),562285006554)), (((((8354729,8358397),562285),15938346033094),562285006554), ((((8358397,8362231),230),15938784969541),562515140186)),
    (((((8358397,8362231),562515),15938784969541),562515140186), ((((8362231,8366161),240),15939243564766),562755682035)), (((((8362231,8366161),562755),15939243564766),562755682035), ((((8366161,8370133),247),15939713424641),563002239660)), (((((8366161,8370133),563002),15939713424641),563002239660), ((((8370133,8374199),249),15940188081705),563251424869)), (((((8370133,8374199),563251),15940188081705),563251424869), ((((8374199,8378171),255),15940673738594),563506499527)),
    (((((8374199,8378171),563506),15940673738594),563506499527), ((((8378171,8382181),249),15941147940165),563755669728)), (((((8378171,8382181),563755),15941147940165),563755669728), ((((8382181,8385917),252),15941626450412),564007216216)), (((((8382181,8385917),564007),15941626450412),564007216216), ((((8385917,8389813),234),15942072058504),564241567947)), (((((8385917,8389813),564241),15942072058504),564241567947), ((((8389813,8393747),244),15942536539046),564485949179)),
    (((((8389813,8393747),564485),15942536539046),564485949179), ((((8393747,8397611),247),15943005331136),564732706783)), (((((8393747,8397611),564732),15943005331136),564732706783), ((((8397611,8401361),243),15943465567894),564975066621)), (((((8397611,8401361),564975),15943465567894),564975066621), ((((8401361,8405417),235),15943912023793),565210269403)), (((((8401361,8405417),565210),15943912023793),565210269403), ((((8405417,8409413),254),15944394686215),565464657320)),
    (((((8405417,8409413),565464),15944394686215),565464657320), ((((8409413,8413373),251),15944869980950),565715274573)), (((((8409413,8413373),565715),15944869980950),565715274573), ((((8413373,8417347),248),15945340770995),565963626645)), (((((8413373,8417347),565963),15945340770995),565963626645), ((((8417347,8421241),249),15945813002734),566212849360)), (((((8417347,8421241),566212),15945813002734),566212849360), ((((8421241,8425237),245),15946275511833),566457047852)),
    (((((8421241,8425237),566457),15946275511833),566457047852), ((((8425237,8429423),250),15946749913674),566707635553)), (((((8425237,8429423),566707),15946749913674),566707635553), ((((8429423,8433631),263),15947246630914),566970130092)), (((((8429423,8433631),566970),15947246630914),566970130092), ((((8433631,8437861),263),15947745710156),567233995962)), (((((8433631,8437861),567233),15947745710156),567233995962), ((((8437861,8442337),266),15948247147741),567499233039)),
    (((((8437861,8442337),567499),15948247147741),567499233039), ((((8442337,8447093),280),15948777473288),567779886173)), (((((8442337,8447093),567779),15948777473288),567779886173), ((((8447093,8451797),299),15949340665786),568078085580)), (((((8447093,8451797),568078),15949340665786),568078085580), ((((8451797,8456347),295),15949897388758),568373014252)), (((((8451797,8456347),568373),15949897388758),568373014252), ((((8456347,8460817),285),15950435590955),568658277729)),
    (((((8456347,8460817),568658),15950435590955),568658277729), ((((8460817,8465377),280),15950964048339),568938516214)), (((((8460817,8465377),568938),15950964048339),568938516214), ((((8465377,8470109),286),15951502858201),569224387521)), (((((8465377,8470109),569224),15951502858201),569224387521), ((((8470109,8474777),297),15952061684813),569521031487)), (((((8470109,8474777),569521),15952061684813),569521031487), ((((8474777,8479403),292),15952612647520),569813653183)),
    (((((8474777,8479403),569813),15952612647520),569813653183), ((((8479403,8483837),290),15953158353668),570103632068)), (((((8479403,8483837),570103),15953158353668),570103632068), ((((8483837,8488177),278),15953681131170),570381566205)), (((((8483837,8488177),570381),15953681131170),570381566205), ((((8488177,8492521),272),15954192561352),570653599371)), (((((8488177,8492521),570653),15954192561352),570653599371), ((((8492521,8496749),272),15954704201110),570925874529)),
    (((((8492521,8496749),570925),15954704201110),570925874529), ((((8496749,8501033),265),15955201927039),571190870605)), (((((8496749,8501033),571190),15955201927039),571190870605), ((((8501033,8505373),269),15955705992817),571459368134)), (((((8501033,8505373),571459),15955705992817),571459368134), ((((8505373,8509597),272),15956216388736),571731366787)), (((((8505373,8509597),571731),15956216388736),571731366787), ((((8509597,8513693),265),15956712892709),571996087078)),
    (((((8509597,8513693),571996),15956712892709),571996087078), ((((8513693,8517823),256),15957194115797),572252777677)), (((((8513693,8517823),572252),15957194115797),572252777677), ((((8517823,8521949),259),15957679099059),572511591173)), (((((8517823,8521949),572511),15957679099059),572511591173), ((((8521949,8525831),259),15958163377850),572770146150)), (((((8521949,8525831),572770),15958163377850),572770146150), ((((8525831,8529769),243),15958618803727),573013403753)),
    (((((8525831,8529769),573013),15958618803727),573013403753), ((((8529769,8533751),247),15959080587550),573260163390)), (((((8529769,8533751),573260),15959080587550),573260163390), ((((8533751,8537561),249),15959547314238),573509672860)), (((((8533751,8537561),573509),15959547314238),573509672860), ((((8537561,8541289),239),15959993677128),573748398095)), (((((8537561,8541289),573748),15959993677128),573748398095), ((((8541289,8545091),233),15960430240488),573981978951)),
    (((((8541289,8545091),573981),15960430240488),573981978951), ((((8545091,8548843),239),15960875273324),574220189757)), (((((8545091,8548843),574220),15960875273324),574220189757), ((((8548843,8552623),235),15961314259466),574455261349)), (((((8548843,8552623),574455),15961314259466),574455261349), ((((8552623,8556199),237),15961756326839),574692080671)), (((((8552623,8556199),574692),15961756326839),574692080671), ((((8556199,8559989),224),15962174356796),574916113231)),
    (((((8556199,8559989),574916),15962174356796),574916113231), ((((8559989,8563783),237),15962617212422),575153546259)), (((((8559989,8563783),575153),15962617212422),575153546259), ((((8563783,8567899),238),15963060339097),575391223280)), (((((8563783,8567899),575391),15963060339097),575391223280), ((((8567899,8571677),258),15963540852346),575649064692)), (((((8567899,8571677),575649),15963540852346),575649064692), ((((8571677,8575199),236),15963981703400),575885725708)),
    (((((8571677,8575199),575885),15963981703400),575885725708), ((((8575199,8578607),221),15964392507101),576106344518)), (((((8575199,8578607),576106),15964392507101),576106344518), ((((8578607,8581927),213),15964789853329),576319816941)), (((((8578607,8581927),576319),15964789853329),576319816941), ((((8581927,8585389),208),15965176787681),576527772058)), (((((8581927,8585389),576527),15965176787681),576527772058), ((((8585389,8588911),217),15965580112238),576744616274)),
    (((((8585389,8588911),576744),15965580112238),576744616274), ((((8588911,8592461),221),15965990259966),576965213002)), (((((8588911,8592461),576965),15965990259966),576965213002), ((((8592461,8596031),222),15966403498218),577187557747)), (((((8592461,8596031),577187),15966403498218),577187557747), ((((8596031,8599519),224),15966818892432),577411149336)), (((((8596031,8599519),577411),15966818892432),577411149336), ((((8599519,8603047),218),15967224578794),577629599591)),
    (((((8599519,8603047),577629),15967224578794),577629599591), ((((8603047,8606527),221),15967634750168),577850549364)), (((((8603047,8606527),577850),15967634750168),577850549364), ((((8606527,8609813),218),15968039176223),578068487459)), (((((8606527,8609813),578068),15968039176223),578068487459), ((((8609813,8613001),206),15968420906609),578274271066)), (((((8609813,8613001),578274),15968420906609),578274271066), ((((8613001,8616203),199),15968791113249),578473912786)),
    (((((8613001,8616203),578473),15968791113249),578473912786), ((((8616203,8619433),201),15969162807734),578674426568)), (((((8616203,8619433),578674),15969162807734),578674426568), ((((8619433,8622683),202),15969537612592),578876689022)), (((((8619433,8622683),578876),15969537612592),578876689022), ((((8622683,8625997),204),15969914596490),579080199085)), (((((8622683,8625997),579080),15969914596490),579080199085), ((((8625997,8629193),207),15970298857785),579287711785)),
    (((((8625997,8629193),579287),15970298857785),579287711785), ((((8629193,8632621),200),15970669297061),579487830952)), (((((8629193,8632621),579487),15970669297061),579487830952), ((((8632621,8636057),215),15971066474328),579702471759)), (((((8632621,8636057),579702),15971066474328),579702471759), ((((8636057,8639291),215),15971464420257),579917608122)), (((((8636057,8639291),579917),15971464420257),579917608122), ((((8639291,8642591),203),15971838826613),580120091875)),
    (((((8639291,8642591),580120),15971838826613),580120091875), ((((8642591,8646221),206),15972220729470),580326703058)), (((((8642591,8646221),580326),15972220729470),580326703058), ((((8646221,8649803),227),15972640654224),580553969655)), (((((8646221,8649803),580553),15972640654224),580553969655), ((((8649803,8653199),225),15973054853472),580778225218)), (((((8649803,8653199),580778),15973054853472),580778225218), ((((8653199,8656357),212),15973447386520),580990830651)),
    (((((8653199,8656357),580990),15973447386520),580990830651), ((((8656357,8659559),198),15973812271679),581188531487)), (((((8656357,8659559),581188),15973812271679),581188531487), ((((8659559,8662453),200),15974182104849),581388982253)), (((((8659559,8662453),581388),15974182104849),581388982253), ((((8662453,8665651),182),15974516246176),581570147691)), (((((8662453,8665651),581570),15974516246176),581570147691), ((((8665651,8668831),200),15974885357540),581770339232))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((8282137,8285617),557729),15929619334096),557729210699), true)) = (((((8665651,8668831),581770),15974885357540),581770339232), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 8282137 8285617 557729 15929619334096 557729210699 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 8285617 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk43 :
    (2 ≤ 8665651 ∧ 0 < 15974885357540 ∧ 8665651 ≤ 8668831 ∧ 581770 = ((Finset.range 8668831).filter Nat.Prime).card ∧ Real.log (8665651:ℝ) ≤ (15974885357540:ℝ)/1000000000000 ∧ (581770339232:ℝ)/1000000 ≤ liPV (8665651:ℝ) ∧ 581770 * 1000000 + 1 ≤ 581770339232) →
    (∀ p : ℕ, 10201 ≤ p → p < 8668831 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 8975641 ∧ 0 < 16010032659951 ∧ 8975641 ≤ 8979199 ∧ 601153 = ((Finset.range 8979199).filter Nat.Prime).card ∧ Real.log (8975641:ℝ) ≤ (16010032659951:ℝ)/1000000000000 ∧ (601153732764:ℝ)/1000000 ≤ liPV (8975641:ℝ) ∧ 601153 * 1000000 + 1 ≤ 601153732764)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 8979199 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((8665651,8668831),581770),15974885357540),581770339232), ((((8668831,8671991),199),15975252256308),581969399406)), (((((8668831,8671991),581969),15975252256308),581969399406), ((((8671991,8675377),198),15975616714238),582167203101)), (((((8671991,8675377),582167),15975616714238),582167203101), ((((8675377,8678899),212),15976007090468),582379148509)), (((((8675377,8678899),582379),15976007090468),582379148509), ((((8678899,8682467),220),15976412984677),582599601292)),
    (((((8678899,8682467),582599),15976412984677),582599601292), ((((8682467,8685791),223),15976824012250),582822927646)), (((((8682467,8685791),582822),15976824012250),582822927646), ((((8685791,8689169),208),15977206779486),583030976514)), (((((8685791,8689169),583030),15977206779486),583030976514), ((((8689169,8692429),212),15977595614920),583242400132)), (((((8689169,8692429),583242),15977595614920),583242400132), ((((8692429,8695769),204),15977970724280),583446433441)),
    (((((8692429,8695769),583446),15977970724280),583446433441), ((((8695769,8699069),209),15978354892905),583655468735)), (((((8695769,8699069),583655),15978354892905),583655468735), ((((8699069,8702279),206),15978734315818),583861995678)), (((((8699069,8702279),583861),15978734315818),583861995678), ((((8702279,8705507),201),15979103252759),584062885363)), (((((8702279,8705507),584062),15979103252759),584062885363), ((((8705507,8708663),202),15979474121295),584264896856)),
    (((((8705507,8708663),584264),15979474121295),584264896856), ((((8708663,8711869),198),15979836584743),584462397985)), (((((8708663,8711869),584462),15979836584743),584462397985), ((((8711869,8714989),201),15980204656172),584663023506)), (((((8711869,8714989),584663),15980204656172),584663023506), ((((8714989,8718043),195),15980562724166),584858262871)), (((((8714989,8718043),584858),15980562724166),584858262871), ((((8718043,8720953),191),15980913093516),585049367937)),
    (((((8718043,8720953),585049),15980913093516),585049367937), ((((8720953,8723947),182),15981246828330),585231458257)), (((((8720953,8723947),585231),15981246828330),585231458257), ((((8723947,8726801),187),15981590080517),585418800825)), (((((8723947,8726801),585418),15981590080517),585418800825), ((((8726801,8729729),179),15981917172518),585597379474)), (((((8726801,8729729),585597),15981917172518),585597379474), ((((8729729,8732473),183),15982252634381),585780584606)),
    (((((8729729,8732473),585780),15982252634381),585780584606), ((((8732473,8735443),172),15982566913191),585952273357)), (((((8732473,8735443),585952),15982566913191),585952273357), ((((8735443,8738383),186),15982906965209),586138098850)), (((((8735443,8738383),586138),15982906965209),586138098850), ((((8738383,8741309),184),15983243468507),586322043425)), (((((8738383,8741309),586322),15983243468507),586322043425), ((((8741309,8744191),183),15983578257019),586505108229)),
    (((((8741309,8744191),586505),15983578257019),586505108229), ((((8744191,8747407),180),15983907901586),586685416431)), (((((8744191,8747407),586685),15983907901586),586685416431), ((((8747407,8750509),201),15984275620996),586886616475)), (((((8747407,8750509),586886),15984275620996),586886616475), ((((8750509,8753587),194),15984630177510),587080680043)), (((((8750509,8753587),587080),15984630177510),587080680043), ((((8753587,8756707),193),15984981866628),587273237899)),
    (((((8753587,8756707),587273),15984981866628),587273237899), ((((8756707,8759749),195),15985338228440),587468418927)), (((((8756707,8759749),587468),15985338228440),587468418927), ((((8759749,8762639),190),15985685558978),587658716241)), (((((8759749,8762639),587658),15985685558978),587658716241), ((((8762639,8765377),181),15986015422697),587839501115)), (((((8762639,8765377),587839),15986015422697),587839501115), ((((8765377,8768077),171),15986327836839),588010774140)),
    (((((8765377,8768077),588010),15986327836839),588010774140), ((((8768077,8770777),169),15986635819514),588179666833)), (((((8768077,8770777),588179),15986635819514),588179666833), ((((8770777,8773483),169),15986943707365),588348556273)), (((((8770777,8773483),588348),15986943707365),588348556273), ((((8773483,8776181),169),15987252184330),588517817760)), (((((8773483,8776181),588517),15987252184330),588517817760), ((((8776181,8779087),169),15987559654608),588686575593)),
    (((((8776181,8779087),588686),15987559654608),588686575593), ((((8779087,8781859),182),15987890723326),588868340036)), (((((8779087,8781859),588868),15987890723326),588868340036), ((((8781859,8784401),173),15988206423862),589041719542)), (((((8781859,8784401),589041),15988206423862),589041719542), ((((8784401,8786893),159),15988495842330),589200710294)), (((((8784401,8786893),589200),15988495842330),589200710294), ((((8786893,8789369),156),15988779486782),589356570976)),
    (((((8786893,8789369),589356),15988779486782),589356570976), ((((8789369,8792123),155),15989061230423),589511428209)), (((((8789369,8792123),589511),15989061230423),589511428209), ((((8792123,8794867),172),15989374514419),589683669278)), (((((8792123,8794867),589683),15989374514419),589683669278), ((((8794867,8797553),172),15989686563273),589855281569)), (((((8794867,8797553),589855),15989686563273),589855281569), ((((8797553,8800261),168),15989991922062),590023263244)),
    (((((8797553,8800261),590023),15989991922062),590023263244), ((((8800261,8803057),169),15990299687565),590192617545)), (((((8800261,8803057),590192),15990299687565),590192617545), ((((8803057,8805851),175),15990617354954),590367471816)), (((((8803057,8805851),590367),15990617354954),590367471816), ((((8805851,8808671),175),15990934694341),590542197543)), (((((8805851,8808671),590542),15990934694341),590542197543), ((((8808671,8811601),176),15991254884697),590718545692)),
    (((((8808671,8811601),590718),15991254884697),590718545692), ((((8811601,8814493),183),15991587456185),590901768930)), (((((8811601,8814493),590901),15991587456185),590901768930), ((((8814493,8817329),181),15991915606034),591082612158)), (((((8814493,8817329),591082),15991915606034),591082612158), ((((8817329,8820377),177),15992237297126),591259949978)), (((((8817329,8820377),591259),15992237297126),591259949978), ((((8820377,8823449),191),15992582920309),591450540386)),
    (((((8820377,8823449),591450),15992582920309),591450540386), ((((8823449,8826277),192),15992931144106),591642627339)), (((((8823449,8826277),591642),15992931144106),591642627339), ((((8826277,8828993),177),15993251602343),591819453689)), (((((8826277,8828993),591819),15993251602343),591819453689), ((((8828993,8831897),170),15993559272521),591989273680)), (((((8828993,8831897),591989),15993559272521),591989273680), ((((8831897,8834933),181),15993888134774),592170844903)),
    (((((8831897,8834933),592170),15993888134774),592170844903), ((((8834933,8837921),190),15994231829715),592360665372)), (((((8834933,8837921),592360),15994231829715),592360665372), ((((8837921,8840963),187),15994569975443),592547480745)), (((((8837921,8840963),592547),15994569975443),592547480745), ((((8840963,8844229),190),15994914114818),592737668243)), (((((8840963,8844229),592737),15994914114818),592737668243), ((((8844229,8847413),204),15995283463372),592941855789)),
    (((((8844229,8847413),592941),15995283463372),592941855789), ((((8847413,8850463),199),15995643407355),593140912227)), (((((8847413,8850463),593140),15995643407355),593140912227), ((((8850463,8853469),191),15995988081489),593331587090)), (((((8850463,8853469),593331),15995988081489),593331587090), ((((8853469,8856569),188),15996327667073),593519507214)), (((((8853469,8856569),593519),15996327667073),593519507214), ((((8856569,8859943),194),15996677751025),593713299571)),
    (((((8856569,8859943),593713),15996677751025),593713299571), ((((8859943,8863237),211),15997058638646),593924215853)), (((((8859943,8863237),593924),15997058638646),593924215853), ((((8863237,8866709),206),15997430355240),594130126313)), (((((8863237,8866709),594130),15997430355240),594130126313), ((((8866709,8870369),217),15997822009006),594347158511)), (((((8866709,8870369),594347),15997822009006),594347158511), ((((8870369,8873707),228),15998234703821),594575936701)),
    (((((8870369,8873707),594575),15998234703821),594575936701), ((((8873707,8877119),209),15998610942071),594784582266)), (((((8873707,8877119),594784),15998610942071),594784582266), ((((8877119,8880439),213),15998995374892),594997848217)), (((((8877119,8880439),594997),15998995374892),594997848217), ((((8880439,8883803),208),15999369300186),595205358820)), (((((8880439,8883803),595205),15999369300186),595205358820), ((((8883803,8887133),210),15999748038559),595415614618)),
    (((((8883803,8887133),595415),15999748038559),595415614618), ((((8887133,8890621),208),16000122807795),595623740456)), (((((8887133,8890621),595623),16000122807795),595623740456), ((((8890621,8894003),218),16000515208326),595841736108)), (((((8890621,8894003),595841),16000515208326),595841736108), ((((8894003,8897359),212),16000895536868),596053101788)), (((((8894003,8897359),596053),16000895536868),596053101788), ((((8897359,8900807),209),16001272798604),596262837574)),
    (((((8897359,8900807),596262),16001272798604),596262837574), ((((8900807,8904451),216),16001660254262),596478317821)), (((((8900807,8904451),596478),16001660254262),596478317821), ((((8904451,8908087),228),16002069571562),596706041276)), (((((8904451,8908087),596706),16002069571562),596706041276), ((((8908087,8911549),227),16002477823330),596933258985)), (((((8908087,8911549),596933),16002477823330),596933258985), ((((8911549,8914957),216),16002866383462),597149597853)),
    (((((8911549,8914957),597149),16002866383462),597149597853), ((((8914957,8918407),213),16003248735456),597362557155)), (((((8914957,8918407),597362),16003248735456),597362557155), ((((8918407,8921791),216),16003635650685),597578135774)), (((((8918407,8921791),597578),16003635650685),597578135774), ((((8921791,8924999),211),16004015018678),597789585218)), (((((8921791,8924999),597789),16004015018678),597789585218), ((((8924999,8928079),201),16004374523110),597990032664)),
    (((((8924999,8928079),597990),16004374523110),597990032664), ((((8928079,8931113),192),16004719561657),598182477971)), (((((8928079,8931113),598182),16004719561657),598182477971), ((((8931113,8934253),190),16005059330673),598372045039)), (((((8931113,8934253),598372),16005059330673),598372045039), ((((8934253,8937241),196),16005410848805),598568230846)), (((((8934253,8937241),598568),16005410848805),598568230846), ((((8937241,8940161),186),16005745236075),598754915761)),
    (((((8937241,8940161),598754),16005745236075),598754915761), ((((8940161,8943313),183),16006071905469),598937348389)), (((((8940161,8943313),598937),16006071905469),598937348389), ((((8943313,8946373),197),16006424409691),599134271487)), (((((8943313,8946373),599134),16006424409691),599134271487), ((((8946373,8949443),191),16006766506254),599325442681)), (((((8946373,8949443),599325),16006766506254),599325442681), ((((8949443,8952457),192),16007109603215),599517234513)),
    (((((8949443,8952457),599517),16007109603215),599517234513), ((((8952457,8955511),188),16007446327255),599705523863)), (((((8952457,8955511),599705),16007446327255),599705523863), ((((8955511,8958743),191),16007787404483),599896308038)), (((((8955511,8958743),599896),16007787404483),599896308038), ((((8958743,8962027),202),16008148234473),600098207492)), (((((8958743,8962027),600098),16008148234473),600098207492), ((((8962027,8965303),205),16008514736588),600303350668)),
    (((((8962027,8965303),600303),16008514736588),600303350668), ((((8965303,8968657),204),16008880212099),600507989426)), (((((8965303,8968657),600507),16008880212099),600507989426), ((((8968657,8972081),210),16009254251079),600717495696)), (((((8968657,8972081),600717),16009254251079),600717495696), ((((8972081,8975641),214),16009635952217),600931369440)), (((((8972081,8975641),600931),16009635952217),600931369440), ((((8975641,8979199),222),16010032659951),601153732764))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((8665651,8668831),581770),15974885357540),581770339232), true)) = (((((8975641,8979199),601153),16010032659951),601153732764), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 8665651 8668831 581770 15974885357540 581770339232 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 8668831 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk44 :
    (2 ≤ 8975641 ∧ 0 < 16010032659951 ∧ 8975641 ≤ 8979199 ∧ 601153 = ((Finset.range 8979199).filter Nat.Prime).card ∧ Real.log (8975641:ℝ) ≤ (16010032659951:ℝ)/1000000000000 ∧ (601153732764:ℝ)/1000000 ≤ liPV (8975641:ℝ) ∧ 601153 * 1000000 + 1 ≤ 601153732764) →
    (∀ p : ℕ, 10201 ≤ p → p < 8979199 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 9351163 ∧ 0 < 16051019028261 ∧ 9351163 ≤ 9354619 ∧ 624578 = ((Finset.range 9354619).filter Nat.Prime).card ∧ Real.log (9351163:ℝ) ≤ (16051019028261:ℝ)/1000000000000 ∧ (624578973197:ℝ)/1000000 ≤ liPV (9351163:ℝ) ∧ 624578 * 1000000 + 1 ≤ 624578973197)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 9354619 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((8975641,8979199),601153),16010032659951),601153732764), ((((8979199,8982559),222),16010428987633),601375965660)), (((((8979199,8982559),601375),16010428987633),601375965660), ((((8982559,8985881),210),16010803115828),601585826415)), (((((8982559,8985881),601585),16010803115828),601585826415), ((((8985881,8989027),208),16011172875256),601793308924)), (((((8985881,8989027),601793),16011172875256),601793308924), ((((8989027,8992259),196),16011522918777),601989794566)),
    (((((8989027,8992259),601989),16011522918777),601989794566), ((((8992259,8995339),202),16011882403638),602191646926)), (((((8992259,8995339),602191),16011882403638),602191646926), ((((8995339,8998411),193),16012224861819),602384002013)), (((((8995339,8998411),602384),16012224861819),602384002013), ((((8998411,9001507),191),16012566313717),602575853379)), (((((8998411,9001507),602575),16012566313717),602575853379), ((((9001507,9004991),194),16012910315289),602769199446)),
    (((((9001507,9004991),602769),16012910315289),602769199446), ((((9004991,9008423),217),16013297286710),602986771255)), (((((9004991,9008423),602986),16013297286710),602986771255), ((((9008423,9012149),215),16013678336083),603201090584)), (((((9008423,9012149),603201),16013678336083),603201090584), ((((9012149,9015889),232),16014091863475),603433763664)), (((((9012149,9015889),603433),16014091863475),603433763664), ((((9015889,9019697),234),16014506772748),603667304944)),
    (((((9015889,9019697),603667),16014506772748),603667304944), ((((9019697,9023381),238),16014929049027),603905086214)), (((((9019697,9023381),603905),16014929049027),603905086214), ((((9023381,9027301),230),16015337405081),604135118641)), (((((9023381,9027301),604135),16015337405081),604135118641), ((((9027301,9031259),244),16015771737709),604379880691)), (((((9027301,9031259),604379),16015771737709),604379880691), ((((9031259,9035107),248),16016210089391),604627008701)),
    (((((9031259,9035107),604627),16016210089391),604627008701), ((((9035107,9039091),240),16016636074348),604867262092)), (((((9035107,9039091),604867),16016636074348),604867262092), ((((9039091,9043109),249),16017076923793),605116000037)), (((((9039091,9043109),605116),16017076923793),605116000037), ((((9043109,9046903),250),16017521338751),605366853813)), (((((9043109,9046903),605366),16017521338751),605366853813), ((((9046903,9050861),237),16017940796745),605603716322)),
    (((((9046903,9050861),605603),16017940796745),605603716322), ((((9050861,9055043),247),16018378198855),605850810875)), (((((9050861,9055043),605850),16018378198855),605850810875), ((((9055043,9059329),261),16018840147630),606111882227)), (((((9055043,9059329),606111),16018840147630),606111882227), ((((9059329,9063529),268),16019313363052),606379438218)), (((((9059329,9063529),606379),16019313363052),606379438218), ((((9063529,9067687),262),16019776866114),606641617945)),
    (((((9063529,9067687),606641),16019776866114),606641617945), ((((9067687,9071779),260),16020235522620),606901168404)), (((((9067687,9071779),606901),16020235522620),606901168404), ((((9071779,9075991),255),16020686693573),607156591761)), (((((9071779,9075991),607156),16020686693573),607156591761), ((((9075991,9080237),263),16021150882847),607419498029)), (((((9075991,9080237),607419),16021150882847),607419498029), ((((9080237,9084217),265),16021618601152),607684518814)),
    (((((9080237,9084217),607684),16021618601152),607684518814), ((((9084217,9088141),248),16022056819672),607932929766)), (((((9084217,9088141),607932),16022056819672),607932929766), ((((9088141,9091961),245),16022488684384),608177838839)), (((((9088141,9091961),608177),16022488684384),608177838839), ((((9091961,9095857),239),16022908924058),608416250608)), (((((9091961,9095857),608416),16022908924058),608416250608), ((((9095857,9099863),243),16023337342692),608659399208)),
    (((((9095857,9099863),608659),16023337342692),608659399208), ((((9099863,9103609),250),16023777666029),608909406110)), (((((9099863,9103609),608909),16023777666029),608909406110), ((((9103609,9107321),234),16024189235873),609143180688)), (((((9103609,9107321),609143),16024189235873),609143180688), ((((9107321,9111233),231),16024596903144),609374827525)), (((((9107321,9111233),609374),16024596903144),609374827525), ((((9111233,9115279),244),16025026355457),609618948957)),
    (((((9111233,9115279),609618),16025026355457),609618948957), ((((9115279,9119533),253),16025470324120),609871425541)), (((((9115279,9119533),609871),16025470324120),609871425541), ((((9119533,9123833),265),16025936904208),610136874102)), (((((9119533,9123833),610136),16025936904208),610136874102), ((((9123833,9128123),269),16026408308454),610405185199)), (((((9123833,9128123),610405),16026408308454),610405185199), ((((9128123,9132499),267),16026878395067),610672864454)),
    (((((9128123,9132499),610672),16026878395067),610672864454), ((((9132499,9136741),273),16027357677766),610945901687)), (((((9132499,9136741),610945),16027357677766),610945901687), ((((9136741,9140669),265),16027822064910),611210570299)), (((((9136741,9140669),611210),16027822064910),611210570299), ((((9140669,9144467),245),16028251885117),611455640857)), (((((9140669,9144467),611455),16028251885117),611455640857), ((((9144467,9148471),237),16028667304512),611692594380)),
    (((((9144467,9148471),611692),16028667304512),611692594380), ((((9148471,9152461),250),16029105069083),611942393394)), (((((9148471,9152461),611942),16029105069083),611942393394), ((((9152461,9156611),249),16029541112458),612191312200)), (((((9152461,9156611),612191),16029541112458),612191312200), ((((9156611,9160771),259),16029994439648),612450205530)), (((((9156611,9160771),612450),16029994439648),612450205530), ((((9160771,9165151),259),16030448653038),612709715353)),
    (((((9160771,9165151),612709),16030448653038),612709715353), ((((9165151,9169339),273),16030926664469),612982941309)), (((((9165151,9169339),612982),16030926664469),612982941309), ((((9169339,9173569),262),16031383508383),613244182619)), (((((9169339,9173569),613244),16031383508383),613244182619), ((((9173569,9177733),264),16031844722067),613508036273)), (((((9173569,9177733),613508),16031844722067),613508036273), ((((9177733,9181723),259),16032298531839),613767765649)),
    (((((9177733,9181723),613767),16032298531839),613767765649), ((((9181723,9185741),249),16032733185249),614016634884)), (((((9181723,9185741),614016),16032733185249),614016634884), ((((9185741,9189643),251),16033170698025),614267243754)), (((((9185741,9189643),614267),16033170698025),614267243754), ((((9189643,9193607),243),16033595396641),614510610981)), (((((9189643,9193607),614510),16033595396641),614510610981), ((((9193607,9197429),247),16034026658804),614757838540)),
    (((((9193607,9197429),614757),16034026658804),614757838540), ((((9197429,9201221),239),16034442296082),614996203519)), (((((9197429,9201221),614996),16034442296082),614996203519), ((((9201221,9205307),236),16034854500246),615232691396)), (((((9201221,9205307),615232),16034854500246),615232691396), ((((9205307,9209323),255),16035298473176),615487507765)), (((((9205307,9209323),615487),16035298473176),615487507765), ((((9209323,9213199),250),16035734648117),615737951831)),
    (((((9209323,9213199),615737),16035734648117),615737951831), ((((9213199,9217129),242),16036155437417),615979658818)), (((((9213199,9217129),615979),16036155437417),615979658818), ((((9217129,9220847),245),16036581908403),616224726766)), (((((9217129,9220847),616224),16036581908403),616224726766), ((((9220847,9224503),232),16036985206473),616456568766)), (((((9220847,9224503),616456),16036985206473),616456568766), ((((9224503,9228169),228),16037381620752),616684538970)),
    (((((9224503,9228169),616684),16037381620752),616684538970), ((((9228169,9231641),229),16037778961588),616913127067)), (((((9228169,9231641),616913),16037778961588),616913127067), ((((9231641,9235103),216),16038155130146),617129613356)), (((((9231641,9235103),617129),16038155130146),617129613356), ((((9235103,9238613),216),16038530074430),617345471070)), (((((9235103,9238613),617345),16038530074430),617345471070), ((((9238613,9242137),219),16038910073782),617564316461)),
    (((((9238613,9242137),617564),16038910073782),617564316461), ((((9242137,9245791),220),16039291443592),617784029525)), (((((9242137,9245791),617784),16039291443592),617784029525), ((((9245791,9249379),227),16039686728565),618011842266)), (((((9245791,9249379),618011),16039686728565),618011842266), ((((9249379,9252629),224),16040074721761),618235534700)), (((((9249379,9252629),618235),16040074721761),618235534700), ((((9252629,9256151),203),16040426034986),618438149989)),
    (((((9252629,9256151),618438),16040426034986),618438149989), ((((9256151,9259451),219),16040806611129),618657717610)), (((((9256151,9259451),618657),16040806611129),618657717610), ((((9259451,9262991),206),16041163067273),618863440638)), (((((9259451,9262991),618863),16041163067273),618863440638), ((((9262991,9266531),221),16041545306295),619084120259)), (((((9262991,9266531),619084),16041545306295),619084120259), ((((9266531,9270011),220),16041927399266),619304794623)),
    (((((9266531,9270011),619304),16041927399266),619304794623), ((((9270011,9273479),217),16042302873835),619521723621)), (((((9270011,9273479),619521),16042302873835),619521723621), ((((9273479,9276989),216),16042676913463),619737899538)), (((((9273479,9276989),619737),16042676913463),619737899538), ((((9276989,9280471),219),16043055340579),619956688372)), (((((9276989,9280471),619956),16043055340579),619956688372), ((((9280471,9283943),217),16043430607459),620173726783)),
    (((((9280471,9283943),620173),16043430607459),620173726783), ((((9283943,9287483),217),16043804656438),620390136825)), (((((9283943,9287483),620390),16043804656438),620390136825), ((((9287483,9291127),220),16044185887266),620610780119)), (((((9287483,9291127),620610),16044185887266),620610780119), ((((9291127,9294793),227),16044578166350),620837900114)), (((((9291127,9294793),620837),16044578166350),620837900114), ((((9294793,9298321),229),16044972658531),621066385703)),
    (((((9294793,9298321),621066),16044972658531),621066385703), ((((9298321,9301739),220),16045352153871),621286265058)), (((((9298321,9301739),621286),16045352153871),621286265058), ((((9301739,9305111),213),16045719679573),621499283806)), (((((9301739,9305111),621499),16045719679573),621499283806), ((((9305111,9308617),210),16046082126742),621709430933)), (((((9305111,9308617),621709),16046082126742),621709430933), ((((9308617,9312067),218),16046458837958),621927924070)),
    (((((9308617,9312067),621927),16046458837958),621927924070), ((((9312067,9315419),215),16046829393632),622142922293)), (((((9312067,9315419),622142),16046829393632),622142922293), ((((9315419,9318899),209),16047189291908),622351808566)), (((((9315419,9318899),622351),16047189291908),622351808566), ((((9318899,9322637),217),16047562796327),622568666447)), (((((9318899,9322637),622568),16047562796327),622568666447), ((((9322637,9326167),233),16047963836248),622801596102)),
    (((((9322637,9326167),622801),16047963836248),622801596102), ((((9326167,9329773),220),16048342412810),623021559106)), (((((9326167,9329773),623021),16048342412810),623021559106), ((((9329773,9333383),225),16048728992104),623246252501)), (((((9329773,9333383),623246),16048728992104),623246252501), ((((9333383,9337039),225),16049115850582),623471189719)), (((((9333383,9337039),623471),16049115850582),623471189719), ((((9337039,9340679),227),16049507486086),623698987648)),
    (((((9337039,9340679),623698),16049507486086),623698987648), ((((9340679,9344353),227),16049897255335),623925783129)), (((((9340679,9344353),623925),16049897255335),623925783129), ((((9344353,9347827),229),16050290511291),624154691445)), (((((9344353,9347827),624154),16050290511291),624154691445), ((((9347827,9351163),217),16050662217540),624371133617)), (((((9347827,9351163),624371),16050662217540),624371133617), ((((9351163,9354619),207),16051019028261),624578973197))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((8975641,8979199),601153),16010032659951),601153732764), true)) = (((((9351163,9354619),624578),16051019028261),624578973197), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 8975641 8979199 601153 16010032659951 601153732764 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 8979199 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk45 :
    (2 ≤ 9351163 ∧ 0 < 16051019028261 ∧ 9351163 ≤ 9354619 ∧ 624578 = ((Finset.range 9354619).filter Nat.Prime).card ∧ Real.log (9351163:ℝ) ≤ (16051019028261:ℝ)/1000000000000 ∧ (624578973197:ℝ)/1000000 ≤ liPV (9351163:ℝ) ∧ 624578 * 1000000 + 1 ≤ 624578973197) →
    (∀ p : ℕ, 10201 ≤ p → p < 9354619 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 9730387 ∧ 0 < 16090771977128 ∧ 9730387 ≤ 9734051 ∧ 648175 = ((Finset.range 9734051).filter Nat.Prime).card ∧ Real.log (9730387:ℝ) ≤ (16090771977128:ℝ)/1000000000000 ∧ (648175734364:ℝ)/1000000 ≤ liPV (9730387:ℝ) ∧ 648175 * 1000000 + 1 ≤ 648175734364)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 9734051 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((9351163,9354619),624578),16051019028261),624578973197), ((((9354619,9357919),216),16051388539683),624794284149)), (((((9354619,9357919),624794),16051388539683),624794284149), ((((9357919,9361217),205),16051741244383),624999871579)), (((((9357919,9361217),624999),16051741244383),624999871579), ((((9361217,9364471),206),16052093611079),625205329898)), (((((9361217,9364471),625205),16052093611079),625205329898), ((((9364471,9367781),203),16052441155057),625408042692)),
    (((((9364471,9367781),625408),16052441155057),625408042692), ((((9367781,9371053),206),16052794556244),625614239588)), (((((9367781,9371053),625614),16052794556244),625614239588), ((((9371053,9374399),204),16053143777551),625818064808)), (((((9371053,9374399),625818),16053143777551),625818064808), ((((9374399,9377993),208),16053500770815),626026495182)), (((((9374399,9377993),626026),16053500770815),626026495182), ((((9377993,9381523),224),16053884081921),626250368910)),
    (((((9377993,9381523),626250),16053884081921),626250368910), ((((9381523,9385043),220),16054260424259),626470250814)), (((((9381523,9385043),626470),16054260424259),626470250814), ((((9385043,9388481),219),16054635559492),626689504691)), (((((9385043,9388481),626689),16054635559492),626689504691), ((((9388481,9391847),214),16055001819982),626903646005)), (((((9388481,9391847),626903),16055001819982),626903646005), ((((9391847,9395411),210),16055360280180),627113297952)),
    (((((9391847,9395411),627113),16055360280180),627113297952), ((((9395411,9398911),222),16055739686271),627335277266)), (((((9395411,9398911),627335),16055739686271),627335277266), ((((9398911,9402553),218),16056112139191),627553265315)), (((((9398911,9402553),627553),16056112139191),627553265315), ((((9402553,9406127),227),16056499555837),627780092083)), (((((9402553,9406127),627780),16056499555837),627780092083), ((((9406127,9409837),222),16056879593145),628002678436)),
    (((((9406127,9409837),628002),16056879593145),628002678436), ((((9409837,9413387),231),16057273939144),628233729207)), (((((9409837,9413387),628233),16057273939144),628233729207), ((((9413387,9417047),221),16057651132770),628454810213)), (((((9413387,9417047),628454),16057651132770),628454810213), ((((9417047,9420701),228),16058039865187),628682736180)), (((((9417047,9420701),628682),16058039865187),628682736180), ((((9420701,9424351),228),16058427809655),628910282995)),
    (((((9420701,9424351),628910),16058427809655),628910282995), ((((9424351,9428143),227),16058815179248),629137575230)), (((((9424351,9428143),629137),16058815179248),629137575230), ((((9428143,9432149),236),16059217460248),629373704261)), (((((9428143,9432149),629373),16059217460248),629373704261), ((((9432149,9436249),250),16059642268101),629623152716)), (((((9432149,9436249),629623),16059642268101),629623152716), ((((9436249,9440273),255),16060076857204),629878447599)),
    (((((9436249,9440273),629878),16060076857204),629878447599), ((((9440273,9444187),251),16060503206939),630129003470)), (((((9440273,9444187),630129),16060503206939),630129003470), ((((9444187,9448189),243),16060917727669),630372703770)), (((((9444187,9448189),630372),16060917727669),630372703770), ((((9448189,9451973),249),16061341390640),630621876778)), (((((9448189,9451973),630621),16061341390640),630621876778), ((((9451973,9456113),236),16061741810495),630857470600)),
    (((((9451973,9456113),630857),16061741810495),630857470600), ((((9456113,9460469),258),16062179718391),631115222441)), (((((9456113,9460469),631115),16062179718391),631115222441), ((((9460469,9464713),271),16062640266717),631386414620)), (((((9460469,9464713),631386),16062640266717),631386414620), ((((9464713,9468947),264),16063088769678),631650626520)), (((((9464713,9468947),631650),16063088769678),631650626520), ((((9468947,9473141),264),16063536015492),631914208517)),
    (((((9468947,9473141),631914),16063536015492),631914208517), ((((9473141,9477253),261),16063978838911),632175293134)), (((((9473141,9477253),632175),16063978838911),632175293134), ((((9477253,9481447),256),16064412814065),632431266107)), (((((9477253,9481447),632431),16064412814065),632431266107), ((((9481447,9485803),261),16064855249473),632692336478)), (((((9481447,9485803),632692),16064855249473),632692336478), ((((9485803,9489943),271),16065314567518),632963483502)),
    (((((9485803,9489943),632963),16065314567518),632963483502), ((((9489943,9494179),258),16065750914008),633221178035)), (((((9489943,9494179),633221),16065750914008),633221178035), ((((9494179,9498421),263),16066197181693),633484840851)), (((((9494179,9498421),633484),16066197181693),633484840851), ((((9498421,9502627),264),16066643881996),633748869790)), (((((9498421,9502627),633748),16066643881996),633748869790), ((((9502627,9506639),262),16067086594428),634010650785)),
    (((((9502627,9506639),634010),16067086594428),634010650785), ((((9506639,9510587),250),16067508704369),634260350520)), (((((9506639,9510587),634260),16067508704369),634260350520), ((((9510587,9514619),246),16067923906888),634506060607)), (((((9510587,9514619),634506),16067923906888),634506060607), ((((9514619,9518797),250),16068347765644),634756992016)), (((((9514619,9518797),634756),16068347765644),634756992016), ((((9518797,9522871),261),16068786783010),635017002749)),
    (((((9518797,9522871),635017),16068786783010),635017002749), ((((9522871,9527017),253),16069214686708),635270534380)), (((((9522871,9527017),635270),16069214686708),635270534380), ((((9527017,9531409),258),16069649964866),635528539758)), (((((9527017,9531409),635528),16069649964866),635528539758), ((((9531409,9535441),273),16070110863378),635801846083)), (((((9531409,9535441),635801),16070110863378),635801846083), ((((9535441,9539711),251),16070533796382),636052743351)),
    (((((9535441,9539711),636052),16070533796382),636052743351), ((((9539711,9543991),266),16070981499245),636318443330)), (((((9539711,9543991),636318),16070981499245),636318443330), ((((9543991,9547981),266),16071430049541),636584758131)), (((((9543991,9547981),636584),16071430049541),636584758131), ((((9547981,9552227),249),16071848026277),636833021544)), (((((9547981,9552227),636833),16071848026277),636833021544), ((((9552227,9556367),264),16072292628774),637097206548)),
    (((((9552227,9556367),637097),16072292628774),637097206548), ((((9556367,9560377),257),16072725941668),637354789225)), (((((9556367,9560377),637354),16072725941668),637354789225), ((((9560377,9564787),250),16073145469185),637604276938)), (((((9560377,9564787),637604),16073145469185),637604276938), ((((9564787,9569129),274),16073606641711),637878643689)), (((((9564787,9569129),637878),16073606641711),637878643689), ((((9569129,9573307),270),16074060495495),638148772152)),
    (((((9569129,9573307),638148),16074060495495),638148772152), ((((9573307,9577429),260),16074497012570),638408690499)), (((((9573307,9577429),638408),16074497012570),638408690499), ((((9577429,9581419),257),16074927492117),638665118104)), (((((9577429,9581419),638665),16074927492117),638665118104), ((((9581419,9585053),248),16075344009861),638913327514)), (((((9581419,9585053),638913),16075344009861),638913327514), ((((9585053,9588577),226),16075723213718),639139385327)),
    (((((9585053,9588577),639139),16075723213718),639139385327), ((((9588577,9592003),219),16076090801916),639358595351)), (((((9588577,9592003),639358),16076090801916),639358595351), ((((9592003,9595423),213),16076448038251),639571704492)), (((((9592003,9595423),639571),16076448038251),639571704492), ((((9595423,9598937),213),16076804521716),639784435690)), (((((9595423,9598937),639784),16076804521716),639784435690), ((((9598937,9602497),219),16077170670945),640003008974)),
    (((((9598937,9602497),640003),16077170670945),640003008974), ((((9602497,9606217),221),16077541476590),640224438415)), (((((9602497,9606217),640224),16077541476590),640224438415), ((((9606217,9609881),231),16077928800808),640455814286)), (((((9606217,9609881),640455),16077928800808),640455814286), ((((9609881,9613729),228),16078310147745),640683701631)), (((((9609881,9613729),640683),16078310147745),640683701631), ((((9613729,9617303),240),16078710488791),640923027283)),
    (((((9613729,9617303),640923),16078710488791),640923027283), ((((9617303,9621077),222),16079082179718),641145306219)), (((((9617303,9621077),641145),16079082179718),641145306219), ((((9621077,9624691),235),16079474520452),641380018243)), (((((9621077,9624691),641380),16079474520452),641380018243), ((((9624691,9628253),224),16079850083543),641604774205)), (((((9624691,9628253),641604),16079850083543),641604774205), ((((9628253,9631859),222),16080220104882),641826291132)),
    (((((9628253,9631859),641826),16080220104882),641826291132), ((((9631859,9635687),224),16080594557539),642050539181)), (((((9631859,9635687),642050),16080594557539),642050539181), ((((9635687,9639473),238),16080991909653),642288587137)), (((((9635687,9639473),642288),16080991909653),642288587137), ((((9639473,9643331),236),16081384746866),642524017498)), (((((9639473,9643331),642524),16081384746866),642524017498), ((((9643331,9646961),239),16081784896146),642763919225)),
    (((((9643331,9646961),642763),16081784896146),642763919225), ((((9646961,9650401),226),16082161251264),642989637795)), (((((9646961,9650401),642989),16082161251264),642989637795), ((((9650401,9654067),214),16082517776685),643203537021)), (((((9650401,9654067),643203),16082517776685),643203537021), ((((9654067,9657691),228),16082897585137),643431483710)), (((((9654067,9657691),643431),16082897585137),643431483710), ((((9657691,9661313),225),16083272900534),643656813609)),
    (((((9657691,9661313),643656),16083272900534),643656813609), ((((9661313,9664903),226),16083647868111),643882013901)), (((((9661313,9664903),643882),16083647868111),643882013901), ((((9664903,9668353),223),16084019384196),644105219391)), (((((9664903,9668353),644105),16084019384196),644105219391), ((((9668353,9671749),214),16084376282181),644319715632)), (((((9668353,9671749),644319),16084376282181),644319715632), ((((9671749,9675119),211),16084727469579),644530849893)),
    (((((9671749,9675119),644530),16084727469579),644530849893), ((((9675119,9678629),210),16085075846386),644740363140)), (((((9675119,9678629),644740),16085075846386),644740363140), ((((9678629,9681941),218),16085438566832),644958575378)), (((((9678629,9681941),644958),16085438566832),644958575378), ((((9681941,9685349),206),16085780705524),645164473696)), (((((9681941,9685349),645164),16085780705524),645164473696), ((((9685349,9688747),212),16086132639124),645376335511)),
    (((((9685349,9688747),645376),16086132639124),645376335511), ((((9688747,9692239),211),16086483416786),645587571051)), (((((9688747,9692239),645587),16086483416786),645587571051), ((((9692239,9695747),217),16086843769975),645804645272)), (((((9692239,9695747),645804),16086843769975),645804645272), ((((9695747,9699631),218),16087205643565),646022709211)), (((((9695747,9699631),646022),16087205643565),646022709211), ((((9699631,9703523),242),16087606151363),646264140303)),
    (((((9699631,9703523),646264),16087606151363),646264140303), ((((9703523,9707317),242),16088007323262),646506062650)), (((((9703523,9707317),646506),16088007323262),646506062650), ((((9707317,9711059),235),16088398238860),646741887622)), (((((9707317,9711059),646741),16088398238860),646741887622), ((((9711059,9714743),233),16088783646997),646974474800)), (((((9711059,9714743),646974),16088783646997),646974474800), ((((9714743,9718789),229),16089162936363),647203451497)),
    (((((9714743,9718789),647203),16089162936363),647203451497), ((((9718789,9722789),251),16089579330055),647454921858)), (((((9718789,9722789),647454),16089579330055),647454921858), ((((9722789,9726709),249),16089990819294),647703526793)), (((((9722789,9726709),647703),16089990819294),647703526793), ((((9726709,9730387),244),16090393914538),647947153462)), (((((9726709,9730387),647947),16090393914538),647947153462), ((((9730387,9734051),228),16090771977128),648175734364))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((9351163,9354619),624578),16051019028261),624578973197), true)) = (((((9730387,9734051),648175),16090771977128),648175734364), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 9351163 9354619 624578 16051019028261 624578973197 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 9354619 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem lowchunk46 :
    (2 ≤ 9730387 ∧ 0 < 16090771977128 ∧ 9730387 ≤ 9734051 ∧ 648175 = ((Finset.range 9734051).filter Nat.Prime).card ∧ Real.log (9730387:ℝ) ≤ (16090771977128:ℝ)/1000000000000 ∧ (648175734364:ℝ)/1000000 ≤ liPV (9730387:ℝ) ∧ 648175 * 1000000 + 1 ≤ 648175734364) →
    (∀ p : ℕ, 10201 ≤ p → p < 9734051 → primeCount (p:ℝ) < liPV (p:ℝ)) →
    ((2 ≤ 9996589 ∧ 0 < 16117762242726 ∧ 9996589 ≤ 10002059 ∧ 664705 = ((Finset.range 10002059).filter Nat.Prime).card ∧ Real.log (9996589:ℝ) ≤ (16117762242726:ℝ)/1000000000000 ∧ (664705580456:ℝ)/1000000 ≤ liPV (9996589:ℝ) ∧ 664705 * 1000000 + 1 ≤ 664705580456)) ∧ (∀ p : ℕ, 10201 ≤ p → p < 10002059 → primeCount (p:ℝ) < liPV (p:ℝ)) := by
  intro hs hprev
  obtain ⟨hA2,hCpos,hAB,hK,hlog,hL,hKL⟩ := hs
  let l : List (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) := [
    (((((9730387,9734051),648175),16090771977128),648175734364), ((((9734051,9737587),228),16091148458592),648403439853)), (((((9734051,9737587),648403),16091148458592),648403439853), ((((9737587,9741131),220),16091511653517),648623185515)), (((((9737587,9741131),648623),16091511653517),648623185515), ((((9741131,9744599),220),16091875537840),648843423363)), (((((9741131,9744599),648843),16091875537840),648843423363), ((((9744599,9748133),215),16092231490637),649058933457)),
    (((((9744599,9748133),649058),16092231490637),649058933457), ((((9748133,9751699),220),16092594087327),649278540051)), (((((9748133,9751699),649278),16092594087327),649278540051), ((((9751699,9755363),222),16092959834073),649500130146)), (((((9751699,9755363),649500),16092959834073),649500130146), ((((9755363,9759041),227),16093335492904),649727804685)), (((((9755363,9759041),649727),16093335492904),649727804685), ((((9759041,9762673),229),16093712445237),649956343815)),
    (((((9759041,9762673),649956),16093712445237),649956343815), ((((9762673,9766567),226),16094084543717),650182019401)), (((((9762673,9766567),650182),16094084543717),650182019401), ((((9766567,9770531),241),16094483330364),650423968653)), (((((9766567,9770531),650423),16094483330364),650423968653), ((((9770531,9774497),247),16094889122470),650670261119)), (((((9770531,9774497),650670),16094889122470),650670261119), ((((9774497,9778387),246),16095294954589),650916671637)),
    (((((9774497,9778387),650916),16095294954589),650916671637), ((((9778387,9782503),242),16095692849863),651158354184)), (((((9778387,9782503),651158),16095692849863),651158354184), ((((9782503,9786643),256),16096113689618),651414071424)), (((((9782503,9786643),651414),16096113689618),651414071424), ((((9786643,9790631),257),16096536804666),651671272984)), (((((9786643,9790631),651671),16096536804666),651671272984), ((((9790631,9794417),248),16096944215838),651919025003)),
    (((((9790631,9794417),651919),16096944215838),651919025003), ((((9794417,9798301),235),16097330837312),652154222097)), (((((9794417,9798301),652154),16097330837312),652154222097), ((((9798301,9802031),241),16097727311151),652395501361)), (((((9798301,9802031),652395),16097727311151),652395501361), ((((9802031,9805619),232),16098107916955),652627208347)), (((((9802031,9805619),652627),16098107916955),652627208347), ((((9805619,9809341),223),16098473896565),652850089148)),
    (((((9805619,9809341),652850),16098473896565),652850089148), ((((9809341,9813263),231),16098853402825),653081288460)), (((((9809341,9813263),653081),16098853402825),653081288460), ((((9813263,9817127),243),16099253145904),653324905268)), (((((9813263,9817127),653324),16099253145904),653324905268), ((((9817127,9820619),240),16099646821227),653564913465)), (((((9817127,9820619),653564),16099646821227),653564913465), ((((9820619,9824299),217),16100002462862),653781810235)),
    (((((9820619,9824299),653781),16100002462862),653781810235), ((((9824299,9828017),229),16100377114470),654010378967)), (((((9824299,9828017),654010),16100377114470),654010378967), ((((9828017,9831637),231),16100755492271),654241302519)), (((((9828017,9831637),654241),16100755492271),654241302519), ((((9831637,9835337),225),16101123759185),654466134116)), (((((9831637,9835337),654466),16101123759185),654466134116), ((((9835337,9839087),229),16101500024497),654695929054)),
    (((((9835337,9839087),654695),16101500024497),654695929054), ((((9839087,9843109),233),16101881230072),654928823851)), (((((9839087,9843109),654928),16101881230072),654928823851), ((((9843109,9847091),250),16102289924312),655178605157)), (((((9843109,9847091),655178),16102289924312),655178605157), ((((9847091,9851167),247),16102694389484),655425896069)), (((((9847091,9851167),655425),16102694389484),655425896069), ((((9851167,9855437),254),16103108233193),655679018155)),
    (((((9851167,9855437),655679),16103108233193),655679018155), ((((9855437,9859621),265),16103541590466),655944180784)), (((((9855437,9859621),655944),16103541590466),655944180784), ((((9859621,9863701),259),16103966037615),656203995981)), (((((9859621,9863701),656203),16103966037615),656203995981), ((((9863701,9867761),254),16104379761031),656457346463)), (((((9863701,9867761),656457),16104379761031),656457346463), ((((9867761,9871973),252),16104791286550),656709448571)),
    (((((9867761,9871973),656709),16104791286550),656709448571), ((((9871973,9876137),261),16105218040029),656970982178)), (((((9871973,9876137),656970),16105218040029),656970982178), ((((9876137,9880441),259),16105639751279),657229528535)), (((((9876137,9880441),657229),16105639751279),657229528535), ((((9880441,9884747),267),16106075454272),657496760499)), (((((9880441,9884747),657496),16106075454272),657496760499), ((((9884747,9889069),268),16106511169843),657764109409)),
    (((((9884747,9889069),657764),16106511169843),657764109409), ((((9889069,9893419),268),16106948313598),658032444449)), (((((9889069,9893419),658032),16106948313598),658032444449), ((((9893419,9897571),270),16107388096510),658302510540)), (((((9893419,9897571),658302),16107388096510),658302510540), ((((9897571,9901823),258),16107807681389),658560277092)), (((((9897571,9901823),658560),16107807681389),658560277092), ((((9901823,9906187),264),16108237189492),658824244937)),
    (((((9901823,9906187),658824),16108237189492),658824244937), ((((9906187,9910627),271),16108677819327),659095158521)), (((((9906187,9910627),659095),16108677819327),659095158521), ((((9910627,9915289),275),16109125923658),659370782520)), (((((9910627,9915289),659370),16109125923658),659370782520), ((((9915289,9919849),290),16109596217197),659660179470)), (((((9915289,9919849),659660),16109596217197),659660179470), ((((9919849,9924503),283),16110056007302),659943236526)),
    (((((9919849,9924503),659943),16110056007302),659943236526), ((((9924503,9929243),289),16110525057649),660232120203)), (((((9924503,9929243),660232),16110525057649),660232120203), ((((9929243,9933793),294),16111002549414),660526333439)), (((((9929243,9933793),660526),16111002549414),660526333439), ((((9933793,9938389),282),16111460686840),660808745117)), (((((9933793,9938389),660808),16111460686840),660808745117), ((((9938389,9942701),286),16111923243000),661094003796)),
    (((((9938389,9942701),661094),16111923243000),661094003796), ((((9942701,9947251),267),16112357022042),661361628080)), (((((9942701,9947251),661361),16112357022042),661361628080), ((((9947251,9951761),283),16112814539495),661644016023)), (((((9947251,9951761),661644),16112814539495),661644016023), ((((9951761,9956423),279),16113267828341),661923913524)), (((((9951761,9956423),661923),16113267828341),661923913524), ((((9956423,9961283),290),16113736178453),662213236103)),
    (((((9956423,9961283),662213),16113736178453),662213236103), ((((9961283,9966139),301),16114224186471),662514837563)), (((((9961283,9966139),662514),16114224186471),662514837563), ((((9966139,9970901),302),16114711555094),662816181672)), (((((9966139,9970901),662816),16114711555094),662816181672), ((((9970901,9975803),295),16115189258916),663111683665)), (((((9970901,9975803),663111),16115189258916),663111683665), ((((9975803,9980699),304),16115680768703),663415864095)),
    (((((9975803,9980699),663415),16115680768703),663415864095), ((((9980699,9985753),304),16116171435866),663719662954)), (((((9980699,9985753),663719),16116171435866),663719662954), ((((9985753,9991141),314),16116677685061),664033256080)), (((((9985753,9991141),664033),16116677685061),664033256080), ((((9991141,9996589),334),16117217108271),664367562560)), (((((9991141,9996589),664367),16117217108271),664367562560), ((((9996589,10002059),338),16117762242726),664705580456))
  ]
  have hcond : l.all (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
        match r with
        | (p, q) =>
          match p, q with
          | ((((pA,pB),pK),pC),pL), ((((A,B),c),C),L) =>
            decide (A = pB) && decide (2 ≤ A) && decide (A < B) &&
            decide (B ≤ 100000000) && decide (B - A ≤ 16384) && decide (0 < C) &&
            decide ((pK + c) * 1000000 + 1 ≤ L) &&
            decide (6 * pA^3 * C + 1000000000000 * 3 * pA * (pB - pA)^2 ≥
              6 * pA^3 * pC + 1000000000000 * (6 * pA^2 * (pB - pA) + 2 * (pB - pA)^3)) &&
            decide (2 * pA * pC^2 * L + (pB - pA)^2 * 1000000 * 1000000000000^2 ≤
              2 * pA * pC^2 * pL + 2 * pA * pC * (pB - pA) * 1000000 * 1000000000000) &&
            decide (popc 14 (wpm A (B - A)) = c)) = true := by
    dsimp only [l]
    decide +kernel
  have hfold : (l.foldl (fun (st : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × Bool) (r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) =>
      match st, r with
      | (s, ok), (p, q) =>
        if ok then
          (if p = s then
            ((match s, q with
              | ((((sA,sB),sK),sC),sL), ((((A,B),c),C),L) =>
                  ((((A,B),(sK + c)),C),L)), true)
          else (s, false))
        else (s, false)) (((((9730387,9734051),648175),16090771977128),648175734364), true)) = (((((9996589,10002059),664705),16117762242726),664705580456), true) := by
    dsimp only [l]
    decide +kernel
  have hres := fold_sound_gen l 9730387 9734051 648175 16090771977128 648175734364 hA2 hCpos hAB hK hlog hL hKL hcond (by rw [hfold])
  have hres2 := hres
  simp only [hfold] at hres2
  refine ⟨?_, ?_⟩
  · exact ⟨hres2.1, hres2.2.1, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2.1, hres2.2.2.2.2.2.2.1⟩
  · intro p hp10201 hp_e
    rcases lt_or_ge p 9734051 with hlt | hge
    · exact hprev p hp10201 hlt
    · exact hres2.2.2.2.2.2.2.2 p hge hp_e

private theorem pi_lt_li_10201_1e7 :
    ∀ p : ℕ, 10201 ≤ p → p < 10002059 →
      primeCount (p:ℝ) < liPV (p:ℝ) := by
  have h0 : (2 ≤ 10201 ∧ 0 < 9230248000000 ∧ 10201 ≤ 10201 ∧ 1252 = ((Finset.range 10201).filter Nat.Prime).card ∧ Real.log (10201:ℝ) ≤ (9230248000000:ℝ)/1000000000000 ∧ (1267111230:ℝ)/1000000 ≤ liPV (10201:ℝ) ∧ 1252 * 1000000 + 1 ≤ 1267111230) := by
    refine ⟨by norm_num, by norm_num, le_rfl, pcR_10201.symm, ?_, ?_, by norm_num⟩
    · have h := log_10201_le; norm_num at h ⊢; exact h
    · have h := lis_10201; norm_num at h ⊢; exact h
  have hv0 : ∀ p : ℕ, 10201 ≤ p → p < 10201 → primeCount (p:ℝ) < liPV (p:ℝ) := by
    intro p _ h; omega
  have hc0 := lowchunk0 h0 hv0
  have hc1 := lowchunk1 hc0.1 hc0.2
  have hc2 := lowchunk2 hc1.1 hc1.2
  have hc3 := lowchunk3 hc2.1 hc2.2
  have hc4 := lowchunk4 hc3.1 hc3.2
  have hc5 := lowchunk5 hc4.1 hc4.2
  have hc6 := lowchunk6 hc5.1 hc5.2
  have hc7 := lowchunk7 hc6.1 hc6.2
  have hc8 := lowchunk8 hc7.1 hc7.2
  have hc9 := lowchunk9 hc8.1 hc8.2
  have hc10 := lowchunk10 hc9.1 hc9.2
  have hc11 := lowchunk11 hc10.1 hc10.2
  have hc12 := lowchunk12 hc11.1 hc11.2
  have hc13 := lowchunk13 hc12.1 hc12.2
  have hc14 := lowchunk14 hc13.1 hc13.2
  have hc15 := lowchunk15 hc14.1 hc14.2
  have hc16 := lowchunk16 hc15.1 hc15.2
  have hc17 := lowchunk17 hc16.1 hc16.2
  have hc18 := lowchunk18 hc17.1 hc17.2
  have hc19 := lowchunk19 hc18.1 hc18.2
  have hc20 := lowchunk20 hc19.1 hc19.2
  have hc21 := lowchunk21 hc20.1 hc20.2
  have hc22 := lowchunk22 hc21.1 hc21.2
  have hc23 := lowchunk23 hc22.1 hc22.2
  have hc24 := lowchunk24 hc23.1 hc23.2
  have hc25 := lowchunk25 hc24.1 hc24.2
  have hc26 := lowchunk26 hc25.1 hc25.2
  have hc27 := lowchunk27 hc26.1 hc26.2
  have hc28 := lowchunk28 hc27.1 hc27.2
  have hc29 := lowchunk29 hc28.1 hc28.2
  have hc30 := lowchunk30 hc29.1 hc29.2
  have hc31 := lowchunk31 hc30.1 hc30.2
  have hc32 := lowchunk32 hc31.1 hc31.2
  have hc33 := lowchunk33 hc32.1 hc32.2
  have hc34 := lowchunk34 hc33.1 hc33.2
  have hc35 := lowchunk35 hc34.1 hc34.2
  have hc36 := lowchunk36 hc35.1 hc35.2
  have hc37 := lowchunk37 hc36.1 hc36.2
  have hc38 := lowchunk38 hc37.1 hc37.2
  have hc39 := lowchunk39 hc38.1 hc38.2
  have hc40 := lowchunk40 hc39.1 hc39.2
  have hc41 := lowchunk41 hc40.1 hc40.2
  have hc42 := lowchunk42 hc41.1 hc41.2
  have hc43 := lowchunk43 hc42.1 hc42.2
  have hc44 := lowchunk44 hc43.1 hc43.2
  have hc45 := lowchunk45 hc44.1 hc44.2
  have hc46 := lowchunk46 hc45.1 hc45.2
  exact hc46.2

/-- LEAF: Step 2 of the split. Positivity on the lower middle range: for every
prime `p` with `3000 < p ≤ 10 ^ 7`, `primeCount p < liPV p`. One strict
inequality on a proper subrange of the target's prime range. -/
theorem leaf_pi_pos_low_mid : ∀ p : ℕ, p.Prime → 3000 < p → p ≤ 10 ^ 7 →
    primeCount p < liPV p := by
  intro p hp h3000 h7
  rcases Nat.lt_or_ge p 3089 with hb0 | hb0
  · exact blk_gen (A := 3000) (by norm_num) (by omega) hb0 pcR_3089 (by exact_mod_cast li_step_63) (by norm_num)
  rcases Nat.lt_or_ge p 3209 with hb1 | hb1
  · exact blk_gen (A := 3089) (by norm_num) (by omega) hb1 pcR_3209 (by exact_mod_cast lis_3089) (by norm_num)
  rcases Nat.lt_or_ge p 3323 with hb2 | hb2
  · exact blk_gen (A := 3209) (by norm_num) (by omega) hb2 pcR_3323 (by exact_mod_cast lis_3209) (by norm_num)
  rcases Nat.lt_or_ge p 3457 with hb3 | hb3
  · exact blk_gen (A := 3323) (by norm_num) (by omega) hb3 pcR_3457 (by exact_mod_cast lis_3323) (by norm_num)
  rcases Nat.lt_or_ge p 3559 with hb4 | hb4
  · exact blk_gen (A := 3457) (by norm_num) (by omega) hb4 pcR_3559 (by exact_mod_cast lis_3457) (by norm_num)
  rcases Nat.lt_or_ge p 3671 with hb5 | hb5
  · exact blk_gen (A := 3559) (by norm_num) (by omega) hb5 pcR_3671 (by exact_mod_cast lis_3559) (by norm_num)
  rcases Nat.lt_or_ge p 3769 with hb6 | hb6
  · exact blk_gen (A := 3671) (by norm_num) (by omega) hb6 pcR_3769 (by exact_mod_cast lis_3671) (by norm_num)
  rcases Nat.lt_or_ge p 3877 with hb7 | hb7
  · exact blk_gen (A := 3769) (by norm_num) (by omega) hb7 pcR_3877 (by exact_mod_cast lis_3769) (by norm_num)
  rcases Nat.lt_or_ge p 3989 with hb8 | hb8
  · exact blk_gen (A := 3877) (by norm_num) (by omega) hb8 pcR_3989 (by exact_mod_cast lis_3877) (by norm_num)
  rcases Nat.lt_or_ge p 4093 with hb9 | hb9
  · exact blk_gen (A := 3989) (by norm_num) (by omega) hb9 pcR_4093 (by exact_mod_cast lis_3989) (by norm_num)
  rcases Nat.lt_or_ge p 4211 with hb10 | hb10
  · exact blk_gen (A := 4093) (by norm_num) (by omega) hb10 pcR_4211 (by exact_mod_cast lis_4093) (by norm_num)
  rcases Nat.lt_or_ge p 4297 with hb11 | hb11
  · exact blk_gen (A := 4211) (by norm_num) (by omega) hb11 pcR_4297 (by exact_mod_cast lis_4211) (by norm_num)
  rcases Nat.lt_or_ge p 4421 with hb12 | hb12
  · exact blk_gen (A := 4297) (by norm_num) (by omega) hb12 pcR_4421 (by exact_mod_cast lis_4297) (by norm_num)
  rcases Nat.lt_or_ge p 4523 with hb13 | hb13
  · exact blk_gen (A := 4421) (by norm_num) (by omega) hb13 pcR_4523 (by exact_mod_cast lis_4421) (by norm_num)
  rcases Nat.lt_or_ge p 4649 with hb14 | hb14
  · exact blk_gen (A := 4523) (by norm_num) (by omega) hb14 pcR_4649 (by exact_mod_cast lis_4523) (by norm_num)
  rcases Nat.lt_or_ge p 4787 with hb15 | hb15
  · exact blk_gen (A := 4649) (by norm_num) (by omega) hb15 pcR_4787 (by exact_mod_cast lis_4649) (by norm_num)
  rcases Nat.lt_or_ge p 4933 with hb16 | hb16
  · exact blk_gen (A := 4787) (by norm_num) (by omega) hb16 pcR_4933 (by exact_mod_cast lis_4787) (by norm_num)
  rcases Nat.lt_or_ge p 5051 with hb17 | hb17
  · exact blk_gen (A := 4933) (by norm_num) (by omega) hb17 pcR_5051 (by exact_mod_cast lis_4933) (by norm_num)
  rcases Nat.lt_or_ge p 5179 with hb18 | hb18
  · exact blk_gen (A := 5051) (by norm_num) (by omega) hb18 pcR_5179 (by exact_mod_cast lis_5051) (by norm_num)
  rcases Nat.lt_or_ge p 5323 with hb19 | hb19
  · exact blk_gen (A := 5179) (by norm_num) (by omega) hb19 pcR_5323 (by exact_mod_cast lis_5179) (by norm_num)
  rcases Nat.lt_or_ge p 5471 with hb20 | hb20
  · exact blk_gen (A := 5323) (by norm_num) (by omega) hb20 pcR_5471 (by exact_mod_cast lis_5323) (by norm_num)
  rcases Nat.lt_or_ge p 5623 with hb21 | hb21
  · exact blk_gen (A := 5471) (by norm_num) (by omega) hb21 pcR_5623 (by exact_mod_cast lis_5471) (by norm_num)
  rcases Nat.lt_or_ge p 5749 with hb22 | hb22
  · exact blk_gen (A := 5623) (by norm_num) (by omega) hb22 pcR_5749 (by exact_mod_cast lis_5623) (by norm_num)
  rcases Nat.lt_or_ge p 5861 with hb23 | hb23
  · exact blk_gen (A := 5749) (by norm_num) (by omega) hb23 pcR_5861 (by exact_mod_cast lis_5749) (by norm_num)
  rcases Nat.lt_or_ge p 6007 with hb24 | hb24
  · exact blk_gen (A := 5861) (by norm_num) (by omega) hb24 pcR_6007 (by exact_mod_cast lis_5861) (by norm_num)
  rcases Nat.lt_or_ge p 6143 with hb25 | hb25
  · exact blk_gen (A := 6007) (by norm_num) (by omega) hb25 pcR_6143 (by exact_mod_cast lis_6007) (by norm_num)
  rcases Nat.lt_or_ge p 6277 with hb26 | hb26
  · exact blk_gen (A := 6143) (by norm_num) (by omega) hb26 pcR_6277 (by exact_mod_cast lis_6143) (by norm_num)
  rcases Nat.lt_or_ge p 6379 with hb27 | hb27
  · exact blk_gen (A := 6277) (by norm_num) (by omega) hb27 pcR_6379 (by exact_mod_cast lis_6277) (by norm_num)
  rcases Nat.lt_or_ge p 6529 with hb28 | hb28
  · exact blk_gen (A := 6379) (by norm_num) (by omega) hb28 pcR_6529 (by exact_mod_cast lis_6379) (by norm_num)
  rcases Nat.lt_or_ge p 6679 with hb29 | hb29
  · exact blk_gen (A := 6529) (by norm_num) (by omega) hb29 pcR_6679 (by exact_mod_cast lis_6529) (by norm_num)
  rcases Nat.lt_or_ge p 6827 with hb30 | hb30
  · exact blk_gen (A := 6679) (by norm_num) (by omega) hb30 pcR_6827 (by exact_mod_cast lis_6679) (by norm_num)
  rcases Nat.lt_or_ge p 6961 with hb31 | hb31
  · exact blk_gen (A := 6827) (by norm_num) (by omega) hb31 pcR_6961 (by exact_mod_cast lis_6827) (by norm_num)
  rcases Nat.lt_or_ge p 7103 with hb32 | hb32
  · exact blk_gen (A := 6961) (by norm_num) (by omega) hb32 pcR_7103 (by exact_mod_cast lis_6961) (by norm_num)
  rcases Nat.lt_or_ge p 7243 with hb33 | hb33
  · exact blk_gen (A := 7103) (by norm_num) (by omega) hb33 pcR_7243 (by exact_mod_cast lis_7103) (by norm_num)
  rcases Nat.lt_or_ge p 7417 with hb34 | hb34
  · exact blk_gen (A := 7243) (by norm_num) (by omega) hb34 pcR_7417 (by exact_mod_cast lis_7243) (by norm_num)
  rcases Nat.lt_or_ge p 7573 with hb35 | hb35
  · exact blk_gen (A := 7417) (by norm_num) (by omega) hb35 pcR_7573 (by exact_mod_cast lis_7417) (by norm_num)
  rcases Nat.lt_or_ge p 7703 with hb36 | hb36
  · exact blk_gen (A := 7573) (by norm_num) (by omega) hb36 pcR_7703 (by exact_mod_cast lis_7573) (by norm_num)
  rcases Nat.lt_or_ge p 7867 with hb37 | hb37
  · exact blk_gen (A := 7703) (by norm_num) (by omega) hb37 pcR_7867 (by exact_mod_cast lis_7703) (by norm_num)
  rcases Nat.lt_or_ge p 8039 with hb38 | hb38
  · exact blk_gen (A := 7867) (by norm_num) (by omega) hb38 pcR_8039 (by exact_mod_cast lis_7867) (by norm_num)
  rcases Nat.lt_or_ge p 8219 with hb39 | hb39
  · exact blk_gen (A := 8039) (by norm_num) (by omega) hb39 pcR_8219 (by exact_mod_cast lis_8039) (by norm_num)
  rcases Nat.lt_or_ge p 8387 with hb40 | hb40
  · exact blk_gen (A := 8219) (by norm_num) (by omega) hb40 pcR_8387 (by exact_mod_cast lis_8219) (by norm_num)
  rcases Nat.lt_or_ge p 8581 with hb41 | hb41
  · exact blk_gen (A := 8387) (by norm_num) (by omega) hb41 pcR_8581 (by exact_mod_cast lis_8387) (by norm_num)
  rcases Nat.lt_or_ge p 8741 with hb42 | hb42
  · exact blk_gen (A := 8581) (by norm_num) (by omega) hb42 pcR_8741 (by exact_mod_cast lis_8581) (by norm_num)
  rcases Nat.lt_or_ge p 8893 with hb43 | hb43
  · exact blk_gen (A := 8741) (by norm_num) (by omega) hb43 pcR_8893 (by exact_mod_cast lis_8741) (by norm_num)
  rcases Nat.lt_or_ge p 9049 with hb44 | hb44
  · exact blk_gen (A := 8893) (by norm_num) (by omega) hb44 pcR_9049 (by exact_mod_cast lis_8893) (by norm_num)
  rcases Nat.lt_or_ge p 9209 with hb45 | hb45
  · exact blk_gen (A := 9049) (by norm_num) (by omega) hb45 pcR_9209 (by exact_mod_cast lis_9049) (by norm_num)
  rcases Nat.lt_or_ge p 9377 with hb46 | hb46
  · exact blk_gen (A := 9209) (by norm_num) (by omega) hb46 pcR_9377 (by exact_mod_cast lis_9209) (by norm_num)
  rcases Nat.lt_or_ge p 9511 with hb47 | hb47
  · exact blk_gen (A := 9377) (by norm_num) (by omega) hb47 pcR_9511 (by exact_mod_cast lis_9377) (by norm_num)
  rcases Nat.lt_or_ge p 9661 with hb48 | hb48
  · exact blk_gen (A := 9511) (by norm_num) (by omega) hb48 pcR_9661 (by exact_mod_cast lis_9511) (by norm_num)
  rcases Nat.lt_or_ge p 9803 with hb49 | hb49
  · exact blk_gen (A := 9661) (by norm_num) (by omega) hb49 pcR_9803 (by exact_mod_cast lis_9661) (by norm_num)
  rcases Nat.lt_or_ge p 9929 with hb50 | hb50
  · exact blk_gen (A := 9803) (by norm_num) (by omega) hb50 pcR_9929 (by exact_mod_cast lis_9803) (by norm_num)
  rcases Nat.lt_or_ge p 10091 with hb51 | hb51
  · exact blk_gen (A := 9929) (by norm_num) (by omega) hb51 pcR_10091 (by exact_mod_cast lis_9929) (by norm_num)
  rcases Nat.lt_or_ge p 10201 with hb52 | hb52
  · exact blk_gen (A := 10091) (by norm_num) (by omega) hb52 pcR_10201 (by exact_mod_cast lis_10091) (by norm_num)
  · exact pi_lt_li_10201_1e7 p hb52 (by omega)

/-- LEAF: Step 3 of the split. Positivity on the upper middle range: for every
prime `p` with `10 ^ 7 < p ≤ 10 ^ 8`, `primeCount p < liPV p`. One strict
inequality on a proper subrange of the target's prime range. -/
theorem leaf_pi_pos_high_mid : ∀ p : ℕ, p.Prime → 10 ^ 7 < p → p ≤ 10 ^ 8 →
    primeCount p < liPV p := by
  sorry

/-- LEAF: Step 4 of the split. Positivity on the top range: for every prime `p`
with `10 ^ 8 < p ≤ 49 * 10 ^ 8`, `primeCount p < liPV p`. One strict inequality
on the final proper subrange of the target's prime range. -/
theorem leaf_pi_pos_large : ∀ p : ℕ, p.Prime → 10 ^ 8 < p → p ≤ 49 * 10 ^ 8 →
    primeCount p < liPV p := by
  sorry

/-- Assembly of the split: the target statement of `BrentRangeS63.li_gt_pi`,
proved from the four range leaves via the proved reduction
`BrentRangeS63.li_gt_pi_of_primes`. No sorry. -/
theorem li_gt_pi_F6290 : ∀ x : ℝ, 5 * 10 ^ 7 ≤ x → x ≤ 49 * 10 ^ 8 →
    primeCount x < liPV x := by
  apply BrentRangeS63.li_gt_pi_of_primes
  intro p hp hple
  by_cases h : p ≤ 3000
  · exact leaf_pi_pos_small p hp h
  · by_cases h2 : p ≤ 10 ^ 7
    · exact leaf_pi_pos_low_mid p hp (by omega) h2
    · by_cases h3 : p ≤ 10 ^ 8
      · exact leaf_pi_pos_high_mid p hp (by omega) h3
      · exact leaf_pi_pos_large p hp (by omega) hple

end

end LeanLab.BS2022GRH.DecompF6290

#print axioms LeanLab.BS2022GRH.DecompF6290.leaf_pi_pos_small
#print axioms LeanLab.BS2022GRH.DecompF6290.leaf_pi_pos_low_mid
#print axioms LeanLab.BS2022GRH.DecompF6290.leaf_pi_pos_high_mid
#print axioms LeanLab.BS2022GRH.DecompF6290.leaf_pi_pos_large
#print axioms LeanLab.BS2022GRH.DecompF6290.li_gt_pi_F6290
