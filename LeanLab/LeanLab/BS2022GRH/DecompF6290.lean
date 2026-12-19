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

namespace LeanLab.BS2022GRH.DecompF6290
open Real
open LeanLab.BS2022GRH.PaperInputs148
open MeasureTheory intervalIntegral Set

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
  -- remaining range 10201 ≤ p ≤ 10 ^ 7
  sorry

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
