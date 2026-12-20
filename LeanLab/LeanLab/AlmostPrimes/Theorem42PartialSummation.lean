import LeanLab.AlmostPrimes.Theorem42Arithmetic

/-!
Partial summation used by Johnston and Starichkova, arXiv:2208.01229v3, Lemma 4.1.
The identity and integral are from Bordignon, Johnston and Starichkova,
arXiv:2207.09452, Lemma 31, display 89, pp. 27 to 28.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.AlmostPrimes.Theorem42Arithmetic

open LeanLab.AlmostPrimes.Burst4Split LeanLab.AlmostPrimes.Burst8P2 Real Set
open scoped Interval

open MeasureTheory in
/-- Finite partial summation for the prime counting and theta errors in BJS display 89. -/
theorem weighted_prime_counting_error_difference (w : ℕ → ℝ) (r : ℝ)
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    let θ := fun y : ℝ => ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, w n * log n
    let count := fun y : ℝ => ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, w n
    let E := fun y : ℝ => θ y - r * y
    IntervalIntegrable (fun y => E y / (y * log y ^ 2)) volume a b ∧
      count b - count a - r * (∫ y in a..b, (log y)⁻¹) =
        E b / log b - E a / log a + ∫ y in a..b, E y / (y * log y ^ 2) := by
  classical
  dsimp only
  let c (n : ℕ) := w n * log n
  let θ (y : ℝ) := ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, c n
  let g (y : ℝ) := (y * log y ^ 2)⁻¹
  let f (y : ℝ) := (log y)⁻¹
  let A (y : ℝ) := r * y
  have hpos (y : ℝ) (hy : y ∈ Set.Icc a b) : 1 < y := ha.trans_le hy.1
  have hl (y : ℝ) (hy : y ∈ Set.Icc a b) : log y ≠ 0 := (log_pos (hpos y hy)).ne'
  have hf : ∀ y ∈ Set.Icc a b, DifferentiableAt ℝ f y := by
    intro y hy
    exact (differentiableAt_log (by linarith [hpos y hy])).inv (hl y hy)
  have hcLog : ContinuousOn log (Set.Icc a b) := by
    intro y hy
    exact (continuousAt_log (by linarith [hpos y hy])).continuousWithinAt
  have hcg : ContinuousOn g (Set.Icc a b) := by
    apply (continuousOn_id.mul (hcLog.pow 2)).inv₀
    intro y hy
    exact mul_ne_zero (show y ≠ 0 by linarith [hpos y hy]) (pow_ne_zero 2 (hl y hy))
  have hcf : ContinuousOn f (Set.Icc a b) := hcLog.inv₀ hl
  have hderiv : deriv f = fun y => -g y := by
    funext y
    simp [f, g, deriv_inv_log_apply, div_eq_mul_inv, mul_comm]
  have hθ : IntervalIntegrable (fun y => g y * θ y) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact integrableOn_mul_sum_Icc c (by linarith) hcg.integrableOn_Icc
  have hA : IntervalIntegrable (fun y => g y * A y) volume a b := by
    have h : ContinuousOn (fun y => g y * A y) (Set.Icc a b) :=
      hcg.mul (continuousOn_const.mul continuousOn_id)
    rw [← uIcc_of_le hab] at h
    exact h.intervalIntegrable
  have hfint : IntervalIntegrable f volume a b := by
    rw [← uIcc_of_le hab] at hcf
    exact hcf.intervalIntegrable
  have hRaw := sum_mul_eq_sub_sub_integral_mul c (show 0 ≤ a by linarith) hab hf (by
    rw [hderiv]
    exact hcg.neg.integrableOn_Icc)
  rw [← intervalIntegral.integral_of_le hab, hderiv] at hRaw
  simp_rw [neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at hRaw
  have hsum :
      (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
        (∑ n ∈ Finset.Icc 0 ⌊b⌋₊, w n) - ∑ n ∈ Finset.Icc 0 ⌊a⌋₊, w n := by
    have hcon := Finset.sum_Ioc_consecutive w (Nat.zero_le ⌊a⌋₊) (Nat.floor_le_floor hab)
    have hsa := Finset.add_sum_Ioc_eq_sum_Icc (f := w) (Nat.zero_le ⌊a⌋₊)
    have hsb := Finset.add_sum_Ioc_eq_sum_Icc (f := w) (Nat.zero_le ⌊b⌋₊)
    have hcount : (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, w n) =
        (∑ n ∈ Finset.Icc 0 ⌊b⌋₊, w n) - ∑ n ∈ Finset.Icc 0 ⌊a⌋₊, w n := by
      linarith only [hcon, hsa, hsb]
    rw [← hcount]
    apply Finset.sum_congr rfl
    intro n hn
    have h : 1 ≤ ⌊a⌋₊ := (Nat.one_le_floor_iff _).mpr ha.le
    have hn2 : 1 < n := h.trans_lt (Finset.mem_Ioc.mp hn).1
    have hnlog : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn2)).ne'
    dsimp [f, c]
    field_simp
  rw [hsum] at hRaw
  have hMainDeriv (y : ℝ) (hy : y ∈ uIcc a b) :
      HasDerivAt (fun t => f t * A t) (r * f y - g y * A y) y := by
    rw [uIcc_of_le hab] at hy
    have hD := ((hf y hy).hasDerivAt.mul ((hasDerivAt_id y).const_mul r))
    rw [hderiv] at hD
    have he : -g y * A y + f y * (r * 1) = r * f y - g y * A y := by ring
    change HasDerivAt (fun t => f t * A t) (-g y * A y + f y * (r * 1)) y at hD
    exact he ▸ hD
  have hMain := intervalIntegral.integral_eq_sub_of_hasDerivAt hMainDeriv
    ((hfint.const_mul r).sub hA)
  rw [intervalIntegral.integral_sub (hfint.const_mul r) hA,
    intervalIntegral.integral_const_mul] at hMain
  have hint := hθ.sub hA
  have hsplit :
      (∫ y in a..b, (θ y - A y) / (y * log y ^ 2)) =
        (∫ y in a..b, g y * θ y) - ∫ y in a..b, g y * A y := by
    rw [← intervalIntegral.integral_sub hθ hA]
    simp_rw [g, ← mul_sub, div_eq_mul_inv, mul_comm]
  constructor
  · change IntervalIntegrable (fun y => (θ y - A y) / (y * log y ^ 2)) volume a b
    convert hint using 1
    funext y
    dsimp [g]
    rw [div_eq_mul_inv]
    ring
  · change _ = (θ b - A b) / log b - (θ a - A a) / log a + _
    rw [hsplit]
    simp only [div_eq_mul_inv]
    change _ = (θ b - A b) * f b - (θ a - A a) * f a + _
    change _ = f b * θ b - f a * θ a + _ at hRaw
    rw [sub_mul, sub_mul]
    linarith [hRaw, hMain, mul_comm (f b) (θ b), mul_comm (f a) (θ a),
      mul_comm (f b) (A b), mul_comm (f a) (A a)]

/-- Integration estimate in the proof after BJS equation 89. -/
theorem integral_inv_log_four_le {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (hLa : 4 < log a) :
    (∫ t in a..b, 1 / log t ^ 4) ≤ (b / log b ^ 4) / (1 - 4 / log a) := by
  have hz (t : ℝ) (ht : t ∈ Icc a b) : 1 < t := ha.trans_le ht.1
  have hLc (t : ℝ) (ht : t ∈ Icc a b) : log a ≤ log t :=
    log_le_log (by linarith) ht.1
  have hlog : ContinuousOn log (Icc a b) :=
    continuousOn_log.mono (fun t ht => by simpa using (show t ≠ 0 by linarith [hz t ht]))
  have hi : ContinuousOn (fun t : ℝ => 1 / log t ^ 4) (Icc a b) :=
    continuousOn_const.div (hlog.pow 4) (fun t ht => pow_ne_zero 4 (log_pos (hz t ht)).ne')
  have hj : ContinuousOn (fun t : ℝ => (1 - 4 / log t) / log t ^ 4) (Icc a b) :=
    (continuousOn_const.sub (continuousOn_const.div hlog (fun t ht => (log_pos (hz t ht)).ne'))).div
      (hlog.pow 4) (fun t ht => pow_ne_zero 4 (log_pos (hz t ht)).ne')
  rw [← uIcc_of_le hab] at hi hj
  have hderiv (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t => t / log t ^ 4) ((1 - 4 / log t) / log t ^ 4) t := by
    rw [uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [hz t ht]
    have hlt : log t ≠ 0 := (log_pos (hz t ht)).ne'
    convert (hasDerivAt_id t).div ((hasDerivAt_log ht0).pow 4) (pow_ne_zero 4 hlt) using 1
    · rfl
    · change (1 - 4 / log t) / log t ^ 4 =
        (1 * log t ^ 4 - t * (4 * log t ^ 3 * t⁻¹)) / (log t ^ 4) ^ 2
      field_simp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hj.intervalIntegrable
  have hcoef : 0 < 1 - 4 / log a := sub_pos.mpr ((div_lt_one (log_pos ha)).2 hLa)
  have hiScaled : ContinuousOn (fun t : ℝ => (1 - 4 / log a) * (1 / log t ^ 4)) (uIcc a b) :=
    continuousOn_const.mul hi
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab hiScaled.intervalIntegrable hj.intervalIntegrable
    (fun t ht => show (1 - 4 / log a) * (1 / log t ^ 4) ≤ (1 - 4 / log t) / log t ^ 4 from by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hfrac := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) (log_pos ha) (hLc t ht)
      linarith)
  rw [intervalIntegral.integral_const_mul, hFTC] at hmono
  apply (le_div_iff₀ hcoef).2
  rw [mul_comm]
  linarith [show 0 ≤ a / log a ^ 4 by positivity]

/-- Partial summation can use a larger error coefficient on the integration range than at its endpoint. -/
theorem partial_summation_errors_le {x : ℝ} (hx : X2v3 ≤ x) :
    2.2 * x1 x + 30000 * x1 x / log (x1 x) ^ 3 +
      30000 * (∫ t in x1 x..x, 1 / log t ^ 4) ≤ 12 * x / log x ^ 3 := by
  have hx0 : 0 < x := (exp_pos _ : 0 < X2v3).trans_le hx
  set L := log x with hL
  set l := log (x1 x) with hl
  have hL2690 : 2690 ≤ L := log_X2_ge_2690.trans (log_le_log (exp_pos _) hx)
  have hl2650 : 2650 ≤ l := by linarith [log_x1_lower hx, log_X2_ge_2690]
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have hax : 0 < x1 x := by unfold x1; positivity
  have ha : 1 < x1 x := (log_pos_iff hax.le).mp hl0
  have hab : x1 x ≤ x := by
    unfold x1
    rw [← hL, div_le_iff₀ (by positivity)]
    have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ L by linarith) 5
    simp only [one_pow] at hp
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hp)]
  set B := x / L ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have hA : x1 x = B / L ^ 2 := by
    unfold x1
    rw [← hL, hB]
    field_simp
  have hAsmall : 2.2 * x1 x + 30000 * x1 x / l ^ 3 ≤ (0.5 : ℝ) * B := by
    have hlcube : 30000 ≤ l ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2650) hl2650 3
      norm_num at h
      linarith
    have hb1 : 30000 * x1 x / l ^ 3 ≤ x1 x := by
      rw [div_le_iff₀ (by positivity)]
      simpa only [mul_comm (x1 x)] using mul_le_mul_of_nonneg_right hlcube hax.le
    have hl2 : (6.4 : ℝ) ≤ L ^ 2 := by nlinarith
    have hb2 : 3.2 * x1 x ≤ (0.5 : ℝ) * B := by
      rw [hA, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hB0 (sub_nonneg.mpr hl2)]
    linarith
  have hfact : (0.99 : ℝ) ≤ 1 - 4 / l := by
    have hh : 4 / l ≤ (0.01 : ℝ) := (div_le_iff₀ hl0).2 (by linarith)
    linarith
  have hI := integral_inv_log_four_le ha hab (show 4 < log (x1 x) by linarith)
  rw [← hL, ← hl] at hI
  have hcoef : 30000 / (L * (1 - 4 / l)) ≤ (11.5 : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < L * (1 - 4 / l))]
    have hb := mul_le_mul hL2690 hfact (by norm_num : (0 : ℝ) ≤ 0.99) hL0.le
    linarith
  have hI' : 30000 * (∫ t in x1 x..x, 1 / log t ^ 4) ≤ (11.5 : ℝ) * B := by
    calc
      _ ≤ 30000 * ((x / L ^ 4) / (1 - 4 / l)) := mul_le_mul_of_nonneg_left hI (by norm_num)
      _ = (30000 / (L * (1 - 4 / l))) * B := by
        rw [hB]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hB0
  change 2.2 * x1 x + 30000 * x1 x / l ^ 3 +
      30000 * (∫ t in x1 x..x, 1 / log t ^ 4) ≤ 12 * x / L ^ 3
  rw [mul_div_assoc (12 : ℝ), ← hB]
  linarith


/-- Transfer the two θ bounds through the partial summation identity of BJS equation 89.
The endpoint bound retains its own coefficient. The weaker coefficient contributes at most 12
to the final bound. -/
theorem prime_counting_error_of_partial_summation {ι : Type*} (s : Finset ι)
    (Eπ Eθ : ι → ℝ → ℝ) {x A : ℝ} (hx : X2v3 ≤ x)
    (hstart : ∑ d ∈ s, |Eπ d (x1 x)| ≤ 2.2 * x1 x)
    (hstrong : ∑ d ∈ s, |Eθ d x| ≤ A * x / log x ^ 2)
    (hweak : ∀ y ∈ Icc (x1 x) x, ∑ d ∈ s, |Eθ d y| ≤ 30000 * y / log y ^ 2)
    (hint : ∀ d ∈ s,
      IntervalIntegrable (fun y => Eθ d y / (y * log y ^ 2)) MeasureTheory.volume (x1 x) x)
    (hps : ∀ d ∈ s, Eπ d x = Eπ d (x1 x) + Eθ d x / log x - Eθ d (x1 x) / log (x1 x) +
      ∫ y in x1 x..x, Eθ d y / (y * log y ^ 2)) :
    ∑ d ∈ s, |Eπ d x| ≤ (A + 12) * x / log x ^ 3 := by
  have hx0 : 0 < x := (exp_pos _ : 0 < X2v3).trans_le hx
  have hl : 0 < log x := by linarith [log_X2_ge_2690.trans (log_le_log (exp_pos _) hx)]
  let a := x1 x
  have ha0 : 0 < a := by dsimp [a, x1]; positivity
  have hla : 0 < log a := by dsimp [a]; linarith [log_x1_lower hx, log_X2_ge_2690]
  have ha : 1 < a := (log_pos_iff ha0.le).mp hla
  have hax : a ≤ x := div_le_self hx0.le (one_le_pow₀ (by
    linarith [log_X2_ge_2690.trans (log_le_log (exp_pos _) hx)]))
  have hi (d : ι) (hd : d ∈ s) :
      IntervalIntegrable (fun y => |Eθ d y / (y * log y ^ 2)|) MeasureTheory.volume a x := by
    simpa only [Real.norm_eq_abs] using (hint d hd).norm
  have hbound (y : ℝ) (hy : y ∈ Icc a x) :
      (∑ d ∈ s, |Eθ d y / (y * log y ^ 2)|) ≤ 30000 * (1 / log y ^ 4) := by
    have hy1 := ha.trans_le hy.1
    have hy0 := zero_lt_one.trans hy1
    have hly := log_pos hy1
    simp only [abs_div, abs_of_pos (show 0 < y * log y ^ 2 by positivity), ← Finset.sum_div]
    calc
      _ ≤ (30000 * y / log y ^ 2) / (y * log y ^ 2) :=
        div_le_div_of_nonneg_right (hweak y hy) (by positivity)
      _ = _ := by field_simp
  have hlog : ContinuousOn log (uIcc a x) := by
    rw [uIcc_of_le hax]
    exact continuousOn_log.mono (fun y hy => by
      simpa using (show y ≠ 0 by have := ha0.trans_le hy.1; positivity))
  have hmajor : ContinuousOn (fun y : ℝ => (30000 : ℝ) * (1 / log y ^ 4)) (uIcc a x) := by
    refine continuousOn_const.mul (continuousOn_const.div (hlog.pow 4) ?_)
    rw [uIcc_of_le hax]
    exact fun y hy => pow_ne_zero 4 (log_pos (ha.trans_le hy.1)).ne'
  have hIntegral :
      (∑ d ∈ s, |∫ y in a..x, Eθ d y / (y * log y ^ 2)|) ≤
        30000 * ∫ y in a..x, 1 / log y ^ 4 := by
    refine (Finset.sum_le_sum (fun d _ => intervalIntegral.abs_integral_le_integral_abs hax)).trans ?_
    rw [← intervalIntegral.integral_finsetSum hi, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hax
    · have hEq : (∑ d ∈ s, fun y : ℝ => |Eθ d y / (y * log y ^ 2)|) =
          (fun y : ℝ => ∑ d ∈ s, |Eθ d y / (y * log y ^ 2)|) := by
        funext y
        exact Finset.sum_apply _ _ _
      rw [← hEq]
      exact IntervalIntegrable.sum s (fun d hd => hi d hd)
    · exact hmajor.intervalIntegrable
    · exact hbound
  have htriangle (d : ι) (hd : d ∈ s) :
      |Eπ d x| ≤ |Eπ d a| + |Eθ d x| / log x + |Eθ d a| / log a +
        |∫ y in a..x, Eθ d y / (y * log y ^ 2)| := by
    rw [hps d hd]
    have hs := abs_sub_le (Eπ d a + Eθ d x / log x) 0 (Eθ d a / log a)
    simp only [sub_zero, zero_sub, abs_neg] at hs
    simpa only [abs_div, abs_of_pos hl, abs_of_pos hla] using
      (abs_add_le _ _).trans
        (add_le_add (hs.trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hsum := Finset.sum_le_sum htriangle
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have hEθx := div_le_div_of_nonneg_right hstrong hl.le
  have hEθa := div_le_div_of_nonneg_right (hweak a ⟨le_rfl, hax⟩) hla.le
  have hxRearrange : (A * x / log x ^ 2) / log x = A * x / log x ^ 3 := by
    field_simp
  have haRearrange : ((30000 : ℝ) * a / log a ^ 2) / log a = 30000 * a / log a ^ 3 := by
    field_simp
  rw [hxRearrange] at hEθx
  rw [haRearrange] at hEθa
  have hbudget := partial_summation_errors_le hx
  change 2.2 * a + 30000 * a / log a ^ 3 + 30000 * ∫ y in a..x, 1 / log y ^ 4 ≤
    12 * x / log x ^ 3 at hbudget
  rw [add_mul, add_div]
  linarith

end LeanLab.AlmostPrimes.Theorem42Arithmetic
