/-
BURST 2026-11-22, session S111, step case3-lemma33-wire.
P0088, Kumchev and Liu 2007, page 10 Lemma 3.3, as it is used on page 12 in Case 3 of
the proof of Lemma 3.4, D at least y x^(-1/2) L^(-B).

Finding of this step: none of the Case 3 LEAFs
`Case3Core1122.leaf_case3_lemma33_removal`,
`Lemma34Case3General1122.leaf_case3_lemma33_general` and
`Eq33RouteD.leaf_case3_lemma33_reduction` follows from
`Lemma33Perron1122.Lemma33Statement` alone. Each of them bounds a mean square over t
by a mean square with coefficients fixed before the t integral, while
`Lemma33Statement` gives coefficients a', b' chosen after F, and in Case 3 the function
F depends on t through the window t < n^2 ≤ t + y. Kumchev 2006 Lemma 2.7 is proved by
the truncated Perron formula, whose twists m^(-i tau), k^(i tau) do not depend on F, so
the proof gives the uniform form below; the printed statement does not record that.

* `lemma33_mean_square`, LEAF HARD: Lemma 3.3 uniformly over a finite weighted family
  F_i, one pair a', b' for the whole family, in mean square.
* `lemma33_of_mean_square`, PROVED reduction: the uniform form implies
  `Lemma33Statement`, the one point family, so the new LEAF is no weaker than the
  printed lemma.
* `lemma33_from_mean_square`: `Lemma33Statement` CONDITIONAL ON the new LEAF.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma33Perron1122
import LeanLab.KumchevLiu2007.Lemma33PerronErr1122

namespace LeanLab.KumchevLiu2007.Lemma33MeanSquare1123

open Finset LeanLab.KumchevLiu2007.Lemma33Perron1122

open Complex Real MeasureTheory
open LeanLab.DERZ1997.Decomp1529b LeanLab.DERZ1997.Perron136
open LeanLab.KumchevLiu2007.Lemma33PerronGap1122

attribute [local instance] Classical.propDecidable

/- The next six lemmas are copies of
`LeanLab.KumchevLiu2007.Lemma33PerronParts1122` (Mathlib only, 0 sorry), private here so that
this file needs no second added import. -/

private theorem norm_cpow_pos (x c t : ℝ) (hx : 0 < x) :
    ‖(x : ℂ) ^ ((c : ℂ) + t * I)‖ = x ^ c := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- Existence of a maximizer of a continuous function on [-T, T], PROVED. -/
private theorem exists_max_on_Icc (g : ℝ → ℝ) (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) :
    ∃ t0 ∈ Set.Icc (-T) T, ∀ t ∈ Set.Icc (-T) T, g t ≤ g t0 := by
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show -T ≤ T by linarith)) hg.continuousOn
  exact ⟨t0, ht0, fun t ht => hmax ht⟩

private theorem pt_bound (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) :
    ‖((c : ℂ) + t * I)‖⁻¹ ≤ 2 * (c + t)⁻¹ := by
  have hn : ‖((c : ℂ) + t * I)‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
  have hpos : 0 < c + t := by linarith
  have h1 : (c + t) / 2 ≤ Real.sqrt (c ^ 2 + t ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (c - t)]
  rw [hn]
  have hs : 0 < Real.sqrt (c ^ 2 + t ^ 2) := by linarith [half_pos hpos]
  rw [show 2 * (c + t)⁻¹ = ((c + t) / 2)⁻¹ by field_simp]
  exact inv_anti₀ (half_pos hpos) h1

private theorem half_integral_bound (c T : ℝ) (hc : 0 < c) (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T, ‖((c : ℂ) + t * I)‖⁻¹ ≤ 2 * Real.log ((c + T) / c) := by
  have hcont : Continuous (fun t : ℝ => ‖((c : ℂ) + t * I)‖⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) (fun t => ?_)
    rw [norm_ne_zero_iff]; intro h
    have := congrArg Complex.re h; simp at this; linarith
  have hcont2 : ContinuousOn (fun t : ℝ => 2 * (c + t)⁻¹) (Set.Icc 0 T) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht; linarith [ht.1]
  calc ∫ t in (0:ℝ)..T, ‖((c : ℂ) + t * I)‖⁻¹
      ≤ ∫ t in (0:ℝ)..T, 2 * (c + t)⁻¹ := by
        apply intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable _ _)
        · exact (hcont2.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
        · intro t ht; exact pt_bound c t hc ht.1
    _ = 2 * Real.log ((c + T) / c) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have := intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) (a := 0) (b := T) c
        rw [show (fun t : ℝ => (c + t)⁻¹) = (fun t => (fun x : ℝ => x⁻¹) (c + t)) from rfl, this]
        rw [add_zero, integral_inv_of_pos hc (by linarith)]

private theorem norm_neg_t (c t : ℝ) : ‖((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖ = ‖((c : ℂ) + t * I)‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  congr 1; simp

private theorem full_integral_bound (c T : ℝ) (hc : 0 < c) (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖((c : ℂ) + t * I)‖⁻¹ ≤ 4 * Real.log ((c + T) / c) := by
  set f : ℝ → ℝ := fun t => ‖((c : ℂ) + t * I)‖⁻¹ with hf
  have hcont : Continuous f := by
    refine Continuous.inv₀ (by fun_prop) (fun t => ?_)
    rw [norm_ne_zero_iff]; intro h
    have := congrArg Complex.re h; simp at this; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-T) 0) (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  have hneg : ∫ t in (-T)..0, f t = ∫ t in (0:ℝ)..T, f t := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := T) f
    rw [neg_zero] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hf]
    rw [norm_neg_t]
  rw [← hsplit, hneg]
  have := half_integral_bound c T hc hT
  linarith

/-- Page 10 Lemma 3.3. A logarithmic ratio controls the distance of two
positive numbers when both are below the same upper bound. -/
private theorem ratio_log_gap {x y B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxB : x ≤ B) (hyB : y ≤ B) : |x - y| ≤ B * |Real.log (x / y)| := by
  have one_side (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (hbB : b ≤ B) :
      b - a ≤ B * (Real.log b - Real.log a) := by
    have hlog : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr (Real.log_le_log ha hab)
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h := mul_le_mul_of_nonneg_right h1 hb.le
    simp only [sub_mul, div_mul_cancel₀ _ hb.ne', one_mul] at h
    have hp := mul_le_mul_of_nonneg_right hbB hlog
    linarith [show (Real.log b - Real.log a) * b = b * (Real.log b - Real.log a) by ring]
  rw [Real.log_div hx.ne' hy.ne']
  by_cases h : y ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h))]
    exact one_side y x hy hx h hxB
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [abs_of_nonpos (sub_nonpos.mpr h'),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx h')), neg_sub, neg_sub]
    exact one_side x y hx hy h' hyB

/-- Page 10 Lemma 3.3. The number of near pairs for a fixed half integer
is at most six times the distance threshold. For a threshold at most one
half the set is empty. -/
private theorem near_half_integer_card (S : Finset ℕ) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ((S.filter (fun k : ℕ => |(k : ℝ) - ((m : ℝ) + 1 / 2)| < d)).card : ℝ) ≤ 6 * d := by
  let u := (m : ℝ) + 1 / 2
  by_cases hd' : d ≤ 1 / 2
  · have h0 : S.filter (fun k : ℕ => |(k : ℝ) - u| < d) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro k _ hk
      rw [abs_lt] at hk
      rcases le_or_gt k m with h | h
      · have hr : (k : ℝ) ≤ m := by exact_mod_cast h
        dsimp [u] at hk
        linarith [hk.1]
      · have hr : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
        dsimp [u] at hk
        linarith [hk.2]
    change ((S.filter (fun k : ℕ => |(k : ℝ) - u| < d)).card : ℝ) ≤ _
    simp [h0, hd]
  · have hsub : S.filter (fun k : ℕ => |(k : ℝ) - u| < d) ⊆
        Finset.Icc ⌊u - d⌋₊ ⌊u + d⌋₊ := by
      intro k hk
      obtain ⟨_, hk⟩ := Finset.mem_filter.mp hk
      rw [abs_lt] at hk
      apply Finset.mem_Icc.mpr
      rw [← Nat.floor_natCast (R := ℝ) k]
      exact ⟨Nat.floor_le_floor (by linarith [hk.1]), Nat.floor_le_floor (by linarith [hk.2])⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    have hna : ⌊u - d⌋₊ ≤ ⌊u + d⌋₊ + 1 :=
      (Nat.floor_le_floor (show u - d ≤ u + d by linarith)).trans (Nat.le_succ _)
    have hc : ((S.filter (fun k : ℕ => |(k : ℝ) - u| < d)).card : ℝ) ≤
        ((⌊u + d⌋₊ + 1 - ⌊u - d⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_sub hna, Nat.cast_add, Nat.cast_one] at hc
    have hB := Nat.floor_le (show 0 ≤ u + d by dsimp [u]; positivity)
    have hA := Nat.lt_floor_add_one (u - d)
    linarith

/-- Page 10 Lemma 3.3. The truncation height can be polynomial in the
true bilinear size U. Its logarithm is bounded by the prescribed logarithm. -/
private theorem perron_height_log {U : ℝ} (hU : 1 ≤ U) :
    Real.log (1 + (256 * U) ^ (8 : ℕ)) ≤ 72 * Real.log (2 * U) := by
  have hU0 : 0 < U := by linarith
  have hT1 : 1 ≤ (256 * U) ^ (8 : ℕ) := one_le_pow₀ (by linarith)
  have hT : 1 + (256 * U) ^ (8 : ℕ) ≤ (256 * U) ^ (9 : ℕ) := by
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 2 ≤ 256 * U by linarith))
      (pow_nonneg (show 0 ≤ 256 * U by positivity) 8)]
  calc
    _ ≤ Real.log ((256 * U) ^ (9 : ℕ)) := Real.log_le_log (by positivity) hT
    _ = 9 * Real.log (256 * U) := by rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num : (256 : ℝ) ≠ 0) hU0.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hU0.ne',
        show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_nonneg hU]

/-- Page 10 Lemma 3.3. The abscissa one kernel is continuous in the
height parameter after fixing its positive real base. -/
private theorem perron_integrand_cont (y : ℝ) (hy : 0 < y) :
    Continuous (fun t : ℝ => (y : ℂ) ^ ((1 : ℂ) + t * I) / ((1 : ℂ) + t * I)) := by
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t h
  have := congrArg Complex.re h
  simp at this

/-- Page 10 Lemma 3.3. The pointwise error is bounded by the kernel mass
in the pairs close to the diagonal. -/
private theorem perron_pair_error_coarse {y U : ℝ} (hy : 0 < y) (hy4 : y ≤ 4) (hU : 1 ≤ U)
    (b : ℂ) (hb : ‖b‖ ≤ 1) : ‖perronI y 1 ((256 * U) ^ (8 : ℕ)) - b‖ ≤ 4096 * U := by
  let T := (256 * U) ^ (8 : ℕ)
  let d := fun t : ℝ => ‖((1 : ℂ) + t * I)‖⁻¹
  have hT : 0 < T := by dsimp [T]; positivity
  have hcont : Continuous d := by
    dsimp [d]
    refine Continuous.inv₀ (by fun_prop) (fun t => ?_)
    rw [norm_ne_zero_iff]
    intro h
    have := congrArg Complex.re h
    simp at this
  have hlog : Real.log (1 + T) ≤ 144 * U := by
    have h := perron_height_log hU
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * U by positivity)
    linarith
  have hmass : (∫ t in -T..T, d t) ≤ 4 * Real.log (1 + T) := by
    simpa [d] using full_integral_bound 1 T (by norm_num) hT.le
  have hkernel : ‖perronI y 1 T‖ ≤ 16 * Real.log (1 + T) := by
    unfold perronI
    rw [norm_mul]
    have hfac : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
      have he : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
      rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    refine (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans ?_
    simp only [one_mul, Complex.ofReal_one]
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    have hpt (t : ℝ) : ‖(y : ℂ) ^ ((1 : ℂ) + t * I) / ((1 : ℂ) + t * I)‖ ≤ 4 * d t := by
      rw [norm_div, div_eq_mul_inv]
      have ht := norm_cpow_pos y 1 t hy
      simp only [Complex.ofReal_one, Real.rpow_one] at ht
      rw [ht]
      exact mul_le_mul_of_nonneg_right hy4 (by positivity)
    have hbound := intervalIntegral.integral_mono_on (μ := volume) (show -T ≤ T by linarith)
      ((perron_integrand_cont y hy).norm.intervalIntegrable _ _)
      ((hcont.const_mul 4).intervalIntegrable _ _) (fun t _ => hpt t)
    rw [intervalIntegral.integral_const_mul] at hbound
    exact hbound.trans (by linarith)
  exact (norm_sub_le _ _).trans (by linarith)

/-- Page 10 Lemma 3.3. At distance at least K divided by a fixed fourth
power of the true size U, the Perron tail is at most one over four U squared. -/
private theorem perron_pair_error_far {m k K : ℕ} {U : ℝ}
    (hK : 0 < K) (hk : 1 ≤ k) (hU : 1 ≤ U)
    (hmK : (m : ℝ) + 1 / 2 ≤ 4 * K) (hkK : (k : ℝ) ≤ 4 * K)
    (hy4 : (k : ℝ) / ((m : ℝ) + 1 / 2) ≤ 4)
    (hfar : (K : ℝ) / (1048576 * U ^ 4) ≤ |(k : ℝ) - ((m : ℝ) + 1 / 2)|) :
    ‖perronI ((k : ℝ) / ((m : ℝ) + 1 / 2)) 1 ((256 * U) ^ (8 : ℕ)) -
      (if m < k then 1 else 0)‖ ≤ 1 / (4 * U ^ 2) := by
  let u := (m : ℝ) + 1 / 2
  let y := (k : ℝ) / u
  let T := (256 * U) ^ (8 : ℕ)
  let D : ℝ := 1048576
  have hy : 0 < y := y_pos m k hk
  have hU0 : 0 < U := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast hK
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hgap := hfar.trans (ratio_log_gap hk0 hu0 hkK hmK)
  change (K : ℝ) / (D * U ^ 4) ≤ 4 * (K : ℝ) * |Real.log y| at hgap
  have hl : 1 / (4 * D * U ^ 4) ≤ |Real.log y| := by
    rw [div_le_iff₀ (by positivity : 0 < D * U ^ 4)] at hgap
    rw [div_le_iff₀ (by positivity : 0 < 4 * D * U ^ 4)]
    apply (mul_le_mul_iff_right₀ hK0).mp
    convert hgap using 1 <;> ring
  have hl' : 0 < |Real.log y| := (by positivity : 0 < 1 / (4 * D * U ^ 4)).trans_le hl
  have hy1 : y ≠ 1 := by
    intro h
    rw [h, Real.log_one, abs_zero] at hl'
    exact (lt_irrefl _ hl')
  have hind : (if 1 < y then (1 : ℂ) else 0) = (if m < k then 1 else 0) :=
    if_congr (one_lt_y_iff m k) rfl rfl
  have h := perron_remainder_bound hy hy1 (show (0 : ℝ) < 1 by norm_num) hT
  rw [hind, Real.rpow_one] at h
  refine h.trans ?_
  have htpow : 64 * D * U ^ 6 ≤ T := by
    dsimp [T, D]
    rw [mul_pow, show U ^ (8 : ℕ) = U ^ (6 : ℕ) * U ^ (2 : ℕ) by ring]
    have hsq : (1 : ℝ) ≤ U ^ (2 : ℕ) := one_le_pow₀ hU
    calc
      _ ≤ 256 ^ (8 : ℕ) * U ^ (6 : ℕ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (pow_nonneg hU0.le 6)]
  have hden : 16 * U ^ 2 ≤ π * T * |Real.log y| := by
    calc
      16 * U ^ 2 ≤ T / (4 * D * U ^ 4) := by
        rw [le_div_iff₀ (by positivity : 0 < 4 * D * U ^ 4)]
        convert htpow using 1
        ring
      _ ≤ T * |Real.log y| := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left hl hT.le
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ π) (show 0 ≤ T * |Real.log y| by positivity)
        simpa only [one_mul, mul_assoc] using this
  calc
    _ ≤ 4 / (16 * U ^ 2) := div_le_div_of_nonneg_right hy4 (by positivity) |>.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
    _ = _ := by ring

/-- Page 10 Lemma 3.3. The common truncation height gives a uniform
summed error. The close pairs are sparse even when X is small. -/
private theorem perron_bilin_error {X : ℝ} (hX : 0 < X) {M K : ℕ}
    (hM : 2 ≤ M) (hK : 2 ≤ K) (hMK : M + 1 < 2 * K) (hKM : K < 2 * M)
    (a b F : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ k, ‖b k‖ ≤ 1)
    (hF : ∀ n, ‖F n‖ ≤ X) (hU : 1 ≤ X * M * K) :
    let U : ℝ := X * M * K
    let T := (256 * U) ^ (8 : ℕ)
    ‖bilinB a b F M K - ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ico K (2 * K),
      (a m * b k * F (m * k)) * perronI ((k : ℝ) / ((m : ℝ) + 1 / 2)) 1 T‖ ≤ 1 / (2 * U) := by
  dsimp only
  let U : ℝ := X * M * K
  let T := (256 * U) ^ (8 : ℕ)
  let D : ℝ := 1048576
  let d := (K : ℝ) / (D * U ^ 4)
  let S := Ico M (2 * M)
  let J := Ico K (2 * K)
  let e := fun m k : ℕ => (a m * b k * F (m * k)) *
    ((if m < k then (1 : ℂ) else 0) - perronI ((k : ℝ) / ((m : ℝ) + 1 / 2)) 1 T)
  have hU0 : 0 < U := by dsimp [U]; positivity
  change 1 ≤ U at hU
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hd : 0 < d := by dsimp [d, D]; positivity
  have hEq : bilinB a b F M K - ∑ m ∈ S, ∑ k ∈ J,
      (a m * b k * F (m * k)) * perronI ((k : ℝ) / ((m : ℝ) + 1 / 2)) 1 T =
      ∑ m ∈ S, ∑ k ∈ J, e m k := by
    unfold bilinB
    simp only [S, J, ← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [e]
    rw [mul_sub]
    by_cases h : m < k <;> simp [h]
  have hcoef (m k : ℕ) : ‖a m * b k * F (m * k)‖ ≤ X := by
    rw [norm_mul, norm_mul]
    have h := (mul_le_mul_of_nonneg_right (ha m) (norm_nonneg (b k))).trans
      (by simpa using hb k)
    simpa using mul_le_mul h (hF (m * k)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hPair (m : ℕ) (hm : m ∈ S) (k : ℕ) (hk : k ∈ J) :
      (1 ≤ k) ∧ (m : ℝ) + 1 / 2 ≤ 4 * K ∧
        (k : ℝ) ≤ 4 * K ∧ (k : ℝ) / ((m : ℝ) + 1 / 2) ≤ 4 := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hm4 : m < 4 * K := by omega
    have hm4' : (m : ℝ) + 1 ≤ 4 * K := by exact_mod_cast hm4
    have hk4 : (k : ℝ) ≤ 4 * K := by exact_mod_cast (show k ≤ 4 * K by omega)
    have hkm : k ≤ 4 * m := by omega
    have hkm' : (k : ℝ) ≤ 4 * m := by exact_mod_cast hkm
    exact ⟨by omega, by linarith, hk4, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hclose (m : ℕ) (hm : m ∈ S) (k : ℕ) (hk : k ∈ J) : ‖e m k‖ ≤ X * (4096 * U) := by
    obtain ⟨hk1, _, _, hy⟩ := hPair m hm k hk
    have hc : ‖(if m < k then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    dsimp only [e]
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul (hcoef m k) (perron_pair_error_coarse (y_pos _ _ hk1) hy hU _ hc)
      (norm_nonneg _) hX.le
  have hfar (m : ℕ) (hm : m ∈ S) (k : ℕ) (hk : k ∈ J)
      (hkf : d ≤ |(k : ℝ) - ((m : ℝ) + 1 / 2)|) : ‖e m k‖ ≤ X * (1 / (4 * U ^ 2)) := by
    obtain ⟨hk1, hmK, hkK, hy⟩ := hPair m hm k hk
    dsimp only [e]
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul (hcoef m k) (perron_pair_error_far (by omega) hk1 hU hmK hkK hy hkf)
      (norm_nonneg _) hX.le
  have hEach (m : ℕ) (hm : m ∈ S) : ∑ k ∈ J, ‖e m k‖ ≤
      6 * d * (X * (4096 * U)) + (K : ℝ) * (X * (1 / (4 * U ^ 2))) := by
    let p : ℕ → Prop := fun k => |(k : ℝ) - ((m : ℝ) + 1 / 2)| < d
    have hN := near_half_integer_card J m hd.le
    have hJ : J.card = K := by dsimp [J]; rw [Nat.card_Ico]; omega
    have hF' : ((J.filter (fun k => ¬p k)).card : ℝ) ≤ K := by
      exact_mod_cast (Finset.card_filter_le J (fun k => ¬p k)).trans_eq hJ
    rw [← Finset.sum_filter_add_sum_filter_not J p]
    apply add_le_add
    · calc
        _ ≤ ∑ _k ∈ J.filter p, X * (4096 * U) :=
          Finset.sum_le_sum (fun k hk => hclose m hm k (Finset.mem_filter.mp hk).1)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hN (by positivity)
    · calc
        _ ≤ ∑ _k ∈ J.filter (fun k => ¬p k), X * (1 / (4 * U ^ 2)) :=
          Finset.sum_le_sum (fun k hk => hfar m hm k (Finset.mem_filter.mp hk).1
            (le_of_not_gt (Finset.mem_filter.mp hk).2))
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hF' (by positivity)
  have hS : S.card = M := by dsimp [S]; rw [Nat.card_Ico]; omega
  change ‖bilinB a b F M K - _‖ ≤ 1 / (2 * U)
  rw [hEq]
  calc
    _ ≤ ∑ m ∈ S, ∑ k ∈ J, ‖e m k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _m ∈ S, (6 * d * (X * (4096 * U)) + (K : ℝ) * (X * (1 / (4 * U ^ 2)))) :=
      Finset.sum_le_sum hEach
    _ = 3 / (128 * U ^ 2) + 1 / (4 * U) := by
      rw [Finset.sum_const, nsmul_eq_mul, hS]
      dsimp [d, D]
      have he : (M : ℝ) * ((K : ℝ) * X) = U := by dsimp [U]; ring
      calc
        _ = (M : ℝ) * ((K : ℝ) * X) *
          (3 / (128 * U ^ 3) + 1 / (4 * U ^ 2)) := by field_simp; ring
        _ = _ := by rw [he]; field_simp
    _ ≤ _ := by
      have hU2 : U ≤ U ^ 2 := by nlinarith [mul_nonneg hU0.le (sub_nonneg.mpr hU)]
      have h := div_le_div_of_nonneg_left (show 0 ≤ (3 / 128 : ℝ) by norm_num) hU0 hU2
      calc
        _ ≤ (3 / 128 : ℝ) / U + 1 / (4 * U) := by
          exact add_le_add (by simpa only [div_div] using h) le_rfl
        _ ≤ _ := by
          have h := div_le_div_of_nonneg_right (show (3 / 128 + 1 / 4 : ℝ) ≤ 1 / 2 by norm_num) hU0.le
          convert h using 1 <;> field_simp

/-- Page 10 Lemma 3.3. The normalized Perron twists are independent of
the function of the product. The statement applies to an entire finite
family with the same twisting coefficients. -/
private theorem perron_bilin_integral {X : ℝ} {M K : ℕ} (hM : 2 ≤ M) (hK : 2 ≤ K)
    (a b : ℕ → ℂ) :
    let T := (256 * (X * M * K)) ^ (8 : ℕ)
    let s := fun t : ℝ => (1 : ℂ) + t * I
    let r : ℝ := 2 * K / M
    ∃ A B : ℝ → ℕ → ℂ, (∀ t m, ‖A t m‖ ≤ ‖a m‖) ∧ (∀ t k, ‖B t k‖ ≤ ‖b k‖) ∧
      ∀ F : ℕ → ℂ, Continuous (fun t => bilinFull (A t) (B t) F M K) ∧
        (∑ m ∈ Ico M (2 * M), ∑ k ∈ Ico K (2 * K),
          (a m * b k * F (m * k)) * perronI ((k : ℝ) / ((m : ℝ) + 1 / 2)) 1 T) =
          (1 / (2 * Real.pi) : ℂ) * ∫ t in -T..T,
            ((r : ℂ) ^ s t / s t) * bilinFull (A t) (B t) F M K := by
  dsimp only
  let U : ℝ := X * M * K
  let T := (256 * U) ^ (8 : ℕ)
  let S := Ico M (2 * M)
  let J := Ico K (2 * K)
  let s := fun t : ℝ => (1 : ℂ) + t * I
  let r : ℝ := 2 * K / M
  let c0 : ℂ := 1 / (2 * Real.pi)
  let x := fun m : ℕ => (M : ℝ) / ((m : ℝ) + 1 / 2)
  let y := fun k : ℕ => (k : ℝ) / (2 * K)
  let a' := fun t (m : ℕ) => if m ∈ S then a m * (x m : ℂ) ^ s t else 0
  let b' := fun t (k : ℕ) => if k ∈ J then b k * (y k : ℂ) ^ s t else 0
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hr : 0 < r := by dsimp [r]; positivity
  have hx0 (m : ℕ) : 0 < x m := by dsimp [x]; positivity
  have hy0 (k : ℕ) (hk : k ∈ J) : 0 < y k := by
    have hk1 : 0 < k := by have := (Finset.mem_Ico.mp hk).1; omega
    dsimp [y]
    exact div_pos (by exact_mod_cast hk1) (by positivity)
  have hA (t : ℝ) (m : ℕ) : ‖a' t m‖ ≤ ‖a m‖ := by
    dsimp [a']
    split_ifs with hm
    · rw [norm_mul, show ‖(x m : ℂ) ^ s t‖ = x m by
          simpa [s] using norm_cpow_pos (x m) 1 t (hx0 m)]
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_one _)
      dsimp [x]
      rw [div_le_one (by positivity)]
      have hm1 : (M : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      linarith
    · simp
  have hB (t : ℝ) (k : ℕ) : ‖b' t k‖ ≤ ‖b k‖ := by
    dsimp [b']
    split_ifs with hk
    · rw [norm_mul, show ‖(y k : ℂ) ^ s t‖ = y k by
          simpa [s] using norm_cpow_pos (y k) 1 t (hy0 k hk)]
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_one _)
      dsimp [y]
      rw [div_le_one (by positivity)]
      exact_mod_cast (Finset.mem_Ico.mp hk).2.le
    · simp
  have hsc (z : ℝ) (hz : 0 < z) : Continuous (fun t : ℝ => (z : ℂ) ^ s t) := by
    exact (continuous_const_cpow' (Complex.ofReal_ne_zero.mpr hz.ne')).comp
      (by dsimp [s]; fun_prop)
  refine ⟨a', b', hA, hB, ?_⟩
  intro F
  let G := fun t => bilinFull (a' t) (b' t) F M K
  have hGc : Continuous G := by
    dsimp only [G, bilinFull]
    apply continuous_finsetSum
    intro m hm
    apply continuous_finsetSum
    intro k hk
    simp only [a', b', show m ∈ S from hm, show k ∈ J from hk, ite_true]
    exact (((continuous_const.mul (hsc _ (hx0 m))).mul (continuous_const.mul (hsc _ (hy0 k hk)))).mul
      continuous_const)
  let f := fun (m k : ℕ) (t : ℝ) =>
    (a m * b k * F (m * k)) * (((k : ℝ) / ((m : ℝ) + 1 / 2) : ℝ) : ℂ) ^ s t / s t
  have hfi (m k : ℕ) (hk : k ∈ J) : IntervalIntegrable (f m k) volume (-T) T := by
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
    have h := ((perron_integrand_cont ((k : ℝ) / ((m : ℝ) + 1 / 2)) (y_pos m k hk1)).const_mul
      (a m * b k * F (m * k))).intervalIntegrable (μ := volume) (-T) T
    simpa only [f, s, mul_div_assoc] using h
  have hterm (m k : ℕ) : (a m * b k * F (m * k)) *
      perronI ((k : ℝ) / ((m : ℝ) + 1 / 2)) 1 T = c0 * ∫ t in -T..T, f m k t := by
    have he (t : ℝ) : f m k t = (a m * b k * F (m * k)) *
        ((((k : ℝ) / ((m : ℝ) + 1 / 2) : ℝ) : ℂ) ^ s t / s t) := by
      dsimp [f]
      rw [mul_div_assoc]
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul]
    unfold perronI
    dsimp [c0, s]
    ring
  have hsum : (∑ m ∈ S, ∑ k ∈ J, (a m * b k * F (m * k)) *
      perronI ((k : ℝ) / ((m : ℝ) + 1 / 2)) 1 T) =
      c0 * ∫ t in -T..T, ∑ m ∈ S, ∑ k ∈ J, f m k t := by
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have houter (m : ℕ) (_ : m ∈ S) : IntervalIntegrable (fun t => ∑ k ∈ J, f m k t)
        volume (-T) T := by
      convert IntervalIntegrable.sum J (fun k hk => hfi m k hk) using 1
      ext t
      rw [Finset.sum_apply]
    rw [intervalIntegral.integral_finsetSum houter]
    apply Finset.sum_congr rfl
    intro m _
    rw [intervalIntegral.integral_finsetSum (fun k hk => hfi m k hk)]
  have hpow (t : ℝ) (m k : ℕ) (hk : k ∈ J) :
      (((k : ℝ) / ((m : ℝ) + 1 / 2) : ℝ) : ℂ) ^ s t =
        (r : ℂ) ^ s t * (x m : ℂ) ^ s t * (y k : ℂ) ^ s t := by
    have he : (k : ℝ) / ((m : ℝ) + 1 / 2) = r * x m * y k := by
      dsimp [r, x, y]
      field_simp
    rw [he, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_nonneg hr.le (hx0 m).le) (hy0 k hk).le,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le (hx0 m).le]
  have hsum' (t : ℝ) : (∑ m ∈ S, ∑ k ∈ J, f m k t) = ((r : ℂ) ^ s t / s t) * G t := by
    dsimp only [G, bilinFull]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [f, a', b']
    rw [ite_eq_left hm, ite_eq_left hk, hpow t m k hk]
    ring
  refine ⟨hGc, ?_⟩
  rw [hsum]
  simp_rw [hsum']
  rfl

/-- Page 10 Lemma 3.3, the Cauchy bound for the Perron mass. Use the
nonnegative integral of the square about the weighted mean. -/
private theorem weighted_window_cauchy {a b : ℝ} (hab : a ≤ b) (d g : ℝ → ℝ)
    (hd : Continuous d) (hg : Continuous g) (hd0 : ∀ t, 0 ≤ d t)
    (hD : 0 < ∫ t in a..b, d t) :
    (∫ t in a..b, d t * g t) ^ 2 ≤ (∫ t in a..b, d t) * (∫ t in a..b, d t * g t ^ 2) := by
  let D := ∫ t in a..b, d t
  let A := ∫ t in a..b, d t * g t
  let B := ∫ t in a..b, d t * g t ^ 2
  let z := A / D
  have h := intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => mul_nonneg (hd0 t) (sq_nonneg (g t - z)))
  have he (t : ℝ) : d t * (g t - z) ^ 2 = d t * g t ^ 2 - (2 * z) * (d t * g t) + z ^ 2 * d t := by ring
  simp_rw [he] at h
  have h1 := (hd.mul (hg.pow 2)).intervalIntegrable (μ := volume) a b
  have h2 := ((hd.mul hg).const_mul (2 * z)).intervalIntegrable (μ := volume) a b
  have h3 := (hd.const_mul (z ^ 2)).intervalIntegrable (μ := volume) a b
  change IntervalIntegrable (fun t => d t * g t ^ 2) volume a b at h1
  change IntervalIntegrable (fun t => (2 * z) * (d t * g t)) volume a b at h2
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  change 0 ≤ B - 2 * z * A + z ^ 2 * D at h
  have hscaled := mul_nonneg hD.le h
  change 0 ≤ D * (B - 2 * z * A + z ^ 2 * D) at hscaled
  have hDe : D ≠ 0 := ne_of_gt hD
  have hmain : D * (B - 2 * z * A + z ^ 2 * D) = D * B - A ^ 2 := by
    dsimp only [z]
    field_simp [hDe]
    ring
  rw [hmain] at hscaled
  exact sub_nonneg.mp hscaled

/-- LEAF: P0088 page 10 Lemma 3.3, the m < k case, in the uniform mean square form that
page 12 Case 3 of Lemma 3.4 uses, coefficients chosen before the t integral. One Perron phase,
the single-variable kernel of Kumchev 2006 Lemma 2.7, at height (256 X M K)^8 serves the whole
family, giving C = 2048. -/
theorem lemma33_mean_square : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (M K : ℕ) (a b : ℕ → ℂ)
    (s : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℂ),
    0 < X → (∀ i n, ‖F i n‖ ≤ X) → 2 ≤ M → 2 ≤ K →
    (∀ m, ‖a m‖ ≤ 1) → (∀ k, ‖b k‖ ≤ 1) → (∀ i, 0 ≤ w i) →
    ∃ a' b' : ℕ → ℂ, (∀ m, ‖a' m‖ ≤ ‖a m‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      ∑ i ∈ s, w i * ‖bilinB a b (F i) M K‖ ^ 2 ≤
        (C * Real.log (2 * M * K * X)) ^ 2 * ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 +
          (∑ i ∈ s, w i) * ((X * M * K)⁻¹) ^ 2 := by
  refine ⟨2048, by norm_num, ?_⟩
  intro X M K a b S w F hX hF hM hK ha hb hw
  let U : ℝ := X * M * K
  let L := Real.log (2 * M * K * X)
  let V := ∑ i ∈ S, w i
  let B := fun i => bilinB a b (F i) M K
  have hU0 : 0 < U := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    dsimp [U]; positivity
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun i _ => hw i)
  change (∃ a' b' : ℕ → ℂ, (∀ m, ‖a' m‖ ≤ ‖a m‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
    ∑ i ∈ S, w i * ‖B i‖ ^ 2 ≤ (2048 * L) ^ 2 *
      ∑ i ∈ S, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 + V * (U⁻¹) ^ 2)
  by_cases hsmall : U ≤ 1
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp, ?_⟩
    have hI : 1 ≤ U⁻¹ := (one_le_inv₀ hU0).mpr hsmall
    calc
      _ ≤ ∑ i ∈ S, w i * (U⁻¹) ^ 2 := by
        refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw _))
        apply pow_le_pow_left₀ (norm_nonneg _)
        have h := norm_bilinB_le a b (F i) M K X (hF i) ha hb
        have hc : (M : ℝ) * K * X = U := by dsimp [U]; ring
        exact (h.trans_eq hc).trans (hsmall.trans hI)
      _ = _ := by rw [Finset.sum_mul, show (∑ i ∈ S, w i * ‖bilinFull (fun _ => 0)
          (fun _ => 0) (F i) M K‖ ^ 2) = 0 by simp [bilinFull], mul_zero, zero_add]
  have hU1 : 1 ≤ U := le_of_lt (lt_of_not_ge hsmall)
  have hL : Real.log (2 * U) = L := by congr 1; dsimp [U,L]; ring
  have hL0 : 0 ≤ L := by rw [← hL]; exact Real.log_nonneg (by linarith)
  by_cases hDis : 2 * K ≤ M + 1
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp, ?_⟩
    have hz (i : ℕ) : B i = 0 := bilinB_eq_zero_of_le _ _ _ _ _ hDis
    simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, bilinFull, zero_mul]
    positivity
  by_cases hSep : 2 * M ≤ K
  · refine ⟨a, b, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
    have he (i : ℕ) : B i = bilinFull a b (F i) M K := bilinB_eq_full_of_le _ _ _ _ _ hSep
    simp_rw [he]
    have hlog : Real.log 2 ≤ L := by rw [← hL]; exact Real.log_le_log (by norm_num) (by linarith)
    have hOne : 1 ≤ (2048 : ℝ) * L := by linarith [Real.log_two_gt_d9]
    have hsq : 1 ≤ (2048 * L) ^ (2 : ℕ) := one_le_pow₀ hOne
    have hS : 0 ≤ ∑ i ∈ S, w i * ‖bilinFull a b (F i) M K‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    have hScaled := mul_le_mul_of_nonneg_right hsq hS
    rw [one_mul] at hScaled
    exact hScaled.trans (le_add_of_nonneg_right (mul_nonneg hV0 (sq_nonneg _)))
  have hMK : M + 1 < 2 * K := lt_of_not_ge hDis
  have hKM : K < 2 * M := lt_of_not_ge hSep
  let T := (256 * U) ^ (8 : ℕ)
  let s := fun t : ℝ => (1 : ℂ) + t * I
  let r : ℝ := 2 * K / M
  let d := fun t : ℝ => ‖s t‖⁻¹
  let D := ∫ t in -T..T, d t
  have hT : 0 < T := by dsimp [T]; positivity
  have hTT : -T ≤ T := by linarith
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr4 : r ≤ 4 := by
    dsimp [r]
    rw [div_le_iff₀ hM0]
    have h : (K : ℝ) < 2 * M := by exact_mod_cast hKM
    linarith
  have hs (t : ℝ) : s t ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hd : Continuous d := by
    dsimp [d]
    exact Continuous.inv₀ (by dsimp [s]; fun_prop) (fun t => norm_ne_zero_iff.mpr (hs t))
  have hd0 (t : ℝ) : 0 ≤ d t := inv_nonneg.mpr (norm_nonneg _)
  have hD : 0 < D := by
    refine intervalIntegral.integral_pos (by linarith) hd.continuousOn (fun t _ => hd0 t) ⟨0, ⟨by linarith, hT.le⟩, ?_⟩
    simp [d,s]
  have hDbd : D ≤ 288 * L := by
    have hm : D ≤ 4 * Real.log (1 + T) := by
      simpa [D,d,s] using full_integral_bound 1 T (by norm_num) hT.le
    have hh := perron_height_log hU1
    change Real.log (1 + T) ≤ 72 * Real.log (2 * U) at hh
    rw [hL] at hh
    linarith
  obtain ⟨a', b', ha', hb', hRep⟩ := perron_bilin_integral (X := X) hM hK a b
  let P (i : ℕ) : ℂ := ∑ m ∈ Ico M (2 * M), ∑ k ∈ Ico K (2 * K),
    (a m * b k * F i (m * k)) * perronI ((k : ℝ) / ((m : ℝ) + 1 / 2)) 1 T
  let G (i : ℕ) (t : ℝ) := bilinFull (a' t) (b' t) (F i) M K
  let H := fun t : ℝ => ∑ i ∈ S, w i * ‖G i t‖ ^ 2
  let J := fun i => ∫ t in -T..T, d t * ‖G i t‖ ^ 2
  have hGc (i : ℕ) : Continuous (G i) := (hRep (F i)).1
  have hH : Continuous H := by
    dsimp only [H]
    exact continuous_finsetSum _ (fun i _ => ((hGc i).norm.pow 2).const_mul _)
  obtain ⟨t0, _, hPeak⟩ := exists_max_on_Icc H hH T hT.le
  refine ⟨a' t0, b' t0, ha' t0, hb' t0, ?_⟩
  have hH0 : 0 ≤ H t0 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hc0 : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    have he : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have hrC : Continuous (fun t : ℝ => (r : ℂ) ^ s t / s t) := by
    have hsc := (continuous_const_cpow' (Complex.ofReal_ne_zero.mpr hr.ne')).comp
      (show Continuous s by dsimp [s]; fun_prop)
    exact hsc.div (by dsimp [s]; fun_prop) hs
  have hNorm (i : ℕ) : ‖P i‖ ≤ 4 * ∫ t in -T..T, d t * ‖G i t‖ := by
    have hId : P i = (1 / (2 * Real.pi) : ℂ) * ∫ t in -T..T, ((r : ℂ) ^ s t / s t) * G i t :=
      (hRep (F i)).2
    rw [hId, norm_mul]
    refine ((mul_le_mul_of_nonneg_right hc0 (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
    refine (intervalIntegral.norm_integral_le_integral_norm hTT).trans ?_
    have hMon := intervalIntegral.integral_mono_on (μ := volume) hTT
      ((hrC.mul (hGc i)).norm.intervalIntegrable _ _)
      (((hd.mul (hGc i).norm).const_mul 4).intervalIntegrable _ _)
      (fun t _ => by
        change ‖((r : ℂ) ^ s t / s t) * G i t‖ ≤ 4 * (d t * ‖G i t‖)
        rw [norm_mul, norm_div, div_eq_mul_inv]
        have he : ‖(r : ℂ) ^ s t‖ = r := by simpa [s] using norm_cpow_pos r 1 t hr
        rw [he]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr4 (hd0 t))
          (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
    rwa [intervalIntegral.integral_const_mul] at hMon
  have hEach (i : ℕ) : ‖B i‖ ^ 2 ≤ 32 * D * J i + (U⁻¹) ^ 2 := by
    have hErr : ‖B i - P i‖ ≤ 1 / (2 * U) := perron_bilin_error hX hM hK hMK hKM a b (F i) ha hb (hF i) hU1
    have hEq : B i = P i + (B i - P i) := by ring
    have hTrian : ‖B i‖ ≤ ‖P i‖ + 1 / (2 * U) := by
      rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hErr)
    have hP2 : ‖P i‖ ^ 2 ≤ 16 * D * J i := by
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2
      have hc := weighted_window_cauchy hTT d (fun t => ‖G i t‖) hd (hGc i).norm hd0 hD
      have h := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 16)
      change 16 * (∫ t in -T..T, d t * ‖G i t‖) ^ 2 ≤ 16 * (D * J i) at h
      exact hs2.trans (by simpa only [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, mul_assoc] using h)
    calc
      _ ≤ (‖P i‖ + 1 / (2 * U)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTrian 2
      _ ≤ 2 * ‖P i‖ ^ 2 + 2 * (1 / (2 * U)) ^ 2 := by nlinarith [sq_nonneg (‖P i‖ - 1 / (2 * U))]
      _ ≤ _ := by
        have he : 2 * (1 / (2 * U)) ^ 2 ≤ (U⁻¹) ^ 2 := by
          have hEq' : 2 * (1 / (2 * U)) ^ 2 = (1 / 2 : ℝ) * (U⁻¹) ^ 2 := by field_simp
          rw [hEq']
          exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) (sq_nonneg _)).trans_eq (one_mul _)
        linarith
  have hS : ∑ i ∈ S, w i * J i ≤ D * H t0 := by
    have hInt (i : ℕ) (_ : i ∈ S) : IntervalIntegrable (fun t => w i * (d t * ‖G i t‖ ^ 2)) volume (-T) T :=
      ((hd.mul ((hGc i).norm.pow 2)).const_mul _).intervalIntegrable _ _
    have hsum : (∑ i ∈ S, w i * J i) = ∫ t in -T..T, d t * H t := by
      simp only [J, ← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum hInt]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [H]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsum]
    have hMon := intervalIntegral.integral_mono_on (μ := volume) hTT
      ((hd.mul hH).intervalIntegrable _ _) ((hd.mul_const (H t0)).intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_left (hPeak t ht) (hd0 t))
    rwa [intervalIntegral.integral_mul_const] at hMon
  have hScale : 32 * D ^ 2 ≤ (2048 * L) ^ (2 : ℕ) := by
    calc
      _ ≤ 32 * (288 * L) ^ (2 : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hDbd 2) (by norm_num)
      _ ≤ _ := by nlinarith [sq_nonneg L]
  change (∑ i ∈ S, w i * ‖B i‖ ^ 2) ≤ (2048 * L) ^ 2 * H t0 + V * (U⁻¹) ^ 2
  calc
    _ ≤ ∑ i ∈ S, w i * (32 * D * J i + (U⁻¹) ^ 2) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hEach i) (hw i))
    _ = (32 * D) * (∑ i ∈ S, w i * J i) + V * (U⁻¹) ^ 2 := by
      dsimp only [V]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ (32 * D) * (D * H t0) + V * (U⁻¹) ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hS (by positivity)) le_rfl
    _ = (32 * D ^ 2) * H t0 + V * (U⁻¹) ^ 2 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hScale hH0) le_rfl

/-- PROVED reduction: the uniform mean square form of Lemma 3.3 implies P0088 page 10
Lemma 3.3 as printed, `Lemma33Statement`, by the one point family s = {0}, w = 1,
F_0 = F, and the square root of x^2 ≤ y^2 + e^2 ≤ (y + e)^2. The range M K X ≤ 1 is
`concl_of_MKX_le_one`. -/
theorem lemma33_of_mean_square
    (hMS : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (M K : ℕ) (a b : ℕ → ℂ)
      (s : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℂ),
      0 < X → (∀ i n, ‖F i n‖ ≤ X) → 2 ≤ M → 2 ≤ K →
      (∀ m, ‖a m‖ ≤ 1) → (∀ k, ‖b k‖ ≤ 1) → (∀ i, 0 ≤ w i) →
      ∃ a' b' : ℕ → ℂ, (∀ m, ‖a' m‖ ≤ ‖a m‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
        ∑ i ∈ s, w i * ‖bilinB a b (F i) M K‖ ^ 2 ≤
          (C * Real.log (2 * M * K * X)) ^ 2 *
            ∑ i ∈ s, w i * ‖bilinFull a' b' (F i) M K‖ ^ 2 +
            (∑ i ∈ s, w i) * ((X * M * K)⁻¹) ^ 2) :
    Lemma33Statement := by
  obtain ⟨C, hC0, hC⟩ := hMS
  refine ⟨C, fun X F M K a b hX hF hM hK ha hb => ?_⟩
  by_cases hs : (M : ℝ) * K * X ≤ 1
  · exact concl_of_MKX_le_one C X F M K a b hX (by omega) (by omega) hF ha hb hs
  push_neg at hs
  obtain ⟨a', b', ha', hb', hbd⟩ :=
    hC X M K a b {0} (fun _ => 1) (fun _ => F) hX (fun _ n => hF n) hM hK ha hb
      (fun _ => zero_le_one)
  refine ⟨a', b', ha', hb', ?_⟩
  simp only [Finset.sum_singleton, one_mul] at hbd
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hL : 0 ≤ Real.log (2 * M * K * X) := Real.log_nonneg (by nlinarith)
  have hCL : 0 ≤ C * Real.log (2 * M * K * X) := mul_nonneg hC0 hL
  have he : 0 ≤ (X * M * K)⁻¹ := by positivity
  set x := ‖bilinB a b F M K‖
  set y := C * Real.log (2 * M * K * X) * ‖bilinFull a' b' F M K‖
  set e := (X * M * K)⁻¹
  have hy : 0 ≤ y := mul_nonneg hCL (norm_nonneg _)
  have hx : 0 ≤ x := norm_nonneg _
  have h2 : x ^ 2 ≤ (y + e) ^ 2 := by
    have : x ^ 2 ≤ y ^ 2 + e ^ 2 := by
      have := hbd
      simp only [y, mul_pow] at this ⊢
      linarith
    nlinarith
  exact (pow_le_pow_iff_left₀ hx (add_nonneg hy he) two_ne_zero).mp h2

/-- P0088 page 10 Lemma 3.3 as printed. CONDITIONAL ON the LEAF `lemma33_mean_square`. -/
theorem lemma33_from_mean_square : Lemma33Statement :=
  lemma33_of_mean_square lemma33_mean_square

end LeanLab.KumchevLiu2007.Lemma33MeanSquare1123
